import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26517 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633995044390051610648) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 117656200872022) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 7674584201973245181964) (lf 5436465227) (lf 5436465227)) (lf 3195157)) (node (node (lf 42334217805837) (lf 85770363666460) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1130485979774369812) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7453223280784909303834) (lf 53332287348821) (lf 53332287348821)) (lf 3490121)) (node (node (lf 83418980840614172431630340) (lf 98964100300852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423445291032) (lf 1130525563401519142) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15772442819) (lf 999910174259609674) (lf 15772442819) (lf 15772442819)) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 1008918473160097864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926090784102505085681668) (lf 7674512142180183867400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007221) (lf 128652189450330))) (node (node (node (lf 1597579) (lf 1008889887468552216) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 123153759010912) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 828739303156154380) (lf 1712209) (lf 1712209)) (lf 3490077)) (node (node (lf 385041) (lf 954857684640268332) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 1130517865612050452) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 7674674287159932289060) (lf 66526963769417) (lf 66526963769417)) (lf 3424597)) (node (node (lf 6641530511650192507012) (lf 954863182198407222) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414162721943142426) (lf 16442392624) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407411962027) (lf 85771236081692)) (node (node (lf 10537361549) (lf 8456454216) (lf 10537361549) (lf 10537361549)) (node (lf 44535120437257) (lf 7674593206973476683784) (lf 44535120437257) (lf 44535120437257)) (lf 1693419988264353848) (lf 128650914381835))) (node (node (node (lf 10000343173) (lf 810733699665920028) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1130494775062216712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 6272631656766815633428) (lf 6107603027) (lf 6107603027)) (lf 3178801)) (node (node (lf 5435957261) (lf 94566053871660) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1130493676758532122) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 882796792335859750) (lf 14832738461) (lf 14832738461)) (lf 3277151)) (node (node (lf 118209782161559) (lf 1008906380545622070) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 138001460691006) (lf 12684992669) (lf 12684992669)) (lf 13503584176538449985582) (lf 918833285130780683)) (node (node (lf 15100780697) (lf 1008918474770874444) (lf 15100780697) (lf 15100780697)) (node (lf 927853687049044106) (lf 8191237149027105013768) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826438225983) (lf 8633850929201975492632))) (node (node (node (lf 9740205138888510980100) (lf 954848889621086236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 1130484879725854732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510330671253) (lf 8191093041535610290198) (lf 121510330671253) (lf 121510330671253)) (lf 3359035)) (node (node (lf 10403094675) (lf 98962757976116) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1130504672546062372) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212566) (lf 122052099637296) (lf 15034212566) (lf 15034212566)) (lf 3539307)) (node (node (lf 48932092846101) (lf 963872582892437562) (lf 48932092846101) (lf 48932092846101)) (node (lf 1597507) (lf 134705073340504) (lf 1597507) (lf 1597507)) (lf 2056437) (lf 102263910498362)) (node (node (lf 11476983971) (lf 116556689080404) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 7674512144379207122956) (lf 114912724082829) (lf 114912724082829)) (lf 3260681) (lf 819738703118647320)))) (node (node (node (node (lf 155659) (lf 8265096191712208519192) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8053882970) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 8191102043237306908684) (lf 7449731147) (lf 7449731147)) (lf 3162391)) (node (node (lf 95117487743109) (lf 810742498980167724) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 1130493676355878932) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 882790193923751962) (lf 53332287348809) (lf 53332287348809)) (lf 3260747)) (node (node (lf 99516339626131) (lf 98964100382772) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515703) (lf 1130507971483648042) (lf 1515703) (lf 1515703)) (lf 195719848542244) (lf 3383707)) (node (node (lf 85772310036618) (lf 1008922871206674504) (lf 85772310036618) (lf 85772310036618)) (node (lf 116561924366530) (lf 6789077433839769534472) (lf 116561924366530) (lf 116561924366530)) (lf 8121147447) (lf 1053965465221333003))) (node (node (node (lf 873787397950750852) (lf 83570937610264) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831877675) (lf 128651317035110) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 7674728317161321299980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211559)) (node (node (lf 647199) (lf 7822338316140471222316) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 1130488178931875862) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 8191237164420267802660) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3359063)) (node (node (lf 7822230220957683957892) (lf 8265060179407863906358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150620029082) (lf 138004682096688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224444023324234301610) (lf 954857684640038923)) (node (node (lf 12684861589) (lf 8053882952) (lf 12684861589) (lf 12684861589)) (node (lf 1477229061188648968) (lf 7674611221371986198536) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 2056413) (lf 6346382606463792283672))) (node (node (node (lf 11074117765) (lf 810733702887145500) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1130504670667014152) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 6789149498030877360148) (lf 14295916691) (lf 14295916691)) (lf 3326257)) (node (node (lf 9731940489) (lf 1053936878858616876) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 1130504671874973722) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701915) (lf 7674674290458467172394) (lf 69825498701915) (lf 69825498701915)) (lf 3391845)) (node (node (lf 963870386017198226) (lf 100064014680118) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11732412989545260630046) (lf 1103496271069052996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1958125) (lf 98962757812235)) (node (node (lf 15100747921) (lf 112158642585676) (lf 15100747921) (lf 15100747921)) (node (lf 1053955576127045770) (lf 999873890375893000) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 991329) (lf 7822230218754297856024))) (node (node (node (lf 10268778629) (lf 954848891365916700) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763625100) (lf 1130494775330652172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 882787994900496406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506491)) (node (node (lf 12013723795) (lf 918833286741590068) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 134701180977188) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 882806687940509752) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 101715094462613) (lf 102262635184186) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 1130534363252768862) (lf 14161584323) (lf 14161584323)) (lf 2056439) (lf 112156897542155)) (node (node (lf 15235113123) (lf 116556689244244) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 7231799293808627335180) (lf 114912724033677) (lf 114912724033677)) (lf 3195149) (lf 837753101628162072)))) (node (node (node (node (lf 548899) (lf 954846691940007960) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 128651317035098) (lf 12416508069) (lf 12416508069)) (node (lf 14966989007) (lf 765688908372852748) (lf 14966989007) (lf 14966989007)) (lf 3293463)) (node (node (lf 112711552835717) (lf 819749698234925100) (lf 112711552835717) (lf 112711552835717)) (node (lf 167129056133164) (lf 1130496974890811412) (lf 167129056133164) (lf 167129056133164)) (node (lf 48934106505241) (lf 6789149506826970382372) (lf 48934106505241) (lf 48934106505241)) (lf 3457357)) (node (node (lf 117108525703317) (lf 1053941276905127988) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 1130525563669954602) (lf 12416622745) (lf 12416622745)) (lf 13208400242012121219110) (lf 954846693215076376)) (node (node (lf 1286173) (lf 116556688949320) (lf 1286173) (lf 1286173)) (node (lf 116561924366468) (lf 6272586614173472079880) (lf 116561924366468) (lf 116561924366468)) (lf 7986798679) (lf 123154631475296))) (node (node (node (lf 2483101701) (lf 83571340410904) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1130480481410842632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448525) (lf 8781559983183671934988) (lf 14027448525) (lf 14027448525)) (lf 3326247)) (node (node (lf 1695889) (lf 8265096202707324796972) (lf 1695889) (lf 1695889)) (node (lf 6863008549520194945170) (lf 137998776008726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275482) (lf 7010591501604692099110) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277145)) (node (node (lf 47832447000599) (lf 8265096208204882935862) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 1130517868027969592) (lf 12685107381) (lf 12685107381)) (lf 15906726093) (lf 94567328956460)) (node (node (lf 8117414155484147122316) (lf 128650914381896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979607107) (lf 936823494652854280) (lf 58829979607107) (lf 58829979607107)) (lf 2007229) (lf 702645111464624152))) (node (node (node (lf 13221798021) (lf 819740902544556060) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1130514566271811592) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 7231952420594004721684) (lf 48933972369477) (lf 48933972369477)) (lf 3473717)) (node (node (lf 1712273) (lf 819754096281436212) (lf 1712273) (lf 1712273)) (node (lf 31339772698647) (lf 1130517866014703642) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451415) (lf 936849882931986480) (lf 69825364451415) (lf 69825364451415)) (lf 3539301)) (node (node (lf 13745439023113) (lf 918836583665827898) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 1130517869235929162) (lf 12819325103) (lf 12819325103)) (lf 974947) (lf 98965375615028)) (node (node (lf 1335331) (lf 963886876543598676) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (lf 3252619) (lf 810731502655930392))) (node (node (node (lf 221195) (lf 1008892085283848220) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1130507969470382092) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856315822162) (lf 828744800714293270) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 954862083760619572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 137999849750566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 8781587028970692018232) (lf 15101321425) (lf 15101321425)) (lf 3506547)) (node (node (lf 12416393353) (lf 102262635266106) (lf 12416393353) (lf 12416393353)) (node (lf 1859779) (lf 630578717843881992) (lf 1859779) (lf 1859779)) (lf 2056419) (lf 1008922871206674443)) (node (node (lf 55528894341157) (lf 1008923970986836054) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886822541) (lf 6051225687487578062860) (lf 130305886822541) (lf 130305886822541)) (lf 3326221) (lf 963853888912949272)))) (node (node (node (node (lf 1335429) (lf 963853891597418520) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 123153356210272) (lf 1515687) (lf 1515687)) (node (lf 16040714443) (lf 999876089398820876) (lf 16040714443) (lf 16040714443)) (lf 3277083)) (node (node (lf 7527046280383705464964) (lf 837764094731173932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 167129056116752) (lf 1130504671472320532) (lf 167129056116752) (lf 167129056116752)) (node (lf 53332287332377) (lf 765702102512386084) (lf 53332287332377) (lf 53332287332377)) (lf 3244369)) (node (node (lf 99516339626117) (lf 8264979114614571089974) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576050203) (lf 134703328297008) (lf 34638576050203) (lf 34638576050203)) (lf 58830516477995) (lf 83572212875288)) (node (node (lf 156132597514252) (lf 117656200593480) (lf 156132597514252) (lf 156132597514252)) (node (lf 1753282) (lf 738665108900970504) (lf 1753282) (lf 1753282)) (lf 16577642678) (lf 8456536075))) (node (node (node (lf 4630618117) (lf 8633850931400998748188) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1130485978969063432) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206673) (lf 675621313871790100) (lf 15101206673) (lf 15101206673)) (lf 3375405)) (node (node (lf 113261375783050) (lf 1053936877918961708) (lf 113261375783050) (lf 113261375783050)) (node (lf 1387139475112869908) (lf 1130517865746268182) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101305037) (lf 828753596807315494) (lf 15101305037) (lf 15101305037)) (lf 3440987)) (node (node (lf 84023517546408279848181766) (lf 1053942375477100598) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548461) (lf 1130534360702631992) (lf 1548461) (lf 1548461)) (lf 15906480301) (lf 94567329103916)) (node (node (lf 4228112407) (lf 954875279242330188) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 855758701897170952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1126034063100707004) (lf 702645113209454616))) (node (node (node (lf 1122313) (lf 1008892084880998428) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 137997836812296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 7674728321559367811092) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408183)) (node (node (lf 1812127763) (lf 918833285130944564) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1130494776941264932) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 999906875724562480) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391851)) (node (node (lf 48929945346057) (lf 7822338323837052616762) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 134704133767248) (lf 1564861) (lf 1564861)) (lf 811059) (lf 100063611633675)) (node (node (lf 11208532131) (lf 1008922871475208276) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 6789068428839538032652) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3350935) (lf 819738699897421848))) (node (node (node (lf 1269899) (lf 85770363502620) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1103503963892465676) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 7674755344256643710998) (lf 16577716439) (lf 16577716439)) (lf 3195205)) (node (node (lf 46732801155093) (lf 954862085505450036) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1130514568285077542) (lf 31339772813337) (lf 31339772813337)) (node (lf 6913040483) (lf 909834882774548548) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 50031738724379) (lf 1053944575440011322) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 630578720528236552) (lf 46734412161093) (lf 46734412161093)) (lf 1859763) (lf 116557561659476)) (node (node (lf 12148056227) (lf 117656200708182) (lf 12148056227) (lf 12148056227)) (node (lf 8707854109071898132620) (lf 8191048000041778364428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260687) (lf 83570937364504))))) (node (node (node (node (node (lf 286725) (lf 918817894920978456) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 123152013983834) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 738667310608580620) (lf 6376005711) (lf 6376005711)) (lf 3227925)) (node (node (lf 80999653353768227677749252) (lf 7822230229749414133804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1103466581033435156) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 738675007189975066) (lf 48934106603593) (lf 48934106603593)) (lf 3162443)) (node (node (lf 83418980840616371656237060) (lf 98964502954036) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1405189058262908980) (lf 1130534359494672422) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15772442787) (lf 1071967769371279434) (lf 15772442787) (lf 15772442787)) (lf 3219847)) (node (node (lf 85232590957988797898440714) (lf 112158239719496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97926681115943859833552900) (lf 666607517547266056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8523817079) (lf 8053800971))) (node (node (node (lf 1335443) (lf 1008889887871205400) (lf 1335443) (lf 1335443)) (node (lf 1515657) (lf 8053899364) (lf 1515657) (lf 1515657)) (node (lf 44535523156041) (lf 8191183108030599725068) (lf 44535523156041) (lf 44535523156041)) (lf 3522845)) (node (node (lf 253963) (lf 1008900880974020652) (lf 253963) (lf 253963)) (node (lf 12282405043) (lf 134700107235348) (lf 12282405043) (lf 12282405043)) (node (lf 53332287234073) (lf 828752497295687716) (lf 53332287234073) (lf 53332287234073)) (lf 3473749)) (node (node (lf 7822122132367603810436) (lf 1008906378532159542) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911276699) (lf 16845045808) (lf 105015911276699) (lf 105015911276699)) (lf 131407411765419) (lf 85771236130844)) (node (node (lf 14832345243) (lf 123152013983816) (lf 14832345243) (lf 14832345243)) (node (lf 48933166948361) (lf 747672310840082440) (lf 48933166948361) (lf 48933166948361)) (lf 2056427) (lf 128652189565034))) (node (node (node (lf 11074084997) (lf 810733701544968220) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 1130496974085505032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 738671705970737172) (lf 6107619411) (lf 6107619411)) (lf 3211569)) (node (node (lf 3288473609) (lf 94566456524844) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 1130494776270176282) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008927826794610844) (lf 8191237165519779430438) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3318163)) (node (node (lf 118209782145171) (lf 100063612010550) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1130525565012131902) (lf 1564735) (lf 1564735)) (lf 16040943823) (lf 954862082686615563)) (node (node (lf 1286289) (lf 1008918475173527628) (lf 1286289) (lf 1286289)) (node (lf 8634004080183119200394) (lf 7674755336560062316552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 14093884494345342271550) (lf 774702706844860440))) (node (node (node (lf 9740205143286557491204) (lf 954848889755303964) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 1130485979237498892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364932) (lf 6789149499130388987926) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3391803)) (node (node (lf 12013707411) (lf 98964100153396) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1130507971080994852) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212558) (lf 7674701319752812838968) (lf 15034212558) (lf 15034212558)) (lf 3162479)) (node (node (lf 48932092846089) (lf 963872583295090746) (lf 48932092846089) (lf 48932092846089)) (node (lf 5033730115) (lf 138003608223832) (lf 5033730115) (lf 5033730115)) (lf 2007267) (lf 102263037575179)) (node (node (lf 12013854883) (lf 116556286443604) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 666609716570521612) (lf 112713566560397) (lf 112713566560397)) (lf 3293449) (lf 819738703521300504)))) (node (node (node (node (lf 286731) (lf 954846690597830680) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 8456536154) (lf 12282290339) (lf 12282290339)) (node (lf 7449862223) (lf 7231889365801174908940) (lf 7449862223) (lf 7449862223)) (lf 3211543)) (node (node (lf 95118293082253) (lf 810742499382820908) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1103473178103300116) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 7674674281662374150170) (lf 66526963769431) (lf 66526963769431)) (lf 3342667)) (node (node (lf 117108525670547) (lf 98964503035956) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 1130514568553513002) (lf 12416639129) (lf 12416639129)) (lf 1603336999258325028) (lf 3408255)) (node (node (lf 102265051635850) (lf 116554944118856) (lf 102265051635850) (lf 102265051635850)) (node (lf 954875284410613892) (lf 7231799291609604079624) (lf 954875284410613892) (lf 954875284410613892)) (lf 8523800679) (lf 123153356161035))) (node (node (node (lf 1089541) (lf 83571340263448) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 8456700006) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396576851988690042896) (lf 882782498684698636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 8633995055385167888428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1130493676490096662) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 999889283538681892) (lf 52232909905947) (lf 52232909905947)) (lf 3408215)) (node (node (lf 7822230220957885309060) (lf 8633995060882726027318) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150619963546) (lf 1103489673193881656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9224435015574619766954) (lf 94564040146951)) (node (node (lf 14832345237) (lf 8456536136) (lf 14832345237) (lf 14832345237)) (node (lf 1663051) (lf 765686709349597192) (lf 1663051) (lf 1663051)) (lf 2056381) (lf 6641530511643681980440))) (node (node (node (lf 13221601413) (lf 810733703289798684) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1130507969201946632) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 7453250299084138692628) (lf 14430134467) (lf 14430134467)) (lf 3375413)) (node (node (lf 1187981) (lf 1053936879261270060) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1130507970409906202) (lf 1499191) (lf 1499191)) (node (lf 53332690034719) (lf 828755795830571050) (lf 53332690034719) (lf 53332690034719)) (lf 3424613)) (node (node (lf 117659959230615) (lf 1053942376416755766) (lf 117659959230615) (lf 117659959230615)) (node (lf 11732696719070832476190) (lf 134703328460868) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1958097) (lf 98965375451188)) (node (node (lf 1843353) (lf 1053954471044661324) (lf 1843353) (lf 1843353)) (node (lf 1679437) (lf 1071931485487562760) (lf 1679437) (lf 1679437)) (lf 3187075) (lf 7896017195049270280216))) (node (node (node (lf 10268844169) (lf 963856090218020892) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 1130496974353940492) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 82469278056470) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522875)) (node (node (lf 14161207443) (lf 918833288083767348) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1103503965503078436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018385) (lf 7674755362948341383224) (lf 53332690018385) (lf 53332690018385)) (lf 3391859)) (node (node (lf 10268893321) (lf 102263037837370) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 1053954470104891403)) (node (node (lf 8338730055520019054755) (lf 117654455795798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 7453160222693544607756) (lf 121510062301325) (lf 121510062301325)) (lf 3244301) (lf 837753102030815256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846692342661144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 8456699994) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 828739301008605196) (lf 16040730831) (lf 16040730831)) (lf 3326231)) (node (node (lf 112711552966797) (lf 819749698637578284) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842879504) (lf 134700106907668) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882073) (lf 8191102056431446442020) (lf 66526426882073) (lf 66526426882073)) (lf 3490125)) (node (node (lf 99516071190661) (lf 1053941277307781172) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 1130534359763107882) (lf 12416622745) (lf 12416622745)) (lf 1612353544697692198) (lf 83572212662296)) (node (node (lf 15944730714125) (lf 117653784674376) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101699) (lf 7674539163777948139528) (lf 14430101699) (lf 14430101699)) (lf 7986798647) (lf 128649974808587))) (node (node (node (lf 4630585349) (lf 6641602571436743295004) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1103463281693196296) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 999876089399148556) (lf 15101206735) (lf 15101206735)) (lf 3162411)) (node (node (lf 1433739) (lf 954857687056285740) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 1130504671606538262) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 7231952430489609371686) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342681)) (node (node (lf 84022336846697872777953286) (lf 954863184614424630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 134702523154488) (lf 12685107373) (lf 12685107373)) (lf 15906726061) (lf 1053936877918584843)) (node (node (lf 2080595991) (lf 128651317035080) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 74772696662024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941725) (lf 702645111598841880))) (node (node (node (lf 73735) (lf 837755300651417628) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 1103496267042521096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 7674674278363839266836) (lf 48933972254741) (lf 48933972254741)) (lf 3506485)) (node (node (lf 1204243) (lf 819754096684089396) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 137999044771866) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 101160975794224) (lf 69825364451407) (lf 69825364451407)) (lf 3359079)) (node (node (lf 31337759301653) (lf 102260621770810) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 138002265997386) (lf 12819292335) (lf 12819292335)) (lf 974931) (lf 98964502642699)) (node (node (lf 2617548835) (lf 963886876946251860) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (lf 3285391) (lf 8633886957998994522136))) (node (node (node (lf 352267) (lf 1008892086491807772) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1130514566540247052) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7453367393773962166294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 1220629) (lf 954862083894837300) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1103483074916057126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305041) (lf 1071957873766629432) (lf 15101305041) (lf 15101305041)) (lf 3539315)) (node (node (lf 828746454143238280) (lf 102263037919290) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 7231754255613330292744) (lf 14161633475) (lf 14161633475)) (lf 2056403) (lf 116554944118795)) (node (node (lf 55528894275589) (lf 1008923972329013334) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898132676) (lf 6272586616372495335436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3162383) (lf 83568924098584)))) (node (node (node (node (lf 1597573) (lf 1053925882802683928) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 123153758863456) (lf 1368201) (lf 1368201)) (node (lf 1827023) (lf 7231952416195958210572) (lf 1827023) (lf 1827023)) (lf 3293467)) (node (node (lf 7527046286980976582794) (lf 8633913990591875072044) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1130507970007253012) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 909817289648767012) (lf 66526426865737) (lf 66526426865737)) (lf 3342673)) (node (node (lf 117108525670533) (lf 8633913996089433210934) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629418) (lf 138001863180336) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098570) (lf 810733704162213916)) (node (node (lf 1279038238836817932) (lf 123151745499208) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1753294) (lf 7231862342004387381256) (lf 1753294) (lf 1753294)) (lf 8121147481) (lf 8053899275))) (node (node (node (lf 2483200005) (lf 774704905868115996) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 1130488177992351752) (lf 129205167055019) (lf 129205167055019)) (node (lf 1008921229322190992) (lf 693635709696950292) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3457325)) (node (node (lf 1187857) (lf 94566053789740) (lf 1187857) (lf 1187857)) (node (lf 11363446580124630417428) (lf 134700241453078) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101304989) (lf 8191183122324250886182) (lf 15101304989) (lf 15101304989)) (lf 3473755)) (node (node (lf 84023517546408279781031942) (lf 100063611928630) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548445) (lf 1130514569895690302) (lf 1548445) (lf 1548445)) (lf 1957999) (lf 94566456066055)) (node (node (lf 6375596055) (lf 963882478497087564) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 7453367386077380771848) (lf 113813212455107) (lf 113813212455107)) (lf 8523735135) (lf 6641602569237720039448))) (node (node (node (lf 40133852209157) (lf 85769960620060) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915460010125) (lf 1130525561388253192) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531272257522401300) (lf 882786896731209748) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178809)) (node (node (lf 3422773267) (lf 954862082686779444) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 1130496975964553252) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 936859778536783920) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3441003)) (node (node (lf 48932092846103) (lf 918836586618650682) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564857) (lf 138002668650576) (lf 1564857) (lf 1564857)) (lf 679987) (lf 100064887242806)) (node (node (lf 11476967587) (lf 1008922872817385556) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 7010429357724455305228) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178761) (lf 7527091320773662916632))) (node (node (node (lf 1400971) (lf 85769960865820) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1130525561656688652) (lf 4228243495) (lf 4228243495)) (node (lf 14967038103) (lf 936831191771381782) (lf 14967038103) (lf 14967038103)) (lf 3260741)) (node (node (lf 46732801187861) (lf 963869284357554228) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 1130517866820010022) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181475939) (lf 8191264203610218119236) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 50031738740763) (lf 1053944575842664506) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 8190984947447971807240) (lf 55530505183301) (lf 55530505183301)) (lf 1728691) (lf 1053959967663112203)) (node (node (lf 99517413499043) (lf 117655798071382) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 6789140486433576091660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293455) (lf 83571340017688))))) (node (node (node (node (node (lf 286727) (lf 918817895323631640) (lf 286727) (lf 286727)) (node (lf 810742502000967812) (lf 123153356161114) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449747535) (lf 8191093036038052151308) (lf 7449747535) (lf 7449747535)) (lf 3277077)) (node (node (lf 81000833945388945089052676) (lf 810742497772208172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1130488178797658132) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 6789149501329412243482) (lf 66526426882133) (lf 66526426882133)) (lf 3195211)) (node (node (lf 99516071190675) (lf 1008905280631341108) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405189058262908952) (lf 138000118186026) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 128658095751330) (lf 999913472794493008) (lf 128658095751330) (lf 128658095751330)) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 112158642372680) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 6272568599774962565128) (lf 117111747289283) (lf 117111747289283)) (lf 8121147495) (lf 8456454151))) (node (node (node (lf 1597587) (lf 83570937593880) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 8456700004) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750395977) (lf 7453340366678639755276) (lf 53331750395977) (lf 53331750395977)) (lf 3178789)) (node (node (lf 253959) (lf 94566053642284) (lf 253959) (lf 253959)) (node (lf 12550840499) (lf 1130525562193559572) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 7674701308757696561188) (lf 66526963769369) (lf 66526963769369)) (lf 3490133)) (node (node (lf 7822230220957885309074) (lf 100063611781174) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911211163) (lf 134705073340464) (lf 105015911211163) (lf 105015911211163)) (lf 9224444023324234498250) (lf 837764092583575559)) (node (node (lf 86322065875085) (lf 123153356161096) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 765686706665242632) (lf 48933703852041) (lf 48933703852041)) (lf 2056379) (lf 128652189614186))) (node (node (node (lf 13221568645) (lf 810733701679185948) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 134699301601288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430150867) (lf 6789140490831622602772) (lf 14430150867) (lf 14430150867)) (lf 3244337)) (node (node (lf 5435957257) (lf 94566053888044) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 1130496975293464602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 936839987864404006) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 100065759912082) (lf 100064014663734) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823216705591) (lf 1130534361105285182) (lf 69823216705591) (lf 69823216705591)) (lf 16040943791) (lf 954862086377865268)) (node (node (lf 1843357) (lf 112158239916108) (lf 1843357) (lf 1843357)) (node (lf 1053955576194228362) (lf 909801897425715208) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1040505) (lf 774702707247513624))) (node (node (node (lf 9740205143287027277830) (lf 8634031075386093895708) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062952877763674252) (lf 1130488178260787212) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269653364884) (lf 747680007421476886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440955)) (node (node (lf 14161191059) (lf 98964502806580) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1130514568150859812) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 7453367412465659838520) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 10268893333) (lf 102261427224634) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 134706147213400) (lf 1614019) (lf 1614019)) (lf 2007251) (lf 102263910547514)) (node (node (lf 15235080355) (lf 1053958869091172436) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301381) (lf 8191020978444014092300) (lf 121510062301381) (lf 121510062301381)) (lf 3326217) (lf 837753099614896152)))) (node (node (node (node (lf 286739) (lf 954846690732048408) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 8053899354) (lf 12282355879) (lf 12282355879)) (node (lf 14027448523) (lf 7453250294686092181516) (lf 14027448523) (lf 14027448523)) (lf 3227927)) (node (node (lf 112711552868493) (lf 819749696221659180) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 1130494775867523092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 828746999737548826) (lf 53332287348761) (lf 53332287348761)) (lf 3375437)) (node (node (lf 117110136283283) (lf 98964100399156) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 1130517867088445482) (lf 12416639129) (lf 12416639129)) (lf 195719848296484) (lf 702645114081869848)) (node (node (lf 837755303000948874) (lf 1053958868151468104) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 112163408068740) (lf 7674521149379438624776) (lf 112163408068740) (lf 112163408068740)) (lf 8523800663) (lf 123154631426144))) (node (node (node (lf 872488965) (lf 1053925883742339096) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 128651317149802) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 8191237151226128269324) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260711)) (node (node (lf 1187979) (lf 918828890037256236) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1130494776001740822) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 6789167522324991524902) (lf 52232909840411) (lf 52232909840411)) (lf 3490135)) (node (node (lf 1237015) (lf 918834387595395126) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1130514569493037112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9224444022773874507946) (lf 94567328858156)) (node (node (lf 12684861581) (lf 8053899336) (lf 12684861581) (lf 12684861581)) (node (lf 58829979623499) (lf 828737101985349640) (lf 58829979623499) (lf 58829979623499)) (lf 2007277) (lf 702645109585575960))) (node (node (node (lf 11074183301) (lf 8264961085922410414108) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1103489669972656136) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 828743699055116308) (lf 14430134419) (lf 14430134419)) (lf 3391797)) (node (node (lf 14026940557) (lf 94566456688684) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 1130511268944838682) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701911) (lf 999892582073565226) (lf 69825498701911) (lf 69825498701911)) (lf 3457381)) (node (node (lf 117659959222418) (lf 1053942376819408950) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732696719070564040734) (lf 1103503967650562116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1941713) (lf 1053941275965161483)) (node (node (lf 1843345) (lf 112158642733132) (lf 1843345) (lf 1843345)) (node (lf 44535388921925) (lf 5534689831825006821388) (lf 44535388921925) (lf 44535388921925)) (lf 3195139) (lf 8264952076524132401176))) (node (node (node (lf 83572548509828) (lf 963856090620674076) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288719403) (lf 137998104920076) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 7231952421693516349462) (lf 1761367) (lf 1761367)) (lf 3162431)) (node (node (lf 12013756563) (lf 918833288486420532) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1130534359360454692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338129) (lf 909828285704781880) (lf 6510338129) (lf 6510338129)) (lf 3424627)) (node (node (lf 12416393367) (lf 1008908579166224442) (lf 12416393367) (lf 12416393367)) (node (lf 1663171) (lf 6051162634893771505672) (lf 1663171) (lf 1663171)) (lf 2023635) (lf 112158239719435)) (node (node (lf 1351717) (lf 1053959967663145046) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 7674521151578461880332) (lf 130306155323533) (lf 130306155323533)) (lf 3260685) (lf 918817891968155672)))) (node (node (node (node (lf 1138821) (lf 8265105198911463276568) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 123153356193888) (lf 1368229) (lf 1368229)) (node (lf 1695947) (lf 936825693676109836) (lf 1695947) (lf 1695947)) (lf 3162395)) (node (node (lf 6346382602072256233604) (lf 837764093523214380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369121227842879504) (lf 137998641790996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287332425) (lf 7453250307880231714852) (lf 53332287332425) (lf 53332287332425)) (lf 3539277)) (node (node (lf 117108257235077) (lf 98964503199796) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515673) (lf 138001057775664) (lf 1515673) (lf 1515673)) (lf 1925227) (lf 83572212826136)) (node (node (lf 1279038238836817932) (lf 1008923970718318664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14362984642) (lf 693629115311538184) (lf 14362984642) (lf 14362984642)) (lf 7986667575) (lf 8053882891))) (node (node (node (lf 1409392645) (lf 7822194192156302082076) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1130484879457419272) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 6789077440436839301140) (lf 15101206733) (lf 15101206733)) (lf 3195179)) (node (node (lf 1695883) (lf 954857687458938924) (lf 1695883) (lf 1695883)) (node (lf 31339638464533) (lf 1130507970141470742) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558295504352788506) (lf 7453313359374526644262) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 954863185017077814) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 138001058037816) (lf 12685107357) (lf 12685107357)) (lf 1941709) (lf 1053936880133685292)) (node (node (lf 4228112411) (lf 8456699976) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 7674674271766769500168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941693) (lf 8633778871607937433624))) (node (node (node (lf 188423) (lf 837755301054070812) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1130517864806744072) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522516036) (lf 828743701202665492) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522869)) (node (node (lf 1543675923) (lf 837768494790950964) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1130525562596212762) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451359) (lf 936856480001851440) (lf 69825364451359) (lf 69825364451359)) (lf 3408231)) (node (node (lf 48929945346069) (lf 102262635036730) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015844192430) (lf 1130525565817438282) (lf 105015844192430) (lf 105015844192430)) (lf 974899) (lf 98965375664180)) (node (node (lf 2885984291) (lf 116556286345300) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 6272559594774731063308) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293443) (lf 810731503863889944))) (node (node (node (lf 614411) (lf 1008892086894460956) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1130517865075179532) (lf 3154468903) (lf 3154468903)) (node (lf 14967038163) (lf 7674728322658879438870) (lf 14967038163) (lf 14967038163)) (lf 3547567)) (node (node (lf 29139004497941) (lf 8634031088580233429044) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1130504672680280102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095056) (lf 882809986475393086) (lf 123709958095056) (lf 123709958095056)) (lf 3252619)) (node (node (lf 1269787) (lf 102262635282490) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (lf 2056371) (lf 1053958868151468043)) (node (node (lf 10773132750418740527108) (lf 1008923972731666518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8117504253868195217548) (lf 693631311650439180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211535) (lf 1008889885857742872)))) (node (node (node (node (lf 1204363) (lf 83570937511960) (lf 1204363) (lf 1204363)) (node (lf 12416491657) (lf 1053965466160939104) (lf 12416491657) (lf 12416491657)) (node (lf 1958095) (lf 7453313345080875483148) (lf 1958095) (lf 1958095)) (lf 3375389)) (node (node (lf 7527046286980775231620) (lf 837764096744439852) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1103489670777962516) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 936838887815643172) (lf 48933972287513) (lf 48933972287513)) (lf 3375445)) (node (node (lf 117110136348821) (lf 837769594302578742) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629402) (lf 138002265882672) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545429098538) (lf 954848892238331932)) (node (node (lf 156132597465100) (lf 128649974726728) (lf 156132597465100) (lf 156132597465100)) (node (lf 14362984642) (lf 6789149491433807593480) (lf 14362984642) (lf 14362984642)) (lf 8121147449) (lf 9329115238))) (node (node (node (lf 4630683653) (lf 774704906270769180) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1103472077786349576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 6789095454835348815892) (lf 1728595) (lf 1728595)) (lf 3506477)) (node (node (lf 1140957193) (lf 1008900882584829996) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 1130525562327777302) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 8781478932684030279718) (lf 14832804045) (lf 14832804045)) (lf 3490139)) (node (node (lf 100615582834835) (lf 100064014581814) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 1130517868430622782) (lf 12685058221) (lf 12685058221)) (lf 69826438324327) (lf 94566456066059)) (node (node (lf 6375858207) (lf 112158239834188) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 7674728314962298044424) (lf 129206509478091) (lf 129206509478091)) (lf 8523735103) (lf 774702703623634968))) (node (node (node (lf 9739988966106397196292) (lf 85770363273244) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 1130534357481406472) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 999880487445659668) (lf 121510330785941) (lf 121510330785941)) (lf 3227961)) (node (node (lf 5570256915) (lf 963869282075738164) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 134701180649508) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162959) (lf 111056580591664) (lf 123710025162959) (lf 123710025162959)) (lf 3457387)) (node (node (lf 31337759285257) (lf 954865383637680186) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548473) (lf 1130525566220091472) (lf 1548473) (lf 1548473)) (lf 1666396739890462770) (lf 102263910252602)) (node (node (lf 12013838499) (lf 1008922873220038740) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 7231790286609372577804) (lf 121510062301387) (lf 121510062301387)) (lf 3211529) (lf 8264961083723387158552))) (node (node (node (lf 1663115) (lf 1053928082765594652) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1130534357749841932) (lf 7449468967) (lf 7449468967)) (node (lf 16577650839) (lf 999881586957287446) (lf 16577650839) (lf 16577650839)) (lf 3293509)) (node (node (lf 83417800140907063963435012) (lf 963869284760207412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 134701315194918) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778806339) (lf 8191291225207982391364) (lf 6778806339) (lf 6778806339)) (lf 3473785)) (node (node (lf 85231410240267290920763402) (lf 102263038083130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 5534689829625983565832) (lf 55531042054213) (lf 55531042054213)) (lf 9224480056518695862450) (lf 123151745499147)) (node (node (lf 12148121765) (lf 117656200724566) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 7231862344203410636812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326223) (lf 7822338305145354944536))))) (node (node (node (node (node (lf 548871) (lf 7896161310237346398232) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 123153758814298) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 6789149493632830849036) (lf 6375989323) (lf 6375989323)) (lf 3293461)) (node (node (lf 81000834017446539126980612) (lf 8633886968994110799916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1103472078591655956) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 7453250302382673575962) (lf 48934106603545) (lf 48934106603545)) (lf 3244363)) (node (node (lf 117108257235091) (lf 1008905281033994292) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 1130504672948715562) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542276) (lf 1071978764487606360) (lf 195719848542276) (lf 195719848542276)) (lf 3359103)) (node (node (lf 102814874558611) (lf 963886874261880904) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289221) (lf 675614714117668872) (lf 117111747289221) (lf 117111747289221)) (lf 8121147479) (lf 123152013983755))) (node (node (node (lf 1597603) (lf 83571340247064) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 128650914381926) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 8191210129628363997196) (lf 44535388905489) (lf 44535388905489)) (lf 3162407)) (node (node (lf 385055) (lf 94566456295468) (lf 385055) (lf 385055)) (node (lf 12148170915) (lf 1130534358286712852) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 882795692824231972) (lf 66526426767385) (lf 66526426767385)) (lf 3539285)) (node (node (lf 7822230218758660702340) (lf 100064014434358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029098) (lf 138003608223792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9224444023324234498218) (lf 918828887084204043)) (node (node (lf 10537312397) (lf 123153758814280) (lf 10537312397) (lf 10537312397)) (node (lf 1477229061658452036) (lf 7231889363602151653384) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 2056429) (lf 8456699915))) (node (node (node (lf 10000375941) (lf 8633886960198017777692) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 137997836484616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916739) (lf 7453223277486374420500) (lf 14295916739) (lf 14295916739)) (lf 3309873)) (node (node (lf 5436219409) (lf 94566456541228) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 137999044444186) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034775) (lf 93464394334250) (lf 53332690034775) (lf 53332690034775)) (lf 3375461)) (node (node (lf 117657945956498) (lf 100063612026934) (lf 117657945956498) (lf 117657945956498)) (node (lf 69823216705567) (lf 1130514570298343492) (lf 69823216705567) (lf 69823216705567)) (lf 131407344681134) (lf 98962086723595)) (node (node (lf 1253521) (lf 112158239932492) (lf 1253521) (lf 1253521)) (node (lf 1053954476615417994) (lf 936823495189987336) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1040481) (lf 810731500642664472))) (node (node (node (lf 9731907717) (lf 954848890963263516) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 1130493675819008012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098995421161226388) (lf 765694405930991638) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473723)) (node (node (lf 10403111059) (lf 7822338320538517733428) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 1130517866685792292) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967029966) (lf 7674728341350577111096) (lf 14967029966) (lf 14967029966)) (lf 3482023)) (node (node (lf 84122774184073) (lf 1053944574500356154) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 138004682096728) (lf 13624713411) (lf 13624713411)) (lf 2007219) (lf 6711476235)) (node (node (lf 12013887651) (lf 1053958869493825620) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 8781316788803793485836) (lf 130306155323589) (lf 130306155323589)) (lf 3178765) (lf 8633913979596758794264)))) (node (node (node (node (lf 548883) (lf 8634031073187070640152) (lf 548883) (lf 548883)) (node (lf 100067236438178) (lf 128650914381914) (lf 100067236438178) (lf 100067236438178)) (node (lf 1712335) (lf 7674611223571009454092) (lf 1712335) (lf 1712335)) (lf 3277079)) (node (node (lf 95118293049477) (lf 8633895976193365557292) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 1103475377126588436) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882121) (lf 999883785980543002) (lf 66526426882121) (lf 66526426882121)) (lf 3440973)) (node (node (lf 99516339658901) (lf 98964503052340) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515701) (lf 138000118513706) (lf 1515701) (lf 1515701)) (lf 1612353545167495266) (lf 810731505138958360)) (node (node (lf 102264984453258) (lf 116556286296136) (lf 102264984453258) (lf 102264984453258)) (node (lf 116561454579844) (lf 675614716802023432) (lf 116561454579844) (lf 116561454579844)) (lf 8523800631) (lf 123153758814219))) (node (node (node (lf 1409359877) (lf 1053925884144992280) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1103458883646619656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 8191264172823892541452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3309863)) (node (node (lf 1433745) (lf 918828890439909420) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1130496975025029142) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 828753594659766310) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178841)) (node (node (lf 30238650343447) (lf 918834387998048310) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548475) (lf 1103496270263746616) (lf 1548475) (lf 1548475)) (lf 1941739) (lf 1008900880973791243)) (node (node (lf 14832345229) (lf 8456552520) (lf 14832345229) (lf 14832345229)) (node (lf 58829979639883) (lf 882780298319101960) (lf 58829979639883) (lf 58829979639883)) (lf 2007261) (lf 7822122132363240767512))) (node (node (node (lf 13221666949) (lf 819740902141902876) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1130511267736879112) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 909808493555744788) (lf 1744981) (lf 1744981)) (lf 3424565)) (node (node (lf 1187977) (lf 8264961099116549947444) (lf 1187977) (lf 1187977)) (node (lf 34638441930775) (lf 1130514567479771162) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909938767) (lf 882806686598234160) (lf 52232909938767) (lf 52232909938767)) (lf 3506533)) (node (node (lf 1253401) (lf 100064014827574) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1130534361507938372) (lf 12819325111) (lf 12819325111)) (lf 15973843152) (lf 98964099989515)) (node (node (lf 123155772539024) (lf 8265105231896812109908) (lf 123155772539024) (lf 123155772539024)) (node (lf 44535388921869) (lf 5682263784414951669772) (lf 44535388921869) (lf 44535388921869)) (lf 3219847) (lf 810731502521712664))) (node (node (node (lf 106507) (lf 85769960767516) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1130504670935449612) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 7674674279463350894614) (lf 52232775720983) (lf 52232775720983)) (lf 3211583)) (node (node (lf 14161240211) (lf 8265096207105371308084) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1130496976098770982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321437) (lf 936849883469054008) (lf 15101321437) (lf 15101321437)) (lf 3473779)) (node (node (lf 10268876937) (lf 1008908579568877626) (lf 10268876937) (lf 10268876937)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (lf 2023603) (lf 112159515148364)) (node (node (lf 55528894275619) (lf 117655797973078) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793800333) (lf 8191029985643268849676) (lf 121509793800333) (lf 121509793800333)) (lf 3293453) (lf 954846689523990552)))) (node (node (node (node (lf 1204357) (lf 963853891194765336) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 123153758847072) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 76971719917580) (lf 14966972619) (lf 14966972619)) (lf 3195163)) (node (node (lf 7526974222789667537028) (lf 7527109346167288709164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 167129056133136) (lf 1103483073708097556) (lf 167129056133136) (lf 167129056133136)) (node (lf 66526963769429) (lf 7674611236765148987428) (lf 66526963769429) (lf 66526963769429)) (lf 3178833)) (node (node (lf 117110136316053) (lf 837769592289312822) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 138001460478000) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 83571339624459)) (node (node (lf 156132597514260) (lf 117655797940296) (lf 156132597514260) (lf 156132597514260)) (node (lf 1687746) (lf 6272631650169745866760) (lf 1687746) (lf 1687746)) (lf 16577650871) (lf 9329115236))) (node (node (node (lf 2483134469) (lf 774704903854850076) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1103464381204840456) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027432081) (lf 7674521155976508391444) (lf 14027432081) (lf 14027432081)) (lf 3309867)) (node (node (lf 1695919) (lf 963864886311043116) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869924) (lf 1130514567211335702) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15101305045) (lf 7674674288259443916838) (lf 15101305045) (lf 15101305045)) (lf 3391835)) (node (node (lf 84023517546404981246148614) (lf 8265105215404137693238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548469) (lf 1130525564609478712) (lf 1548469) (lf 1548469)) (lf 1941677) (lf 94566053412875)) (node (node (lf 6375596059) (lf 8265096220299510841420) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 828737104132898824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1810621) (lf 702645112806801432))) (node (node (node (lf 319495) (lf 954848888547246108) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 134699301928968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 8781478922788425629716) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3359031)) (node (node (lf 1812111379) (lf 837768495193604148) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 1130534358689366042) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 107758045659184) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359083)) (node (node (lf 31337759301641) (lf 102263037689914) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819341497) (lf 1130534361910591562) (lf 12819341497) (lf 12819341497)) (lf 811091) (lf 1053942375476805643)) (node (node (lf 2886000675) (lf 116556688998484) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 666609713886167052) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3318163) (lf 810731504266543128))) (node (node (node (lf 1155211) (lf 85769960849436) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 134699570364428) (lf 4228243499) (lf 4228243499)) (node (lf 14430134423) (lf 882787996242837526) (lf 14430134423) (lf 14430134423)) (lf 3178821)) (node (node (lf 46731190542357) (lf 954862085102796852) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1130507971215212582) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 936853182003937342) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 32437673631771) (lf 102263037935674) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 7674476113383164837896) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 116556286296075)) (node (node (lf 11611185315) (lf 117655798054998) (lf 11611185315) (lf 11611185315)) (node (lf 8707800064226900869260) (lf 7453178237092054122508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3244303) (lf 1053925882802536472)))) (node (node (node (node (lf 1335435) (lf 83571340165144) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 1053965466563592288) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 7674674273965792755724) (lf 16040845519) (lf 16040845519)) (lf 3440925)) (node (node (lf 253969) (lf 837764097147093036) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1130514567077117972) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 90165859450916) (lf 66526426865689) (lf 66526426865689)) (lf 3391829)) (node (node (lf 117110136283269) (lf 837769594705231926) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814563866) (lf 138002668585008) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1630361895557480490) (lf 85769960259595)) (node (node (lf 10537361557) (lf 8053801032) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852101) (lf 7231871349203642138632) (lf 48933703852101) (lf 48933703852101)) (lf 8120901689) (lf 8456552459))) (node (node (node (lf 9463472261) (lf 6715425576528734748700) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810658) (lf 1130493675550572552) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5839167571) (lf 693635712381304852) (lf 5839167571) (lf 5839167571)) (lf 3522861)) (node (node (lf 3288473613) (lf 1008900882987483180) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 1130534358420930582) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803997) (lf 7674728331454972461094) (lf 14832803997) (lf 14832803997)) (lf 3539291)) (node (node (lf 118207768879251) (lf 1008906380142968886) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 134702925807678) (lf 12685058205) (lf 12685058205)) (lf 69826438324303) (lf 94567329153068)) (node (node (lf 1286297) (lf 1008918473562914892) (lf 1286297) (lf 1286297)) (node (lf 129206375243971) (lf 882780299661443080) (lf 129206375243971) (lf 129206375243971)) (lf 8523604031) (lf 7822194189957278826520))) (node (node (node (lf 79791760533807327459983364) (lf 918820093944234012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 1103463281961631756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 6272586621870053474326) (lf 117112149942421) (lf 117112149942421)) (lf 3277113)) (node (node (lf 10134659219) (lf 1008905279020531764) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 137999715532836) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269340878) (lf 114355115524144) (lf 123160269340878) (lf 123160269340878)) (lf 3506539)) (node (node (lf 48929945329673) (lf 954865384040333370) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752224440) (lf 1130534362313244752) (lf 12752224440) (lf 12752224440)) (lf 2023669) (lf 102262634921995)) (node (node (lf 15235063971) (lf 116556286427220) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323595) (lf 7453151215494289850380) (lf 130306155323595) (lf 130306155323595)) (lf 3227913) (lf 8633895965198249279512))) (node (node (node (lf 1155085) (lf 1053928083168247836) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1103464382010146836) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951382) (lf 6789140494130157486106) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3342661)) (node (node (lf 83418980732527781374738436) (lf 1053941275965472820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 137999850078246) (lf 66524279119897) (lf 66524279119897)) (node (lf 7181492323) (lf 999906875724726340) (lf 7181492323) (lf 7181492323)) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 954875276826345544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 6789068426640514777096) (lf 55531042086981) (lf 55531042086981)) (lf 2007253) (lf 128649974726667)) (node (node (lf 11611185285) (lf 1053959968602800214) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 7453223273088327909388) (lf 1695823) (lf 1695823)) (lf 3178773) (lf 8265060162915189489688))))))
set_option maxRecDepth 524288 in
private def p26517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c136807301ae37040038abf00aa06cc6df81330c1a17442fb80ab030636945ab8b4f96d207d620081f4800f370401d883716262ca41268a7d00ee092c5768049012a0264003818316ae12b45b4847b0d13071427041838b463582003c5a31b462ca41268a7d034e2a9c06b83cb04da01dc03985a3169e2d7c20080071b622da46a286890ba618640c18229037e206a6a2c0730b4a0edc11487e50382355a003c17f0c2e18642e785d30bea1a24055800707652d3e1e58d2507d22da45a78da5036e35126e0c03b106e2c4c594824b01862bb41108a5c9b7f0d6c59c85a505960b441aa8287160535161b1817f076618643728688911b169439dc07903151cb62e585db00b91cae06f81448b9b030c115c13300ba07ce30487010bb5028e3818600807720dc58985a5007622642d188b904561cac051807303e61cb40578b291b522d7c6928b691b4a17346d641f3957e07cc396c8371626169401d88990b4622e4115872d0e56028c0398b291b52230c5af41f380760a1c1a98b03111a0b441ad8b388077028c41b8b1300e616942d1803b0e76227c465822b1a8a0a1c1a98b031652224c6d48b5f1a4a0d6c5b48b3903e60b4455f4db78e121ba26a2c837162600ec41b8b130b4a227c2d188cb04561cec03980a3165236a45af873f1187034441cc40f017120de2d285a3047f01ec41b403b8076028c03988c316d220e4135828716062ca402b823e907316941aa82cb05ca2c0c02b81d704ea082431385cb0c822ca441c828e918701cc01d80a30b4a36940f9835505960b94581805703ae09d4104862b0ba217dc055883981762ca42e6c0bf018629f452e83e1807e0c0e0b5806c83e736942d180b3016e09ac1438daf16062ca456b80571b5a12b46d480bf16ae0f145af83e114f900ee01d8b69157e015405181f304d60a0c5948b1300e608fe6d481f59a4a2d7a0f9c03b16d22afc05188c30b4a168c2ba856906aa0b2c1848b3905e2082c11f8b1303ea2b5c06c830303e60d842e68b570c4b01f46a245cd8b460ec439a862483e7182c2e785cd0c12172c2f380d900e601540f9802b00260754576804d0092084c5538a7d14ba02f40c9808286070154099815b16cd07ce02a86090c16172c2e7865b0b9a20e4102830303e62bb40f78012907315d41598d5f0602084c0ab8a5c83e7081418181f315d9189656b85a50b460ec444d8179083620e40e180b88607171418141f5967201542d585a50aea158403c818f002e034c0708aa7058a054c102813315da182415a85cb0cb60c0201dcabf00aa028c2d585a50aea15846d284d11b7201d42568ad700f2063c6db80170046034c0708b13154e36fc1aa82cb061204ec59c82c50c1208142e58aed0c4a075415a803b03e936fe03c85a50316028c1358b291b5a02fc0d08a7c9b7b18440eb82091b77175c3174db98b46368a36cc7050db136be2d28dae9b6f16942d188378506090a0bbcd2516d1028e0518b28814b01e46d740a38b4a05dc1aa82cb014e028c04f85a3051e190432185cb0b9e189c2f48837016a090c6d88b1316d2104420b8b5f16ae029458182e5157e06cc56b818b033e06845538a7d079e00d404340a5814e02946dac1d7041120de41b8ad7036606dc55f8b691b6711ec273483780f236cc6d884e316d105de05980b7050e0a0c6d88b0316522c4c5b481d709c6029c051809f1b660a3c56b86410b9618cc0e2822d02f605dc41b4db38b4a07140c54db18b4a06ec0db8abf15ae36be073818e9b5b0a3c05586411b571c042f94da98b46031c14786410b9617cc05584011b45369e02380949b4b168c2038da39ac22d5a6d0c5a51b3f02bc1aa4d9d8b4a366e03c818e9b1715cc2b483970732106c23f41e59b1619820f1c1e303ca15f26ccc14105e1365e0bc81969b2b0ae437c864d8e0a19326c8c5811b21364e2c884709b230a8c1624d8f9a9200a232bc7090cad36362bf8445097e04442324d8b8e12192a6c4c44108ad0b5609882d48ddb1bb42ae4d878c3e1a8637d86a08d6b1ad4384861c9187230c2e288c09b0b12c418e8d838d7a1b143344d818d3a35fe38486b48d531c243544d7d8c3e193e37d864e9af7110c2584d798a9216e26bbc023004a14126bac595091a04c42394d73867616e26b8c283047935be14082409adb10fc22a4d6b83ba076c6ac4d69865235646b3c07b03b60a0c1204d65896e073a6b1c4b9039d038e16080e3024134be1b68d2e9ac301f420a836d0791357e2c0830f066e0b0a6aec16501be04826adc6270e021902196c5a506660cb26acc5a50659355e20d847b09bd19b6380866c9aab0ce42dc4d538162073a6a8c0cf02de01b26a7c6e50c1d353619882a50585352e05a80289a9307740ef857c9a8f10541ca4d45882e0f226a1c41f0171350625c83f89a7f15ac2bb847e9a7b10042164d3b819e05ac0e74d399a4a34aa69bc1651a6b037c0914d3389720ff2698c5a30b4a25ea697c07d082a0f02696c4f30b7134ae52884ad14b534a62078d2786ca0e5a692c4f10822138a691c40f072d348620783949a3f13041a085b89a3b15cc2b2833b1a3713042dc4d1983c208f2364c7050d91345e2b985650a72345625c85b89a270eb425a47078e121c1a688c0ef0311343e2238449005134360f08281041d342e2638443095d3426245848f1245) (q (ReplayFast.packedGroup 6 0x2c146f380b70b9e1cc46ee45cf900209f402b85a30d122b1c6b08dab163a02ac28b85f50b9e1a146d98b27095a0ee41b083969bcf084c5788007026e379458281d700ee378c400827d00ae16942ba856906aa0c2416580cb05e2082405c86890c562b1c2e885f7015606dc20d8b269bcb01dc2d285a30aea15a4141824304ae0d5412383090032032c17883030449378e2d285a300e201cc5638b051b3a0a0c01182469bbb2ac4400827d00ae02ac2fb85d10c56374c02b85a50b4608246da81d1160a0a0c1234dd385a222ae1ad8b148e63370c6e94137800e20041098af104fa015c2d2803b14da20dc0378b05026e1cc445580ab06aa02dc6d58ab11ba606ec4468b271b5f07142714dab8d122b1c0db8db3164d22ae0eb806f04fa015c2d185f30bea172c2e785db0c6a358458e8517045e093c56f821f04422c54523802d00ba058c5914731807620dc5828a6d000e030405e8b1f148e08845368adf049e29b42d485a70b4635846948b1d16360fec28b83d1115504de1098af1007620dc58281d714da01bc003880104fa015c2d182cb041218a4315862d0b9e17442e986350bee183c3988b1f026e02ac05e8d61148e2c74110851715be093c11748018b46102439fcd61163904de09b8689158e06dc6928b268e632bc401d8837160a075c13e80570596082431685d30c1e18ac2e885f714da01bc0608405015604dc3448ac7036e1734593468980f236ba2e6c41b1b6504de1658af100ae2ac46e981bb1b3a223459380d301c21a2454a846d026e05545914213800e16a42d385a50b460a1c2e6803b1bba084c1aa830905ca1cc45368b151562374c0dd888d033e2c9c0df81c5152a34942718153163e105c58e83f90a2e0f3c4004731813e09e4039873f049a1cc414786410c86172c2e786330bd229d469280d1151202e4446819f081a06440418003006a08bc28b8a9e94eb169c2a7473f8b4e298c0dd8ddf14f5084e0038ddd04f201cc2e6803b106e0a1c2d2835b06aa0b2c1728dab0e7e29bc5318de30496299c1098a311bae10142058a751a4a29ea6f1ca6300aa09e403987311ba2230c53a473f849a00141ff840508161cc405c80d1039a138c5ae47318b461cfc39a853d0e6136ae13c807314da2c545588de31a4a2c7c2028daa9bc72ac458a827900e62c9c2058dab9b56378602a802d017a055c6d1400580e6093405f80049bbb173401d8837000e2c145358de1017e01bc13982870b4a0d6c6ee8355160e0b2c1728aaf000a375c1288a4304262b6a6f0c5cd007620dc14385a70b4a0d541728aaf03762c446efcd250a9d3776202840b161a34945884ddb81a603646ce8ac49bb335845674dd780aa030c0ab80ab0be617dc2e585d10bb618346eac05d000204ca6e8c0c7080a36b26e7c0831b9b0a3c6e5c5e916731c0c3214ae180fa103405c4aa18dea1832323c60d0dea17da2e6c2150b990a5614a85d78bae191a544ca8915aa06ec5544a89836606dc55e400584e6168c1478dad0c82001402a85cb155e18cc6b0822f0a2e2ada540c07100e62b12442c0c7018629522e6c28700ee20e400385ab0b4e16942ba856104c22ce41aa82cb05b20b9416180cb0172370c6d385cd1512221454082b5160e2acc58a8ac904f22a82540ca9515022a141398aa183662a82442c5a31116221c29e8884954301c41ff805501b236b40638aa11b92103c5984aa1881e2a82544cac11b9e2a222e6c5ab0b4e09846d380771ba237342a784310132372c5558ac115c203642e64dcb84962b145578b071b962a426e8cdcf1ba2092c6e9cac703662ac26e8cac503662aba6e7caab03662b02544c071151137365638adf15622c5454a8dcb81b237226d3c077034e369a6e4c055056a054c18081331b7e196a544c3ff0b56169c13080770aea15cc56f8aab15822b6c570805501b2173404c80950796069c0788a891a96054c1b083bb02662b9430585170b9e1a141da45cd80aa00ac023803f151228fc0a985cc9b7f1c043044dab8436291a6d1c05d1a8b02ac6d585da8c331b9430c4b39850e16941058354907316942d18d44800f16ac2d385a50b46001c6d18077167220e414382611a8b0784123483996722bb458181d300ae001c12485ab0b4e169441c809f014e2ca4130828306aa0b2c6df483996522ce45818da300ee351400382490b56169c2d285a304c20a0c12380231b3a2b5c0388dc91b8e031c41c8b5e9b930a0c6d180771a8a0ffc05c4dc784de371602b8dac9b8306cc0994b399b46370c56b8b390596001c594822114ba030c0298257162609b403980771a8a09241a98dc10172172c1ff86271b5a36d40d98b0305ca2afa6e1c1a1111937060618641051d2ce66d180071652088452e80c300a6095c589826d049216941aa835b050e2ce458181d7051e190432285cb0ba2189c2ef820905a22afc6e0814501be2a9c017815d00b93706029814f02ca01740178aa69b7f0a3c6ad82089b631c043134da3800e00ee2d585a70b4a168c132826900f60a0c01d4d45800e16ac2d385a50b4602b405780cb04ca09a401dc1db048d001e41b8b1300762ca41268a7d019620dc5898b290076093453e807704962bb4024835b167202540d38aa703422b5c6a28191000d35160b08b66800f00ec41b8b131652093453e807704962bb40248095034e) (ReplayFast.packedGroup 6 0x1e9612485750ad21e9441b8dc914ca1a245838b3905e234ac582824f042a2b7a532c7a5049220dc5628d39000a2b1c1268a651bc701dc6f0c0cb1bb7107405c4dd7842a0bc26e4c35b0f49368614f82b68f4b1e9458b87a5159609246ce8b09049a36826d3cb3b08122d126cec0790b4616946ce4da19b8629c2583c5a51a720d523d2c2490b56168c2d283431b42369c16583450f4a2c1c562824500460784561835f05a60c540a28aa8960f168c3d282490b4a1a245838d9d848a008c6ce4b07955e0b4c1678aef04322c1a6d3c3430b560d7c18485a31b4e25326d0cda11b92087c1a18dd38b560d7a6e4cac104962b1a6d0cda1068a01e42d185a5145a062c0e28dab8b92287a6d0c3430b560d7c3448da10b460c246d3c5c5129536862ba85690b4625346a8c30905dd069603c85a5005a00bc5388a9b01c206940c64d3985160012695cdc314d92ce634485750ad21694002828b06b60d541788dc3042a177a59ac2a1068a0c7256dc0cb1b4d180630087030bb92ace5628517159d13566958a3a82f70ffc20c8413083e05ec6d680c716ba2d442568ad082f705ec26a8ad4955722ec26888b6954b104c05c4a8d883e138a544c00514df0a2c534c5a3083a151a533c0c911550b6e16d814491730a7c45c45df8bbe299c5354a638b46358458549ed8dea18aa47fc151026518ce06180bf1461177e128824d15b5172e37a85de8277015c6d5409f80aa02ac323813a800b027c109800503062be204fc5a31ac2027a181c0c70155027e109830306b60f8414185690aea0bc46d08057000a001c04f82730b56169c55b8b2d0c660b440eb82090c4e172c32088ff018602fc5288a730442098453448ff84e60a5a45cc2b703ca0c72330c7090cc1221e0ac8b528c6718cc585400586b6001240dc5d1045d1f0610f82608ba318d459c8292800b1f0400384090606027c10985a30aea15a41788da107c202cc05b82830ba22abc5598517110e00145318dc3155222e4124824b1556012404a81c509c62af4256881b127122e603a8dea903716ac2d185750ac206fc0d3881b058a0be447f4887800e0c0c10983e1050617445578517016e027c2d18887111a370c0e2803b14c6138c1268abd1196135445c48878606169c53745d184260c0c1f08283016e15a42ba82f10f82001c2d385d1036606ec44382d113da29be6ef8a8893db168c6ce888d01c207140df84e316222a9428b81530fbd221e5648887166d1746109830307c20a0c2b480070812027c2d185730ba22c1c28b800514de370c5648a751a4a2cdc2568b3508fe11bc4f645d184260c0c1f082830ad215d417887c100ae001c20483ab00ea027c13985a305a2375c5468a430a2e00146da8939146218ac6e185d1147617dc69c888501552a361f082830ad215d41788da1081216ac2d385a3044209845348ad9151a145c002888f14cf092c5334ad980823542546cddb15b637245484a69807e22ac0df806c8f83001c20480750606027c13982130aea15a4556863315de145c1ad82f115ea36841f080b70f822b645348221148129a602a80c302ae02ac6d68de10be6092453485cb1b4e176c5468dab805e017256cc1b303762b0c58088879b5e22323e0caf515de16ac2d385a30aea15841308ad9044a0b0c1258887111e0be415a87c102de2a32319c28307c1173e1118a4087c316942ba856906b60bc41aa430384260c0c10985a30b9e0f846b08af88bb31c0c2f443e1800e084c34485cf0bb20f84540809f04e6168c02b8d610b9a36ac5aa824b081606dc572822114a2030c6ee45d98b4637622e7c3e10d122a0404f8213000e169c20485170b9e2b0c02b86330492092c1268ac114ca08840248a3b0186153c03b80cd081e34a41cb8099159a0d841e5803315a60ed41d1868b00c217642f2463383ae37a22e7c00707c2084c2e785170b46378c2e68b008b9f001c1f0851708120eac3448a81013e09cc02b81d71bca37ac2e78ded1ba617cc31980ab02f608c26f8c5c512f137b62d18df08b9f092434485a30176031c06180bf1bda37bc2e78df1942217145074def8b9a2d722e7c5cf1a7137b62e68a7a9bd7075c28b8de984e608bc31985cb0c820a426f3c5091b6f15746db86c69bcb001c1f085170b46378e25685bb14210f863448a81000e027c13982130b462bbc56280571ac217341f08b0b162210240db8ddd815617cc6e9c5cb1003190414b43e18176030c05f8a4307c229aa2e7c80111550c0e2d285a300f60a0c12185cf007600fc1814dc78e0618d26d5c0730b9a168c6b08689159e2be45aa81b70816371c05d80c3017e29441f08a72962b00fc03645cf8b4a168c03d82830486173c01d430381920c0a4cec0bf04a20a4a455c077007e0252400c3030b5616a401f804103611cc62fb80aa8b9f01dc2d285a30506090c1aa825705b6089209bc1d1048d027e1098007026e173c05d809f07c237945828689158e168c52380c5163e34945938d611a522c7458d8517095a26742e9c3a31645027e2e7809f026e001c1098af104fa015c5588de5160a075c3988a471b86374c563820901b218b42e9860f0266055c455473184262bc400381371bca2c140eb8ab10b9e027c13e805704462c541688dc304122b1c31680d90ba6183c099815b1645173e09b807704262bc40038de31bca))) (q (q (ReplayFast.packedGroup 6 0x101457f47e7956e09dc6fe8af88d2f0d2c04f8231063210041d783ff09c613142d185a5039634943f38ab902b22d6a118c09f04ee06d41a5807100a602ac2fb86f50c1a08c46fa85cd08362adc27380d908da221c09a4231813e09dc03881b500a602ac2fb86f50c1a0d2c20d84e708da1a5c5b38aad046229a42e68ab696cf168c70646978836139c23680531b16036409a815916cd08c61a5841b09c613a4273846d013e09dc03881b500a602ac2fb86f50c1a17d438186350be61c0434b8319098a2ab40eb8231075a29a469e8d25157337bc55c4d8b8b9a2afa534c1b500e229a20fac411083e2d7a04fc5a31ac20d2c0fa809f080a102457fcd2516a1027e0fa827f036a0d2c0388053015617dc37a860d013e2b142e6841b155e139c06c846d026a0564587409f83ea0d2c04f834b036a09fc0388053015617dc37a860d1b162ab602985cd08362ab427380d908da04d40ac8afe9b1701ec13f8053015617dc37a860d0be61c0432083430b46169470780b709ce11b42e68e111b160914124828e9b17009c6c54e1180a62ce45918ab102b204e2707c07b0b56169c2d185a50486091c0ed82690836380a04fc27f00e206d457785cd0836027c55747b58822139a0fac34b1c162d5c0fa8b1300f61ed458183431bd606d403885cd08362afc04fc4e701b20b4c236809e9c17168c20f8e0b1c1b0a242a34e0b883e06d45ae85cd168a2bbc5878aaf1c0b05646fec2d304552d76138827b15e12d162d182850a8d29a606c82d3013d0d2e2d18d61069629a40618b2694d30d2c5aa8b45168629a40024b45869629a45b4840900e206d40298b2704fe3772003c00716890d2e2d18d6106952d1e0168086869729a46988071036e0d2c1358053095a2c7406180ab0be61c042ed8dfd1a522d1c019806107462d4a1a5cdfd14d212b45ab8d31036e01c40298b5d161609e47028e0d1676382c05585f70bf21bd4372862b0ce2084c1a54e0d9616169418c85c10eca034405c4e05881e37f25aec4ad1c162d747024e0b81862c72704c0ab0be61c043208297163937f65348a74869709e42d28af906962cec1aa82cb1bf938162d185a500f6091c01383969bfb014c6da434b863206dc13c85c106952d7605a8a69095a2d5c69881b700e2014c2d185a50f6a091c57c802303a2076c13e8ae5015600c42f985f70e021bd42ed862b00ba08240a782cb028a0d546fe82d3167529a62d18d610a9638145aa807100a62d74062840114d209ac1458b27168606d46ee4d5b852e356c6da4e058a963812703c0c3017a29b2702ca6904d612b40db80710b4635840298b51163a03142018ddc9c0316ac2d385a30b4a01ec12182470172076c7004e03819602e2700c0cd04d137fe55a8ab707630ec46fc45fd8bfa02aa6fac3190b4616946fa4dfd957a12b455b4dfb815617cc38085db00c12ace09b8ab315ad37e628b83b8965b09dc5964df78b961a626fac5170b7a25ea1d8c2770632003c0088185076208c26f9c5f3015537c669c8271161137662d184071bb137b66b08b3a9bd737ac13e827f15ed37ae581827b168937a66b08b549bcb145c4b34dd58a2e2c226e8c53b0009372638286eb8dd615726a8c0531aa135162e5864480cb35140324da580a601926a8c03100b91cb6029872c9a7309dc1368b16965b09fc589461196760b3c596422b80a61844361862f04120034001822a8c23014c2f186111ba934c62058da49a5702ac1a685f90dca19c2396c72d0be52ce658b82d3156117ee2fd822d0c6f1b0c31b4ad1960a0c6458b4ac580f61ed2540c5cb0bd524e606c813292270c6411648f58b92269a432c443098e12c2423c4c7142d20e6039822c8f6b168c2d287b48e171c2c331c7050cc51f4e31b86c30bdd1f062e289128f6b078414082468f4b1e943e988f501ee211a3d2c7a501ea03e443247a5901e03ec3da47579b5628b235bc7050d6d1a7e2fd80aa8c4f2b2c3448ab48ba31c1434f4347853e0ae20bdc29f063904de3d28a8902f604da0c5c223149505ee0bd8347162e168c2d2818f0316370c01180e1032229c454d806f017e00d404185e90e06190c147826b04da091c58443478d1216ac2d383470c4e0d7c6e1821f04d10d1e2ba85691aa104de3d28a89159624e43138ac704e216ac2d3835f026e2b1454087c104c22b0c10e81d7147608bc06185d0826f16ac5448acb12720d7c18a830f026e2b1c3d285a90ac2168c2b98281050a2b0c56b805710720d1c489882f129a0b4c554814501be2a1407c846513cd0d1e13885a3068a0d1c2e0875715aa37446928ad0927304dc54485750ad2083448dc30905d920e656b85a71a6217046ef8ad4826f2a243d28839026e2b0a41cc17b0b5620e43e0888f86120d7a3e0cacb0b56169c31382610e6b08441af46278b461694447889a826f1e940bd8a890b560d7c1848315026d05ee2d585a70b4601ec03b82650e6904de02b8ac715122b2c13887a50b46246c3e0894d0eae24e409b86270e02190414780bb018e02e4568817b1a4a2b5c2e08ad48f83246c5448acb0f4a16ac2d385a30b4a0d1416987c11195246e5448acb0f4a16ac2d385a30b4a226c48d82d30f832aa40a28023048e1f0209bc0570b4616946da8209026e2b12447c8cb068a223a3d2c7a50b4616946f88d30960f169c532c4350a9d) (ReplayFast.packedGroup 6 0x146434481810e7e019456285190b4a01e40c780e10c1e1a24596805301b62adc54f8b0b005e0544039872d01560ffc34b8d3116a234945aa40db8e7e019456285190b4a01e40c780e10c1e1a24596805300ea036c29f80aa81b7003c09b8ac502ee014c2f987010bb6037428b80db152103762f987010bb6014c06d8aa680cb1cfc00785a701ba377c03240dd8e7e37ac0e885a500f2063c070860f0d121a1439f8deb03a2084c06e853f880e10245a740dd9b3a01d42d28079031e0384069860f0d12014c05585f70dea183406e80750dd503760298ab1152a037457842138b4a01e40c780e101a61a2429f821283a3003c56b8519158e2b3c5618075081207440dc80650b9a2aa20e8c0c300f6003c02985a30b4a02ac2f985f70bf21c0437a86e50bb618ac360878115520b4c10481d10e091e06061800f0b9a2b542e0878101be2a1409d815f15a51e0603d800f00a61e046a8805d158200ac01981db00520d945664781801e173456a8053029e05140a382cb08da082426c8ad30006128c030417782ee2afa375c2490dd51cfe20e8b67083a1cfc03c85a5031e1d7601283968e7f2d740078ac7159e2b0c061873f09ce11ec5548ad30372381239fc00f00ea2b1c061805300ca2b546ec8ddc8d0b2be455b8a9f05a60544115460f9b86381a2e9cd391be22c12109c053157e2c4c58181b905a636f4109453f8b4a01e40c780e101a61a24007813700a601d4204851715de2a44557815105a604cc30786e50bf202ac05e8dc314d514660078ab28427014c55f8aa701ba2c0a0c0c1b9157e2adc0bbc517155d037616988fe81b700bc0a8805c80cb06e40de8abd0d122b52007c00f0176030c06280651c0e2c7c03b800501670a2c552406580ca003c06180c501662c7c3f38b1716522c9c2e08d291636174c4d040b3801e031406180bb00ca16ac2d280db082602cc7038b1700ee0c6405c828915e2037448b835f16720c543f2814501be2c8c0af8a9481bb036c209800f0176381c03b80b90512084a06dc00f018a030c58f400f81b6001400780db0b460ffc5ad40db801e01942d185a501b6060469880dd0a320c644b3896b0a7e05da28cc00f0302168c6d341818a960602109c5750ad2246a0c1c24d1131060606d800f07fe084c03285750ad2168c2d28b3d16ce0c6457d8d6116a2101c55c8def05a60bd448b40db801e036c69880dd02ee102469285a31bd1037600782130b462d7c2048d6116a1036e00780db1612298c2038e0b1621036e1ff8b4481672c7c58282851c01003e00780dd000900460298d5a801f036c109806500e2014c2d1851912ca2b146f880ab0bea1c0c30b86350d0a02cc4438181167a001c6b08b3b0f02145c6fc83b7001e00441e5817f045e0644124824d14e2033404d41819be2146403885a506321d740c2818114ea003406b80d9032208b4124824d0496060c39f8dff1bca17345b4473f954e29f4576804d0e7d221e05982130a3201c402980db12ca2b146f880ab0bf21b9436085f70dea18340328b09110e0e6c589806508da374404f8b6892cb084c28c80db00e2014c0598deb015617cc38086411bd60a5a39fc0cd01291c1612282491b5914660da8b531b690ec610f835e81b7036c00280db0686084c58f853b1681036e1098b1f00ca01c40298b17036a036c594827f015617d42fb85f90e061bd437286170c6a1a1430686c10e7e146456283b1160914662078b17165206d40328af10a322c9c04f846d0735084e03285750ad2168c2d2870507fe101420082131b721a5c6c58d610b9a2cec57c8e0b05ea2adc18c82d3122d1cfe2d1873e8e0b10842d380dd0a9d1bae0298dac8a33139c23d846d1c21037653780b3816610745b340b3883a02cc0da81b31b6a36cc55a40b381b61074032807100a6168c06e8af71ac22d141378b3b161202ac2fa87030a8e185c34280b3015e36b4124824d049629c45718049013202541e58191076e08a40c040dd81b609c458640db8a76019403880530b46169458b81b51ac210745a28b1d16ce2c145688b5d12ce25ac055851912ca17d42c587030a1e185c36a81850e0a037406d86ea961b01c40298ddc910f106c20e8b0d1baa221c5b48de58b4a0c642e0896a9bab10742078b5e961b103c5864dd188da014c23d8aaf161e03640ac813496d3168c2d28b1116d2358418c8de516a936d60da81b7168529a613a8db48f03168c03d8dd50f01221e2078b3c89b70c642df896a878b1c0c342434b80fa0f12109c5a3080610046f4409f8b82136a032c34b110e168c534809f00ca0a1c2a38212813f383c6e88e0f0a76027c2d18e0d1b4f35846d34e0f94d2027c0038d8b00c92d062a5800680cb0d2c04f8b5314d2027c0328b67000e10141098b1704e62d02032c09f00ca001c20280051c1b37ac5a0c34b14d2139c236809f00e2014c2e68ab5168203640d981590c8f02ac323813480cb29a42d180651beb09ac2a34065813e29a42d18d8b00ca35842008b3a9b17168c5adc28b0a8d01961a5809f00e2014c2e68ab5168206cc0ac83a500c92d4e6928b3c95ff0b941aa4aad8b460f2603e83c894d3106c1a5409f8696027c443c0c3018a1f9e6928b1e8d2f168c2028e0d1b71027e0c1809e84630e84214409f813e06d41a5823107fe1a5c2e68ab716a605643f38b6716ae)) (q (ReplayFast.packedGroup 6 0x188e33a86228c6b1b1435e46338d8a1ab2317c6c50d4918ae36286928c4f1b1434046218d8a188230bc6e70db9185637386908c231b9c36645d58e121752307c7090dad183638486d28c1719cc35946098ce61a6a302c6730cfd17ee37286c08bf31b9435845f78dca197a2fac7030cf11576379855c8be71bc42ae45e98dde15722eac6e90ab9004e2ea80128bbf015c53445d381b201546e045cf80f635ba2e6c07b1ae1038e02680e2878301f41e0409d80ee027204cc07701310b1e2c082c6878701f41e143c780fa0f1a293c5a30a4d091e03d8246847b01ec11e424180f60902121c07b048515a603d8d18848b01ec12243298b4a0ca2232c57f08c914ae2d1852a812f01dc04b409580ee025204dc077013511ae2bf846a88cf15fc23344638afe118a234c57f08d114a62d185288a5b168c29645258b461492162c58105890b262c082c885871604161432b8b4a0caa193c5a5064d158603c8d10831301e40c4418d80f2063229fc5811a9914661b68d4689b7001c52d44d7800e2962269c00714a9108e0038a4e875f001c5244303800e28fa12bc007146908b60038a3a8457001c525421784b616e2109c16d028907d60b2872a83af140401441d18dce18ea0c5c0cb00ee025c04a818b0a72069619c82608317032c03b8097012a073c29c825b1a29060e0b5814483030cf429c826082ef14e41f941718b6e0d7a06ec2d10455036e339868a8157179c380861480cb374c0328689000e02ac5288b3b163a2adc10b821d16ba015457c8ae505a6074c104862f0d8617bc6e1888d14e6064403780bf04a200dc04140ab8446001c5258075111a067c0c88dc30d12001c5238a390c6628c451a827100aa06e401a80db010617a438185f5060602ac52a84071a4a296a06dc007049209346ce8a4280cb001c03280db043628ea06dc065000e036c032821b02e20c640328ac50b5603740bb8735000e291c2d585a70b4a28fc130818282ef001c0bb84d481bb001c2d38a5d1bbe03720b8c065158a001c10d8a4281b7086c525409f827a03c2032c065000e074451d406580ca16ac1af80070315019603881b516ba019404f8d2501b62be458e8b5716a2015c20280c71c11036e032809f1a4a2d740da80710b560d7c06d8409034a088c0038a41110a015c6ee40db9a4a001c52e8b2916062d7c067821d0802031c57681d702e229f4124824b11562c4c0e280db09c503760038a4309aa379452d409f800e16ac1af809f0446294204fc5ab06be019400380dd0b9e07d402b809f0446001c26a8a5b0b820c240c0816d103e01ec00385ab0b5215842ba85a30b4a15cc0a2802301be091451a846504ae275c16380f91205027e20481a516ba06d40388223000e135452d86330b8202ac2fc86e50ce21b041a6809f059611b40c0816d029507d6003822314b9075e57680bf04a205c20d2c0070446291a06ec5ab06be01942ba856901ba0bd4111818081bb01940d281d101b9069600381d11485060e125889882e3371458140db80ae01ec2d185a5016e07d412182491b5101962d385ab0b46019403d82850b4a090c12381db1bc209a2032cb5d036a01c400385ab0b4e036c5288af91616015c0eb83190306019420f84db09c501960038a51007e0c6457c805716ba06d403287030c16063c0a7816b02e22adc3088938831f033c0364065800e294406780710c2e18d4032824911562b6c0c88213153d060e5858b1d0b5616a42d385a504ca29cc12680bf113208b444f86350e0617d405584d316aa34945a883f9112e108c44a40db831e349406884d70a32060c06d803f1ba605c403640db9a4a001c06d8a5a83070c645ae81b500e216ac2d385a30b4a09940c181a5049a02fc44c8725113612b41d78b010156075c2fd4183800e169426a81831461146618c80d11a4a001c2d585a70b4a291c59384ad1ba605c410e826115be22641278b1514d9135e0688d2516ba06d40038a43160a2bbc5888057080e12b46e98171162a001c52181711a4a2c44068807114d602fc05585f30bea17e438087030dca179c30b86c10a32073c27484d7161e11b42378aaf028e00946904519817e01c40c8817f043a00042ef808289cf17e405544db89b6098410e835e831f07440c7430388020c0a26dc03f019e22ac0e0806c8427035c0be41d18446374a0d2c5ab0b4e09942d28a6d14f612b444c85df043a374a0c7cb5d036a01c40038a4114aa290c5238057018e100418c81d7015617d438186170c6a08b4124824d049628c451f807700922b6c0658a35012a035c0c8817c8303001c5208a3914ba135452d82d30b8224f206ec0070b4616945258a5114ba0c6428b89670b9a135206dc4ad000e169426d8a4a80cb08b400681d7030a2be42568b00800f2a24003400f8dca1812003c5a300ca37b400780650c4e2b2c2d28079031e038454d81510c1e069409b807501b62bdc5628b090ba6145c00380dd027606ec5a18177883e2d9a09dc0531b4503761ff8b6681b701d400780650c4e2b2c2d28079031e038454d8151111a064430781a50276177438185e901b606ec5a18b531b8629c41e7808481b7019458b800f0c4e2b2c2d28079031e038454d81510c1e04ec2ed87010c1217cc137807501a6014c055813507fe101c23684e7168501962d18d61001e04dc39f8065158a) (ReplayFast.packedGroup 6 0xada681cb290a0d31de53a8aa698db0cec0e746018c020172319c5910c66364a611c597112d03760ab80dc8de315dc2bd81ea81570ccc194400d818206dc0c984ad0de202ac0064c15897e118a57fc4290dc71b8c34c4aa9807e032403647d38036008401386839a1e119a31bcd4b072d186e20e83968bdb0a1c57f4319816202bc2a3417f87c605f61b383c0801b035c0c9817e80030c6412685ed02fa000400687d28bdb186c30c86370bda1a0c001808290c30cd468d4185895a06123e9c26d0fa51a7e02a81bb0d3d0dd61ba857c908705940a3480b8c2e1aea3e7c32f15511bfe31f86ff0b411ec63e7880b0f6203e4430480b81ea03ec40547cf8f9e210c07b88f09813169419785b897df11142cb857c85770df422d86a30d4e184431f850b0ab20aea5f6c37d17d313ec2834b698b2e11fa5b3c5530aaa2c4a5afc37b0a0d2d7627c850707aa2d5e31586ce96ab13ec363860f0a352d4e27d850914eb29d43684b5183fa097a3b2c7650ec12d3e0ae8c6c968f0cdc1614b45968a2fb41e68be8968b0f3c1e88c749687308c5f782d118111d1625c8744967301f403b8021002a14c459c47918b8a1e425a0c62f08a92cf631785f2967713041fc47458a6a1d1259cc38f07f52cb62848b298c221942593c339161701dc03d8b0a96470a7407a82b8963f0a7415c47658b8a1d9258ec4b714d11d1603e8077086a0fe238ec4fb0a111c6e27d82290a391c461d684ae8e1f12646c4470d8e1a1c6c38780fb0e211c6e07b80f50e891c36386871b01f21c7216ac59505a92c6e27d8229162f0eb428f4b158882126407c8b1388ae0ae4588c63f0d4d2c3e03b807b04bd02d605a8b0d80420e5a585c53704c92c2630b8666960b184428347238b8a1c8a531c58114c52c0e26484b0960300b402f8a8109a92bee19b835e95f3012c04c44718aa2155c23841e783ce07a42be4af794f60d0404b4af180ea101c3384aef864a0632576cce9074233ba572cc5307423142571c41d07352b7e0ed823c95af010c0364ad58b8a204a569c4fb0a152b4655f80b900f23562567c3cf079a2f72566cbe302b22f32565c0d101962f82563c5170d492b0e25683b28fa709343e94ac1874a0e8463b4839809a049a3e9c0830fa620e255bc037156d03fe01e80fe8a83145c2a04abf80f60a0c05c4abd8a62149a55cc0c300b9191e02a8646845f0ce429c808d04c9075613681d5049608ba55bc3cf04a237340434ab588360e6a53ec41514f92ace151833f05892ac619285cc955f06ac2dc4aa9869e0aac1934aa789f21422552c60d0d8d2a7e27c8de6821f043c1624a9b822e0c441624a95896e16e23cfc4b708c504ae070818c824b04ac00b81248337361c0cd479b8f3e1e6a548c52f0b7129f61b683968d1b0af42ac850a87231a341ec43898712006c1c84a7b819a026253ac63f056d29ce1528d5894e3174436485070aae1152537c311059129b6222846694d7185c28f4a69888a1192531c3370b71297619b82c494b7183c31c4a5983ca0d1a177c59702820bba52ac23906591a36307868c94a3165c0a0847e949f046c2344a4b866616e2524c11d058d291e0888464948703ec0cd4a418c76094a51fc2390a4d28ee11c832694730a7c1904a3583b60902518c07500e6275a3cfc5c50f3d275e27d851e92d7110425a496780ea1024338496580ee380a49cc04b012d246e1a583c906ce34ca48bc0c5017a030c60a4039817e0f4401c8086922700fc04b48ff81ce0632455c2cf02651bee1b2847b0df5075e28181d6913714142be4899897e16e244bc37106de15f244ac33f0585221e25c83f28bf70fac0d7809689b317ec26c4885888a118a40dc6750d7212ba3f3c5e50c1210ba3f2c5310a551e0627c850a8e7f02f4016805c8e6b0d0429b82668e5b150c05c4725804a0e522e9c2d10ba51c2617482e10af91c161458d428e07020c07e86030bd51c06297852a8df7106c1ca426384c6177a37acd0308163402379c29f06351bc61e980848ddf12f423246ed881e10ea375c54d0b711ba6013838c81ff114c07f46e7897a16e2372cd4904091b8e2e580608d27030c1d286928dbb175432546d7816e0d52131c62d0bee0c0212fc2630b6a097a12dc0490196096c369c1ad01291b3614580b88c6718cc2f946cb9b7e174a362c5cb1b491b0e1b2838c8d8303341f480988d7b0d941c74689849a09b4039868500061a22359c53304c91a96039824b0d490a5614a85e28d6303440e746ad83e60172352c1d50d110da60d681af0b7109761b583690af9085e12e82168d3701740f985d28d2f0fc42dc4693880a10aa348c26f0d1702fc01b82510d090bce068843a8317011c0d3818a85d70bac2b782f28d1309b440d468580de373a008c26f00211a0e03989128463031411846818982358a33fc4bf1ac919e62d28d6889ab01bc5a34007800e1352030c05300c10176029805c80c7014c031405f80a6017a0bec07102f9082602b8208810f01bc043422f80e608ba0bfc07102fd06160388184810701bc04143b580ea0ed209ac055026904e602a81388267015409943b380ea0eca1dbc075076d02160378084877301d41dc46758df61bb2339c6fb0d95197637a865c8c071bd430146718e0237ca335c7010dc5197e38086828cab19d4335463f8cea195231dc6750c7d)))) (q (q (q (ReplayFast.packedGroup 6 0xc9a72acd5906520a0c1204e538afe14d425e8c0893e313444f84e51853a0be415b4e498c9e19cc15e8e490a15393e2e2884a9a6710d403f8d329c9b0ddc2314e4b9c562b4a724c37701e611a2709ca211c262862723c5370a9d388e2208b4186fa2fb45a086ce8c2b185430b8dcf1c460f62722c5c9142d390e07c845690c31694430437586ea212a720c9b51c7f171c4d24def8f1237ba6f9c051071d29c61bf8a708eaf1d5c2e28df29c7b12e427a4e3b8102067271cc37d1c6138de06580949c6b03dc3eb4b4381022d0a719c22713ad0aee17c849d057538c607d8e0115a537e66fc86ce9c5f23b42e288ea9c5b0a7415b4e2b96520afa6f8c7931be138a607c87ac9c4f173c3a14e2589f62cb2711c24f13ad38861ec8b570a15387e210853b0a9d3876024809c94eb29d46e74e1b853a0bec15b43758b8a21221b9c37306e9386646685c71179385e3298e158c42065a709c4ff0a7a146a708c08107b11e262e487889c1f171448547938b921e4a706c9c10b8e2732705ca250b8e2852704c32f1c0f0aac1a783289c0b012404b4e0396520af2700c6cf0da218fc3178dff857a156c22c4df98c5e116a3cdc79b0b8e17244f4450786fe141a6f9c5c7143937c644085c710e537be48a85c712090f0e1e18c0d881a30326f6c36d078d17ce31085f29bd705d425946b58d6a25aa525c5a5149537a619c82688e5301f401481210e5127ae26689ea949f12f41c38a4e9bcf0c241754a118db619cc5f44137942205e409b4af789722bda6f2c0b707913786012801b024d376630b89d69bab03cc15c4dd3889600a20f2c1e50de536ce22c8daf8c5e1b3a6d3c0e70311360637c864d0ba20ae42ad8456990f03ec07c87b890eb126443a4c81891612844c34455888225ac6c08454986328742648a0e95db2bb45db46b58d6a290a535ca6b0d7502ae2b380aa984b10c4606c4190a9d2fbe2e385c912f92d7651c81e51b412ce617d8b1e95ff18fc58f4af7886a13d2558c0fb032d2a6e50b85c51429296e24a8497135129066be82be9157078414082468903125424b8481132d21d624a84810fe11e6e4ed85c513b91e4e2e288748f131714483477b8b8a1f5a3bac5830b12234a3b9c495092e238a3b8c0c515fd000613880008d0b02fc34245a7807a374a12cc5a704b11da61bd8b5c8ecf031c14b4725883a1c92344c0bf0d1100460618010810f14cc6d34037806e021a0c2c1b703091d362bf8bee8e8306e4455473d880236ca087c33f021d0ff626083fc8e6712e459c472f866e2a6a393c0cd15ed17ee06585fa89ab02f426a4569850215a21c8c52f072201c403780750e4e2fdc0398c0d0e9a30bc3a085370e6602dc120824303b60c945ff8c250a921cba399c74d07221c9c1cb853700e201bc03a8bf700e630346178741004e006c1208ab1040a0a146128bff0e5f30c42e0879903e21cf2394c36708d11c9e20a87410e4e0f2c1a54639804e0f1a1ebc38d08c50e463a0874d0e52032c1eb85370e4e16d42d983cb013601c403a80730722068464343918796026400c8241048a0a0c1e5809b01320124023863915f20e44234857b03420ca231cc07100ea0684640439180ea01bc039879b09fe18e41c8851e8e531d040658727079614dc3bd80988c7318e43b383790ee518e60f8872887af1c9c2d9807500de01cc399879303e2094c31c863d1afe18ac1ec83d706ee0dfc21087750ee21cbc23184450ed11dfe038807314711dee00d83c68ee316cc27a474d8e8201c403a806f00e613143a687330f2607c412986391afe12cc3bf474d8e821dc43a6853700ea01cc0378c0d019601cc03a806f181a01c464387270796068404d474d8a6e1d340578241004e02c41cb474d8e8214dc3b8877b0e991e1e20f877d850a02e23a6c06f00ea01cc2a4879b186213fc29e851f0dc218ec3a6477b8e4e0f2c04d80990032090405b8dae8ee31d0439383cb082e0d2a3b5c0cb01311cce29b87328e530dfc394476980ea1dec685877e8e9b01bc039873d0f321d260f882528e5f1c9c2d9807500de01cc3c485330e5e1e1c0f882530c7218f46bf862b07b20ddc1bf877108c601c403a843d096a1df2393c7270a6a1da2393c5350e4d1d1e51881f114821b82393c53700de01cc393852f03e21dac1298a5b14611d0e15582ec8e831d24297874d14621b6c33984fb0a6a1d0428386df0c6a16cc038807506ee0dfc3a18463087a12d43a34dd388a60402369c0cb0da5356e1688d5a9ba3033404d4dcf86fe2b4a6e6c0fb0f8e126c3ea4dc58f5e1eb424d87b696fb12dc232458d8b22161c2c68a2a82c305845be49af935e0dec4e44dc393c60dfc4e34dc183a609ec10449138192244a6dec04101be059c0914db986ca34826dac7e30fae0bec4184db386c60f341d945cf83c2173a6d4c5310a020efc2924ab9805e2ae26d3c23904c13676025809498732e0c0ab8c389b1701140364d71897a11a26b7c44108a906b60d686ea9ad308141124d6583420622006c03d0019358e25e844508d1096656d82590315021e12880869ab7074c1044d4d9b360cd40c44d4b86ba16e26a3c1f1057e350e594850c97872f0c1e88b7688e311c42874d398b42175437b4d318c9a0afa692c4bd14d10ff629c809307f9346e0f8850c9a3313e42834b4f874205445a74d118dba) (ReplayFast.packedGroup 6 0x3aba28fc37d1305115625f8464830f202c689410f821e2a6c2e48e0b021f1d5c2e7851f097e061c08782ab053615ec22a85c5117e25040f882fb0b35185673382b68b9f147c25f84fb030e043c152829b0af622f448281f11c921b6c72989c1140a0eb4709451f88aa18540c3810f0556159c14d85c50f3622fc4a08eb303e20bec53a89c288ab043c1528dee830f061c3ab432783e2380c56941878b92061c30a810f05560a94726418789f6043c155829b030e224445b88bb0b2a131c2218dc90d5635d40df87c2830f043c14d82a5055613ec30a857b030e12fc0f88e490d72171c72d8a011a16394c1d68e0c830f234447d85951202131c2218dc90d5635d40df87d4821f1d5c0c384bf021e219427d83270b8a11542228d8d10463a5c45f82ff1ca607c464989c30db60eb428f82270f9e250414e859b9d620ada22ac3270b8a13ec43281870b36115445f459b8f9e3824113817513ea3a5c729844313860eb45358d1288ab043c0f8832709f6219449b85c513ea3a5c4a084431a210c9e27d8187097e043c4328335117a28140f88327088a288472989c1075a1154724829d1c4e24fa22ac6b90db6147c28d82270b7637ac6ac4327821e219445e81f1140a13ec4f9844308aa24fc2ca832688ab21940c38a0513e6110c3e78e09044e05d45108e571ca612c44e086bb075a3762193c29d0aba18fc15b82f91605061e3ab8615021e219419a84fb030e17143cd8e970b3622fc477849f088207c44118d11064e25020c3c4fb0c2a043c4328187066a17143cd8e9708aa22fc759844103e2157c2e78e271282162469c45cf8c2a27d42c38d1112821f3c2e78e6891df277424289f4821f23bc2e2810f10ca39cc483410f91de219419a89dd120e16040878eb31046127c22a4dff870a11a2477c865120a0cd430a811d058e12fc73a8dfe90cb17244324327869e165c193486591de18544328e271c9b171c2228d8d097e253c4188915145a233414e82f909f607c415b86510c2239342854c938ce6193c15f82b701e61564752846890cb0cd44328c61869e223a432c5c71cb223bc0c3833518c224540ba8a0110ca1ae4516844309f63aac4a74c618cf235642708a01122a28b4466894f0b9e131c22184fb03e20a742ca814d19261574630863f05a20ada477c8ef1ce70cd408e830f058937fe10081f91b9f343c2324db583f2080401448ef8b921856705879b0c2a23bc5108a1d117a241427d81f11b9e0aac49f8e731b69373e47788bd0c2a24140f88a1d09f628843cd81871ce636d449f8e0902ea3a6c3e785cf1d4d36d614e858f0aba18fc15e80f9160706fc41048ef9c321e6c30a88ef0536159c1558def0eae171c0f88eb31c1a0dfc6e786cf0da218bc31f8dff056e03e40df8db491df1e6c30a81871bde1d5c2e381f11cb63a144a78e0902ea3ad470688ef16053ad63e785cf1d663a9e2af8e271cd13a1672d85c70c2a37bc3cd8b15037e20c2350c597061a366230ac79b066a16043ab8e1909f63a9c75989c106fe3a5c1d686a102ea18547424ea7854a043c3ab85810f360cd42e38a1310623acc75389cc9d373acc4e08e8511df3a6c6e746158d721aec33986148d430a947398a1d1ab219e411382c70a3e03cc36d86a111dd179e32f85e6942328447514d39853a0bec69c4d11853a0bec688432786160c9a759c53510c13ac632886111c9a2b4a746ce8d0c951b7636e82bc943f36dc6e7445588aa287a6d7cdaf1b9d2c4e07c849d1625399e5948ad288e70ae47338472864f0aac193874288ab281c4e1845513b9061e19a8023030d3abe2ea86c70e393ab614e82f901f20ae2755c29d0b2a19d2754c4bf11093a9e24c84549d4b0ddc2854ea389f61472129c1f11a36094c31d86d09d4307c45a94e9f9016146a74ec4591b5e2fa258ac29d05f22c521eac3ad07a938ce0f88e2c88ab0eb41bf8d6f08aa1a8c0ba86171c66356274dcd7f0d8d3a6644b839c9d2f281c2e28e5a9d2b11fc20d84e29d270a742208b12930f011c0934807900e261c24687ee902b20544ca84870fe93a46251898e821f0c440874e8f87560ddc1f94e8d9afe12c240ac483093a2052403c4890946201a3b5c76b1d17012c0d847cd85fa1f32744c5c9140d1c3e07c870e9d0f03e43fc4e85938239cc5028d1314391dae3b581b096072c0c4b589cd075a28b2581c44116053a0e4e18379134d39fe73f8e709d03125c24d849f0fe939fe24c849d134939f64ee84a1132139ee4ee84a5102539e649f8495124939ce502844113b523be22c89da8ee71dcc4718905092a23da3b9c8ef0ee6128446d48ef91be126c47749319262126c4914e71904232063fc8495102112067398481190239c2739ce7b1cf239ca73dc9cf13b6123c4c44e79890a126c4ca4e778ff617143fc4e7580f2007c72a4e73934a120c4f94e7193a212244c747f18b0616242c289488917129424584a10fe1061e0c38e549cdf39bc24984a7132939be3fa848f102939b603c8077036124de2c38589126d1f7617d82ff0fb939ae17f8db49cc312fc7304dd5887a156c6ea84689cd30d3c15582f50e860c2c0a34e27869e1f3c2cb83091c4d399e32686aa9ccb0d9c1e34e63808e0252730c11108d5397e29b8a4a93d713244f54e5d8ab20af272dca051cb3171c5094e5789a213244f943278b9e)) (q (ReplayFast.packedGroup 6 0x1ec03c82ab06592dbe03b807b16db2dbc5cb8b6d04962dc25cbc24d049e2e62539c07d00f61c02195c32f06550cc603d8079066229ca5b7cb6f172e09445d242b1804e00941584a81950213526edc28b1bb53d560678ad69ea7081c1124f4586aa0a1c1124f4184de0a5a79dcd45052d2d5e1ed8b570a1932062e3894e95ab156415b47c98b8a21a21fbc7c91e8a0fdc56a80f9190217143e48f4507ee2b5407c8c8109361fea640c57f190207144104ad59e82160424d849f0f8d1f262bf879b038a0fda3d5c5c513210fde7a2857f07ee3d4c79d84a70f5603d442b47ab8afe160446d43f79e8a15fc2c087ab15aa0fdc3e44ad59e8a1eac2bf80fb15aa3cea3d5c57f0b021ebc3db87ab0b8a321a7a9c581093e03e407b88489ea3129c42b4f4f955209a25a4c3a3074a2d227a6c08d04d13d2e1f489389d8b03147624f49879e1dc27a2c1cb037e3d142c0857f0ee63d1e07d8df09e8b15fc3cd4eb18b0215fc3b98d9903e2296e4ef8a5b1429276624d89d893470c34758498b9346296c4c549d9894227627a1c57f0d793d062c087d5093a238a79fc8210b8e20c279ec7d503e2209279dc57f0b0223dc40880f510cd3ce643380f910913cde2e38a2a9bbb031c6ee4f35853e08a41904f33861e0d7a045c08b04d122662bf834111310bc62bf82f11cce1d340a34f3186860c6a374c0190dd13cbe023809c9e5b033c0e74f2b8742335a14ac2951aa13ca62d985b704c9032601f80c886cf2ab41b3806494a311145284f27963a12dc792c04f08c53c8e1a282a106352c0e25f8468910f10d444349538ada2c0a4a8c22912a20eb44a94f21817a018278fc285048d3c76207839a9e3712f42354f198f2e1ce40f887509e2f00c402f4f1580460482789c02107193c4601680829e1f171441347238e461c82786c0d90269105e20b817c9e17079c2e64f09911a08b2783c02d00bd3c1604087c29e03005c7804f0385420c725f9c07300e22fca6eec2731bb91a965eb8bd10d4a2f52780c02507191b0601380250562097234bc26d052d134e02586c1012a0264269833b0d2d3bfe07381469dfb0ce41af4efb955208920d2c53703493be619c8ef7862a0d7a77ac0df02913bce07d8b1e9dcf3b9c4564ef1880210aa777c05104093bb66ec8029020a0b12775c0f316f93ba608e8ab29dcf17144574ee58af615bc23f4ee386a60d7a770c2270de53b7e60685430a493b761838d909d8f13ec30886171d8e142276dc0511821360e6c184b09db312b4642423b847608cc0874ed7818e10aa6fdc0531bf5192630486489dab0b442ef4e7f837611bc73f41e9848608f40f485249da70d642dc4ed181860182767c24901053b3625f8d729d970a7c2ea4ec98546357a763cea303da089c1304e9b812e09a251dc333147528fe2998a3e84b316b412c476784e61d9a523c4bf148d021e1998086806f02fc01b4dcd86623a6a421c0df10852abe19d8aae87ef03dc6e643f587ee16cc1fa4dc1859a3702762c3a10066017a761c04100d93b06364850c9d7f0cf40fe82c29d7b110c0bc84b09d7703ec1a34eb9867a16e275bc14d1d6b0aa41624eb39b2e35f41a34d87888203dc22b8d871b2d3ac60a081729d5f30e462a8bb702a231c2348ccd3194630843488cb89d0b01dc03e83fa993f050c738847e827b04f41784c9b8ade3a52064c0c90131246e11486f2800302fc00041eb841607aa243c91b0b8a121a535c58314d52b46220845893fb103421d492192422b42093c04f024d27be72b89ef140916362c689fc936f12944db4c998b4a0cd44e84c9580f201ec6ac4c1797fe326c1268c94982301f47424c039806331c60b824f193d300e601824b04a23042601cc03049a3262755c41109c93a9e114831a9d4b076c1224e9b854a0b1261ccc3902ba054c5c74e9181ce0512742c367005139fe06a81349cfb0a2c1aa4e798506091a73ac5c510e939ce7268888955b2ab40324931828e0bc2490c93109422482535c58d14d539c620d83969c9339244664923981a0d2a490c9211246125c4924e6f86ca18da734c3651bb1122e2458e6e9ccf0bc4075857c9cb3334c651824b1995393646a822912213926516822912f9389e29585450479384e08480289bd7228c24b88a09bb30a9c15480289b270ab46c94db58632153a360c04b0d81366645288bd092a22ca6c9c2af005135d66ba87ef094a26226bac49f092e1fd24f7c4cd13dd276e73f8e711d22276a6a0c9790a7a25d269cc11d0591344e2cb844d055e15f24f4c44309a2364a43ac9e910ea39f2688c5971b312cee0498b3a9a1705041754b038af60bb2568ce79126527a64da89e9092a288243ac49b092e269a403c875100d2a6e29985a30b71246614f829d123127f62c289fc93a312ec2dc498d86a202e2243c98d090e12742418818931b274c40984911321121e4cc84870ff5246e4e88a9b093a121c4cb43bb9a82246c1dd8624901f203c24d849f0f79203e45084a70f7d1fde407849b093e1fda407c98d094e203a1efc3df0b7127464e888110922263a54dc7f90906205a53ac5c50fc5234e46982fd0fad29ae2c589fa93bb23140f8890c926f22b40f888ea91df0d941cc4865886610e4568451b89f6146a405c6f90b411aee14e8ea08d5736d4161451f86fe147a2e7c1c5021d166e27d81f1053a) (ReplayFast.packedGroup 6 0x14c5eb862d05022f4c137841517be106c5f28af1100106de0738be105122f5c1408bd304de060c5b5862d00a601cc39885cb025e2f741b2861b1bba2f9a097c03307423a02073c54b081e060c5b58bd705022f4c31680e703b22afc5ea8d2917ba00cc0db86870b9627b402e812f0bbd06de207839706c229f45ef8be701ce076455f8bd50a2e0a240508a6114be0ed41e586ed0a9a13c45f281b7179e353469640e797ae0a045e9826f0c5a29f45ef807503062dac144840f01ce18645f141d997b6103c0dc81bd179a2f9423d81d885130a245f384090c6d0a261db8be517ae0a045e9826f0c5a060c5b582890c622f6c1dc8704876f2f5c1408bd304de18b40c18b6b051218c45ed84030816101c5f08be717be0a2c570428981420edc1448146876f02847af814d051311ec5f2840308160a245f0412f859602840a7812f1ed10a262a58be685030edc1408bd505122f9c5eb8a7d17be18b428b82150d490ede1db8be1081e02e40108d22876f2f5c316818316d6085406d8bd117ca00c420183b688f300cc1d086e2876f2f8c1d284eb0fce3a021cecb0d017109fe0a78144827306ec0de8f6a81b72f8c1d2841b00a6298452f8bd71b460e74236847b08f22f3456683b70bb617942e58dbf0c1209fc10782cb027202a406d8d0884ff3d84143828105122f6c5ea8be7037201cc13f4da386ca2f74019836d17be2f8c1d286e29a5713945f2400384de18b405085cb13da3694001814f159a0b2c0a247858c5a10ba356cbdd00660e94371863794fa2f7a318cbcd037237f230cc3a31a522f722fecbd515de2f3a256c3650c3510ae29982688773028400f8015059f008431b42758a463c7a0f9c2cf069104d66dd8bda81430094050839681b700cc7b086e3085635445ef40d383e604d2050c0db179a028406983ff083610542078be517be2f840dd80751ec209d4103864684eb036c5e6841b04ea2f921dbc62d1b49000e76880030411081e0c18630830b0b4c10440db81b602dc3ae40e79bf600cc68440db8eba081c5e983b9030a2f541ff805701ce2f3c03880a10836105420e8be517be2f9c0db84ad0a2e17f406d83b68773060c5b580c317ad06160738bcf030a06dc1dc4185882a039c5e7807101420ffc1038bd300ae139c30c80d300462f7c3568247062e06141dc46ad97be0ffc03880a100ae17f406d8515076e12b41dcc41b17c90ede1ff8025002e0ee41db836307960e345ee469b804a0e62103c0e7179e1a6c1728bdb036a050c1658071014200941038519073a2f9c5ef83ff081e106c5f08be51ec212b42e087851a551a6e011820e81df1ab46d140a184d6008c6e3820f055e0b2c7ad8be71bea371c0508a6114be2f5c136827117aa2f6c29082e505ce0b642be8bcd17b203bc5e78f5d02ae1a6c356c031051d04ce01886ad026537d66fa8be71eb709cc5eb4df5883a37d26e3cbd304de2f5a6e0cbe302c636ee1ad8bd89aa30f2c697427f880a09fc3984d3d874a2f8a684cd2717b907ce0f98da4959f079c1234631959a2daa316c0c303062daa314c0c31aa10d2610c8bd8852b030c1388295069209241258bd5062e15a2147c21517a109ee25b846884eb11bc5f14207883a0e720eac40106c60ed20c1cf5b019e08845e8820703062f6c13d822317b22f5c1668dc10c5a27b46a785f70c8a18a45f381d50c362f5400d824b00da0a3c0b58be31ec609d45e6462984422f440c18bdb04462f646e089ed0c8a18b42fb8d4f17ae0b34103876717c218a45e6827517c518a6067822117a2060c5ed822317b237044f6864517ae1d9c5f0840f02d6132e036829180360e5a13acbd917b604b40ad81b905d60c1409c846f1a1213c45f241838996060a0eac41d019e01ec3be41d384920a420c1c0cf157e2f541108bd117ae09d40e98223040e060c10486291b8e075428a8f6d17ce145c6b08bde89973d6c20a840f08360ffc0678f6d17ce2f5c13e822117a2074c103805717be01d45f28be1018e36ec5ee8acf0446060c10486290c6227b41e286090e621cf42658d3c9b772f440e98207019e362c111816b03062f341048dbb0d3d3db6145861b083a008405c41838596033c5e98bd905a22f340c1816b002e01b27b5cbcd05ca2f6a7b4c14517993d9e136824b05293d966df8d0d05960b9416c8bcd17b2055c09c4f6397c23d860638bd69caf171472b4f5f82820ffc1cd41d989e21392015ca6114be354402e8bd100560764019802904ba2f727aec21b16d53d6e10d8bd29d0303140304dfd979a2b346fe4a5994b205ea6bac405018a1f9c6d249db93b635d474084a7094220227a3c79b1c6b3d1c6f7447988ea11e40f148839c3220d62e288338b9222fa3dfcc8710251eee23e857c8f531ea43dd883501f220ca3ddc0f501ee220a3d4c7bf0f5203ec3dd4ba588862e92371c0c50dc638d27a1c1a71de12c0605e8b009de3011c0944e35879a3bc2431c0c5074a10bc6fb805e8a83012c7a1427984f21502422c4f305e51ece3d9886301f22112643cc871c6a212a7acc0ed03193d5e531833b02493a7e08e833f1a3f12fc7364c95888203dc22b4b99964e2e64087857914e51e462e487908e6b01dc03d8734988701dc03d86b2974b0eb474f84ae849f093c1268c4297330cbc64a4b978a72347a1edc08107b52dc61558c94865b))) (q (q (ReplayFast.packedGroup 6 0x321c56585dd0146040c673860180a239a213fc33f058a0aa4559827f0c02030c668460198a60acc01781911916035c30080fc990f0e8c643805119cd05560aa8cee99b70cf4667c1fd0591321e1d18e6919cd1236236848b134a12343fc4c7386fe37e42834c398916205c4cb84a313e530de1fc8d9d07e530d661284f91b6d309627c8b5e83d708dc28181ea874f16442da86c70d9e183431387fd1c3e0e9a04fc2af013d2e665cc865297e711145f946ff8dfe0d1a5f9c46317cf2f8c5284be5806e372c4ce4be386ca39c25f0c44514d221841b2846297bf364c01485030e992f7600a8f1297b710641e04869893e3d423dfcc870f7e21a407a88f897b300740904bd7824a29840904bd5804a006c0944bd3828603c25e8c17915633aec6be8ab0979f05e42208d831e05215646b885501f6257a5e6c0510d792ef60fb81ff00512eee222879e973318846cb4b8997123ce407b80f511ed2e2640887b701f61f524dbc49f136d2e06455825e96ff3c042344b6b892a25b2588c45b16221cc259dcb1105792b3e2b785670aea15ec5674b0d93de284a430c107022a00a2059c0d101651a96352886084f3102413c4af1880a3b5a577c52f1dbd00060da800095c30f340ea45718ac615c256ac4bd1bfd2b360e28b98910f14d44434acb817a3c1a561c02d1e412ade0aa8e7e952b14dc6f442cd834e0b32548c19f05a529be0378bf294c311147934a5f819a3d2a525c4b708d529261578e66939f14bc713458d817e2ada2c1c5830b19264e29a8c24899b264c4d084cd13351df6292852b083a1df249cc0cb127126260268d8e922306cc78648f3849a3c42470c2850a4628d23ffc4b709e915c62b585790ae20a3a242c4f9090a1ffa46cc53711312186087853910c11ffe3ff8d6c902b0a8416a480d8a72292a404c7410f3d1f063e08910900f0e2462d48018afe2a523ffcb050d451ff627c850e8fcf03ec22d47d18a122ca439847b3900e20544c488090922273a3c2c4bd08c51d0669484f48e630a7c15e472d9c562a9a371c2250d5b0a1c10746a58a622182177c34f05560bba336c345113918de1508dc88c633974284462d83e21866364864d0bfb2b5428445d386ee03cc193455d82c214146bb80190241151627c85910ab911c62c886a90c1a11c228ecbbd079e2eea23ecb4518e511de00c8023024510be1e983d119b5105647088d906fe236a206c7b3081a03dc07d87d0881b203407a88f28793032c04d43b987920fd2081c45302050ede20683c08693101c561431b86fe3a72171c0e51ba50b76186820d06a6342a16cc51d16120c6a169c0e103110b360658295808e025a147c89707310a262e489c282ff14ac133841902fd0a064f78a20847b009c11e8245050a36a2104cbad19a20e8466742078a6a34520f9c53703fe09a20f1c5a3152107662a2872c836f0e1c6b84185866e29ba0c1c3371d92013476e4161804a006c09041538b6a0d7a0a6c14d186e31bc0ae8b8c829b05345c0815718a505360a98151176900ae757802b029a30d40af8b88829b05640aa8b7e82731ff43ff8497100504d6139868a826701bc136824d1b5904be14f81f11e6a08a43a48193057903be2c08eb881cf198477040dd867e292206dc2291e4502a60ba8a38814f14cc11c852a814314e459d402b9872056c0b181608017100c0de867080130cdc76e400397ae00241388bdb04da2f541378bd3014e000c5e680e7017602c4056818316d602845308a5f1a1a0b6416f82e717b23a640ab846d00563d942ed400980062f3407380bb03062dac00480a91596002c5e980dd0c6204d2005c18316d6100c06d8be4801304e407380ef00062f340d98bcf0012002c5e98bd70176060c5b580a1025e2f547b3828e825f070c57740ef8012002c5e9812f01ce02ec0c18b6b00a603ba097c0a100e601c45ea8bcf064a366a005c00303062dac56680090016176c6d88dbf00062f3407380a106b6070c5ec8ed50ba617f2005c0e7159602ec0c18b6b1a7a3692004c003179a2f6c0dc818316d6014c07380bb001219c42ed812f036e2f72004cbdb00062f340c18b6b014201cc03a800900162f545ef813317a2076c76d8bdd025e176c6df8db1030a2f4c1088bd902ae1d02097c0e703062dac0978aca8267000c5ed80e70176060c5b581330c622f4a099cbdb03062dac0018bcd029a060c5b5800900062f340dc80e7017607cc09941b781ce02c4693414d82ae0d2209cc20700072f8c0c18b6b01ce000c1d28aca8007053423d8be517c6060c5b58bd702722f4c07380bb00061a640db8be1080613ac21741b781a2039a09cc18316d62f5c05081b7028a0b745ec82e517b60b8c0a685970596039c05d80ad08f62f8c5f28163027200ac2ed866d052a0a3a0dbc14d01ce02bc5308a5f028211dc23e81e3041d05360738acb17ae060c5b58be3074a02840a681471ebe053c07380bb016207246d285e50c121e142758d2a81cf060c5b580e717c2076420d841d17ca2f9c0db8be3074a13ac6ba41b7836e076420d8be5037a2f6c0c18dc116d507660738be103062dac5f18d270d5906de0738be105122f5c1408bd304de060c5b5862d014206dc5ea81d917ba00cc1d0812f1bf6176c03a800b1b622f7c104841505962afc5ed82cd05a62f641098bcc83b30d941cb818316d6) (ReplayFast.packedGroup 6 0x183e2d2860e836b27ac0da4da38682023c0f94d9d803207dc74d4d8f867214dc5244c7981ea3aca388c4410e2130764f0849f104d04ae12d812b058922562158af91839046608c820103f231e224bc941092e24d208cc33f112a0b2408c8dd898f30cfc63c8dd905890b1e15382c6909b17244264a49949209826c2c0cb04c9360e58e816111e935d629c81029ae7111425e8c8710c229a26b6c1250005357e2e285c912811b9e14f86e69aa3071c4c64d4d889a2ac2689c4bb1ae5327e072812686af0d5c2dc4bdf883e13d259cca8900c92ac62cb8c9e949338141324a03886e10c405c49b39aee344a4d5c32f18c106d60da8a029343210c17541e983d214a24abc04108d1254602382688cf3047c33c4387897a0e1c2328463070a21821c3c4bd088e343c430838708d524c621980b8924f3c9423248f594c20e345dd485d894e2662404c3071dd11d060e486cc8e03168c5ef433d867a0d1a33cc10d005104f6157813c8cb329244984637854a0cbc6af830f040219e46e680e10245187e152830f1d7d04c609889b5124a187c71f885b12aa26d44d48637133e0a841a28179166a19a4310864f132e13442218d848c9f2c7407981968c6f216c4c7899f0542163c0bc8441166a199433a84f91359187e09889b5038a38fa098cd3d0262249c17e85c51ad904c62e281308967111425b88088263249c6a68957156223d42bf89570542217425b81310cb20d0c31b8999163a35445dd80f30e82268426284dd06ce065c30f861d0c9e35fc3308b3909660c84472833712ce078c10388a712a226ca32cc85d12ae18dc32c89988c6f124c6b6413190ba255c09883430c6e2c746a880f3032e187c3278b390e0118de4d589991342217431b89568e0335c447246378b1205e4221880b0542198c35b8637064212d427b84fb044e0eac38089b2826321744ab81310cb32c746a880f31e063854334413192ae21740e5899905421fec16a81310cb2193459188e5061e052c6384ab191ea2644558849f1adb072c3fd4ab190ba26446b683431ae223946a88ab09ae30cdc7994d6d90ba162440586631e0635460bc89a09a9b071469ec5c511e9265626684c909a22652695cefb1bd1237646e8093183934561878cda81df12e407749278b8a249a685c5c5135533ae1bb8c1499cb03d437f4c1f853a31da600c57f1d99183e46c857f097e183a57dc43d1dd5061e0c38b1a8c1f0cd4600433d82f23a32101c6c70c1e3a8a0fdc33d08d22bec2248447040607ec0144c1d897e11942248d0898370a7c75044738b2a0be42394bc388fa14740ab8b75983e2dd41e783cd18352dd667283d31839147628e8bc3079a0f4c5ba4c1f983e33ac1e88ce69a13366c0d848dd897e11942358449088e366c68447c791c61f1c24988dc9a131cbc1c64cc98682332223bccef1c510b1e23b82c699e3142c2ac86e699df03ec07b87c681df14e40774ce38b020cfc0f14cd18a76146a538ca7110152cee22080f91676390a318c1f101f6362435186a70c2218fc3184ccf85fe0bec3ec4625986e189404a46d3897210d429a8af70776032c3698c370c4b006c312419b992a03dc0cd4cc98a72024c1334c9d82f202045f84c97931e147c4d44c3983ae15f2246c48d187116d62da8f56991701dc77880291a1e321e1c28784864b0c9439d4c798232384a637c0df028d147628e8b72982714d40814afb95f60b1a06ec11d01ba15ec2324c0183c6043a5fbc53514c52fae24f80f718e52d16582819c96630204310819c88e704c414e8472960b19cc30f4afb8af611a256fc341012628fe29c8268942f1a8c27c8b0493e3047419f8b030af60b124b3c53701dd1cbe0278e8a825f1b1c36886610c7618fc0974601816a045c0c2872f0af6180423348f18b8a25ba215c4bf08d5097e12f8339085622aa474c5c51c8905de4898a67097205da20ac41511e20de447448a39146307c0638c12914702fc0608cd08f0f02040014703917a171445f46e78fce03ec59d460380de01d45fb45ff8b8e28922d3c86108cd11f65a2847d17d60f4c63c4569814e106451f43238872153a069c15901a509fe03d878684e311bc488425b86463d62127cc971802093464e41b593e2285a0aac4c9098e26620a6c5010a062182081c57f0dcd03f67388d3e81db126c24b88a281af0b9435640a3849e000a041c88b05fe1f12024c89111120be43e14001866e334416481fd1b220b1415480830002338c0a2814f0ade15ec1648c530206373447f8c8b01ae0acc5978b3100923c2c60f8cc9006a064c05f824d0e05000616282a90592364462981031b9a020c47f8c8b01ae0acc13881b5199e012460f8035032602fc0008cc90ad22b7c65b828500ae0514678814f01fa17fc30189670bd633ac6a880848107020c05182c903fa0122051ccd10106314c63780d502060acc19e825b0da6299c650804b176a053467386290bba028c2d38cee8107020c19b82c8810707f46688dcd0106076c2e68afa8107307c62981031b9a0acc66480830326322c0c680ed14b9020e12680bf18a600d463780d5010617ac30181548093040c0248e3682ab055407e4103867e0b24110819118a60acc5da802f020631bc0a680d501fa003c2f08ab919a1040e629802f067e0b141648ab303220acc05a827f1d2206840a78c1f19de)) (q (ReplayFast.packedGroup 6 0x26020adc2c704de0a5c32285d70b962a840ad83a3074a2e7c673815718e9056e0ad839f17162f04201869e82b72ed44f98b8d12222e4a069c0d30a5a03665e1856d0fe61fec26487f481a706045d18aed05a2357c2464061901e11e40ad806119b231a464481bb01b2034a030c03300c2176c2ee8dbf0bea0e045e1847d085e24445fa415b8a3a2eb45c3815b0fd911e666b8bb319be11e466e480f901e22b41d183a519a922b65d8839f175d203e4ca8bb28fb333dc1d08cf48f7b21dc50489711b0e277a32cc659073e2e9c5d7824d16e5151e2a3854e8cb32ec45bb824d1751192640788b3093a1f0a164c5c51a71025629a8a6307ca12b42a740578c920c3c02b8095066e0b240df8f548c932b6402b418198f62b045c740dd929e171c49f405780ae025419b86490cb2047406e818108c9196604a8057037e121c1c484d717ed192602b8095097e13041c442d381660d7a12ccd0b1351015e19b830f05a602544f881bf038a1ecc26b835f0b02078c4b3810f00ae2acc47940578a320cdc18782d3012a27c40df81c50f66135c531858103c61ef44b3810f1d4a14d42a486eb0566067c12c88430c922bb410a827d07362e8c1ff80570cb2055c5e547bd866e3b241878bce85a702541878d7103562acc6e688f2812b0c3c04a41818ae6111c0288c130719047e152833705a6395204ac0950c020cdc0c080cf023d060604a8601066e06042d1852f182620046a982f314e91eb677f82ea8d5b14c44c2465d9aa60e6a2b6c7bd0fb21fb45a187ac83030cdc0c08c0a891b0fd44fe4181812a123419b8581030202d410081f91ae2369433c8a890ada2df4160859904b9196e6b881f90d5915b62468095016a36943cf43bb88fa217c4ad88ad137a08a40bc8c5e830312340c0800903062b6c2b683bb0d8519665ca8bab16f22ecc05f8b8e8603245c632865902ae0c0232cc65b0cba36c432285df1e82331a1ddc535077515b62468095054618042c0879f0ada15cc2bb82150cb11926324852c817f06cc05f4649978639da216c64908592d1e4168bc313952aae55588cc891b123476482a7968e0a9c19b86e293fb24b45e189fc891b0cdc04a81f9040218040e780ad0cf20d9404a86011ae2073c0568da5066e122426b8c131aa60bcc23185b316b6153a244c4890919060604a8601030119e66ec86788913122c2444985897a0fea2e6c4b71aa9025604a830f066e128c11080948a5b303c4c24105931a1734366852c812b02542d183370b02041429786b114e93196635801118cd058e0b18cb902b2318a0b1c16302ae3192614cdcd06a92e861aa8152925714cc6f44105812a0cdc0e381cb0a5e0614187892b020a02d418981d903ae153c6d48aef05e52e7e39f83a318510b1e1638ba1074632fa163c3a5073e2e7a0a4c5270a5201f40eb4095866e052404a830f0945025619b809502920b1c764830f0dc51a6e027838e829302547aa830f012a07f424384d7066e1604159814906be359c2a68201042a18dc0958a750a6a15241e4869b001200ac13e8130981f17144c14a7595c6153a2a6c54d0d6334b435849fd94ea1f824cacf2b19bd0c461ee89fc812b0c4419b80950442265204ac311066e24ac04a8c0b9d922f3e5a382a70dc502560e580950d9734f472040959522210c0c28337038e07f404a8ef71ace08540e584810622053c1598f1d15c609f62a7827d0a6a0e245d186cb04c60b445e5cac118f52e8e5e58ba29257364449546cb971e0b443654bcb99820e84662426384c60c042fb85e10e7e302c1d08c0e80bb030c14b8d4500b924ae75b81728fbf1f7c5e1892a972321f44f28979179e283a5c2c0af039d26560b782c88d970c04131865b170a1b2c5c84149866e052415182c2899b26542668155134d2d565aa871c95af00bc01680028a2f2eac5e58517178927ce5e3815b171923ce36b839a8dc71b8c1af481795120d7a355c7c3092222da08fcad700da047c16444a395b20b22244c6ab0946122440b46ab904212444f94385897a0cdc6d2878508ca0e1408688f30d5519e633c82c481ef03dc677c37d1bf22fb266dc2291165327e0bc8a0484fb33cc5db8cd31972308413e80c31e761cfa161c2c3058a013469a469b8d36048a639c4f918e52d064fc8493104d1b6636486d917d23a3c28d43bb886a0eec57b448586fa1212591c4bd0afe203256ac55708b1099e03d807704cd189629a8624908311143c24625897210d457b81c90c4a0eea39ac07b00ee0992045c735011602e2228c45117d1155615b85550b410ff61fe8c11014111de67784771081297613082691a1a3bea4f5c0591ea523ce2bd89ea8b6b02f447945ab8b5616d2458c8e91c1520de22f8c9e8c070be459140dd897e0372250c0710c0505fe2238ad4826705fc29340bf817e04ca19fc8371e1503b60768d988553162414e8d950b4103b66f580ed094222c20a4cef502920aa452e4181861e336c08f861f03020cfa2a9c55316812e0629b8800959f14e47a6433f9a2a0c3c0fe833f023e2b3c5c08b518196025a0c0c1fd030222ac567cebf03fa0894554806d16a202bc5674d398936129c409495986fa0dec4ac433f867e34e24f5c2a70cf206dc6ec4815868a2052189c3131bb227aa6d2c30f066e15ec22484470d5527ae77680230d55061610081130309) (ReplayFast.packedGroup 6 0x22a63f885a10df219342e288a890cb309445743bf877e360c32d418390ca159c0c148a9904e21e448586031289226e2e288ec90bb17143df484789361292407c1f1183d0f06053856907811fde77e8d5301962afa3f9c4330a9d1f9672387df8a763b1a3ecc57f0b4614cc2e647ad83961efa2fac9e1104e30742fa475d9652346a39fc37f06f62642395c84b010223b234fc49f0f351a06197898d06bd169e22285a68cf312dc5f9856c8cb7171432cc6590926123c3fd465990ba206231bc4431d95035e06b81728587165c161454d8616153230fc4bf002e046c68446018b8a04622fac0f9094513962728eab083e153a2b7c4450b2e05060a08e948ac3111453489270ac1151e5c28d5305e6151a2b6cb1d14c211142b0c161156204822a9c34f1cf1153628b82248a7f0c24112452d828205cc0228e6e8a2f05ac6f345118b9234f424789f48a1f06fc4ed44c985e6071c06944b3867224e413444a581f6128e5b38d810b41128649c8a948933153c246c1cd03b111f648382fb128111e673588d288bb072c090441388262f7a218ca810e7d10be1308295015e091a1dfc5c5077b34e44c8849f0ff50eee24d8d6e870b2fac24f855114e10de62d18c38826708dc099436184ba0d82192c45d0af90bd640e83ad100503c617a832501e10dc61de80b88407080c38e436b8ac239521b0cd4911350cfe0bc881c866f27044dc849910050cc629b80af0506292413283eb0a9d0c4e2e489be861f22dc04089ba8603012c13442f182f2066a171c0ad00d906060c08c9685a302045ab42cf875a1da2164c6e904ba141213ec4f9088209f2163c02905c6037c23f42c5851a02e2161c7ad065104260eb810900510b061b58504854f13e4288429b82f212d2095c53102550a5e18c8322850f12dc3cf89270d850a064d88983075a267a13ec37f1b66141a131c1c901a5055e53e81570247009c091425b910a1222104c44113c908066a0897c83fb13e42878aa50a1107e64f28cdb12b9042611e81088247140409141af9316276452d418389e61baa0c0c1810306277a0c2caa715a6289a0c1c37906fa27120c0c37b06fa26e20a4ca7303b205220adc7d91771055e1cb861b14fa02dc0f4412b8b46040a091c52f139e149208fc847141504662e48822822708544d04109877e1f9205dc5c9093e208a030ce0d0b8a0a2202bc5c7143100264f78281161a131c5004001861e00041108001066e128a000c30f0176000403080090212060c02b801f059d015e0008061061e0a8c02b85970b02225c08c406180020714187806101770cdc40b406180020c3c03089671dfa06ac0d78f29050630a2030c30f000201846e6810f0356338a030c337061e00040df80bb03860d7c02b80b50dae0d540988abf0d9a0a1c03082c50af6326a030c337061e00040df80bb0b020acc08e81ab034e276c6718bf70dd60e240ab818115da29f416887df0602145a006c37b06fa22a2000c337061e205c006830f00ae0cdc0008ec9039616041038597054601845dd825d11e904160128d4c812b3db42a74001866e0c3c00681cb039a02d41af858100ae0a9c0fe820100020b142a68095131a137425986370a5e034e0ec854e812b0cdc187835f0dae349c00681cb00ae2eec069400180ae0c3c00682a7040207e40fe8337039a16041038e05039602ec05a835f056615ec2b78579054a0b0412d8dd90cb60cfc1aa86d702622c741b28a7d05161534082802b02ae09f404a86490592196400083ba81b32eec1b288f4812b1fdc5a3400d801a168c6b08b38801b015c04a82a303060024764800d061e0cdc6098d3701b1025619b830f001a2fdc04a8a7d02561a0405a835f02260a9c08f818506263db40f68dcd058a36a414d8122825710dc06583f4824704c41a1812b124221d42c785c514b6056c091412b8256048c458815b0aa61e6a0adc4fb0e3a1b1c3cd8e5b08821752095c757116217243cd8e231d2d047e089830f054e07f40f68a7d00ae003419b835f0a6a02d408f8343012a03cc0fa8adb1a7e0fd421b8431131a1df4098812b01da248443a85c514b6048c38e86c70cc2036c5b5895c82571d5c4588cef0f35048e516894b18622e4208fc535151a377a089c00d061e02d41c240618586375a006c30f00ae01840068ec90546050406c400d80c218041c4830f00c2044c19b835f038e015c36b82f306aa0a2c2a781310a5e0a0c6c7809b050e09ac09586010566048c0a7880f02e611ec6f6800d15ae0172006c11f16f22f1c5e48bc5177e2e540068b8282af0b1c5d1412385e604c40e38d8f013629bc0a7846d03ea203c271827d023e245c0ad411f8cb203b2089c33706be015c1988d511b9a044c1c9831280032b5c159800105a2055c131400180020824572826f169e0172086c5c91251018619b830f06be073c05680570b020184764800903060a8c2cb80d91a6e050c172844505e20dc44c440d98b2e375a030c337061e0d7c5c2806106a902ee0fa8eb502890186187853f066e37342c0861f03f201840f1811e80c30c3c6e685b300c211841c44061861e354c179854f039e02b46e6853f009a07e410a861f01762e144b2806101a71d740914061861e373402b853f009a1cac152846d066e113c08686790312138c1b08d5911c2128403080d302b603644c187ed094a))))) (q (q (q (ReplayFast.packedGroup 6 0x98c30781e10a6e23644918427877601920f0c10d0232098c307857f067612fc0f181e08777001436b8b5a84c707140864119821a06fc3f881c50b8a128c08c8d5f04c61a7c2d0426382321be43268ead0f3507862e284a3106610bc3ab410d800204342e281e10b9211f20f0c8f3021904de298843504c504ce29884bd108229a46b9814d03ee04ca086c0010b8a043421381e1026e14e419c8e53021a12f42bf85c90f2616e44b7888d08a2281a09bc427021a394c09b83bb03c210bc41a43bb8b8a128c0f0c10d084e12f42bf81370b8a078429c85cd101a123c24b829d0b122d4c0f6857f0a72173425e84fb07762c1c0d286510bd214ec1138dd506ee284224bc57f0a72173444684bd101a247c42884511279123e446884b11ae240c228c179045a088c56441e188a2109c09b85c5021a1284729848f053a3a8444f81cb114e1f1407a84a703c1123e4498c1b123d11460868427097a04dc2e28775086a072c3eb85350a9e239429d84a70db2202a213c427026e123c3cd85c5092e11443c9448f8f12109e2598427026e17140868935053a3a8424788b48967109c08681370b8a12cc428848f094112ce2e284510965128641e86bb10a1109e2e288f90b8a1dd4250849f084d12862508902894b14ec36c4451853a162427d8ef3094a1944325861108a21752247c1cb0f7e2c7c1dd8650885f3a842e48918826f1714086842f0a72123c25e85df10fe394c2bf897b026e35522efc48f085e043419c812a891f10bc2e285df091e36ac2e289e710fe129424f81cb105d0c4e2d1853909721ccc6aa85670ac60c4a247c5c5021a11e443a848e892f214424b84a51269177e21787c1021a37bc23ccb27086a1234723442f885e11e40868435085e02d429a85c509322534465829d03e231dc514442f8f8210bc3c445698a6a150e21a84988a27346448744b3926a129424f81cb0fc5128647c85a10df217443d68d8888f3171441981f1094110be0868435016a14d424c43bf8672345c3cf43bb867214e421a87e4862708e451d8569045e2632086c00102190bee1be83ba854b0a9452a83c1004a0622129cb271c8e3bf42a181cd0d990436129842f077e00340f6810d053a0bec63b8312821b094c1df810c825f04bc38e4253885e0efc23c81cb04a511e621783bf001a07b423c829d18ee17144e444798b8a24ba217c89b077f17141df842f05f611e40e58d5e885f10bc3c4445d8f9a233a217c1cb08f10efe2e283bf001a10bc22e81ed094317246af829d091731dc50d446b8dd23bba22ec00d03da11744a48e2d0ca218444d7850c88bb31dc553829d0da218fc0e582bf01ea1f8a217c5c50946243c00681ed0b0a2a9c30886fd0b422394253842783961f5a1dfce4f0b8a109c00681ed1c9e17141df842f109a0a7463b85c910e110be00681ed10a20a7415b800d096e07b432886110a1a0ddc3cf846b0892013422e43bf877e109e17d8850877f00340f688511c5a1944308873f0a190ea610586a0855310bc13442a789a22e92144c37f08b109560bc8f0884a70bec17f87da83c3162437f400d801a23a412a8253001a035c18a8a95077e12841668a6d0915035e54a8913034a3bf43fb8225059a078406b42798002243a12ac2530b8a0ea41df800d0a6e069454a8255038e12cc166809714da006c1cc42559be217243fb882305ee0c2407a82a91abd094e00685c50512171400683a90b9237c445f81f10102269c1bd8d1b04a62d5c36386cf0da2109c306862b0c7618fc1ec82551c361a5c322864113da19ac50d85df04f2161415344a38b92241a1dfc00d1162003473a800d077e0ea418a84a31356171428981f110662a5477c8913059a089417281728a2717142e48df10f363a0c373896e894700341d480010b8a123e2e48df10f3611f425243bf801a276c1d4800d077e0bfc30043bf8752003400085c50f7e128c3cd43a9800237bc006c1cb00190e160f8808117f900361df800d05ee22847648385079217d417b83a905fe17143fd87c50f7220140f8837b010223bc5fe43a987521f1c24784a70f950ea62c185c511ca23b4456890f06f61b1c36784f90c1a189c28989eb07510e1600683bf1d92245c6c183850beb383c17f8f0e870b0e1417f85c5077a1f1420ac7b9102618c440f43858b3e17143df88f911da31cc487400d83960efc4d58ec9001a360c2c183851c1e171443c8827168233944b94385877e3b240068d83122e160c2e2865910ca202a006c3bf06123b24092800d0f620e2462884150b8a17d2006c3bf122e0c24764800d0709245e18488a18a6e2c9c0d283391dfa07346ce834f157e39e40ec84331c8d00361c481250b8a1efc1de8c4518a2128c0f8800d11410e161df8ec90b8a23e4476884b070a1f5a485c65301ea2cc247ac0fb03e2380468d48f3839623721dfc1cb00020efc46ec5c508f10efe1df81a5152a23741428de291bb14dc723832308660a4404b458d84de1632469c465124e118c78081208b5716dc2d548c7888e321a457c4451d2922a61a088dc8dcb0004372480f808e322a1dfc001101e072c4548001077d21963648864915322a400088af11d122a600081cb115222be3f885a10df21b242e28865915a18b443248ad91da243c61288e4901f22c42e285c91bde357c45f880f143521964638865114d) (q (ReplayFast.packedGroup 6 0x9a40ed8552829b05344d58531097a15fc0f1833902ad05364d5814d0b4615fc04f808305ee07ac2cb844504ea0d4c297838706722a6c3588d5312ca153c794852107c31c2474a43878a5e055a0f4c52f0172076460681e884eb0bdc041809f029a07ac0b880010ac107ae2d1857f09c200241c383530a5e12241f0833903d62a6c3588d5312ca3ca4706854f1a0a30cc13a83cf1a010f8600484e1000237bc6f88e0d1c3207c40408cab1c3a30ca1c3c00909c23bf45c28d5312ca12246198df11c1a020470c41eb855a07aa0c3c4bf02361cbc58140a5897e02940a38c6f08921dac581414d8afe12fc19d81e2827b000409e4149919a28b4440891501ae25f209ec1c50ad904be1be88e6822736bc14440e78dde0e34233409f816a072c04f40d783e204ba04fc083013e000417b81bf13561e6c06b83390a6e3bf41a18def1be203ec720837d022628644b681091a3207b436380e704c1044e1be85c7092a28ac50b845a81af37bc6f88e1901f607c408485c7136a0df406b4109943225b427c87d081af171c24a8b1112f9027e0e5808305ee06fc04f811502120ce429b81c702de15bc00484e109b635d46ce813d01ad04262b78187097a04241d38353041a044c2a641098a6a04542b789ab020e05340848aef04160e1c0358517157e05221c3c9ab0212082c29a85a3097a15fc1128ed30225061e08a8001030e02742b7800909c238646f78df11c1a1d5c72d81f101020eb46028c2f0c7208120c3c14d15de14bc264409f810606fc17b809f1356061c25e8a69070e0ce477e8d7506a611f41f04387897a0e9c1a9820d070d0e9e29a8a031b6a0c121c3c9530ddd0c1629a8a0301720bb64c98c36830f061c19c85371dfa0bb40e38d9d0aa5061e0c383c909c2002472d8e191be238343ab83ad010230bc1e38e650fa5027e041814f05960c142fb85e1037e0bdc2d189ab0a5e0e1c19c8c1309921cec57785770a02027c5de80d6870f14bc1c383a700d607642a78a03043608841a9854c874f14bc25e85a30afe0e9c76986ef042a254a1d3c49704490e1e000818709ca002470c8def1be238340f88081070e299c1108c04870f053c1c38e1d1832000c55c8b7a870f0f2460242798de2118a0fbc057145507ae0fb81ea83c30b7c112418788ba29b4082852c81b325a4480891b141d022e48a87c1121a39340f040838106022c00085c50909022e0e58791010700042cf818701b2022c13c85c501060bfc425890311f23254351861111ca0df428940838b8a1dec20a808284f307141c341878b3e128417f8387096e036404582f7038a15b425185c511fa020c42588d70b0e240c0bc844304f21f040c388ed086a14d42a7853b121e1b6436a87fc84f323f425b857f04f2078c297854311ca22b4476837b074d128e25b857f18120d3c0a944a18b8a26ac04580d9070e020c3eb81f10fd60a7c2ce81c50ada206440f8443153e20aa1c3c0010b8a03642e48def05fe208a06cc0010396036218ec04d040903662cf85c501b206fc04585c91d2e37bc3cd87930c6222fa06cc59f01b1078629e8a1081b317146f789ab011620cc0df82f7011603640f8859d0b923a5c3c989f512de05e4221829f0e76128425e831d070e320c10581e0863b0d0c18e86550a8a286a250c4e1001a38744e1808117f2133461a8a1a892f082c1c3448f875630da09bc1370c491176156820b1a21036622e80d90add11962268bd288bb12f45f9408f811e187a1fec3391dc602e2176c1c71b1d075e73c88ab05d9022e17b82cb0002119419c808b0a6e2c2c0eb81cd038a26ac77e8679024a0d4c05c843304a611f469581f7044239e452485c50f7e095c1038a9314662a2c0088a8e83af14dc19c8001020a07240e0867903ae00341308a6504fe2bda0ebc537067200040ff8215044234444d1848f0251022e23282f708ba022c0eb81a5152a2b7c3fb41d78a6e3bf41a98b271406153c22e83390b2e00040fb81ff0442125c4ed85c5020a135c5de883907fa112c6a987bf16b63a5455181d70e11125e40b8c1281170bdc22e8efd06a614dc4d58339092e00340d28a951a56022c5628369094211f224bc46505ee11740828efd06a62c9c5de849703860e4e1c980b8892f07b429b8d5305e6153c29d85c50b3a17240fe8a1a88bb3bf41a98b270a6e0ce40e3845d1406025222ec1c7037e14dc0068d9d08b9121638c82ff0ea9119623281c5092e1212250c56315dd125e23282f713563bf445488d9034e00ea247c5750ace2742232c4650a720bdc5938efd06a6280c53a4465801a07dc23282f713562c9c77e83530cba07346c780b9048e10cc129446588ca14e40e5833913563be459381c706a6280c2a781d908fa123c242c5c50b921e6c69e8a1b090a27d2247c3e11ae911f610a88ab03490f862b983e110861bba232c2f7001a07dc22ec1ff027b085419c89ab0a6e3be459381c714920d4c05c8e7915de15ac09e81d686cf0054010838f1d09098e1a7874283c3254c08984648233000408c40bb817639ea08cc26302320d9c2e481e086cf06fc08641e18fba117208cc119021a078419d81bf038614d46098d1d149e305403683af06b60194606836688a3343c1bc4371843e3bf211dc531157a149411d8370827326dc09c442f86ee292a0f0c1190afe043419d84bf03c6) (ReplayFast.packedGroup 6 0x2520d9c0b908662ad427a409f80720734184809f00da005c0a3821b05d5027e01c83091dfa07340a98171013e0bac11281470046005c102409f841a02e420987f28073122432e833b111e0d4c0c88309000e070c66980b900722edc5548f551842328c54a868b013e09b4665403987fe001c669834f1666030c0d98ccb013e092446c8537172e0a641c48369181a190c6748c2119da176401c409f869e027c11f41b38186014c0c88007059601cc008826d0d2e32e432186410bda17643388c710b6a06cc61081a1191904de0368d8b12ad001e0f58001000e04dc3a58137000e1c4c17f8796826f000409b420190ba2e220a4c1610fa504f66c28a48826f05240e281370402052209bc149026e001c4d481cb135604f441289df093a1ef209bc149026e080600381cb0be904de09b820105ee3bf40e68353017210cc5718e468403001c50a80070bfd04de09b81eb8396052209bc137000e17d20cdc2af08c9053625b8be0826f001c0a4814d038a21dc09e88c1135604dc4e28081000e25c44d489df10ee072c4128a09093a0bc209bc90912e20a7c4d4887713be03ec4608137104a049424e8a090e762cec0bc8c3b04a2066a09ec1cb027905360038149038a21dc4fb89091352288c0a689df087e03ec24184570d3a1aa451289e9141105360038149038a21dc46089090396209407a814d079207ac4e2414d839607142b48535052e05320c3c1870f8507ae040800302c20e620c3c803024a2e2404d87870f6d057650183f88293001c45840f19c02143206ccd7d033902964f180fb10f5028e501899307e9027e19d835f03860d4c0f4408380ee005403d801f1e321ce410280a31881001e0008083000e01e404f8e090ec21c5405287a3164e13ec3a88f190e721f4406b80f301f21c843bc833b1a3d029605280bf8672310a052c0010ea21c540568015003e3c6439c820514e613dc3e8806d02ba2dba045c26f0d09001e04f800101060bdc00381c5014a2e242bf84b701163bf429b8d55039a02fa045c09f000e07140008083014a2e2409e803501e2022c15a810901b2061c07a888110f621f4535853d03f903c617b8083013e001c05280f3038a00045c48035027a12dc4d581cd02a605341e481eb1156085410d80f10faa22240ae8b6c81e30bdc04f8007014a03cc0e2800101062e2425b813d02a600d40e689ab029a07ac10682b5029203c20f5c2eb12a62dfc0a341498212000405c84330292153c535853b030e03d40fe887a830f20b40c2c0d70f6d053625b8305086a30dc0508de4821320ec07a87c2814b0bdc00381c51356027c05283391dfa14dc0e683fd0866153c129870508fa055c6958af71c090296003809f0106029401a81088117071425b8353000222244d588e3074e23ac1bd808a821300043e087d511c6042447b849d19dd042600088e30f8226ac46a81c5109224543ea813d11f6240448684911b2e134429e84710c39029600389ab013e020c052889d03e200d4078c9ab12f20714429895501b238e44ae40d9935625f409e8a6b040207f44ba40a585ee001c4d5809f010600d4084834306a602940a687310ca2192c30886610de607e40e281850a3e12e41d340a586860a7c4d580a50e62194432586110cc205ec0e2800101e205e406c88ba814b04f400080a4821307140a98109029a1cc432886530c2218840c280f106ee0604699819c829b07c445288b3119219246774109853e0714000813d014a1cc432886530c2218840788d97154e2832078caa710f502960f889dd114a22dc55588bb09f21aac221863281330d4c0e681e8806b26ac1c34007813e000404182f7000e00d4052833b13560d7c1a980f10a6e055c04982cd02120262078c001021203c2089ce8711c504266f7879b01f23cfa078c0011bde1e6c3ab8e1903e203c4706837f0226156c19340f1800237bc70c81f10eae14d450181090a9e171c29d8e490405029601a809f05ee029419c8efd0a6e0d4c6a9896502ad0296003809f010600d400089ab171237bc70c81f10212171c0a44035800e027c04182f7006a14bc052833b03860d7c0ec83530a9e280c37640a5800204945c480a50133276c04c40a593b600045c48125154604144d585970b46063461f80f11dfa02946a984e308961404384847e81e300045c489ab1bde37c470c8e5b03e205e408485c712f9029619c8597039e08bc56781ff042a2ef46c9844d028603c204cc181100d00d6003809f01060bdc05284e10f6600245b0833b0322168c0e189ab0a5e078c1af81d906d233840d583531a0e30cc139809903d200d41248684814b1ecc00081251712138404cc00918b9001e4d5814d013e020c17b8007013214d405283531406153c20e8b5a814b12f477e8b85074d02860b0817e8133001c0008099029237bc3ab8df11c32171c06b896c813314dc2a340078afe0cec25f81c306be0d4c05c8099182614d45018993000a0fe405083f3151a068455484d309b6001c2768a048133029419d835f0386026446c80bf9eda001204cc4450b2e15fc000823f1bde1d5c7068e191cb607c41d680bf000a26cc6cd818700da02643728225182e0b7c1b983c6817f14ec5aa40a583860cec1af835301720ffc00484e1091233845b188d9047e029444a8ccd18fa067c1668055191e02fc619415784ca))) (q (q (ReplayFast.packedGroup 6 0x2e7401680d1196e100c0fd877101a232dc05883cb07a605f465943238b962b0a161c0cb180d0a5e1e583cf1a5e32d2132cb9d005a034465b84031e9207ee0688cb719720e940678b9c83ef2c0401b8249049a32444708cac83630a7c0f8871d04522d4c36382f70cc23cc41af41a182ae0d7a054c1b1044e02a208ec4770fde215c07a88da8157054421840a5897e04740fd40578f3a02940fb89750a6e02ac02b8e471e6e286419184331319015e51580570342107c2a580f083431e7405281f712ea02ac19c898d16b608e406586b28157029429b81f712ea169477e821f152a099443d81a101560da2132c0a500023bf41d88265043e2a5403f8829121a0aec4a342659df20292119c23304c907de16183bd1432283405281f7052e168c46c89e307620fcc4a343bd838a07de50680a5052e14cc1d8894705421e7443d8179077a278c22081f71456163c59a86650cd219d431a84f712d60eac2468524877b029414b87d903ed0a5e1618a27052e278c51189ad06fa0ec44a38bed0d9e1b44317863f1d5a20a40df81cb10f6286424a87e6852f0ec418b80a50a6e0a5c49181f70afe109c2e64297814a14dc19c83b1128e35d425e857314560d1479b8a1903960a5c0008829026e243417c83af06b608aa15dc0f501b3036430140a583ee0fe41d889470002243414e8a2313ba0aec51383fd014a0ef21fec2bb144e000451188c50762251c486829d07fe27ec1fe8a0c87ff2c742e98bba87fb1654221859a85770aec4ba8001144627741d88947121a0a741fc887b141a05e41fe887b01ea072c41443fd9c2e0af215dc0011446277448683f9065e0ff44e3812b13c602941d88947039620a415d89ac87fb0cbc0008a2313ba0ec44a3890d053a0fe41fe857f096e078a1fec3cb13c602946e182bd1c02194c285862f15a90fe60e281f687e72c540df8828876328ac02b81c50762072c0fb43b1935625d4000890d10f6001c41480f5068e194c310819702f228321cec96515290b0e000890c84fb131420386f484f7000447142538f6204645c441c98b26162c4a7415b9cfa0d7a078c0010017073457b84f50b6e12ec005800d01e2107436683b081e3008430d400b801607b427a84bb0ffe2bdc078818102b607243b7885f137238c424689ca8393056c3ff8af701e2060400581ed09ea12ec1f981c904a60a242ab8e010a15094e4c782530da218fc15f82bd000e0a744994253984a278a0e4c6a30d4e184431f868c82b703c43ff8af7120223ac47b88e302b6110414486a30c22309448640f181e224220adc7ff09ea12ec1f940f18ffe002c0f684f509762bdc0c088771412277c22080fb08b21a9c31f82bf057a001c14e894280b303ec078400b95ee1ffc13d84f509760fe416187ff15ee06041c48cd7018e329c27a84bb04a6186c20e8d2f04fa00845ea8cf900b2014c62d80751712053c0e487410c520e740ad85db04d6002a1fcc1810712186c5ea8c5907e7072c5c442c395ee1ffc27a84bb04a60e9413ec4f509762bdc30d801b16a213d42d9861b00362bdc69787ff03020e242db826904fa14745cd8937138909f606781cb00d909ee27a84bb0ffe2bdc1c4818119fe32a467e8cd904a60e945e0821b122634bc6618c2d0b1a33ea129c8e31352260c42d898f133e26b407d827c810b0d8c1e883490bce021204cc0191e29020e4ed8c54806b020c01a83530612026405fc253039a24c204cc0831356026401a40838396000400f8015003a00840e28121017e08143a28a73071a00342bb827b0e1a020a01ac3091dfa00d2131c34f065e0aac161826287bf046c68743dd800e333c003892505f21fe20f2c1e5068d0ef671282bc8753110c268881a874f0d1416c4373933217144cb42e3802a0b8a180c65917760ef2178c84f112238ec49642eb8e56222a15ac5c511aa0d1446842998b8a19b44484275819638120dac0510601047e0048119023e06d44fc426f83860762136c1db0002081211fc5191e3a23bc1f9410b83e2042a11ac435097214d4252854e826707c43c0410b80022342083c445097a231c6928785124e2854079837700022414083813310e6042c0f68d43047d04ce0838001120a11143c283771a4a03cc50a84bd124e231c523882104da24fc17c813315fe1b42099c78d0052000448282750f1a2ef466482370265042e463878d097a1114493810700520004482878506ee34940798a150322048408586c70da2198431f826f117a0ce429c8235127e364c1d442359442098411382351e4625b211fc23f053109be0f8826f05330af414e893e8217111400089050f0a0ddc50a810b04eb346c45e410b888a041c3c6878506ee2854085813397d22872085c339097a111449380011a4a04cc090410780022414222878506ee349450a8107021620841368873127e180c3288611053207b40f8827511790a663c08a1884eb0ce4692810b10e6041c25e8445124e2b3c03682750b4a3c2464f896c84eb0ce46ba426d820a000448284450f0a0ddc69280f3142a12f449388c70f1a0484137826d117909be0f8823e84db2ef456f423f8f1a001c3808e4b143908be20083cd0461085632f873c823f06d408f420d87ba0f7a0f5c02b028e005c01280eb01ce0e3a0d9cf3d0f85027e1848efc807300e404f8353039a02e421981b30b66) (ReplayFast.packedGroup 6 0x4c65b840100ea00b42568221197a32446578273018e191c56381bb037232b465d8cb108362afa007c037189232cc01e8a7d196a0d8c0098cb7079a32e4229839f070219ec00786771b7e00b402a87ef12fe05ac1fa8c6301aa2adc07f8cbb0322106c0bb84e280ab32cc53e8cb5002632dc65c839f006e0f345368f1b1496058c4c040139a52004a01fcd25163a0bca009ccb9006e31240168cb308a604a40098c6302d634ec5548a4b180e1ebc6d381931909004e0948cb919662bcc57a82211922004c603803f14ce17ec19c86ea802700dc62480d500aa29f465a8363007a01d4080815f0025040653e8cb506c60f4401b8c4908a600f40b3838301aa00b40f7810102be181a0b3c67d02bf175c0b3412994fa032c5798af502fa070437684c10a6a06b41fd412794fa32d401b8c49005a00bc06280bd00be32cc2f2860908520f2c1e78939180d044620f8b5a81df03bc37680970e4e2742077c3ed0a6e29ea072cb9d01ca324401680cb086a152c6578cbd018609cc31485e30bae26741498c0704922be2072c03701960144219843501ca0e245ee86e91b9d03961f2843b096e0e22070c3cb079e0e2c0258c06817b3b146fb822e806f00dc0cf81271966038463180e5196e04441268dbd173a02f460380471a6d039620780e5024e067c0708c63006e0e545dd800102ca0492072c127033e00dc1b7879f02bd03860938cb3197200dc01680ef01c2321409480e5173a00cc0b78cb700c6176c6df8271032905be0728b9d01de03846428127196600b41068ec5080a176c65e8dbf0e4a11b448840e581de00dc09380e50f3e07da094c025024e32cc65c839f046103be0938cb31972067c01b80ef073e0e8c65b8b9d0082000409484b71776118c2238d2081df049c659819f006e032c5798af5034e32ec27884ef196e04440b78b9d017a083460384051cc60a5465e80ef042e09fc7a18279101d05be020816f03f7000409041a79522321465c819f006e13a4016846f04e2184c6a7860b0bc212a422781a7033e00dc01680cb15ea2b2c6038e6303f60a52126cbbb108507ee0778ef0834f069c5ce41f7833e069e0b781fa82bf00045ea4127824e057c6948cb682bf057c6038297017b00b465c83a51596179430485dd0bb202f401b84e9085210142008cbd196a07dc657415f9972067c0168a5f196e2b645ce80c5074a057c0cf8a5f196e032c14a8cb9006e13a406283a5034d08c66918cb6841b067c01b84e9005a04447628df7046107d61d18cb8834f0f2c1f183bd0851067e0e28036832b13c465d41678a9632bc65e82731339018e5ce802d00c5057e36286988223032c1e583d3052a301a01bc037196632e456c8b9d07461b2a01bc04f0d7a03cc016844f006e32dc65c816718c6069c56c8b9d018a057c1b2819f0fea045c08888df10b206a425486af0bf236fc2f0891115963c5c5208194835311b42378395083632ea0cfc15f06ca00dc65b8cb909d639c465d415f95b22e7401b8cb71972059c63181a7089e00b46598ec50bb636fc0af816308da067a0afc02d1d8a179430485e10bf212a4117846d02bd069e1d2812682cf32e401b8cb70196069c1cf83a519662e7422f846102ce04da0d3ccb9006e32dc6ab8cbb09d600b43fa811102ce06a45ce81a70a3106a665a8cbb1336369c76c41a7997200dc65b83a5005a11ec65d84eb02ca1fd20cfc911152232120b1c4eb1976106c26f415f8a3232d201bc0cb006e1bb2093cad9173900de6948036818332440168b9d195e02161288430806f231c3c284451a4100b60658af5029e00dc65b8cb9005a31b44ed840f18260bca016c00115ea00dc65b81a7173a058c65c815f1892210c0fa814f01be09340d48af31a5a098c0c8819f09e232ec64280c1180e00b405e8de1024e32cc0428cb5041a0eda131cbbb088a0f9c143424d80022f5a0cfc19f04c606320eac0010072052a0d3c037196e053c0bec0cb00da103c14840c181822e7465c816302be05f462440c1829e2aa201bc037029e2aa4060417d808e069c0008d5c818300dc0608c4915b6011c0d382cd173a05f40a780cb03aa34dc1df81ce82fb00dc5798af502fa0b3456d83ef07e235520eac163173905f60be8c48818305f45ce4037806e32cc0a780cb1b1600dc65981d50002301c060814f15e62bd45ce8225005a3a0402885dd0bb232e40b1815f1892210c0fa8d5d106e165c0c88ecf0dc907560a780cb1b162e74021c3a5197100de60380c1029e032c1e9804307422e74110806d1922006c6578251006e186c2f78cbd0bae09cc149404380862e746578c0706460f4c2f586870d32135401b8af1049209346488cbd195a076c4708285048232d428a81d48087301c132801b008632441e98caf006e17c43048af10c3632f2132c14f019601b20fdc001024905f60af8cb881970b0c0678b9d1972032c132826d196605f40578caf019e2e7465c81fb01a232dc5658b010bb617941248251049a197c3048c91195a1a4c51a8cbd0a2a148c5708cb484db05f465780cf173a07ec1d88b01049209441268c91195a014413643bd880232d21d8c0cb019e2e7465c8265829e058c0af8c4908f631ba0bec0cb01a232dc1e583cf07a632d420b8cb28197034465b8cbb019613ac65c40cb9976032c60380cf02fa099465a417d819e)) (q (ReplayFast.packedGroup 6 0x400e404d9ac2013203ec5a908c501361d782db00c9012e754833912a2050c0fd401d803a0482023c2ad0556010c023804b0672111429c8091036e0134134404b8036005419c8445124e16cc25f81b50b4e29b407182a8808f0abc15682a3164e00a40238b1d029a07140b040478aea0ce418485790b2e11142bf83e106bd010e02582ad055e011c021807d06da00a2021c043067215fc0f98461153507ce02585330af214945dd81f3151a29420f9c04700960abc29980010086168c44c8120808f010c023833903e5010e02580430af211140db85331a5e14942568a6c834f149c5ed852a828314cc2d188988087012c15682af067214cc021826700520d9402582ad067214cc02182670d05046e11d885e8087012c2bc80010086012c156868300960ab41578b1d0af2046c2998c11151a149208dc04b02360b5c1708efc823711145b440e7856e05f2044c5010a062c2c014404b82362c742cb84450282046c2d1874d0a021114536804b00a2039a025c105023614cc2cb8339088a15fc133837912560224025867f08d1046e2cb80010b461d342818501034e0ce4222857f188621841bc811b04fd069e0a1801d0b2e069a13fc5331886168c0b0898912a2048209cc12508c200042b08124803b009400b8023003a165c5f182c6819303245ba81390d2109e62158c150de20f7a138ca97153216e2084c109111106260c48d6a84db10f467542658eba38ca131c5070aae0a2212dc389071e012c51f424d8016153a11dc80311d626f463c895a84672b6406781b700d908c673b88e312aa31e44cf42298452072c32d422f823223a2114c5c50a21085e0008038842b0144372420d823224fa101c71d0f81029674f80a483ef1c7400081f1021507d63f485c50fd507be24e879a811f0d0404741c98fb20c4a0e0c53514c906ee2bf85cc81c3161407041b9861a117209dc30b05dd00c6018813a835b0a2c19841a98af60daa0d3cbbb115d04e609c8336833f096c4ed40f7893a03da0cac441167a2b420c9c8470f3505f63c4890482ef0ccc11941738d4a158c11d416f853e07c46d086510c96185c330871b0b7a3a9a0aac1550091059e19c8c6082c723c44b6415f861e21aa0aac00705f224fa063c0c71121051e19c8a9a827f020415d4129857e0af4003829d0fc1049e00381188223202408c410b8ef61f52080c9ab023103ae07588691b8903fe17a882c81df20744ea849d133d03ae3db885b093a219a072c7c10a7a2452070c58b0b22280206ac4f309de03c42a740cb90063c143db400b89de002a063c10b128501260008049121102a625c832f039a0d7c29a81c5086a0bb44c6404981960cbc06380010ea20bdc6f781cd038a0d7c1a8804909720c12024c14f000237bc05e805701960cbc0e2805f039a001c06380490152026c612808106f6018c367857f096e18ac0f18e110f820eb448040cb819600043a8852f01aa150c6f740d5829e032c02b852f000e0004468891511aa0d14150858f015202f46128c350d8e1c1c3308b351e46089c06a853b0a52153c1d584210ed1035648a85c309562402065c0070002234448a88d5068a0a8406387c11ce613ec16c853d00ad031e0a780c5018e0bdc0e28efd039a14dc6c78a6508f2044457b40c785ee3bf4000890906722454003822705060d5411c87c10a6e015c52e853d03da080a062c0011bdd030600388dc817b0f7447140a9800e23ac17c892c80c72e246b6405f80be0be417e80011091017e003884f05fe000441f405589820d0404980a91991010e00f807b002a01f410285330a5500fe013801b040900f627f853d005900de637814701d6119a016c22905420e9a009c5850391003e0078b9d002632cc0fa803d002632cc53e8cb5006e312401680cb197229b422987ef007e0f2c1e88c0700860f343768cb680870f2c0e0898f04ea003201fc03d005a00dc0098a6d189232cc65c84530fde003c0b9813f14fa32d401f8cbb06c62e7401783810cee181432f85e506922b2c6428d65180d00fe01e80131966003c5ce8037189200b423d847502e632e4233845307461fba01ec03f196e010c01e87b51975010e0098cb3001e07d45ce403d806e31240078b9d005e018c1b98a7d196a101c021803d072a00940098cb306c600b42ed865f07660d242688c85031213340e087fa808700fc65b803d072a006c0098cb314fa32d40658af315ea0f2c1e880ef180d00fe53e8cb5002632cc0078b9d005a0e8476280bd0bb613a432f84e10e7a055465d403d802632cc0078b9d14fa32d4016840f083632dc65d83a11d8a02f41b985db098e0852009c01308da23ba009c043007e00f40098cb714fa32d42568cbd08120d940078b9d005a32e41d28055197613ac4c087f5024e36340704055802632dc0078b9d19720e94021803f007a0d9453e8cb5006e00b4065847b08ea05cc3f681cf08aa0382021c00f173a004c65b80c5095a32f401b8c49005e00b41e58cb9074a017c2f2860915e232ba01fc013196e003c5ce804306e500f6274800f173a004c65b8a7d196a12b465e8409006e3124017802d10c632e2009c00f0196004c07286ec80272bd457980cb0026301c6dc840f006e0f2c01f8bcd001e0302009c3e9009603ba007ccb9001e0d94065804500da05ac63181a9006e312406a8a7d196a) (ReplayFast.packedGroup 6 0x1d3c1a182a10eb20c1c1af406780e201d431a896b0f05014603780730e8d012e0e28040808f00043a7404580020e42020c7a70b8e1e2a01bc5770892111c02383c1011e00a2015c02b1be2049c01b85c50b92286a01bc03702221e240f88c770b920a7414f820d1356058a01bc0010b8a0464003878903e218b437c8875002d00ae2e485c503220434003800102fa07c44d58163053e122a00bc0070b4215542a88b2c8017152c00580010006070c05a82190dda280c146823d1a45002e19d800100061694566810f0016005c1ad81c302e60bcc57785790ac60ca40d186ea802f152c005c10f0a5e2b34137854e8007053c024801100060cbc4d585a50016354c79680371826005c3748f010dc6051402881210055005e0a48396801702dc00589ab0322183c35280170712276c6748aed0302046412c400b81a2073c566840f0d01000e008832f06be0d442d28183029e012400885a513560cbc02081cd038a13a400585b30a6a14dc2a4809b0006011404c8ec3063a1b8a022c32f029e2c740a5802b00da04dc00c81a88007228c0928253071231346298c57000631443b3840507a610b2005c8010a9e0494129800b152e35e2020c1c50a5e20040928253152e09c4696824c8023003c0088041009610cc21a8439008a3bf455f8d8e809702d42978498808b0e1c0074041829e0124008800f0082168c0e780ad0072011409282010105011600e83868083053c0088049006e01040b88d9f0cfd0106024814f001e02dc0a38386806f04941298082802f088410d89db15521a42008c33b06be070c0e2800f0a5e168c024814f002202d40ec86d70a9e02dc55f86eb062214a2008c33b06be0d4c00785a30a5e30040e181c503221454024814f016e276c1b481e319a630840d581a30d12332c03d8abf007207a4577819b1b460222007c049029e010402280170596019c0e2833b06be00dc287802b19a62edc17082e505d2003c11280111996076c0eb403786760d7c02483af11b200dc609842b08d607840254067802e053c0248041008a019c0518037008a158469285b30a8d00de0a781eb006e00aa051c067029e01240208045002e053c33c81eb1495019e0a780490082011403380a3015203ac01588ff01de30f40bc897112aa257407b89788153012462a40a380923154253849f0f55019e0208049029e2e24206811d0f4a1ec42c284a70b421be4364871d03da0894455847d1cb21ea200bc14f00920104022801700ce15fc1298a9680cf02d40a780490082011401583af03aa05146bb844d01d21eea00bc14f0092010402283af038a02dc015833b06be071400b8537172e1b5c5ad82f30a9d01161d7804500ce0d6405181c5035602a405bc57f13b62cca054c13100ce0d641d78ed30dd614d429b8f4508d6067c57640a3813204943718e791826025c18e406786be3bf419d809902c20c74112820f016e0e5a022c3af00ce01141af817102a62abc2d580a30ac200e2051c01517b1019e2bf8125038a143c599404586b20ebc02280671da614dc18e801f0046077c0ee80390e9a20e2033c5b303561ac4092854f063219fa022c3af044a22ac17382df031601140d5855d064a0492022c22505be0b9c1ac83af1af201140928191038a143c6108ca319a604d4679404584160ebc0228445051d01162be82c108c5005e0a28023002e17b46b440418082053c06784ca8083053c024804104422aa454a82e3043602dc05882431b1601140c881c504f2276c3484045816e2aa417180a31e5a10cc5d08c0d16ea02a2020caa905c6086c110818f002e006c022804100ce02fc05b80a3019a152c20c8aa9008a2dd405e8359155201145ba8a95015206440e2861f01910336066835f02a61fcc63640cd85c602dc55480a306b22aa4691854f0b6629f45ba8d09015102fe1108aa9152a063c00c824500ce0b8c10d80bf058a0d4c05c40bf831e011400d8aa90442152c2a483b907862dd45ad80bd86be0cec054c00d0235017e36b86cc8093017c17c82fd0091017e02f80cd05fe015a02fc0cd05fe001c4a184f901c6071402f80f50152001c4a182f706be3bf419780c701f902a6066814f05ee038c0e2805f01ea0bfc05e8007128613e43ad813d0b4a0cbc1a880a9170202fc49980f7129502a617b81c5000e250c3ad80c701520bc45828aa6827b001c4a1891d02860ce409e4143800e1b5c6cf891d05ee07144a1815b157e070404b813d818e1f4207ec7d11239038e06682ff02aa001c64040cd829e030402440978a6e04f2023c0270a66140c023404d80f6069a023c237034d0076026801d0086236400383091eaa0eba021c04d000e000433c804306123cb41d74043809a007402380430b2e11142bf874d06c2157400e8043067211142348d630b660c2413a81a0809b011c528841b0afe2fcc1cb85a918450076026801d008e165c19c84450afe29b423185b30b52099c130889703ce2182026cbe7003b0ce4023801d008614dc130826915520134003807d86120eba026c597088a15fc3a681e70a0a006c12e817f1606025c0668db48097165c2bf82c90e99007629b801d008e012c3a680fd008e012c2cb857f112d012e00e804b088a01f2025c44517c62da200ec33904ce011c0218597000e11142bf81430096013c7a7804d04ba0e3401481e71992)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2d885ad02ca09c41fb8b32805f037c06480dd0b02012406080b501ce059406580eb005e0fdc5b28b2104e60172075cd291539039e01980b50b020124073805d01d309ac46140e781ce2c8206fc55f0aca11fc06f40ab84a202aa06fc0df16c2037c06480dd1b722d34073c3a30175037e2bf80df0902037c5998007023d037e06f81cb01822cca06fc1cb01d103262af857f0aca037c52b847f019203a206fc0e714ae29142d8857f0b5a16041fb8a3301be261c41c8a2f04d228f41288649017503a62bf848681cf295c1fb81651465037606e8a5701ba2d6405d85ad0a9e03741d084ad169503762d7855f0afe159427a80dd025a11fc24040dd81ba294c2d6854f0176038e2568b4881bb16bc27a857f01ae28dc1fb8a3302ca276a06bc3a5017503460df8e36819f071400640cd948a0e8c58c40b9817615fc05c8eb0819716c416940c983961202060c581017f01240608054809f013c35e40bd8a3215c43be40bb84b202ec08c80bb1a7a023c0e58e76817702f44d5827b019224944da858f133e0a7405f898f088202ec2ea864b0d3a3bcc42d81bf1cee1c3c0e289a48193096427c8056817f02f405f83330a6e169440086ca817f09644528925136a163c4cf800111c60a740f880bf136213ec064898305020ea41b980cb131e0ffc36540cb89f6110450f40c984b2229405f89b109f6000447181f1124a0a744da858f017a267c72985cf131e216c22080fb0db902fe12c800111c607c4492829d136a163c05e899f0a5e015c27c80bf1ca6263c2208a9e817f1b2c05e85a5065e249400088e3053a26d42c7899f1002072c4c781810226065205ec1310002001c36581cb0462071442d40bb87ba072c36540b989361e6a058c97103e22352057c5c901cd028e6f9825a8083357c06e40178146010400b8b2706123bf41a981cd017210cc26e80ad81e2391a00bc0070b8a010405781cb06120714056800d1c3a3084000800d03da17141758003002e209a057c309015a072c0e2800d000211ac18040ad838a1d1421a853515ee07340e084990e0a1b4c1af40418b92171402080a9917e00ac4584041814626ac02085c9000e171405485a10b0a286a054c5c9003a1e6c00380bb000206fc0be879317a201d2051c229000e160c2d040418b8a010400088d6808317142e481630082028c4b18493039607d2051c2b30b92058c4b980070146227c0f88977154e1b4431f82bf01e62c740e28854814700740e5895f093e07d2020c0070b8a16842c2897680630104018409b8082139a04cc0411b5901ce0398b32811f0004044c3090005021e55483af016e0da2041c37b025d01fe024807b8396015203aca1300ea072c74440758002207c509800306120464505407387ee2a5a038c2d701d2084a01cc001003a00e2037c001021501b6507887d12f23af44ff4067954628cc0ac8a7e80ab3cfc02a800100da019c0e280ff00de1f0c0658071171204940c38063015e02c404e834b0032313c62382410496312a038c00100aa019c0e284b700e601bc06580ff100601b44168825036613ec7108bff1e5e10ba037c067103a07143db806d00de14dc0384073878e009c012801b088e1ca2038c4b70afe06ec604888d03ea05e411689131bd101be412881d102211040e280011712019c4018055063620b2033c06d00aa20b4000810b00de0cec56f87c3104a173c033406f80da0154416800102161edc037807103ea1694197882509f601cc29c8d75102237a40b3807f0fc20a74418881d0b1e11042f9819c80e70154416882500de000408587c3036604a4328861103ed01c603887c30f6e209402a882d0002035c085407180de12e4000853900e2049418b87b7103a05e40398d550e762a0a039c88d150901c629c83390f6e01b4038406f8f6e01b402a882d0002042c5c4882500de07d406b87c3067214e4038cd75103a3d3c12a406f8002394c5c4406d80da07b4000810b00e21b1c36886610c7e01bc0fa8da105ee3bf40e283430f6e0cfc0bd406f80de01b419c80010b4a07145c08b8880e320940f680550e3a20b2037c055105a20940f6800102163894094406d80da07d43e1882500aa20b4000810b038a0612036c00100aa20b441284fb03da01b407981c51712394c40180cb085e03fc710406d8002042c4d587e1053a01546b087c3104a20b41938377110e200c1bd87f880cf06c40fa40559e7e1c542b4881d006a20c429785a30002042c3f0858f053a015c4018825000239dc61a843d088220446008051896e234a025c0f300a90116475884901022222020c04b008201c403980450232040400385c50ec62d7400087528097010402881ed1d9201042e283090006012c0e58716809701042e2804a80a30464022c0450081012e2e4878e808f00d43e040458b8a1e62020c795008a012c3d0804114621b8436f8655008e1cdc03680670ebe1ddc2d281ba808f0144023404b808e01ec39b806f00e60acc1c8804b065e1d7c3bf866703a21d243ca404b80f61cdc04185a300961c7c020807100ea01bc2dc84b70f061ad43bb408380de01cc2c0857f0e9e1ddc3ca80670c7a1d2203dc04b00821f643bb80670cd201b43af81c90eda1c7c038807500de1e0c4b586bf0c46290c3a782a5010e13dc0f6879506fe3882036c33900e201cc3bf831f0642) (ReplayFast.packedGroup 6 0x4640358573006200e40154037888e15dc299804d006d01ae0188029005601ac006804b023101ae0f6806b005600c40a081ed0062043400b86f90d9214341bb879f021a005c37c86c90a1215643268001015d01ae0008119002e1be436480678c9a019a025c0d9161e06fc01c404781b22362018c119017600ac00b86f90c9a00a4000803103da040476080831b422562018c3390a6e00341348309037e071404340298056046402382b3017601bc01485a50666012c06f8d61006201aa025c02b164600a603780470232005c37c86b70cc6193437b82cb079600ac01780a9009600a4048844309f613f42e2887f02f235ec51c817b096a133c0de8277069a0ed41e2866e8053011c08c80170df2193405486630056012c0178029003a033c2e2886c819f046402380170df2198c0bc817b068617140238119002e1be4326834701ea00ac00e88191df200aa014c119002e1be4326804701520d1c331802b0096174405d802f05f61f2407a85c5102600a44e940a980de02a408c80170df2172411a8162815317144bd406f8232005c37c804700de07b430c406f8b4600ac29c8339164e2a540858f4d07d6034a023c119002e1bf401583390a721cd4184800106be000c1a9806f1406071c2a7853b03b23b1c3e0402b8b8a02a408c80170df2001c00080cf005618b402340cf823226ac0548387119502a62e280a9005620ca054c119002e1be4364871d03da08d406740918b0e18da033c5fd040500a60e580670372019c05481bf005204ec0ff8069001a14fc048825e8053019c08280670f2200a40e382dd072502a62e485c50151036606c833b102d03662d1835b1ac2019204dc8b1038a040c04d8971144a21dc06c89df01f600bc0bc8441022203f42df833c8223044445840ff839602fa06cc02f02060acc07f80bf013625c443b805501ea0d1c32986210c9635fc4588a2502f2296432785bf1af627da04dc8b1013603fc02a80011212046c43b80f51182169419780df138a02044d580d91285046e06188b08227188c0ce411180fe072c412410b8a6a0262061c3350976037406185ce815b0cec06e409b8666169445880c30a6e13bc04d80ac8207000448440ff839622c207ec0fb14b103de29c84b9018103be0f882be809736841a381ed0095002e0058d4a81d7002c10a40e980161142073c00b06ad038e0058d1281bf002c10340dd8016078a068c00b0d8103360058b968197002c1b440c980163262061c00b1cbd03060058d548173002c60440b78016079a055c00b1a91026e0058d2c8133002c2dc409382f22962044c915053e25f2042c00b0d4901fe000804880eb031c4a1872d11a101ce47d80f510d501ae6f781930f25014e03381190176014c2538f0e80a708bc08c800100ce17d402985c5128a209c2c485a10df2193430181c510f1019e0e5822e80b3002c25e85390672394c77e81e30776040a029c0010232383a018c537012605dc260832d02b900be0178e5b038a00c2019c37b017500c601780310002396c0e5808900a900c60188033005e282472d886f13aa014c45d81f100b201761be80ba80a721bc07d893b00020ce429b807f1de6194432986110c5e098c4de847903821f7c5074033805e002c018800110de24ec50480331cb601fc25b81cb1cbe01d402a896901ea000c1a281e5044e087c0d240339cb622ec0f8893b053a000403a858f0066283c0e5805500923a82019c00b096e14bc604805712d213e43e88afb153d00c60008901005f171403a400b8062002c019802f0abe15fc2b281cb02d63a5424040338016030456c8072805f002c0178223166605ac060402f805e2d9459082731576002c1108ae90446086c5998afd0182356c03489ed0c8a267453b81d301a100be01780318446002a017c02f0182002c03580b50b62376c1af402f8a962cbc59984ad16560e7c05d400b805e02ec018803300a613c400540538b5a014a019c02f017600c42d6803300a7038c2a74033805e02ec018800b08220fdc1d180331a4e2a72019c02f0afe002c20889db0b0206fc5ea8396806300c400584f1005e02ec0198a4d0afe06bc027c37d0f3500ce017857f07ee013c5194031805e02ec2d6854f14a60e7c2568a4c805f295c005857f005e2c845a583890a820d9437d83cb14ee1a6c6f98abb154602ac574402f9642002c05d83a116b200bc23d8abb0a962d9413980330afe1604738805d029e05446f08066805f2ad4005c0b7010a02ec01780c901ba15fc207800b09d210d41c4803107463c742af857f0b02159423f83f702da2a746f083968063152c061805316ca09cc2058f1d08da0d6c59f81bd0b82136404d400b81ba3c7405b80dd019202e42a5802f01962d941398085081e0e5c1b6827d004a157c06180530afe16042b2847f043e2ba40b682db1bc22cfc55181bd0b82026401887bf0492002a065c0bb0abe15fc2b283a313b612041fb847f02d22a7205cc0b701ba16bc2d8857f0b5a0e241f4836507960d9c34d8df30146032c05c8a7701d22f92065cae907ee2a1a05bc0bb01ba16c42bf8b21019a0e241b28bcd15ba10d405180b8810b2d8459280bb019203742bf83a3169a0e241f48bcd079610d453c808515d500be06e80c901be00bc05b408583de021205bc57f0176032c05b843507122ccc1d18b2a8197)) (q (ReplayFast.packedGroup 6 0xdd400280fd00aa01240268053135600c435d800c809b01340b7800c8027001404d830900020154024801300c60266006803d00ae13e40378ee700ce00cc6818b1e80df07c459680ee80a3003427d851500020eb458b8711095e047421e805080c70034009809b0612000401e8e2f0096037c035806f005600bc1d68063018603ec58d8b0901b5018e717806306ea01141ec81130d2901be0008063001a00f42d1852f01c6015c1ba8045168a3462027c0331a8d00e615a806a8027071425c809b061213140008055009200bc00281c10a6a02e429d8057002600e41ba806b01be03ec0bc8345166a1c2c2e14039801a13e4009803d008e01ec328864b0c221754220804f00723464284837703e22eec069404f801a031c3e8806e807300f401c8099009e042a01cc039009f110c0278472813300f45cc8b1e812b0704668800c80f7011c15c406d80f60204041403d807a0714000806c80e700040728056807b072c0e2805500060c240068055013e000404c8033012a03cc58e8073000a042403f84b700ae00f468c80910a5e1b1c06f80b90cae205407d409f8396026c1ae812b0079026e0018054813338bc07a80fe812f13ec016830901bd00f6015800100aa01fc01e80f5011e00c414e8005001a3a84084403d8002015404a80f3163a01cc0028109011e00ac02b853d09fe037c01e80fb1ca638bc153802e812b01ac07a804c812303d41328030811b0a64067408b862a015203ec0ef165204ca032ce57010e131c04840639c5e00cc006405b8396015400283c9008a016c082806b00c616fc0278c3280b7001457b80450396360c02d4063800a018c210804b06ea10d4219843900d6003471780451ba200cc1ed86950c4606740cc80f300ca01b60e5820080cb043458e802f020a05e426880fb131a309a031c0051c7a1ffc02281cb00b70f240314017802e03ea02cc49d0175013e24880ba80070004001400f861206fc0078054808701bc0218082808f0a7c14e806e8087164c14e800d03e200ac27c8055017e04fc728861500a60dfc036803b8ca2192c30885d504da142a008c425017500165938005002203dc21a81c1008600ec046870501e1010e002801101ee071400480011dfa072c10081250446095a008c005001214dc08f838900223bf406a80c10446108a008c005039a14dc008854f0a76002408f8005038a003419c8b271492089c508848d0055004600281c5067214dc2198439157e2922002c0090a6e001402a89db0022064406c80cd023e0e240658cd70002000c05d8249152a30ac10e8211177e330402d808a80230004002800913b60ce410081250022316c1b280a2802302ec027800c800b14dc77c81c7012a3be419c81bf00122c9c29b80b3000a02640d68a03098500260008339164e14dc0238059000e010c03289ab00121384184809f00222cdc02a8d75038e025c6ce80bd0aa501960238059000e000419c8537096e2e0406e81cb00ca055c554807c80b3011c00083390a6e016425b8b8101ba072c02a800306b601960328923181a02845564059824e011c19c8537025a071c02b80591c8e001421080991aea21140d680971b3a026c11c86d6813700bc05d800d0056091c04d85c7059e029202cc12d062a071c09380470176003419c8b270a761b340ec802b0dae016404d80970b8e089c052837b142104b60938129800201541ad8002824f011c77e8315170a3bf418a83711aa60e72080cbef02c5026e729802b001a040401783ad09f614dc05d837b01361a3c36d83d51c3e146a04dc67316bd0036006809a811300340444075801a01d2039c00d00e502c600680b0808b00340224109801a042202ac00d00a9031e00680c6824300340af40e5801a0392031c00d00c5015e0068056820f0034083411f801a0602004c00d0011047600681f88237003478c4119801a3922088c00d0edd04360068750821700344b04105801a23ea081c00d1259040600689c081ff003442f40fd801a20ea07dc00d11a9037e00688d081a7003445940cf801a2332057c00d0e7102a6006893e814b00344e64091801a2802043c00d1441020e006895a80f7003444e406f801a2472036c00d12b901ae006891480cf00344484053801a214a026c00d1101012e0068888807300344354031801a213a015c757001a00043e0802b12f200bc0e2887d01fe3acc07a807a80571d5c006802b13ca0034017844100021f04018829d0396015403f8b13017500ae2d2802b06722e043ab40378c0603d470b4031801a252c1a7809f005700bc00680010f82232404d81f1005625e401b8da10ca618843258d7f00621d5c43e8a2d02f222e42df806d0962193c1044037800203fc3ab4031838a1d5a015c001001a00ac2e7887c805700340158a1d1356252c464800d0f820cbc2d281cb01be026c05f80551396242c719402b801a171c5164029801a015405f8c78801b00a400681cb11d100a6000800d0b8a209c001830900a5005e25c80b8801b049c0008119002e1be43648029006e00340f685090ab21934018802b00721f6405740398232005c37c86c9005200dc00681ed00cd00de08c80170df21b24018806b005200ac1a084bf006e012c2868377014a080c69880f31cda00e2025c02b006204640f6804a807300c408c80170df21b2428683771cc2) (ReplayFast.packedGroup 5 0x12f4025802b0a62039c6528039008e0adc3288611154e015a025cdef008e2d4a022c0c7001a02340f880b1068a01aa01ac01f0002328400b800d005b37bc0f88034803f000400f80238012003402a807f000e008c25f8031038a220c014c0ad1bde00ac0238ea08047015403f800d1b0637c401180f51bdd008e4418def009e018200fc00d1b1a007c5dd8a6d110a045c08a85b30b6e008c04e8df1110637bc03080330709008e6c68269038e0a5200fc00106ee363400681cb1be200244418def00c207c4168401d8046062200cc02b01be012c03580fb01ca00b200acc0316da035c1274007800200540118019088a01442d4801d097a12fc04e8597015602dc01784b70b6e1f3c0c68006802b014400e80150b52165c222801f007e03ac2d38062803f007c02884bf13561cea00fc051097a007425f83c9003d001e00688831be20114003401f80a212fc25b8df100a212dc014800d003e01160f88dee80530074441401f80a212f400e84bf005e12dc2db8883000f003400f8e07000e03ec0368bfb00520c2c02a402981ea01346be80ee803f001c0bc8bf118fe01141858028802b014425e802f097e16dc00e8079003e005403b8b71040a02bc3b2811102363274391405180a23634031405194d222145f98138809301fc01bc1bf00a900c60e28085038a183c00081bf017e015400281c5021e00dc006852f0062031402b804906fe0182024c0f900f900f6222892707ad00de0e28035800a220a018c0c90f35004e0e5800b80aa023c0178013006a002c00b802b038a00c4000800500aa012401e803700f6194c310804d9b2e01b40ce4037807a014c1a1803d163e00dc32881750c2e0cac113800d09f63a8c58b85bd0149004e01a8017038a00c4000800500260154024803d025200bc047805b0ca2192c32986170cae1884028832f06be06740cb804d02ea0a7416a8329024201c47724053801a040c063805280b7180c06382be80a300d400b81c50062000402a8049007a0144049808280a300d4005801700560714000800500aa012401e83ad00060034184851b13ae01ec08c864b0b7635fc028403580b6005e005802b000a01540008035009601ac001853500e6003404b8016806b001402a81c5001600ac0e68001009200f40318035163e194430b84b90a6a10d4247809480c7023c02a40358002015c01e80748017168c00580350002001402a80490132016e0e280130002016a026c0670102040a018c00500020154024803d01fa0dd401880ff009a00ac00681f100a700cc725404d80020dd40248035013100c6018802b0b46002e29884b900aa002c00140318002))) (q (q (ReplayFast.packedGroup 4 0x33c2003c005000e002c0e58007802e000400a800d000e0074011801f1081008e00380150002005c00e80b5062a363401f800d007a00d42d981710842153c0e3805e803b3634729832f08d629b400e831c802f026c10f80158046000400681cb005a008c18a8015004636340028a6703960004006802900d237bc03088831be200cc3618384802b005c2108023039600146c68001000e08946868029079200544414029801a001c4208e53003f007c69240238016000400280bf002e003400384450136008c0308e53000a0d741ad8c13046600a4022822a8047004401180a88053304c1198302804700cc008817d04ca1c0a00bc001002e00a40118d8d001a00240e58035910601840168df100660b42014c4bd00520f9c4424029897a001c22280b9006a02fc01c83771776358c07984bd001a001421b8def005a220c0238ea1192600a4037802b0d7237c473185570d5a00bc1d5829b020100e605f8055097a003405c8007000a10d44418def005202446a34035897a0034003884114d2007e1bb80f3000a072c4418def005a346c0238e02802f003400f84bd0002005c05f884114d20ddc07981cb020e37bc01685c70a6a02e428680891c05005e00b81cb0002003418a802d1941005e00f8001001a001c01a8017005a005c0068e5315ce) (ReplayFast.packedGroup 3 0x2409140058006231c0058447148e29f4280801b004e168c00080070b320344053809d1dde00bc000800d0006001c03284e1005a0014602400b94fa140400d80250042009c2d180010006001c00582170b3203a41588031014e0524777802f001a122403284e1005a32aa001c0130f36005c001801501f200da00bc001002637ba00ac00100263d1c001c015005e00040098def0f36000c17b80411d26016404540158612000a002c8831be202040304003800601540df8017002a072c006805d000200143b980ed11ea37c200bc1cb0f35005600180550396000c02a800d00ba06fc0008e35000237bc0168df11c02)) (q (ReplayFast.packedGroup 2 0x44018800f037e012400c81f10086011c01d8da08023000402b80050026000c006800701c200ac01680110a7a00340fe80568023004c043800b0026018400680030012000400880348017000c00384bd0a6a08fa002c003000e0e642808003088e001c0028463073616cc76f40058026000c53e80051356) (ReplayFast.packedGroup 0 0x180130012220c002800b0002000c004800700ae038401584ff001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26517 : (runProg 6 (evenMask 217) (s26517,get4 s26517 0) p26517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h99 h108 h109 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s26517 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4855,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R (R Z5816 u124 124) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),Z6954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3413⟩,⟨⟨Z267,(R (R Z5056 u124 124) u127 127),Z267,Z267⟩,⟨(R u71 Z1167 71),Z6104,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z7314,Z2243,Z2243⟩,Z3658⟩,⟨⟨Z464,(R (R Z5395 u109 109) u124 124),Z464,Z464⟩,⟨(R (R Z1415 u20 20) u32 32),Z6440,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u121 Z2550 121),(R Z7837 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩,⟨⟨Z623,(R Z5656 u100 100),Z623,Z623⟩,⟨Z1734,Z6743,Z1734,Z1734⟩,(R u126 (R u121 Z2998 121) 126),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4887 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5852 u124 124) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2030,(R Z6997 u108 108),Z2030,Z2030⟩,Z3456⟩,⟨⟨(R u7 Z305 7),(R Z5248 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),Z6152,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z7526,Z2259,Z2259⟩,Z3710⟩,⟨⟨Z487,(R Z5444 u100 100),Z487,Z487⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6518 u88 88) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2758,(R Z4116 u124 124)⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1831,Z6813,Z1831,Z1831⟩,(R (R Z3095 u52 52) u58 58),(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4940 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z5980,Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z7083,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3545⟩,⟨⟨(R u7 Z338 7),(R (R Z5301 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,Z6240,Z1322,Z1322⟩,⟨(R u126 Z2394 126),(R Z7608 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩,⟨⟨Z529,(R Z5493 u127 127),Z529,Z529⟩,⟨(R u126 Z1546 126),(R Z6588 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2849 u56 56),Z4271⟩,⟨⟨(R u80 Z797 80),(R Z5736 u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1919 u109 109),Z6860,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3231,Z4780⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5015 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1124 u88 88),Z6032,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2180,Z7212,Z2180,Z2180⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5357 u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z6364,Z1379,Z1379⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7727 u88 88) u108 108),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3809⟩,⟨⟨Z562,(R Z5557 u124 124),Z562,Z562⟩,⟨Z1659,(R Z6690 u108 108),Z1659,Z1659⟩,(R u121 Z2950 121),(R Z4416 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5778 u114 114) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z6896,Z1954,Z1954⟩,Z3355,(R Z4811 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5826 u109 109) u114 114) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422⟩,⟨⟨Z285,(R Z5206 u124 124),Z285,Z285⟩,⟨(R u71 Z1174 71),Z6116,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z7345 u88 88),Z2247,Z2247⟩,Z3666⟩,⟨⟨Z472,(R (R Z5406 u114 114) u124 124),Z472,Z472⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6460,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3881⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5665 u100 100),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6754,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z3022 57),Z4659⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4896 u115 115) u124 124),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,(R (R Z5865 u115 115) u127 127),Z1032,Z1032⟩,⟨Z2052,Z7011,Z2052,Z2052⟩,Z3500⟩,⟨⟨(R u7 Z315 7),Z5258,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),Z6172,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,Z7543,Z2264,Z2264⟩,Z3716⟩,⟨⟨Z491,Z5457,Z491,Z491⟩,⟨Z1496,(R Z6532 u88 88),Z1496,Z1496⟩,Z2769,Z4215⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6824,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R u126 Z3198 126),Z4734⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4950 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5992,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z7097,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3551⟩,⟨⟨(R u71 Z361 71),(R Z5308 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,Z6256,Z1340,Z1340⟩,⟨Z2404,Z7647,Z2404,Z2404⟩,Z3776⟩,⟨⟨(R Z543 u67 67),(R (R Z5502 u115 115) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1574 u32 32),Z6610,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4291 u114 114)⟩,⟨⟨(R u80 Z802 80),(R (R Z5746 u115 115) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1923 u109 109),(R Z6878 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u64 (R u62 Z3276 62) 64),Z4789⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5020 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1128 u88 88),Z6052,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2187,(R Z7240 u88 88),Z2187,Z2187⟩,Z3595⟩,⟨⟨(R u65 Z427 65),(R Z5367 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z6386 u108 108),Z1386,Z1386⟩,⟨Z2454,(R Z7744 u108 108),Z2454,Z2454⟩,Z3833⟩,⟨⟨Z575,(R (R Z5564 u109 109) u124 124),Z575,Z575⟩,⟨(R u65 Z1694 65),Z6708,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2954 121),(R Z4531 u114 114)⟩,⟨⟨(R u65 Z856 65),(R (R Z5788 u124 124) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,Z6909,Z1963,Z1963⟩,Z3373,(R Z4824 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4866 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R (R Z5834 u109 109) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2012 71),(R Z6978 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3428⟩,⟨⟨Z292,(R Z5220 u124 124),Z292,Z292⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z6124,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2251,Z7491,Z2251,Z2251⟩,Z3675⟩,⟨⟨Z479,(R Z5413 u124 124),Z479,Z479⟩,⟨(R u96 Z1432 96),Z6484,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2635 u52 52),Z4012⟩,⟨⟨Z652,(R (R Z5671 u100 100) u127 127),Z652,Z652⟩,⟨(R (R Z1764 u100 100) u114 114),Z6767,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z3032 57),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4903 u124 124) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5956,Z1049,Z1049⟩,⟨(R u120 Z2059 120),Z7026,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3506⟩,⟨⟨(R u71 Z322 71),Z5270,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1282,(R Z6192 u88 88),Z1282,Z1282⟩,⟨(R (R Z2318 u46 46) u61 61),Z7588,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3729⟩,⟨⟨Z503,Z5466,Z503,Z503⟩,⟨(R u126 Z1533 126),Z6552,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2806 126),(R Z4236 u115 115)⟩,⟨⟨Z703,(R (R Z5703 u100 100) u124 124),Z703,Z703⟩,⟨Z1888,(R Z6834 u88 88),Z1888,Z1888⟩,(R u126 Z3206 126),(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4965 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6008,Z1088,Z1088⟩,⟨Z2138,Z7129,Z2138,Z2138⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5325 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1349,Z6276,Z1349,Z1349⟩,⟨Z2413,(R Z7692 u88 88),Z2413,Z2413⟩,Z3783⟩,⟨⟨Z548,(R Z5521 u100 100),Z548,Z548⟩,⟨(R u96 Z1581 96),Z6656,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2939 57),(R Z4308 u124 124)⟩,⟨⟨Z811,(R Z5759 u124 124),Z811,Z811⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,Z3322,(R Z4794 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5037 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z6068,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u35 35),(R Z7253 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3610⟩,⟨⟨Z436,(R Z5376 u114 114),Z436,Z436⟩,⟨Z1391,(R Z6408 u88 88),Z1391,Z1391⟩,⟨(R u80 Z2489 80),Z7762,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3840⟩,⟨⟨(R u80 Z589 80),(R (R Z5575 u114 114) u124 124),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6720 u88 88),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2958 121),Z4563⟩,⟨⟨Z882,(R Z5796 u114 114),Z882,Z882⟩,⟨Z1969,Z6918,Z1969,Z1969⟩,Z3380,(R Z4840 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4875 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5845 u115 115) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2019 71),(R Z6989 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3446⟩,⟨⟨Z296,(R Z5227 u109 109),Z296,Z296⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6132,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2255,(R Z7508 u108 108),Z2255,Z2255⟩,Z3691⟩,⟨⟨Z483,Z5424,Z483,Z483⟩,⟨Z1461,(R Z6502 u88 88),Z1461,Z1461⟩,Z2738,(R Z4048 u127 127)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5679 u100 100) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115),(R Z6795 u88 88),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u115 115)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4691 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4933,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,Z5964,Z1058,Z1058⟩,⟨(R u120 Z2076 120),(R Z7049 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3527⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5288 u109 109),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6216,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2388 126),(R Z7593 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3737⟩,⟨⟨Z518,(R Z5484 u109 109),Z518,Z518⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6568,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u126 Z2818 126),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z5715 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,(R Z6852 u108 108),Z1897,Z1897⟩,(R (R u126 Z3210 126) u128 128),(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4995 u100 100),Z141,Z141⟩,⟨Z1112,(R Z6016 u108 108),Z1112,Z1112⟩,⟨(R (R Z2161 u46 46) u58 58),Z7147,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3574⟩,⟨⟨(R u1 Z398 1),(R Z5352 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z6352,Z1372,Z1372⟩,⟨Z2426,(R Z7709 u88 88),Z2426,Z2426⟩,Z3803⟩,⟨⟨Z555,Z5532,Z555,Z555⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z6674 u108 108),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R u57 Z2946 57),(R Z4363 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5768 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6891,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3328,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5046 u114 114) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6090,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2232 99),Z7278,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3633⟩,⟨⟨Z456,(R Z5381 u127 127),Z456,Z456⟩,⟨Z1397,Z6428,Z1397,Z1397⟩,⟨(R u57 Z2509 57),(R Z7804 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨Z609,(R Z5582 u124 124),Z609,Z609⟩,⟨Z1723,(R Z6727 u108 108),Z1723,Z1723⟩,(R u121 Z2962 121),(R Z4584 u124 124)⟩,⟨⟨(R u84 Z892 84),(R (R Z5806 u114 114) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1974,Z6929,Z1974,Z1974⟩,Z3386,(R (R Z4847 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4857 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R (R Z5817 u109 109) u114 114),Z907,Z907⟩,⟨(R u7 Z1986 7),(R Z6955 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3415⟩,⟨⟨Z268,Z5198,Z268,Z268⟩,⟨(R u71 Z1169 71),Z6106,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R Z7316 u108 108),Z2244,Z2244⟩,Z3661⟩,⟨⟨Z466,(R (R Z5396 u109 109) u127 127),Z466,Z466⟩,⟨(R (R Z1416 u20 20) u32 32),Z6448,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u121 Z2551 121),(R Z7839 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩,⟨⟨Z624,(R (R Z5661 u100 100) u124 124),Z624,Z624⟩,⟨Z1737,(R Z6744 u108 108),Z1737,Z1737⟩,(R u57 Z3019 57),(R (R Z4643 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4888 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2031,Z6998,Z2031,Z2031⟩,Z3458⟩,⟨⟨(R u7 Z308 7),(R Z5251 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),(R Z6154 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2260,(R Z7527 u108 108),Z2260,Z2260⟩,Z3712⟩,⟨⟨Z488,(R Z5447 u100 100),Z488,Z488⟩,⟨Z1485,(R (R Z6520 u88 88) u108 108),Z1485,Z1485⟩,Z2761,(R Z4120 u127 127)⟩,⟨⟨(R u80 Z682 80),(R (R Z5687 u100 100) u114 114),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1833,(R Z6814 u108 108),Z1833,Z1833⟩,(R u126 (R u121 Z3155 121) 126),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4946 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,Z5984,Z1073,Z1073⟩,⟨(R u57 Z2095 57),(R Z7084 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3546⟩,⟨⟨(R u7 Z340 7),(R (R Z5302 u114 114) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1336,Z6244,Z1336,Z1336⟩,⟨(R Z2396 u109 109),Z7609,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3756⟩,⟨⟨Z535,(R (R Z5497 u114 114) u124 124),Z535,Z535⟩,⟨Z1553,Z6592,Z1553,Z1553⟩,(R u120 Z2854 120),Z4275⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5737 u127 127),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1920,Z6869,Z1920,Z1920⟩,(R Z3237 u61 61),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5016 u115 115),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1125 u88 88),Z6036,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2183 u108 108),Z7217,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R (R Z5361 u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z6368,Z1381,Z1381⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7736,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3818⟩,⟨⟨Z566,(R Z5558 u127 127),Z566,Z566⟩,⟨(R u1 Z1666 1),(R Z6692 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2951 121),(R Z4419 u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5781 u115 115) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6897 u108 108),Z1957,Z1957⟩,Z3357,(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4862 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1997 7),Z6974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3424⟩,⟨⟨Z287,(R Z5207 u127 127),Z287,Z287⟩,⟨(R u71 Z1175 71),Z6118,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z7357,Z2248,Z2248⟩,Z3670⟩,⟨⟨Z473,(R (R Z5407 u114 114) u127 127),Z473,Z473⟩,⟨(R u96 Z1426 96),Z6472,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R Z2585 u54 54) u58 58),Z3882⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5666 u100 100) u114 114),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1760 u100 100),Z6756,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3029 57),(R Z4667 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4897 u115 115) u127 127),Z35,Z35⟩,⟨Z1038,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1038,Z1038⟩,⟨(R Z2053 u56 56),(R Z7012 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3501⟩,⟨⟨(R u7 Z317 7),Z5264,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z6180,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,(R Z7561 u108 108),Z2308,Z2308⟩,Z3718⟩,⟨⟨Z492,Z5460,Z492,Z492⟩,⟨Z1497,Z6538,Z1497,Z1497⟩,Z2770,(R Z4221 u109 109)⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1871,(R Z6825 u108 108),Z1871,Z1871⟩,(R u126 Z3199 126),Z4735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4951 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5996,Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z7112,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3563⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5309 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,Z6260,Z1341,Z1341⟩,⟨Z2405,(R Z7648 u108 108),Z2405,Z2405⟩,Z3778⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5504 u124 124),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1577 u32 32),(R Z6614 u108 108),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4292 u114 114)⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z5748 u124 124),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1924,(R Z6880 u108 108),Z1924,Z1924⟩,Z3318,Z4790⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5027 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,Z6056,Z1129,Z1129⟩,⟨(R Z2188 u108 108),(R (R Z7244 u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3596⟩,⟨⟨(R u65 Z428 65),(R Z5371 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z6390,Z1388,Z1388⟩,⟨Z2459,Z7754,Z2459,Z2459⟩,Z3835⟩,⟨⟨(R u80 Z577 80),(R (R Z5565 u109 109) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),Z4539⟩,⟨⟨Z859,(R (R Z5790 u109 109) u114 114),Z859,Z859⟩,⟨Z1965,Z6911,Z1965,Z1965⟩,Z3375,(R Z4825 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4867 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),(R Z6982 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3430⟩,⟨⟨Z293,(R Z5221 u127 127),Z293,Z293⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6126 u88 88),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2252,Z7498,Z2252,Z2252⟩,Z3677⟩,⟨⟨Z480,(R Z5414 u127 127),Z480,Z480⟩,⟨(R u84 Z1434 84),Z6492,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2637 u35 35) u52 52),(R Z4028 u114 114)⟩,⟨⟨Z657,(R (R Z5672 u100 100) u109 109),Z657,Z657⟩,⟨(R u99 Z1802 99),Z6774,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u57 Z3033 57),(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4921,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5958,Z1051,Z1051⟩,⟨(R u120 Z2064 120),(R Z7031 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3517⟩,⟨⟨(R u71 Z325 71),(R Z5275 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z6196,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z7589,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3732⟩,⟨⟨Z514,(R Z5471 u124 124),Z514,Z514⟩,⟨(R u126 Z1535 126),(R Z6554 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2807 126),Z4239⟩,⟨⟨(R u7 Z716 7),(R (R Z5704 u100 100) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R (R Z6835 u88 88) u108 108),Z1893,Z1893⟩,(R u126 Z3207 126),(R Z4746 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6010,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z7132,Z2151,Z2151⟩,Z3569⟩,⟨⟨Z387,(R Z5326 u127 127),Z387,Z387⟩,⟨Z1358,(R Z6280 u108 108),Z1358,Z1358⟩,⟨Z2415,(R (R Z7693 u88 88) u108 108),Z2415,Z2415⟩,Z3784⟩,⟨⟨Z549,(R (R Z5524 u100 100) u109 109),Z549,Z549⟩,⟨(R u96 Z1584 96),(R Z6660 u108 108),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z2940 57),(R Z4311 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5760 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z6888,Z1937,Z1937⟩,Z3324,Z4795⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5040 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z6080,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7266,Z2212,Z2212⟩,Z3613⟩,⟨⟨Z440,(R Z5377 u115 115),Z440,Z440⟩,⟨Z1392,Z6410,Z1392,Z1392⟩,⟨(R u80 Z2495 80),(R Z7765 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3841⟩,⟨⟨(R Z596 u108 108),(R (R Z5576 u114 114) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),Z6723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2959 121),(R Z4567 u114 114)⟩,⟨⟨Z884,(R Z5800 u124 124),Z884,Z884⟩,⟨Z1971,Z6920,Z1971,Z1971⟩,Z3382,(R (R Z4841 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4879 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5846 u115 115) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6993,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3447⟩,⟨⟨Z297,Z5231,Z297,Z297⟩,⟨Z1235,Z6136,Z1235,Z1235⟩,⟨Z2256,(R Z7516 u88 88),Z2256,Z2256⟩,Z3696⟩,⟨⟨Z484,Z5427,Z484,Z484⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6504 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2740 u54 54) u61 61),Z4060⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5680 u100 100) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115),Z6798,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u115 115)⟩,(R u64 Z3077 64),(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4935 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z5968,Z1064,Z1064⟩,⟨(R Z2078 u100 100),(R Z7057 u88 88),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3531⟩,⟨⟨Z334,(R (R Z5290 u109 109) u124 124),Z334,Z334⟩,⟨(R Z1312 u58 58),(R Z6218 u108 108),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2390 126),Z7594,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3738⟩,⟨⟨Z519,(R (R Z5486 u109 109) u124 124),Z519,Z519⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6580,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,Z2825,(R Z4249 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5723 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,Z6857,Z1898,Z1898⟩,(R u64 Z3219 64),Z4768⟩⟩,⟨⟨⟨Z156,(R (R Z5000 u100 100) u124 124),Z156,Z156⟩,⟨Z1119,Z6020,Z1119,Z1119⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7148 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3581⟩,⟨⟨(R u1 Z404 1),(R Z5353 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,Z6356,Z1373,Z1373⟩,⟨Z2427,(R Z7718 u88 88),Z2427,Z2427⟩,Z3805⟩,⟨⟨Z556,(R Z5540 u124 124),Z556,Z556⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6676 u108 108),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u57 Z2947 57),(R Z4364 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5772 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6892,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3351,Z4802⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5049 u115 115) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z6092,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2233 99),(R Z7283 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3637⟩,⟨⟨Z459,(R Z5388 u124 124),Z459,Z459⟩,⟨Z1398,Z6432,Z1398,Z1398⟩,⟨(R u57 Z2512 57),Z7805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨Z615,(R Z5583 u127 127),Z615,Z615⟩,⟨Z1724,Z6728,Z1724,Z1724⟩,(R u121 Z2963 121),Z4607⟩,⟨⟨Z895,(R (R Z5809 u115 115) u124 124),Z895,Z895⟩,⟨Z1975,Z6949,Z1975,Z1975⟩,Z3388,(R (R Z4848 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4858 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z915 u114 114),(R (R Z5821 u109 109) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1987 7),Z6956,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3417⟩,⟨⟨Z269,(R Z5203 u115 115),Z269,Z269⟩,⟨(R u71 Z1171 71),Z6108,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z7322,Z2245,Z2245⟩,Z3663⟩,⟨⟨Z469,(R Z5401 u124 124),Z469,Z469⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z6452 u88 88),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7843 u108 108),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3875⟩,⟨⟨Z625,(R (R Z5662 u100 100) u127 127),Z625,Z625⟩,⟨Z1743,Z6752,Z1743,Z1743⟩,(R u57 Z3020 57),(R (R Z4645 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4892 u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z5862 u114 114) u124 124) u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2041,Z7003,Z2041,Z2041⟩,Z3488⟩,⟨⟨(R u7 Z311 7),(R (R Z5256 u100 100) u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1268 121),Z6160,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,Z7534,Z2261,Z2261⟩,Z3713⟩,⟨⟨Z489,(R (R Z5452 u100 100) u124 124),Z489,Z489⟩,⟨Z1487,(R Z6522 u88 88),Z1487,Z1487⟩,Z2766,Z4197⟩,⟨⟨Z683,(R (R Z5691 u100 100) u124 124),Z683,Z683⟩,⟨Z1836,(R Z6818 u88 88),Z1836,Z1836⟩,(R u126 (R u121 Z3157 121) 126),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4947 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R Z5986 u88 88),Z1074,Z1074⟩,⟨(R u121 Z2112 121),Z7085,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3547⟩,⟨⟨(R u7 Z341 7),(R (R Z5305 u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1337,Z6248,Z1337,Z1337⟩,⟨Z2401,(R Z7623 u108 108),Z2401,Z2401⟩,Z3763⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5498 u114 114) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1566,Z6600,Z1566,Z1566⟩,(R u120 Z2855 120),Z4276⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z5741 u114 114) u124 124),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1921 u109 109),(R Z6870 u108 108),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5017,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1126 u88 88),Z6040,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2185 u108 108),(R Z7223 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3593⟩,⟨⟨(R u65 Z422 65),(R (R Z5362 u100 100) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6380,Z1384,Z1384⟩,⟨(R (R Z2452 u79 79) u127 127),Z7742,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3823⟩,⟨⟨(R u80 Z573 80),(R (R Z5561 u109 109) u115 115),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6698 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u121 Z2952 121),(R Z4420 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5784 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1961,Z6898,Z1961,Z1961⟩,Z3359,(R Z4818 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4863 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2007 71),Z6976,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3425⟩,⟨⟨Z289,(R Z5214 u109 109),Z289,Z289⟩,⟨(R Z1177 u88 88),Z6120,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,(R Z7358 u108 108),Z2249,Z2249⟩,Z3671⟩,⟨⟨Z476,(R (R Z5410 u115 115) u124 124),Z476,Z476⟩,⟨(R u84 Z1428 84),Z6476,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3976⟩,⟨⟨(R Z650 u109 109),(R Z5668 u100 100),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6759,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z3030 57),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4899 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5871 u124 124) u127 127),Z1044,Z1044⟩,⟨(R Z2054 u56 56),Z7013,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3503⟩,⟨⟨(R u71 Z318 71),(R Z5266 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z6184,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z7568,Z2310,Z2310⟩,Z3722⟩,⟨⟨Z493,(R Z5462 u124 124),Z493,Z493⟩,⟨Z1498,Z6548,Z1498,Z1498⟩,Z2771,(R Z4224 u109 109)⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1879,(R Z6829 u88 88),Z1879,Z1879⟩,(R u126 Z3204 126),(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4959,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5998,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7118 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3564⟩,⟨⟨(R u71 Z364 71),(R (R Z5312 u124 124) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1346,Z6264,Z1346,Z1346⟩,⟨Z2407,(R Z7682 u108 108),Z2407,Z2407⟩,Z3780⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5505 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1578 u32 32),Z6618,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u120 (R u116 Z2916 116) 120),Z4299⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5752 u124 124) u127 127),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1925,Z6884,Z1925,Z1925⟩,Z3319,Z4792⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5028 u127 127),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1132 7),(R Z6060 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z7249,Z2189,Z2189⟩,Z3606⟩,⟨⟨(R u65 Z430 65),(R Z5372 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z6400,Z1389,Z1389⟩,⟨(R u64 Z2462 64),(R Z7755 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3837⟩,⟨⟨(R u80 Z578 80),(R Z5570 u124 124),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6717,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2956 121),(R Z4547 u124 124)⟩,⟨⟨Z864,(R Z5792 u109 109),Z864,Z864⟩,⟨Z1966,Z6912,Z1966,Z1966⟩,Z3376,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4869,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5841 u114 114) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6987 u88 88),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3441⟩,⟨⟨Z294,(R Z5223 u100 100),Z294,Z294⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6128 u88 88),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2253,Z7506,Z2253,Z2253⟩,Z3679⟩,⟨⟨Z481,(R (R Z5417 u124 124) u127 127),Z481,Z481⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6496 u88 88),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,Z2719,(R Z4044 u124 124)⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5673 u100 100),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z6775 u108 108),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,(R u57 Z3034 57),(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5960,Z1054,Z1054⟩,⟨(R u120 Z2070 120),Z7043,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3519⟩,⟨⟨(R u71 Z326 71),(R Z5276 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1302,Z6200,Z1302,Z1302⟩,⟨(R (R Z2320 u46 46) u61 61),Z7591,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z515,(R Z5472 u127 127),Z515,Z515⟩,⟨(R u126 Z1536 126),(R Z6556 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 (R u120 Z2812 120) 126),Z4240⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,Z6843,Z1894,Z1894⟩,(R u126 Z3208 126),Z4747⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6012,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7133 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R Z5338 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,Z6284,Z1364,Z1364⟩,⟨Z2417,(R Z7707 u88 88),Z2417,Z2417⟩,Z3786⟩,⟨⟨Z550,(R (R Z5530 u100 100) u124 124),Z550,Z550⟩,⟨(R (R Z1605 u79 79) u127 127),Z6664,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u57 Z2941 57),(R Z4312 u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5766 u109 109) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6889,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3325,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6084,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2226 99),Z7267,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3620⟩,⟨⟨Z452,Z5378,Z452,Z452⟩,⟨Z1393,Z6412,Z1393,Z1393⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7772 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3854⟩,⟨⟨Z599,(R (R Z5579 u115 115) u124 124),Z599,Z599⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2960 121),Z4575⟩,⟨⟨(R Z885 u20 20),(R Z5801 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1972,(R Z6921 u88 88),Z1972,Z1972⟩,Z3384,(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4881 u109 109) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1010 84),(R Z5848 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6995,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3451⟩,⟨⟨Z298,(R Z5233 u124 124),Z298,Z298⟩,⟨(R u57 Z1239 57),Z6138,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,(R Z7517 u88 88),Z2257,Z2257⟩,Z3707⟩,⟨⟨Z485,(R Z5429 u124 124),Z485,Z485⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6512 u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),Z4084⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5683 u100 100) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u115 115),Z6808,(R (R u99 (R Z1817 u67 67) 99) u115 115),(R (R u99 (R Z1817 u67 67) 99) u115 115)⟩,(R u64 Z3078 64),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4936 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z5974,Z1070,Z1070⟩,⟨Z2083,Z7058,Z2083,Z2083⟩,Z3533⟩,⟨⟨(R u7 Z335 7),(R Z5296 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6224,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7596,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3739⟩,⟨⟨Z522,(R (R Z5487 u109 109) u127 127),Z522,Z522⟩,⟨(R u126 Z1544 126),Z6584,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2836,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5730 u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,Z6858,Z1900,Z1900⟩,(R u64 Z3220 64),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5001 u100 100) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1121,Z6028,Z1121,Z1121⟩,⟨Z2169,(R Z7167 u108 108),Z2169,Z2169⟩,Z3583⟩,⟨⟨(R u1 Z405 1),(R Z5354 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,(R Z6358 u88 88),Z1375,Z1375⟩,⟨Z2432,(R (R Z7719 u88 88) u108 108),Z2432,Z2432⟩,Z3806⟩,⟨⟨Z560,(R Z5549 u124 124),Z560,Z560⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6680,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4392 u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5773 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,Z6893,Z1952,Z1952⟩,Z3352,Z4806⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5052 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z6100,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2235 99),(R Z7287 u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3639⟩,⟨⟨Z461,(R Z5389 u127 127),Z461,Z461⟩,⟨Z1404,(R Z6434 u108 108),Z1404,Z1404⟩,⟨(R u57 Z2515 57),Z7809,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3862⟩,⟨⟨Z620,(R (R Z5586 u124 124) u127 127),Z620,Z620⟩,⟨Z1726,Z6731,Z1726,Z1726⟩,(R u121 Z2964 121),(R Z4623 u109 109)⟩,⟨⟨(R u84 Z901 84),(R (R Z5810 u115 115) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1976,Z6951,Z1976,Z1976⟩,Z3390,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R Z5822 u109 109) u127 127),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6961,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3418⟩,⟨⟨Z270,Z5204,Z270,Z270⟩,⟨(R u71 Z1172 71),Z6114,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z7337,Z2246,Z2246⟩,Z3665⟩,⟨⟨Z470,(R Z5402 u127 127),Z470,Z470⟩,⟨(R u96 Z1421 96),Z6456,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7850 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨Z631,(R Z5663 u100 100),Z631,Z631⟩,⟨Z1756,(R Z6753 u88 88),Z1756,Z1756⟩,(R u57 Z3021 57),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4893 u114 114) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5864 u115 115) u124 124),Z1023,Z1023⟩,⟨Z2043,Z7006,Z2043,Z2043⟩,Z3498⟩,⟨⟨(R u7 Z314 7),(R (R Z5257 u100 100) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),Z6168,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R Z7542 u108 108),Z2262,Z2262⟩,Z3715⟩,⟨⟨Z490,(R (R Z5453 u100 100) u127 127),Z490,Z490⟩,⟨Z1495,(R Z6524 u88 88),Z1495,Z1495⟩,Z2767,Z4211⟩,⟨⟨(R u80 Z689 80),(R (R Z5692 u100 100) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6821,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u126 Z3197 126),(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4948,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5988 u88 88),Z1075,Z1075⟩,⟨(R u121 Z2117 121),Z7089,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3550⟩,⟨⟨(R u7 Z344 7),(R (R Z5306 u115 115) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,(R Z6252 u88 88),Z1339,Z1339⟩,⟨Z2402,(R (R Z7639 u88 88) u108 108),Z2402,Z2402⟩,Z3775⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5501 u115 115) u124 124),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1569,Z6608,Z1569,Z1569⟩,(R (R Z2877 u115 115) u127 127),(R Z4283 u109 109)⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R (R Z5745 u115 115) u124 124),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R Z1922 u109 109),(R Z6874 u108 108),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u64 (R u62 Z3267 62) 64),(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5019 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1127,Z6048,Z1127,Z1127⟩,⟨(R Z2186 u108 108),(R Z7234 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3594⟩,⟨⟨(R u65 Z424 65),Z5363,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z6384,Z1385,Z1385⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7743,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3830⟩,⟨⟨Z574,(R Z5562 u109 109),Z574,Z574⟩,⟨(R u65 Z1692 65),(R Z6700 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2953 121),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z5785 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,Z6900,Z1962,Z1962⟩,Z3372,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u115 115),(R (R Z5833 u109 109) u124 124),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6977,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3427⟩,⟨⟨Z290,Z5218,Z290,Z290⟩,⟨(R (R Z1203 u20 20) u32 32),Z6122,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2250,(R Z7392 u108 108),Z2250,Z2250⟩,Z3674⟩,⟨⟨Z478,(R (R Z5411 u115 115) u127 127),Z478,Z478⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6480 u108 108),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R (R Z2634 u35 35) u52 52),Z3988⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5670 u100 100) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6760 u108 108),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z3031 57),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4900 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5954,Z1046,Z1046⟩,⟨(R Z2055 u56 56),Z7024,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3505⟩,⟨⟨(R u71 Z321 71),(R Z5267 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z6188,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7578 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3725⟩,⟨⟨Z499,(R Z5463 u127 127),Z499,Z499⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6550,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u126 (R u120 Z2800 120) 126),Z4227⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1885,(R Z6831 u88 88),Z1885,Z1885⟩,(R u126 Z3205 126),Z4741⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4964 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z6000,Z1082,Z1082⟩,⟨Z2136,(R Z7122 u88 88),Z2136,Z2136⟩,Z3566⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5320,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨Z2412,(R Z7689 u88 88),Z2412,Z2412⟩,Z3782⟩,⟨⟨Z546,(R (R Z5508 u124 124) u127 127),Z546,Z546⟩,⟨(R u96 Z1580 96),Z6628,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R Z4307 u124 124)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5754,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1928,Z6885,Z1928,Z1928⟩,Z3320,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5034 u109 109) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6064,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z7252,Z2196,Z2196⟩,Z3608⟩,⟨⟨(R u65 Z431 65),Z5375,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z6404,Z1390,Z1390⟩,⟨(R u80 Z2484 80),(R Z7759 u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3839⟩,⟨⟨(R u80 Z583 80),(R Z5571 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6719,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2957 121),(R Z4548 u124 124)⟩,⟨⟨Z873,(R (R Z5794 u109 109) u124 124),Z873,Z873⟩,⟨Z1968,Z6914,Z1968,Z1968⟩,Z3378,(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4874 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R Z5842 u114 114) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),(R (R Z6988 u88 88) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443⟩,⟨⟨Z295,Z5224,Z295,Z295⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6130,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2254,Z7507,Z2254,Z2254⟩,Z3689⟩,⟨⟨Z482,(R Z5423 u109 109),Z482,Z482⟩,⟨Z1447,(R Z6500 u88 88),Z1447,Z1447⟩,Z2735,(R Z4047 u127 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5678 u100 100) u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115),Z6794,(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u115 115)⟩,(R u121 Z3060 121),(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4929 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,Z5962,Z1056,Z1056⟩,⟨(R u120 Z2072 120),Z7048,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5283 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6212,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z7592,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3735⟩,⟨⟨Z517,Z5474,Z517,Z517⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6560,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z720 7),Z5710,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,(R Z6844 u108 108),Z1895,Z1895⟩,(R u126 Z3209 126),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4992 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z6014 u108 108),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),Z7136,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3572⟩,⟨⟨(R u1 Z392 1),(R Z5339 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z6292,Z1370,Z1370⟩,⟨Z2423,(R (R Z7708 u88 88) u108 108),Z2423,Z2423⟩,Z3801⟩,⟨⟨Z554,(R (R Z5531 u100 100) u127 127),Z554,Z554⟩,⟨(R u96 Z1633 96),Z6672,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u57 Z2945 57),Z4355⟩,⟨⟨(R u1 Z823 1),(R (R Z5767 u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6890 u88 88),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3326,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5045 u114 114) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6086 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2230 99),(R Z7268 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3632⟩,⟨⟨Z453,(R Z5380 u124 124),Z453,Z453⟩,⟨Z1394,Z6416,Z1394,Z1394⟩,⟨Z2507,(R Z7787 u108 108),Z2507,Z2507⟩,Z3858⟩,⟨⟨Z602,(R (R Z5580 u115 115) u127 127),Z602,Z602⟩,⟨Z1712,Z6726,Z1712,Z1712⟩,(R u121 Z2961 121),(R Z4583 u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z5805 u114 114) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1973,Z6926,Z1973,Z1973⟩,Z3385,(R Z4845 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4882 u109 109) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5849 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2023 71),Z6996,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3454⟩,⟨⟨(R u7 Z304 7),(R Z5234 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z6148,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R (R Z7518 u88 88) u108 108),Z2258,Z2258⟩,Z3708⟩,⟨⟨Z486,(R Z5430 u127 127),Z486,Z486⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6516 u88 88),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2744 u54 54) u61 61),(R Z4115 u124 124)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5685 u100 100) u109 109) u124 124),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1829,Z6810,Z1829,Z1829⟩,(R u64 Z3090 64),(R (R Z4707 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4937,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1071,Z5976,Z1071,Z1071⟩,⟨(R u57 Z2086 57),(R Z7064 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3534⟩,⟨⟨(R u7 Z337 7),(R Z5297 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6232,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z7607,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3741⟩,⟨⟨Z523,(R Z5492 u124 124),Z523,Z523⟩,⟨(R u126 Z1545 126),(R Z6586 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2839,(R Z4252 u127 127)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5733 u115 115),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1903,(R Z6859 u108 108),Z1903,Z1903⟩,(R u64 Z3221 64),Z4774⟩⟩,⟨⟨⟨Z163,(R Z5010 u124 124),Z163,Z163⟩,⟨(R Z1123 u88 88),Z6030,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2171,Z7176,Z2171,Z2171⟩,Z3585⟩,⟨⟨(R u65 Z415 65),(R Z5356 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R Z6360 u88 88),Z1378,Z1378⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7723 u88 88) u108 108),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3808⟩,⟨⟨Z561,(R Z5550 u127 127),Z561,Z561⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6688,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R u121 Z2949 121),(R Z4415 u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R Z5777 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1953,Z6895,Z1953,Z1953⟩,Z3353,Z4809⟩⟩,⟨⟨⟨Z247,(R Z5053 u127 127),Z247,Z247⟩,⟨(R u7 Z1149 7),Z6102,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2238 u108 108),Z7310,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3641⟩,⟨⟨Z462,(R Z5393 u109 109),Z462,Z462⟩,⟨Z1410,(R Z6436 u108 108),Z1410,Z1410⟩,⟨(R u57 Z2518 57),(R Z7812 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3864⟩,⟨⟨Z621,(R Z5653 u100 100),Z621,Z621⟩,⟨Z1729,Z6738,Z1729,Z1729⟩,(R u126 (R u121 Z2997 121) 126),(R Z4635 u109 109)⟩,⟨⟨(R u84 Z902 84),(R Z5812 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,Z6953,Z1977,Z1977⟩,Z3412,Z4852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26517 ok26517)
