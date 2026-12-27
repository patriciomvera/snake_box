import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 9150639001836842729524) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 7453160222693544607756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181492323)) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 954868681635692608) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 765694403783507990) (lf 120410416439491) (lf 120410416439491)) (lf 1908967)) (node (node (lf 99516339626117) (lf 1117018059967332359) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 8412724221582542372950) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 96762929283120) (lf 123709085556881) (lf 123709085556881)) (lf 1728691)) (node (node (lf 981886983952629915) (lf 8486340038001930223660) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855787295844221082) (lf 134701180715044) (lf 855787295844221082) (lf 855787295844221082)) (lf 1794139) (lf 3326217))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 8412670160794827784246) (lf 12282355879) (lf 12282355879)) (node (lf 15369674949) (lf 7453250294686092181516) (lf 15369674949) (lf 15369674949)) (lf 1603336999258325028)) (node (node (lf 81605370723245044590002182) (lf 1116987273641295879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 8634103152771341254720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 738675005042491418) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411765419)) (node (node (lf 118209782210711) (lf 7896017197248293535772) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1035947768579670106) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 909835982286176326) (lf 14698569923) (lf 14698569923)) (lf 16712130743)) (node (node (lf 990895282651873420) (lf 981879284283686956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356244535) (lf 134703462531128) (lf 35738356244535) (lf 35738356244535)) (lf 15101305051) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881714614408) (lf 1053942375879884854) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503843527) (lf 1044912086343942156) (lf 15503843527) (lf 15503843527)) (lf 61029942616135)) (node (node (lf 3288604689) (lf 105560632983563) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 127550328864800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407411994831)) (node (node (lf 3825475605) (lf 8265006121918684200988) (lf 3825475605) (lf 3825475605)) (node (lf 105015642742935) (lf 1053968764158951526) (lf 105015642742935) (lf 105015642742935)) (lf 1098995421161226388) (lf 16712106216)) (node (node (lf 999903581552459926) (lf 9150404814656219037748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309487) (lf 5534689829625983565832) (lf 105015911309487) (lf 105015911309487)) (lf 123710025195727) (lf 3457325))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 9150566947541339553850) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044949476048404616) (lf 81369766494228) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9076870068535266394278)) (node (node (lf 12013723795) (lf 1026940568519524363) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 9150566961834990714964) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 1044926379994841126) (lf 13893198023) (lf 13893198023)) (lf 974947)) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 1103509461182251016) (lf 8120639541) (lf 8120639541)) (lf 1108007568553951430) (lf 991345)) (node (node (lf 11476983971) (lf 954862084565925940) (lf 11476983971) (lf 11476983971)) (node (lf 106115624304816) (lf 1071931485487300616) (lf 106115624304816) (lf 106115624304816)) (lf 53332690018385) (lf 3506487)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 9150422830154240180278) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150469) (lf 6125012663782550487052) (lf 55530505150469) (lf 55530505150469)) (lf 15369789603)) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 8634040102376557953088) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 936831191234314262) (lf 981897982156300482) (lf 981897982156300482)) (lf 1925227)) (node (node (lf 810733704834072708) (lf 1117019159478976523) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 8486529212276024311894) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 936853181466918968) (lf 5839167571) (lf 5839167571)) (lf 2007253)) (node (node (lf 18143888236565) (lf 8265006130714777223212) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 1103509463061299236) (lf 12953559227) (lf 12953559227)) (lf 1558297154224275482) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 8486466144289054965814) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 855760899175546892) (lf 117111747289221) (lf 117111747289221)) (lf 125909316706469)) (node (node (lf 1695879) (lf 1116991671687872523) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1035933474928508992) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 7453250302382673575962) (lf 114912724082829) (lf 114912724082829)) (lf 1062978719843958954)) (node (node (lf 963870386419851398) (lf 9150395794262824747036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9002857884217955877012) (lf 1026943867859796064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48933972369477) (lf 16577781975)) (node (node (lf 2214846491) (lf 1026915280557473836) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 134705073340472) (lf 34638576148511) (lf 34638576148511)) (lf 15101305045) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8633941019886220738618) (lf 1400875) (lf 1400875)) (node (lf 14027382981) (lf 675621313871790100) (lf 14027382981) (lf 14027382981)) (lf 61029808136231)) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1035940071998275660) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 90165859516452) (lf 6376005711) (lf 6376005711)) (lf 16040911023)) (node (node (lf 3825475593) (lf 9150449837458353291292) (lf 3825475593) (lf 3825475593)) (node (lf 1107989974220161174) (lf 1103463281693196296) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 48934106587207) (lf 1941725)) (node (node (lf 4362346525) (lf 7527136372163099492404) (lf 4362346525) (lf 4362346525)) (node (lf 12819325087) (lf 8559955857719852957704) (lf 12819325087) (lf 12819325087)) (lf 15101321431) (lf 3244337))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 8486529196882861523002) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 9076870067985174806694)) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1008922872280514644) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 8560289140584953397286) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 87421711769747) (lf 1026906484464451612) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 1103509461450686476) (lf 32439015923739) (lf 32439015923739)) (lf 1108007568553853078) (lf 925761)) (node (node (lf 15235113123) (lf 963869283820683316) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 7231790286609372577804) (lf 4765294659) (lf 4765294659)) (lf 6510338081) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 8412580088802280210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295802051) (lf 8781343810401557757964) (lf 14295802051) (lf 14295802051)) (lf 15772442819)) (node (node (lf 918820095555379332) (lf 1035913683047514123) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739125901) (lf 8412697187890150195264) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053962173398212802) (lf 7453367393773962166294) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1630363545428901930)) (node (node (lf 7822230220957683957892) (lf 136348502524016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9150621006130030886998) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1071965570347876408) (lf 6107586579) (lf 6107586579)) (lf 8121147479)) (node (node (lf 1279039888305635348) (lf 918828889500385324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559221) (lf 134701583630378) (lf 12953559221) (lf 12953559221)) (lf 122610245066955) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 15637815463) (lf 9150566945342316298294) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 76971719983116) (lf 1630279) (lf 1630279)) (lf 130307497435301)) (node (node (lf 927837191354318982) (lf 1116992771199516683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 1116998268758130752) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 909811793030365210) (lf 114912724033677) (lf 114912724033677)) (lf 15906726061)) (node (node (lf 3825393685) (lf 7896026204447548293148) (lf 3825393685) (lf 3825393685)) (node (lf 34638441930775) (lf 1053965465624068192) (lf 34638441930775) (lf 34638441930775)) (lf 12544182333624451366932) (lf 8121147497)) (node (node (lf 4228112411) (lf 9150638997438796218412) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 1103509464806129726) (lf 106115691405487) (lf 106115691405487)) (lf 14832803997) (lf 3277089))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 9150503897146556252218) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027382921) (lf 936830091722489876) (lf 14027382921) (lf 14027382921)) (lf 131407143526599)) (node (node (lf 14027202705) (lf 1008922871206674443) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 1117004865827897420) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 792724797640802342) (lf 7449731147) (lf 7449731147)) (lf 62129856913457)) (node (node (lf 10330573028833030750228) (lf 8486457122796149047324) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 35737953558581) (lf 1103475376321282056) (lf 35737953558581) (lf 35737953558581)) (lf 52232641372183) (lf 16577847519)) (node (node (lf 6510092321) (lf 8486367063997741006900) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 8559964864919107715080) (lf 1581121) (lf 1581121)) (lf 14967070935) (lf 3391797))) (node (node (node (lf 42333143932933) (lf 3424627) (lf 42333143932933) (lf 42333143932933)) (node (lf 1053944578930204834) (lf 9150620990736868098106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 58829040083011) (lf 1071938082557329428) (lf 58829040083011) (lf 58829040083011)) (lf 66528037642343)) (node (node (lf 5704491029) (lf 123152819290119) (lf 5704491029) (lf 5704491029)) (node (lf 3691421747) (lf 9150611997831264501844) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 93464394399786) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007267)) (node (node (lf 120407060603027) (lf 1053928082228723740) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1103509461987557396) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 5973401685) (lf 3227907)) (node (node (lf 29140078338053) (lf 1008905280094470196) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 5682272791614206427148) (lf 13624713411) (lf 13624713411)) (lf 15101313244) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 9150449851752004452406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 6272640659568023879692) (lf 125908377182403) (lf 125908377182403)) (lf 57731139264581)) (node (node (lf 139275) (lf 1008900880973791243) (lf 139275) (lf 139275)) (node (lf 6936768500368374268044) (lf 8634085138372831739968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 936831191771381782) (lf 42336231399437) (lf 42336231399437)) (lf 130307900334251)) (node (node (lf 47832446984211) (lf 774704905331245084) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112869908) (lf 1008926170815397978) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 127550328864824) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 86322065875085) (lf 9150539918246993887276) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 1103496269726875696) (lf 12685058205) (lf 12685058205)) (lf 999920078253867162) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 1026920778115612726) (lf 15637717129) (lf 15637717129)) (node (lf 13893165251) (lf 909804096448970764) (lf 13893165251) (lf 13893165251)) (lf 9003074083391570215076)) (node (node (lf 3288473613) (lf 1116994970222805003) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 9150548943038434689100) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 108856349229088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1067481769849749676)) (node (node (lf 3825393673) (lf 7084387479601361141788) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855638) (lf 9150621013826612281444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 117112149942421) (lf 13872496543862660726840)) (node (node (lf 14966579355) (lf 8264961099116549947444) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1103509465611436106) (lf 106115691372703) (lf 106115691372703)) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 8265105217603160948794) (lf 102816082665643) (lf 102816082665643)) (node (lf 15637979273) (lf 747678905762365460) (lf 15637979273) (lf 15637979273)) (lf 135805726941351)) (node (node (lf 10403094675) (lf 1035945568885194763) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8634040113371674230868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 909818389160460326) (lf 14027448523) (lf 14027448523)) (lf 7584161873)) (node (node (lf 32437673631771) (lf 8634040082585348653084) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023607) (lf 1103490769484300296) (lf 66524816023607) (lf 66524816023607)) (lf 122609976631447) (lf 16510730462)) (node (node (lf 11208532131) (lf 918833287546896436) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 747672308692598792) (lf 4362477601) (lf 4362477601)) (lf 14967038159) (lf 3522869))) (node (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 9150503900445091135552) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 82469277925398) (lf 120410416455883) (lf 120410416455883)) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 9150639019429028773972) (lf 3691405347) (lf 3691405347)) (node (lf 123709085573325) (lf 8560199070791429079082) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 120409073901723) (lf 810742498443296812) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 16442130464) (lf 105015911276699) (lf 105015911276699)) (lf 66526963769429) (lf 3178761)) (node (node (lf 12148056227) (lf 9150611980239078457396) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 6493929530858903093260) (lf 14161600707) (lf 14161600707)) (lf 1859683) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 1116991671688364084) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 7674521151578461880332) (lf 1613893) (lf 1613893)) (lf 15504023779)) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 9150539929242110165056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 792716001547780118) (lf 129206509461699) (lf 129206509461699)) (lf 16712016101)) (node (node (lf 117108525670533) (lf 1117018059967332363) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 8634085150467459645526) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 1071953475719856176) (lf 15101206673) (lf 15101206673)) (lf 1108019663920054450)) (node (node (lf 981886983818403986) (lf 8633913990591875072044) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855787295844155546) (lf 1103489671851704356) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232909840411) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503646887) (lf 954863184077553718) (lf 15503646887) (lf 15503646887)) (node (lf 14295801989) (lf 765688908372852748) (lf 14295801989) (lf 14295801989)) (lf 1603338648727093284)) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 1026926275673751616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920055308) (lf 7453223280784909303834) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1071986469458690250)) (node (node (lf 819742003734659206) (lf 8412526031313100505116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098981675319574692) (lf 9150621008329054142554) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569875) (lf 936859779073704010) (lf 14698569875) (lf 14698569875)) (lf 2023655)) (node (node (lf 8117414155484147122316) (lf 9150566939844758159404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244511) (lf 134703730999352) (lf 35738356244511) (lf 35738356244511)) (lf 14832853205) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 127554490237064) (lf 9150639002936354357302) (lf 127554490237064) (lf 127554490237064)) (node (lf 15503909063) (lf 675621310113693716) (lf 15503909063) (lf 15503909063)) (lf 61029942616103)) (node (node (lf 5436088337) (lf 1116998268757737479) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8486529206778466173004) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 747687701855387684) (lf 1695823) (lf 1695823)) (lf 16040943823)) (node (node (lf 5972959253) (lf 8412580074508629049372) (lf 5972959253) (lf 5972959253)) (node (lf 135802505322647) (lf 9150639029324633423974) (lf 135802505322647) (lf 135802505322647)) (lf 9003002017000365523092) (lf 2007277)) (node (node (lf 2214846493) (lf 8486340042399976734772) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309471) (lf 666607513789169672) (lf 105015911309471) (lf 105015911309471)) (lf 15101321435) (lf 3506477))) (node (node (node (lf 1187977) (lf 3457387) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 8486511182484352008250) (lf 102816082649251) (lf 102816082649251)) (node (lf 127556637982856) (lf 7453367392674450538516) (lf 127556637982856) (lf 127556637982856)) (lf 8781695141208057757862)) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 8412724220483030745172) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 1071947978161717286) (lf 14966972619) (lf 14966972619)) (lf 974931)) (node (node (lf 50031738740763) (lf 1008892085954936860) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705081) (lf 1103512759717183496) (lf 8120705081) (lf 8120705081)) (lf 999917328870719638) (lf 991329)) (node (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 12953567408) (lf 1044909887320686600) (lf 12953567408) (lf 12953567408)) (lf 53332690018337) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3375437) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 7822284278442500816950) (lf 15369281669) (lf 15369281669)) (node (lf 11953868503918561476612) (lf 6272586616372495335436) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772475619)) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 963875880890449984) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053955576194228418) (lf 82469278122006) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 61030076604459)) (node (node (lf 954848892909928580) (lf 128650377510923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1026938370301657174) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 909834881834975288) (lf 6107603027) (lf 6107603027)) (lf 2007221)) (node (node (lf 18143888236557) (lf 8633941012189639344172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 134701314932774) (lf 12685107381) (lf 12685107381)) (lf 1558297154224209946) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 963870383332311094) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311429) (lf 882782497342423052) (lf 125907840311429) (lf 125907840311429)) (lf 130307766132933)) (node (node (lf 1433759) (lf 1035927976698888203) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 8560054946807259938842) (lf 121509793849541) (lf 121509793849541)) (lf 1071985919098699946)) (node (node (lf 7896026205551422750854) (lf 6863008536317934354460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675319459988) (lf 9150612004428334268512) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 48933972254741) (lf 16577781943)) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 134705744511032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101305037) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 864793390553235514) (lf 32438747504683) (lf 32438747504683)) (node (lf 15637995717) (lf 8559964871516177481748) (lf 15637995717) (lf 15637995717)) (lf 108203214782563847118798886)) (node (node (lf 14026940557) (lf 1035940071326973963) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 8191264186018032074788) (lf 7449747535) (lf 7449747535)) (lf 1076488969238724782)) (node (node (lf 5972959241) (lf 918820093407363100) (lf 5972959241) (lf 5972959241)) (node (lf 1107986125593821334) (lf 134699301470216) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 52232775721031) (lf 1941693)) (node (node (lf 6509830173) (lf 7822284277342989189172) (lf 6509830173) (lf 6509830173)) (node (lf 12819292335) (lf 675614713043927048) (lf 12819292335) (lf 12819292335)) (lf 123710025162911) (lf 3309873))) (node (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 837765199746654370) (lf 1026922977138868282) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 50033081294923) (lf 909808494495481876) (lf 50033081294923) (lf 50033081294923)) (lf 1908841)) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9150593983432754987092) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 7453277332776530870314) (lf 16040845519) (lf 16040845519)) (lf 679987)) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 1103475377126588436) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9076798001593970114710) (lf 794689)) (node (node (lf 8338730055520019054755) (lf 9150548929844295155764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 7453151215494289850380) (lf 5033730115) (lf 5033730115)) (lf 53332287299617) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8486367065097252634678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 7010501415318493364236) (lf 15369543875) (lf 15369543875)) (lf 15772442787)) (node (node (lf 918828891648401540) (lf 85769423388683) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 8634058116775067467840) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 7674728322658879438870) (lf 1679437) (lf 1679437)) (lf 1630361895557480490)) (node (node (lf 954862087519248516) (lf 136347495825419) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339638579237) (lf 1053959968065929302) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 936859778536783928) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 1279039888305635340) (lf 9150503889449974857772) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 1103509463463952426) (lf 12953559213) (lf 12953559213)) (lf 122610245066907) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 15637733513) (lf 1008906379606097974) (lf 15637733513) (lf 15637733513)) (node (lf 56630687883331) (lf 1044912086343680012) (lf 56630687883331) (lf 56630687883331)) (lf 9003074085041039229124)) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 954875278705459276) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1044919782925336602) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941)) (node (node (lf 2214780937) (lf 8264961085922410414108) (lf 2214780937) (lf 2214780937)) (node (lf 34638307581975) (lf 9150639026026098540640) (lf 34638307581975) (lf 34638307581975)) (lf 1531270608053633044) (lf 8121032793)) (node (node (lf 6375858207) (lf 1116987273641852972) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 134703462678598) (lf 106115691405471) (lf 106115691405471)) (lf 14832738461) (lf 3162407))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 7896161328929044070458) (lf 58827831861283) (lf 58827831861283)) (node (lf 15637995657) (lf 81369766297620) (lf 15637995657) (lf 15637995657)) (lf 131407143526567)) (node (node (lf 1204243) (lf 1035944469373550603) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 8265105231896812109908) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 855775192826708006) (lf 6375989319) (lf 6375989319)) (lf 7584211025)) (node (node (lf 10330573028832359645192) (lf 954848890426392604) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 3825655861) (lf 1103478674856214536) (lf 3825655861) (lf 3825655861)) (lf 103367511432038939215151174) (lf 16577847487)) (node (node (lf 87046201075363972919820304) (lf 8633941016587685855284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 74770549047304) (lf 35738356162593) (lf 35738356162593)) (lf 122610245099679) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064422562) (lf 9150639005135377612858) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 58829979623499) (lf 6272586621870053474326) (lf 58829979623499) (lf 58829979623499)) (lf 66528037642341)) (node (node (lf 3556941829) (lf 123154362925152) (lf 3556941829) (lf 3556941829)) (node (lf 3959857203) (lf 1035944470044786772) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078771728) (lf 1044928579018096682) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007251)) (node (node (lf 120409073885339) (lf 9150638988642703196188) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834533905444192282) (lf 1103512760522489876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66526963769431) (lf 3318163)) (node (node (lf 55528894341157) (lf 9150593965840568942644) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 675616912067182604) (lf 14161584323) (lf 14161584323)) (lf 123709958095056) (lf 3244351)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 918834387058524214) (lf 11745419427) (lf 11745419427)) (node (lf 14295867589) (lf 747674507715854348) (lf 14295867589) (lf 14295867589)) (lf 57731139018789)) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 1008911877164236864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1044917583902081046) (lf 44535388872717) (lf 44535388872717)) (lf 130307900137643)) (node (node (lf 47832447049751) (lf 9150359765465805717532) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 9150593986731289870426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 1071984262045827128) (lf 14698602707) (lf 14698602707)) (lf 2040055)) (node (node (lf 846763051944411276) (lf 8265105209906579554348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1103509463866605616) (lf 12684992669) (lf 12684992669)) (lf 999920078253801626) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 15637815433) (lf 9150611981338590085174) (lf 15637815433) (lf 15637815433)) (node (lf 14430036163) (lf 8191264172823892541452) (lf 14430036163) (lf 14430036163)) (lf 9003074085041038983332)) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 981896876469731404) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 5906038816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 5972877321) (lf 7896044218846057807900) (lf 5972877321) (lf 5972877321)) (node (lf 93696104703966975552176150) (lf 1053967664647323748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 121510330671253) (lf 136905708437736)) (node (node (lf 12819095703) (lf 8412535051706494795828) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1103509466014089296) (lf 12953575607) (lf 12953575607)) (lf 52232909938767) (lf 3195179))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 963872582355566650) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638077577) (lf 747678907909849108) (lf 15638077577) (lf 15638077577)) (lf 131407143297191)) (node (node (lf 12013707411) (lf 117656804786262) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 963886876006727764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 936839987327336486) (lf 14027448519) (lf 14027448519)) (lf 7584161841)) (node (node (lf 50029859676187) (lf 963856089681149980) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639543) (lf 1103496267042521096) (lf 8120639543) (lf 8120639543)) (lf 118211661586583) (lf 16510730430)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421873) (lf 891787497708126216) (lf 106115691421873) (lf 106115691421873)) (lf 14967038111) (lf 3359031))) (node (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 7896161332227578953792) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 1044917583901622294) (lf 129206509478091) (lf 129206509478091)) (lf 15638257893)) (node (node (lf 99516339626131) (lf 1035953265466703883) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 1117009263874408532) (lf 3691405331) (lf 3691405331)) (node (lf 15101206735) (lf 8560226092389193351210) (lf 15101206735) (lf 15101206735)) (lf 2023603)) (node (node (lf 120409073868947) (lf 9150395803058917769260) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 134703328296992) (lf 105015911211163) (lf 105015911211163)) (lf 6510288981) (lf 3211529)) (node (node (lf 15369281699) (lf 1035926877858742324) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 675616913677795340) (lf 15235342531) (lf 15235342531)) (lf 6913040483) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 8264979114614571089974) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150531) (lf 675616915825278988) (lf 55530505150531) (lf 55530505150531)) (lf 15772459235)) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 8043744292016778559552) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 891795194289520662) (lf 129207314800843) (lf 129207314800843)) (lf 16712016101)) (node (node (lf 117110136348821) (lf 1053968763756265483) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 1008923971792142422) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 8560199074089963962416) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2040053)) (node (node (lf 981886983952621714) (lf 837764096207568940) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846779546229620890) (lf 1103496268921569316) (lf 846779546229620890) (lf 846779546229620890)) (lf 50033349713947) (lf 3195149))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 9150539923744552026166) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369543813) (lf 8191120057635816423436) (lf 15369543813) (lf 15369543813)) (lf 128108474425541)) (node (node (lf 1433745) (lf 1035926877187244043) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 9150611986836148224064) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 747682204297248794) (lf 114912724082885) (lf 114912724082885)) (lf 1071986469458690218)) (node (node (lf 963857191810515078) (lf 8486313007608072929308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098981675319574676) (lf 9150639022727563657306) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8043744303020015894674) (lf 1044946171204403274) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639)) (node (node (lf 990895282651824268) (lf 1008900882047959084) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356211743) (lf 134704133701688) (lf 35738356211743) (lf 35738356211743)) (lf 14832853197) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 127555161342088) (lf 1116992771199991862) (lf 127555161342088) (lf 127555161342088)) (node (lf 127008023044291) (lf 6493929535256949604372) (lf 127008023044291) (lf 127008023044291)) (lf 57731273252903)) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1026932872743518284) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 7453250307880231714852) (lf 5436465227) (lf 5436465227)) (lf 16040943791)) (node (node (lf 3825377289) (lf 8633941003393546321948) (lf 3825377289) (lf 3825377289)) (node (lf 855784546461073558) (lf 1117019159479058534) (lf 855784546461073558) (lf 855784546461073558)) (lf 1098999269653250196) (lf 2007261)) (node (node (lf 6509830175) (lf 837768494254080052) (lf 6509830175) (lf 6509830175)) (node (lf 12819325111) (lf 666607515399782408) (lf 12819325111) (lf 12819325111)) (lf 123710025195679) (lf 3522861))) (node (node (node (lf 106507) (lf 3506539) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 1008908578629353530) (lf 129204361715875) (lf 129204361715875)) (node (lf 127557309087880) (lf 7674728321559367811092) (lf 127557309087880) (lf 127557309087880)) (lf 9076843046387410583718)) (node (node (lf 12013756563) (lf 1053962166686400523) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8486511196778003169364) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 909818390100131878) (lf 16040714443) (lf 16040714443)) (lf 974899)) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1103475376589717516) (lf 1531963) (lf 1531963)) (lf 1108007568553951382) (lf 991297)) (node (node (lf 15235080355) (lf 8265105214304626065460) (lf 15235080355) (lf 15235080355)) (node (lf 12953551024) (lf 666609712812425228) (lf 12953551024) (lf 12953551024)) (lf 6510338129) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 7896071254737473241142) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512599404548) (lf 7305604284502109274124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15504007363)) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 9150548936441364922432) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398221003) (lf 1044917583901818902) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1630363545429098570)) (node (node (lf 954862087519248530) (lf 1117021358502264843) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 9150611998930776129622) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 936856480001851448) (lf 6107619411) (lf 6107619411)) (lf 2023543)) (node (node (lf 15944730714125) (lf 864785693971841068) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 134701583368234) (lf 12685107373) (lf 12685107373)) (lf 1558295504352788506) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 15637733541) (lf 9150548930943806783542) (lf 15637733541) (lf 15637733541)) (node (lf 125908377182341) (lf 909804095509299212) (lf 125908377182341) (lf 125908377182341)) (lf 130307766132901)) (node (node (lf 1695903) (lf 100064618741814) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1053947873438023744) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 7453277323980437848090) (lf 112713566560397) (lf 112713566560397)) (lf 15906726117)) (node (node (lf 2214780949) (lf 7084369465202851627036) (lf 2214780949) (lf 2214780949)) (node (lf 1499191) (lf 1035951067114553440) (lf 1499191) (lf 1499191)) (lf 1531272257522516036) (lf 16577650871)) (node (node (lf 6375612447) (lf 1035922479812231212) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 134706147213368) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101304989) (lf 3522845))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 9150449853951027707962) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356277897) (lf 8781325800401094754324) (lf 13356277897) (lf 13356277897)) (lf 135805726957799)) (node (node (lf 11879456905) (lf 112157702848523) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1053954470507790412) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1044925280483475492) (lf 5302214727) (lf 5302214727)) (lf 7584211049)) (node (node (lf 5973155873) (lf 9150503880653881835548) (lf 5973155873) (lf 5973155873)) (node (lf 1107989974220062870) (lf 1103472077786349576) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 52232775720983) (lf 1810621)) (node (node (lf 53330676293661) (lf 8265006135112823734324) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292319) (lf 675614714654539784) (lf 12819292319) (lf 12819292319)) (lf 15101321423) (lf 3326257))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438178) (lf 9150611983537613340730) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 58829174317131) (lf 936830092259754004) (lf 58829174317131) (lf 58829174317131)) (lf 62129454243941)) (node (node (lf 3556941843) (lf 1035951066443415563) (lf 3556941843) (lf 3556941843)) (node (lf 864788446912544912) (lf 8486529211176512684116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 909820588183715882) (lf 1712209) (lf 1712209)) (lf 1666396739890462770)) (node (node (lf 120407194837147) (lf 1035913683719208988) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 134700106973204) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332287348821) (lf 3187075)) (node (node (lf 1351717) (lf 981883682330198068) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 7674512144379207122956) (lf 5033746499) (lf 5033746499)) (lf 6510223393) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8633941017687197483062) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 7453223273088327909388) (lf 117111747289283) (lf 117111747289283)) (lf 8634112179769926238370)) (node (node (lf 918828892453732493) (lf 1116978477548142603) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577741) (lf 981890279399964736) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 7674755344256643710998) (lf 44535388921925) (lf 44535388921925)) (lf 131407546245323)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 9150639020528540401750) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1044946171204288568) (lf 14698586323) (lf 14698586323)) (lf 7986798679)) (node (node (lf 1279038238836817932) (lf 7896161321232462676012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 134701986021424) (lf 12953559197) (lf 12953559197)) (lf 122610245001371) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 9150593966940080570422) (lf 11879620745) (lf 11879620745)) (node (lf 12027664488512300269574) (lf 7305766414088694906892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9003074085041039229092)) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150539935839179931724) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 91263223513120) (lf 130305886822541) (lf 130305886822541)) (lf 15906676909)) (node (node (lf 3825475607) (lf 819740901605031964) (lf 3825475607) (lf 3825475607)) (node (lf 93694038668630720082395158) (lf 1117015860944175200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1531272257522401300) (lf 8121032761)) (node (node (lf 10671579287) (lf 7084369478396991160372) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1103509465343000646) (lf 12953575611) (lf 12953575611)) (lf 8265136760400524181660) (lf 3211559))) (node (node (node (lf 1122439) (lf 3178857) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 954865383100809274) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077637) (lf 1044916484389994516) (lf 15638077637) (lf 15638077637)) (lf 127008828350631)) (node (node (lf 1812127763) (lf 116555749425163) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 8412679184486756958292) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 882796790993584166) (lf 7449731143) (lf 7449731143)) (lf 7584210993)) (node (node (lf 10330573028833030733832) (lf 9150539909450900865052) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 66524279136309) (lf 134699301666824) (lf 66524279136309) (lf 66524279136309)) (lf 103367511432038939215151126) (lf 16577716415)) (node (node (lf 2617548835) (lf 864790092018352180) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 74772696530952) (lf 4362592305) (lf 4362592305)) (lf 14967070927) (lf 3473717))) (node (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1116994970223247418) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 693636811892932630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1621357445551800420)) (node (node (lf 5704687637) (lf 123152819290123) (lf 5704687637) (lf 5704687637)) (node (lf 3557187619) (lf 9150621005030519259220) (lf 3557187619) (lf 3557187619)) (node (lf 12396716473473078755344) (lf 909820589123387434) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2007219)) (node (node (lf 102815008776339) (lf 1116978477548830748) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 134700241190934) (lf 105016045559979) (lf 105016045559979)) (lf 6510288983) (lf 3514795)) (node (node (lf 55528357404677) (lf 8486529193584326639668) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235326147) (lf 6124994649384040972300) (lf 15235326147) (lf 15235326147)) (lf 15101313232) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 9150503894947532996662) (lf 12282290339) (lf 12282290339)) (node (lf 15369609413) (lf 7453232280287582666764) (lf 15369609413) (lf 15369609413)) (lf 1603338648727339076)) (node (node (lf 647179) (lf 1035922479140667403) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 9150593972437638709312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495239061920104516) (lf 738675003700281370) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962059)) (node (node (lf 84023517546408279781031942) (lf 6715425576528734748700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112755220) (lf 1026940569324912730) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134467) (lf 1044939574134636606) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 990878240020267148) (lf 963864885774172204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7084401006900703232156) (lf 134702925594680) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 990912328639266970) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1035927977370370102) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503777987) (lf 8191291194421656813580) (lf 15503777987) (lf 15503777987)) (lf 1892455)) (node (node (lf 3288473609) (lf 1035933474257109003) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 9150566957436944203852) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 127550328602656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856929895)) (node (node (lf 5973155863) (lf 837755300114546716) (lf 5973155863) (lf 5973155863)) (node (lf 93696104730989123407757334) (lf 9150639028225121796196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1098999269653364932) (lf 16712122612)) (node (node (lf 14966579351) (lf 8486322028001467220020) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 134705744511064) (lf 12953575599) (lf 12953575599)) (lf 12913153249393756454942) (lf 3375405))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 9150548933142830039098) (lf 102815948431523) (lf 102815948431523)) (node (lf 127557309087940) (lf 765693304271880212) (lf 127557309087940) (lf 127557309087940)) (lf 135805189808295)) (node (node (lf 14161191059) (lf 1117010363385823243) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 9150548947436481200212) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966989007) (lf 91265371144230) (lf 14966989007) (lf 14966989007)) (lf 62129454063665)) (node (node (lf 32437539397651) (lf 9150548916650155622428) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362543157) (lf 134699301928968) (lf 4362543157) (lf 4362543157)) (lf 122609976533143) (lf 16510599358)) (node (node (lf 12013838499) (lf 8412670159695316156468) (lf 12013838499) (lf 12013838499)) (node (lf 106115624304816) (lf 74772696727560) (lf 106115624304816) (lf 106115624304816)) (lf 8265145767599913156766) (lf 3408183))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 8043735284817523802176) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 747680005273993238) (lf 129206375243971) (lf 129206375243971)) (lf 15638257893)) (node (node (lf 117108525670547) (lf 1053967664244621323) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 981902374027870294) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1044928579018358826) (lf 15101206733) (lf 15101206733)) (lf 1859795)) (node (node (lf 837756402579759250) (lf 819749697698054188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816351084699) (lf 16442392608) (lf 102816351084699) (lf 102816351084699)) (lf 8120901717) (lf 3227913)) (node (node (lf 99517413499043) (lf 9150620987438333214772) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 7231799293808627335180) (lf 14161633475) (lf 14161633475)) (lf 7181475939) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 837769593765707830) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8559964867118130970636) (lf 55531042086981) (lf 55531042086981)) (lf 15369789635)) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 8412679173491640680512) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 909809593067438102) (lf 129207314768067) (lf 129207314768067)) (lf 1908965)) (node (node (lf 117110136283269) (lf 126451354222603) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 9150593984532266614870) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8560226095687728234544) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 134701180977188) (lf 855786745484361882) (lf 855786745484361882)) (lf 1558297154224275530) (lf 3326221))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8412679167994082541622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7453277316283856453644) (lf 125908377247941) (lf 125908377247941)) (lf 130307497681061)) (node (node (lf 1695889) (lf 98963563118603) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8634112159970596012096) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 765696602806763546) (lf 130306155323595) (lf 130306155323595)) (lf 1071986469458493610)) (node (node (lf 963870385950048390) (lf 810733702350274588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098977826827436180) (lf 1117012562409291866) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 1044949469739286608) (lf 1744981) (lf 1744981)) (lf 2023607)) (node (node (lf 1302559) (lf 9150593961442522431532) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 16442392632) (lf 34638576148527) (lf 34638576148527)) (lf 14832853149) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 127555161325704) (lf 8265006138411358617658) (lf 127555161325704) (lf 127555161325704)) (node (lf 8486466157489704943750) (lf 675621311724306452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 56631493189671)) (node (node (lf 9731940489) (lf 1116998268757737483) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 8191120070829955956772) (lf 5436465223) (lf 5436465223)) (lf 16040911055)) (node (node (lf 5973155861) (lf 864776897878818844) (lf 5973155861) (lf 5973155861)) (node (lf 1107989974220161190) (lf 1117021358502314090) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1761367) (lf 2007229)) (node (node (lf 2214830097) (lf 9150422829054728552500) (lf 2214830097) (lf 2214830097)) (node (lf 12819325103) (lf 666607517547266056) (lf 12819325103) (lf 12819325103)) (lf 123710025162959) (lf 3211569))) (node (node (node (lf 221195) (lf 3539307) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 9150593969139103825978) (lf 129205167055019) (lf 129205167055019)) (node (lf 127557309071496) (lf 891794095985967124) (lf 127557309071496) (lf 127557309071496)) (lf 9076870068535266164902)) (node (node (lf 14161240211) (lf 119854284357643) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 8634085149367948017748) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 1044926379995103270) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 134699570102284) (lf 34638576050203) (lf 34638576050203)) (lf 1108003719927611542) (lf 925793)) (node (node (lf 12013887651) (lf 8486466143189543338036) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 666609714423037964) (lf 1597507) (lf 1597507)) (lf 53332689952801) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931139) (lf 7453178237092054122508) (lf 13758931139) (lf 13758931139)) (lf 15504007331)) (node (node (lf 774704907479523460) (lf 126452897726475) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 8265123235300205346880) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173263995074) (lf 1071939182068695062) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1630363545429098538)) (node (node (lf 954862087049461892) (lf 136347495825415) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 1035945569556414550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 1044943972181000248) (lf 6107586627) (lf 6107586627)) (lf 8121147495)) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1103496269324222506) (lf 12685107357) (lf 12685107357)) (lf 12765570287405265141786) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 981884781841825846) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 936825693676175372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108474179749)) (node (node (lf 1695919) (lf 100063074762763) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150639008433912496192) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 936833390257569818) (lf 130305886871693) (lf 130305886871693)) (lf 15906726093)) (node (node (lf 1543675913) (lf 7822239228152575868956) (lf 1543675913) (lf 1543675913)) (node (lf 34638441930791) (lf 9150621011627589025888) (lf 34638441930791) (lf 34638441930791)) (lf 1531272257522515988) (lf 2039929)) (node (node (lf 2080595991) (lf 9150620983040286703660) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 134702925807678) (lf 106115691405495) (lf 106115691405495)) (lf 14832804045) (lf 3178785))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 918836586081779770) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638077639) (lf 81367618813972) (lf 15638077639) (lf 15638077639)) (lf 131407277777095)) (node (node (lf 14026940553) (lf 1117004865827602443) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688749) (lf 9150639015030982262860) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989323) (lf 765703199876530214) (lf 6375989323) (lf 6375989323)) (lf 62129856913489)) (node (node (lf 5973155849) (lf 8412670146501176623132) (lf 5973155849) (lf 5973155849)) (node (lf 9076653868811560468630) (lf 1103473177297993736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 48934106488855) (lf 134156258083004)) (node (node (lf 4362346513) (lf 8412580087702768582708) (lf 4362346513) (lf 4362346513)) (node (lf 7084410014100092207262) (lf 675614716802023432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321375) (lf 3375413))) (node (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064430763) (lf 1035930176393625658) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50032947060803) (lf 1044916484390453268) (lf 50032947060803) (lf 50032947060803)) (lf 66527500755045)) (node (node (lf 3557007381) (lf 1053965465221333003) (lf 3557007381) (lf 3557007381)) (node (lf 1466419) (lf 1026937270790029396) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 936842186350592042) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 1103490770289606676) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 66526426882133) (lf 3195139)) (node (node (lf 29140078338083) (lf 9150566944242804670516) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 666609716570521612) (lf 13356277955) (lf 13356277955)) (lf 123709958095056) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 864791191529979958) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 8560027917512914272268) (lf 125907840311491) (lf 125907840311491)) (lf 1876069)) (node (node (lf 918828892453707908) (lf 981879282806915083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739076749) (lf 9150566950839874437184) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 909809594007109654) (lf 44535388921869) (lf 44535388921869)) (lf 131407546245291)) (node (node (lf 5838921751) (lf 7822194192156302082076) (lf 5838921751) (lf 5838921751)) (node (lf 1387139475112869924) (lf 1117010363386036310) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 1071971067906097208) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 1279039888305586188) (lf 954857686519414828) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058221) (lf 1103489672657010736) (lf 12685058221) (lf 12685058221)) (lf 999920078253867210) (lf 3408153))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 15637815461) (lf 8486529194683838267446) (lf 15637815461) (lf 15637815461)) (node (lf 12027736546106338197510) (lf 7453340366678639755276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9003056068993060733092)) (node (node (lf 2214731789) (lf 102262098051083) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 963882477960216652) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 909820588183601184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906480301)) (node (node (lf 5972959255) (lf 9150404801462079504412) (lf 5972959255) (lf 5972959255)) (node (lf 93696104730989123407855654) (lf 1035953266137808996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 121510330785941) (lf 8120901689)) (node (node (lf 12819095707) (lf 7822239241346715402292) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 134703731114058) (lf 106115691372719) (lf 106115691372719)) (lf 1826911) (lf 3227943))) (node (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 9150539925943575281722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027366537) (lf 738671708655091732) (lf 14027366537) (lf 14027366537)) (lf 135805726941383)) (node (node (lf 10134659219) (lf 1117009263874179083) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 8486466160781729382484) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 891803990382542886) (lf 7449862223) (lf 7449862223)) (lf 62129856716849)) (node (node (lf 1269787) (lf 8412679153700431380508) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 1103489669972656136) (lf 4362543159) (lf 4362543159)) (lf 103367511405016791359471638) (lf 16040845503)) (node (node (lf 2886000675) (lf 9150449850652492824628) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 1044909887320227848) (lf 4362592289) (lf 4362592289)) (lf 14967070879) (lf 3506485))) (node (node (node (lf 81000833945388945089052676) (lf 3539315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 918839884616663104) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455107) (lf 82467130441750) (lf 113813212455107) (lf 113813212455107)) (lf 1621361844068098150)) (node (node (lf 29139004465157) (lf 1117015860944044039) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 1053958868554301524) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 8191264189316566958122) (lf 14027448525) (lf 14027448525)) (lf 2023651)) (node (node (lf 120407194820755) (lf 7822230229749414133804) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276715) (lf 134700509626394) (lf 105015911276715) (lf 105015911276715)) (lf 8120901719) (lf 3547567)) (node (node (lf 11611185315) (lf 1026919678603984948) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (lf 15101296848) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 7896161326730020814902) (lf 15503515811) (lf 15503515811)) (node (lf 13758931077) (lf 7010528436916257636364) (lf 13758931077) (lf 13758931077)) (lf 1603338648727339044)) (node (node (lf 647215) (lf 94565516541963) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 8486529200181396406336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495239061920104460) (lf 6272631660065350516762) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411962027)) (node (node (lf 118209782145171) (lf 7084360458003596869660) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 9150612001129799385178) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 1044942872669519940) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 990895282651873428) (lf 9150548925446248644652) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 134703328297016) (lf 1564735) (lf 1564735)) (lf 999919527894007962) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 9150620988537844842550) (lf 127555161342116) (lf 127555161342116)) (node (lf 14430101703) (lf 8560226075896518934540) (lf 14430101703) (lf 14430101703)) (lf 57731273482311)) (node (node (lf 5435957257) (lf 105562176880704) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1008918474234003532) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 130849266139168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943847)) (node (node (lf 2214764553) (lf 9150422815860589019164) (lf 2214764553) (lf 2214764553)) (node (lf 105015642841239) (lf 1117018059967430756) (lf 105015642841239) (lf 105015642841239)) (lf 1098999269653364884) (lf 136905708437736)) (node (node (lf 14966841503) (lf 819754095744565300) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 134706147213400) (lf 12953575583) (lf 12953575583)) (lf 123710025195735) (lf 3440941))) (node (node (node (lf 1188959098322862084) (lf 3391851) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 981886980865081402) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362498449544) (lf 7674638249566820237332) (lf 114362498449544) (lf 114362498449544)) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 1008926169741606923) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 981901274516242516) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 999890383050047526) (lf 16040730831) (lf 16040730831)) (lf 7583965233)) (node (node (lf 50029725442067) (lf 981870488190664732) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524816023605) (lf 1103503963624030216) (lf 66524816023605) (lf 66524816023605)) (lf 135804653068439) (lf 15973728446)) (node (node (lf 15235063971) (lf 8486457135990288580660) (lf 15235063971) (lf 15235063971)) (node (lf 12953567420) (lf 1044909887320424456) (lf 12953567420) (lf 12953567420)) (lf 1843297) (lf 3424567))) (node (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 8634031095177303195712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 747680007421476886) (lf 129207314784459) (lf 129207314784459)) (lf 16712016103)) (node (node (lf 117110136283283) (lf 125351842578443) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 9150566962934502342742) (lf 12550840499) (lf 12550840499)) (node (lf 14027432081) (lf 936845484885475376) (lf 14027432081) (lf 14027432081)) (lf 1859763)) (node (node (lf 981871590655615122) (lf 9150404810258172526636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855787295844221098) (lf 134705744511008) (lf 855787295844221098) (lf 855787295844221098)) (lf 8120967257) (lf 3293449)) (node (node (lf 125905692565667) (lf 1053941276368257076) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 7305586270103599759372) (lf 15235375299) (lf 15235375299)) (lf 6778806307) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p33958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c946ffc2c90eb137f626d84469bdb12cc0494deb8e4a1d62446c1bb053b035c0914299853a1d2c14c488b902613c2444c41d0d6635243194887905e21ca3bbc7770dd92206358829e87eb0fd41f9870290f30f3c16488778e4a17243ac48758fb61f3a03ac0b9006209f403a48718c0e008a1a6c72d068d0d161a286fb06991f1e3e3843680eb019403a479180a21e423b6c0530ed921ae2638dea90d301946f6405f809a017a0b2c06702c901e6032807882cf019c0b3443780a610da21ac053086911d6035847480ef019403b407b80ca01ea431c4ef09390eb638283ac90b32204438485191022142416c88110591f7e44087de908f2204423400f90f2003a420c87910b1201e443888a8fef221c40347ef8fee1fba3ecc7f70fb11f163fb87c48f5b1fdc3d6479b8fee1e6a41cc841107120be420882e904b2104412480f9082203a3d5c8410f552176435886290a721ac429480d90d62032424c86b10911dc6446877090b7223442e47f58fea216a40dc7f510351ec643487b08edf22243b747f991121fe2376c8770dd921ce43a86ec90db21cc376477190da1bb2007c771001d1dbe3b7800e842f014410b41e58e3e079238ec7050e3935d60228d748c6b1c1c31a43278e160c9a194c70b0651089e02c82268a7f1c2429f412380ae048a094c057025104ae02b812a824f015c093412580ae0492319c7070c6518ee383863a8c6f1c1c31b46398e0e18e22a2c7090a89150638485408a7b1c2429e45438e12150a192c70b06490cae385832a86471c2c191473f8e0a1cfa6b3c70b1acd34be02c8d2e9bf70b246e847f18c22008a3e0c6af0e9d1eee3ea87b790d61f0239dc6050d510676359874e833706743a6819a875b1c7c39d40c1855203041e982d884af019c0d883670562075c19982570f7622243f883ac888f016c22343ab856201440d887b7075537e63a683dc8f3b221c3ce4df7803e10ba3c7c4430acd0866028821881431e3c0504df581a2137405847f385c602c23dbc7b70fe537ce3fe8778842f0ab410b4809911220226f8c2b701611e2602680a10f12221c3bc805f000a1e426f7c059057202c26f4cde9092137b601380789bd7013421b4de9803602c23c9c7930141379e0508789110e1de402f4d558bce3552445c78901411e463c8821890df222c43786ec87570d9c1d54de5823a1f223c5c00f01421e2c3b747fb90f21fea402c7f51009378e6df8dd69aab02842798d550f11378628685b90b111f4644587d08fcf222c3f34ddf90361fd43c347b381920a4c3d94ddd888615aa419c88b106521fe440887e903f222c40f4ddb85e60c626ecc2f306d91ede43c87b7042d375e17983169ba3137c0584773818e1dca3cac1610efb0bcc6e8425584aa02843c587ba823b21e43be404f809e02843ca811c9ba30c5c39e836c8fcb22343f247d18fa20c5a3c2c8890f0920fe3768dd110851ee606587b38082023a3c1c0a100ee1e2444387828ee700e4047476d8f661ee43b687730ef2200c41f478d8f1a028241fcdd700bd200643c88008f8f1ee441f880280eb01d416c878511121f1a3cac79510f21e323e5c7730f95375e00384368f4321a43d04dd39ba61eca6eac2c506951e7e444879e8ffb221c3fe478b91121e2a6e9c8870ef13746446886c9b9f1dcc3dc485f9116217a3c8c7b901421dcc3c84dcd858209ba10bc1d7042d372e06f81849b9308dc1f24db5841235c23f1c709083616bc29e47778eee1f8a39ecdb50fc90796384873c83c7078c0f287029b8f0e546c54dc580c611826e1c083098137060b081909b7f21f46dec88b0fa136ee38582fd064936e63908dae9b6f077c01147db911a1f6a6dac88d0f9d36ce285852e9b63045c19c4daf8e0a1cf2438c8710dd936b63d3882191022082418c831111a1e923ccc71b0eb51dd63ba87989b5716241b68da9907221043f64da7903a369644688309b4705841b84da18b5a06826cfc5891b3b1bb441a888110e1366e2a98d99903a20a644688289b2f0e041c1830b04d9365618c8d938f4e1f4e44087d29b2314342c44d8f803a007c30a4d8b8b66362a6c6c1e9058609b26c5c0830341362638c8575022e15526a4c6f11a91361e1ca874e9b0b0b041354d83857e09b26c0c5af0d66109c25b4d7f8d5e169423f84b69afb142429641dd83ba076c1c24d7b87020e140ed8d79858209b2146c1db051a09aa6bbc3b5070135d619080db021115a61fb85689ae713841fb84909ae31c2c1c8832295872b0c6b7cd6f0cda19cc5654d6f95a219bc5644ac3958e2b143388ac29adb0e341c24d6b89ce06f42ae85dc9ad30e4c3a74d6787160bfc19140a98152008a0efc1dd03be1c0a6b2c4e30921358e27580b09ac303742924d5f8b5612f26aec6f70dfa159238ec71d0e7d356e3928b06907b221c41e4d598b5613023a0c7050e81355e382871b0e79355644388128ad3138424445638ad21be42b14d538e16082431d4d5187e212946a7c4d90911353635b86f31a9716cc1cd874e9a930e546a3c5b30e9d351634b8d43858609ba6a0c1e104d534fe2398690908b222c4224d3d8b561d3a69dc4730b1934e627d8503016134de073817e9a6b34d4574856f160934d62b9857915b534ce28b8519004534c617b83a106d534be0f082bf044d34b62dc8d2b8a1a161a694c2d504fd) (ReplayFast.packedGroup 6 0x329a7a4c4fd0bed3d1e2038f4590e63d0e412852c9e8320944394f3f8886118a79ec7ef02c20db279dc61f1e7321243ea4f3785e203bc18c4f3585e20c623c7c7290f1d3cce2d48e729e6311ac237878a9e5f0e7c1f04f2d9b7a375a795c5fd0c3d3ca6239868c9e4f17f4127868e9e4b11cc2c34f238af636ca6d8c7191b613c8628485710a5d3c7e38c81170ae203c42aa8d999b3214ba78ec5fd049e3c6e23986929e33142c2bd80f51e2f14bc78ac3191e271f644134f118a1a34ea787c5b70eb93c3612783710d1e3c2e42e87ea9e13212430e4cab849e05846554f07804e397e2668e5e9e0b1d341ef4f03846a0f92484c70b12113c063f7836c9dff17242f84efd8e260bdc1aa831910ea0ce277dc39507bd3be63a683e48e3f1c7c6d74ef78ba2167a77ac04301253bce0f381e90e053bc674f839b01213bbe06885049ddb122c2488eeb8b4a3ab2774c2b7050e3b9e0ed826a9db3015c76c4ee58bfa18825f4c497092a2fa2771c76115593b863b28edf8ed22d1a76ec769164d3b6e35586af09113b6602d8562867b13a43ac4335866a1b9419e4ed78b0611d276ac045021d3b4e32d822682cb06bc06a81649da30b040584ecf9ae615a4766c6af0d493b2e2e881849d9303940c24ec78ede1dea762c04900453b0e306872b0e053b0617483930d6e021414f412b836a037c0954ebf85fa0e641924ebd852a03240494ebb875e0c141bf4eb98b6602340d24eb79d6e0f92751c5a91d453ade70f85f69d6b17ec30f4eb38a1215b42974eb18b521d3a757c5a90a793ab628d8598822703640be410d822600440864eab8dfa18ca754c5150fc53a9e28a853c851b0b0c1464ea581961412751c5f70be20f9470f83de9d43187442388609d3f032c0494e9d8dee18d274dc7d9062d3a6637f86389d2f168c28a853e9d2b207c422861d0dce14b2749c5150a853a36396856a9d171cb41a44e8988423a1e28985409d0b10842a24e79872208241954e7790ba1a4a739c5130a7d24261c8874e920f0bf4193490587220c9247dc4270c7123b639e8dda91c709846b648d990421fa2469c6050d45232e2d2847f0b2d22f62d388b582e6166244ec609004521c6033806b1b9e142c34ac835104214ba341c60910e1163e28a859686e7163c4838e7311da1da41b988bc8b1f241c34a883710ba203473988ed00d6019435d88ab120a238c46584a1080622743a485a911a6101c47d86050c661a0c2c7489d8d2a20dc42e86bb1156241434a8837120e20ec3f787b711b222d4358889c91c7241c34a883b0fde20dc3db8e7311da16ac35788d980ce019403488d90e9e238c44e828105aa39e445e48e380ce01a41c683971ced2366382858e916b1a5441d87ef106e1edc032806905020b2c16a88bd116a0f8a455c06b00d21a42452c38d0e9d22460828328911f0b243654695920e39cc4768e8511b2238c2e186950b36165c37986f90dfa1d743ac82c91d1606dc1648e7311da223c035806500d21b0c05888910d2e308406585f2912306dc354874f06ea3a1c7214695920e3a244698e7311da170c03380651d1a22ac3ae87590d2a1d8448487050e9e1da445e88b507220e543f688a511221eac748c0f903293a3e3e282829d1b241c74784e51d193a3e45587589d1b1b2c16488ab0eb93a2e36584df0bdd3a2648388ab1ce623b42e185150b32165c38489070eba1d640db82c909ca1b2c34e86950e061d3c1bc80e502fa3a1e1ca87691179236673988ed1d0a019c0358dcf0b16163446985b70a0e143446c87250ac217bc224853c9d0b019c03585a10b52238c6e788d29d071f943d24e8184c21a9273fc6050c6922d60338069073e0dbc1da88b49cfb09841bf4e7b901a20da73cc389072239de45a88a51ceb0bcc1b84e738ece241a738c1db04d913be035806509dd39be03580691cd139b617283dc89df13bc24f4e6b8eaa0e021b9c37311571c6c2c7c76112110dce033806b00d21d643ad85b70b8617241cf83bb076a238c46c88ab116a143417b83731b52163a734c5fd0d25399e27286ca9b9f142c2c6480380a2200c4008dcf0f1a002410c4e658e961d3425b4e6380860242730c48d09220fc46ac4e5f87da397621b8df39be6017a72dc02d1cb302f402f4e578c161a8a72ac0b9093200cc03c4e538b5a0692728c0390121393e15e84df0d9539360da80df02f9392e35b84be9c93164c69b4e478e4a1d6a722c51b0b4216fc2cb473b8d5a1cea721c17d0302039c2cb47f18056017a32bc6130fe1194632886570e05390630a87029c7f16c43a743fb8b9217ba1fcc3fb07f21c0a71ec3990645374e6e982189c77144c29e4ded852a37b271cc859106a161a71bc50b0b0d38d615e875a9c670bf41914e3189ce111a403c4c9100d38be02b81bb016138b639285c90eb938ae0de81229c531abc3544e278d861d62712c6050c65388e2fd86209c4306fc1e7429381920a4c17643b3876602c270fc2bb037e37d26b1c1bf1ac53876085811301b60c8a70dc5130fc538662f584f09c2f0fa421a4dfb8376015c6fd434386860cfc3814d638592358a70ac2f306d5384e24d80769c2316bc29f4e0f8e0a1d3a706c7ef0dd9382e07d81f9004537fe6ff83ce87df0fbc2234e098b5e1d3a703c1df0425085e02f8dd3042d381608e805e9c071dc43e74e01879e)) (q (ReplayFast.packedGroup 6 0x1d9c35d83730dce23ac7c3858d204b170c470471d80ca01a438e9025119a1abc485889f1d1f39bc0f98e8f10cd409635b88cc8e3b1c7481286b71aae1d84467471d80ca01a40f982830f7a216c737871d0bf60dcc3b0867f204d1c76034806503e60a0c3de885b1cde1efc423861f0cd619b433983730e3a409e48686af119d40966ab90238ec2228a810c305068d407e07a8f20a03b229c3b08d571151406e2018eaea0331b7c24f501780d601a436a86908cff19fc38e501587763e42809c38b06fd40461c08387071a3632807c6ff0cc9403630286ad0c693b6e76d86a4a017032c04a500984ee03023b6c4e505861a843654005800a1db2803c7250a3617442b050058ba23ab2800c0450221366628490010ade3662534c6730ce229a2679cd151a361a2c6795003880e3b92800c56f0a12155a5e0c5a90a7d051e0a38bc09fff1cac301865e9f1f2bd42038aca81cf039c7c74ffd8bd613ca728c0c71ca13fee01d80d702153fe628a85989fef1c0c1fa8ff58c1e008a7f9c3eb092a11d2776c6a11dd9360e0f08d829fe31c942b0405b872e016a7f7c6af0c2211f43514fed83b2089a7f5c26105350a261448fe98086023a7f3cbc7027231227f2c5710aea15dc5754f9b8c923e6a7f1c5b303493f862d785428f6b142c29642198f6a08627efc59502fd3076032806b18393f7629287029fb7063c7ed476f80d2075c3b74fdb816e01da7ecc6fd0a8501e613e80789faf0e3c0bf4fd5904e1f6418e4fd383ae1e427e8cf390c453f3e35f8e569f9b1afc3ad4fcb8e721dc443d4fc98c0618d27e3c6fd0dee159a333cdbd0639198e33386f70cc53f1635b8d689f8704cc6244fc188fe1a8a7adc3ed08e939760f986228ff31c642848f5b0a61001600680051cb9103620687f90ef53efe2fd861c9903093c6404fbd8ef21ff421a4fbb8d6a35a27dcc6b50e9d3ede70183169f6b3a6c75a4de59bca0b6a7d9cbcb027a2f4a627cbc5026a2f02623c12d1799310e6218149026604fc6234c439f66313c09c8c429f6704bc0a28c768e431c8439f4eb987363ae27d8cdbd06313ebe1da8fad87120f823f0c82f0fc13eae2d3874e9f5303d46ed87d7104a3c8274ccf131bb5016e35a820f1d320c8a02cc05b00b23e9e30186649f4b03d47594fa3854e1e423b6c76d04313e8607280db033d3e7e139826d060a3e761c683809f370acc10c4f998b6214f2702c4f11c0a205a7cbc6c10c16197a7cac4ad1f270fc42444f918e4e1d6a7c7c59303093b2e1da8eca9a8f0e3c6a34f8d87fe1c0a76cc5ef1db234e27b4c5010be53cf61cd81a11ca63aee06c81849b8f2aa435f8aac9b43139434e83ff0915253e69f88f390ba20da46dc85b0f9d22b6092834e8dc71c3c38887130dca1c3437186e10ec61d843b2894f10ce21943f7883911e622b45158a8b11b62c3c7bd83bb0b6e170c2e785cd0eb62bf436486bf0b12161c0588b1302ae11a42398ab71ed2256c0b08ebb14b522b671685c9073e22b46d08f7b076a28bc50385a11d5a055c1b64da19c5a0e7c2e48a95142e168475683c502ae0db452548ad9c5a21dc164839f115a22fc5548a170d8e1afc1e683c501622ab4525836b06da093c0ab8161131a36844a348ad9c5a21dc164839f0b923dec1df83b5147a22b450386c70d7e0dac1b680b11482093c0ab816112fa24d46d0c39b01023682479c8f3165a28cc5828a9b1ef60eec2db85d10bb617643ad8b190d921afc2c4858701622cc40ab8473157e371c4b1816114ca3aee18283890701253e4a788f3165a28cc5828a9b1ef60eec2e885db0bb21d6c58c86bb0d921afc0588b310d1a1a3c2398249157e3b044d2824f13ba29924a7c94f14562a2c46d8b0f1ef60eec2e185cf0b9a1d6c57e86bb0d921afc0588b130d1a1a3c2398249156e3b044ce824f14b627761c48eba929f38b443b85c90d760b244ee8f8d1ef60efc51e88ad0d8e1afc0588a41129e1a342398935143614047be494f9ef60ed4503839f129e3cf441d4f8d93ba38b443b82c90d7622fc5548a170d8e1afc1e683c501622ab4525868d0d1e11cc234824f14ee26342d58501010a1adc25e49dd90ee1aec7168f8d07762aa454a86bf1c8a27745564f8d90ee1aec51e8a2f0d7e391452089dd88d21a324a7c2c90d763dec1df83b5147a22b450386c70d7e02c40b08a411e1a1a3c69d897d04923b0450d46198f9e1f643b888850c321ce2491c92301de03d44a74923924603c44ee4d9f85ee05846cf4f8b8b1220c40c94f6580e63d927c4c3890e9d3e1e39187589f0b144c7c1c72d0e0537f62318dfd08cd3e062fe861c9eff1b8c3728f169efb16b42f94f7b8e4e0eec3ae4f798e960f827bbc74b0e9206840cf803f01250a36302873b051a1a8a7bac47f097d3d4e3018f529ee7203c4254f718e5a1582750c5fd1d421a327b7c30301fe0ca27b6c6bd0c021a327b5c39b0d6e023414f4f698b5614040418d8b0e9612f27b3c413084a008a7b2c1971b5a14ca6fbc0111bed3d8e02180969ec3333c66c868b19c53d7e2fe861f1d373a6c4264f5d84020a626e9cdd300bd3d6e40e88290aa93d66127811718e53d5e0788f209eab182c35f86aa9ea719ec3194c93873e1d6a601c0eb0a5d2ff66498c03092a2ff2649c4970932324a7a8c3ed0f153d3e16582849e9b1be46d74f4b849e) (ReplayFast.packedGroup 6 0x3a42778c6ef0e9d3bb673a8ed38e7a375a765c2f31e81384e42c88610d25382e3b4876b13e138164e6876713a937b627e85ee9b33107431c4d8d86a23cd26bbc4ff083e13026a0c3551e6934c63ec8f34999725d407c8afa998f21644304cc58eca2a62654c7ef06e1328e3f38d30993f0d5450a41cd839a06420f0c1e1057e09ca61ec75f0eba1c8c3b64c3b904a3aca613c66d1f69309605f8e04984316b479e4c1d840e382a60ac7111b3130462728eec981f06e47654c0d8dfe4042604c6b11fd501e601880788edf01443b7428d8e960a32485c5a51ee923863848f8491a702ec70948d18a123c7a459c5a711c1226e2628ff2913306e47ef428981920a2244bc02f1fb521a63368eb48f9b0b1c769479981963bc238ec0cb1bd91a6e05a88688cf30e246bb429585fe404a145c6ad11a5039e0dc80e683bb06e472441938d3e363204dc2bf1a81026680e874900ce01ac03280690e3a19e404c86b10d5a227c47f81f305061ef43e187e5101e23ac25088b70806101c46a8193013630846078c150d2e09a41bd8213008a150c37c875a8137064c04c86790d5a23fc80e871d00ca01ac03486b1113e07cc14187bd0fca23ac45b8da50d12124c03381dd1952331404d80410b6e025c2c5817311cd07760c980990cf21ab447f901d0e3a019403580690d62227c0f982830f86203c3de87e511d622dc24f8da50d12019c34b8269013a328c1bd81dd0b6e162c4738799112e244a0eec4ed00d6239444c85e51995064e04c86790d5a23fc80e871d00ca01ac03486b1113e07cc14187c3101e127c3de8da50d12019c34d8193181607742db85950b16239a0eec4ed00ca01a44728c250bca22620c9c0990d3619e435688ff203a019403580690d62227c0f982830f7a1f9447588b71b4a1a243a58067013616dc2c588e70b2a327c0ee809d8082084a04dc06b00ca1c74034889f05061f0c407849f09da1ef43f288eb116e1eac6d2849300ce239444c809b2046239c2f2858a8137019c03280691126025c0c980410bce331a04cc679203a1c74249806700d60194034889b12160a544688c3b1842303c04c8d83113e1ae460e88b30fd623ac45b837b186e1d743938725115e04ac1998c0081330194034806b18421c7404c809d013609d435a828b11fe309c73782db10ca1f34407881b093e13cc2f08c3891df1be43ae48d1852a407433c889b12161c74249874900ce01ac477889f0d7222cc3d487eb106e23ac45b8c091126234481188e7091e373c1f883fd0a7a2352604c06700ca064c0ca80f901d6235460484d90be623d42f485ed18793026246848b0a2a0fc42a148d180ce01946c188b5015e1394270826d04de00840f4848f02e616646048c11181a1be446848b5891a122c01083fd116a09c2675c4e50e921d643af86f906f61662408c2c30ebd00163248004852b407433c889b12161c74249874b0e92204414a8ceb019603242f9889f0d7223d445987eb11d61dac45b88c119ef0ed41f04ceb92160a5438e84930e92019c0358ef5012a024c01f889f0d7222cc3f5883711d622dc47088e70b1a373c283854311a923860b9859a852b1c7404c809d013601ac032806904ea1ad414a829111fe33dc6758e6f10ca0b6c40787cd093e206c27985e119e9204680e86791136242c38e84930e92019c0349027014e032c246848b0be6005440888e1204a025a408c8110e39409e485871d0926019c03488ef012a024c0098015091e122c057826d204b408c44f86b9116e22cc17987eb06e1408e3a58749203305cc47ec5990e020e12477c90b0e3a01ac03286b511fe39bc432880f093e13b4472881191ea01ac03286b511fe39bc432880f093e179440848eb80ce01a473a48e58e9217ba470c0a5014e09b4010848a913719e4485901d0cf2226a46fc4eb058602c2468c6490cd20dca44dc71d0b6e2044249806700d6227c35c88b3106e162c44d88e6916701ac03280690f6e203442e828309421a4c0f684030bf2180431b867d06e5226e44b889b1225225e3b185c311e920463a4806700d6019435a88ff1cde219440788390942162c201840711ce3a9c46a4679a03a2344408867900ce01ac2db88970b1623943b388de912f19e438e874900d6019441b880d11c1204646885b700ce01ac408858b106e203447548118d5a1ac4468901d0cf2019403488eb10221f143b388990b8622cc45d889691d71d2480e871d00ca01ac33c88e189de226424f84ed0bed237e2e1889891a3407433c88c90ece2262466c6fb06fd23263a485f0917707cc14148998e3a1d24035806500d223bc35886ad113223ac0f982830f7a1f0c6d2880f0942100c20388d10a7a019c03585070a2a163446f48b3a04a23aa33cc71d1166019c035806500d222ec73786911eda1a4c35d83730dce3e1c33c87670da623ac24f85c3101623846d2858c8cf31c8c35a90230cf21cfa45dc71d00d60194432880f093e13b43b084ef0e92355c2fb88f8916701ac032806911661a4443388650f8a203c80c82809167019403488b30daa0a02459c06b00ca1f0c40786d3093d1c7638e86b3119a1d84467889b8d0a1d0238ec71d0e96019c032806911921adc357889b11fe23f4813828105960b5445d901710ce1fbc1ee839f076a0dbc459502780ce01ac03487bd1b4a216c3488f6d0d26))) (q (q (ReplayFast.packedGroup 6 0x43a42aa51b5880617e431050a3860a428a88ac38f003a44528d9c77110863caa8d8c719235f0bc470151ad90de20ac2aa51ab85e20d4c07a8318a35314348d3c2f10e3221628d2c157033d468e20184690971468607581ed0651467e2d88e3aa33b17f4347519b83e60a0c3dd831ca3333cac3e2c7c51099465e0f98f5ea32b36f43cb51938baa11e42cd5191822e1c6428685b91bc242ce8598554a31f13947c68490a07b13dc81e518d9b9e462e479868ca31310fc36551878a6640bc7c0518588e612728c1c1f3215539a623984070f6a369c411815710ba39a41c2482d8a1a20b28becd79070a00748be482d8b7220b46f051819b4a210a8bfc3f9088d45f601085251de545ee20387b522f340bc3115177880e3d0a78bc2f10a163c5a8bac19f034200fc08751738b6e15528b8c0af0586391c2ee875ea2df038c093516d8e461d6a8b5c0ad0a0945a61cf82490529459e28e905e9a5b42cc696516589c612328b1c2090c6d458628e8702a2bf1364246515d9b4a16228adc10104220ca26c4c50d0b7236228accf670c65455e37d873ea2ab109431b50a181ea42828a9c46d0d194546271848a90a7220c429864aa29f448c4f951218ec64482839c6bb0eb13c8e07a8f229b2f41cc6cb51458e5245128a6c44308c9452e3018636a0d3110c83451499e1e16228a3c72b228b110c33251438e4a43f2888c587222216328a0c3b51df544fe2db8586a27b1d240cf513b8a16162289cc4731b4d44de2858d3aa26b082c31d4a0b86be282a899c7130e1e284a898c9cd06b226e2897c41d225b1a1c319512b8b661acc00a808908564172884c2f10e260cda4e5cb1b0a162baa4dbc9e313960d644db4a0f941e4422894c30b06fd44361b0835d2219449e17f8105064944963b191238ece280a890c76113e144460ab9110a23f180435e868e93cb15fc2bb89e4a23b0c2c1c0511b8aea267a888c5b722214466289905ea22f0e3c1858023222b05bc6bc50d9871e43bc0b7838f21de43640b58124a2270f1439390a286170c2c1868022941b1c4c3888a0ca22341cc87e510f876a0f7a886c3531431442e1cf875ca0bb417425f5109946a0d4454e5107841618da6cbc3b51b2e0e0c882c2c30eb5436618283c50e4e43641a751038bba4406275875aa1ff0dfc0c98702a1fb0ed43ae50fb87e2122a87cc72b0446180c821c67d0cc11bae28386eb2086150a87bc3af2041283e1aa835f141d40963599024a1eb1c1c3598d46a1e7055c2c650a3a1460dfa878c06d050143be18283c5070143b618283c506fd43ae3b984609fef1c8c7fb50e99b7a20aa416c835105a3622247c3f1091d42ce4168834987b0e2461e90b2a1cf048c2b550e580e63652753c5a31d4d438e2d1851521c3109c29e50df8dd20c6a86ec72b21b7183c38150d99b060dfa86bc1990a8535e61c28d790701435637f837e9b2b0bc407783531b2a0652869c76b12c9434630481fb0c69433e1a8897ea19b1ca438150cba1523b92864c5a30e122292863c0eb1d2d2146197886110a2192a862c5a30a2a0124861c0450a8543063b28a7ea17f0c141c34f439f023d0c42550bd8a1642ee2848afea17319ac3a04dc38b66370a85bc4071b4d42d607a852e9d2b101c74a50878446421a811c01d04d933ae37786f10cbd22d63a4902319d622d2734c2491cd142ce1da88cc9e2b3c5429a507da0fa212a0bcc179079223bc2cc50b185e2380c6c650af873e0ce2856c2f10e2e1dc244ec63b0c6a10ac44e50ab85e20c5a854cf390639429e395834a9ee3146c7b850a58e56420a848c38f02e64242851cd832041428678a901ea13f1ca42218560a13b0bc41a88316a1370bc41a881f3062d3a6e0f985fb05e20d4474d8620a13312847b98620a12f010404b509585e20d5418b50198b4e0e3c80c4f8d87fa3e32849c073094142462cc86f30e9d423e0f98073050542363ec831aa1170bc418d508987120c141d78380a10f1cac81049418ec61d944a05085909621343ec882520fe0c6a64fc35f193d420e1118664a103081414d507f8dd614ca83ec8250a6941461ff8614998b41443b18cc4a0f71aec1cf875ea0f30e7c3ed8336a0ef091c72882a2a0eb148c0bd8598a0e71bec33c507189b2122a698c0f91a6141be1e2906d8e4e1d72835c4071af941a6394865ea0cf0fdc270848aa0cb117401e8464919b23343ae50638ade2c0a418c8311b9d41866d68eb2a0bf1c94381503b872640ea82ec49109b2130282dc355147141666d48370a0af415c3b3876115d5415e574876315f5415682a87690eca1dac59a5055a0aa1d8c3b08a9aa0ab2ac43b38a9ca0a718047095051955e1dac599504fa09e1d8c3b289cca09f27cc3b589d6a09b28043b289d2a097007c00a810ea093217473450479e2614b2822c35f06aa2842821c0eb063141061cf8336a07f1d94556503d89fe02c281dc2e5054540e628e8022a06f0ffc24850358e521582819c73d1c2940c6299902f904a212a816c727068d40ae3918668a05307a40ed8634a04f1bf437b8560a04b10747a9501d8c0619f432f5013869240460da80df02fd3fce0f686389fd721f46de881f06321bac2974c3d876a30f27edc2050c753e1617282050545331e38b8cc69eeb35843814f3d8a3e1c0a6d3c50b1b9e369c2964f1f8a3e047c74648319062) (ReplayFast.packedGroup 6 0x3ec011522f86020c0c011522b860e48aa916c51b242948ae1848022a4533dbc194830100454826082832aa40b482490252278e5a147c1848702a44b16c4699802301fa14fa911c701068d48861878702a43f0d5c512521d8eae06f41a24e8d82423a3290dc0db01ba1c0a90cc6b10e9d485e18483469c9716cc72552158b4e165a502c2f305e22812909c0b11843020461050f58a46166247ec39b0c0a1ac413086a521ea05cc2d388fd0eae0e0a87ad0f50c0a1ac413086a50d52139424483f1040a18e2908c6b1241f0e6c906c5ad0e9d0ece397905487630ec41d95205a40a2a0a904c57d2411482e290848aa40715f490152098aee29ea730ce611abd481e57d8571162d48162b88a8c9cc3398423b8d649417282c3978355136d26562be85771329480e2bb8ad8a40326642b8899ea3fb3f4418b51b78b5a46da8fdc5671c561582643c117190d47de50a8117151147d6337867313f540fe3b0903e93ff1d844ff49b586c60d6c4da51f382e616728e3c35d155546e637c853ca34726bc0f989fca1470d74558401ba38a16b400d87092145449e8869126a2fb17f43464de989ca37a2893c9d706ae2702859c4731571327e1c79126931721f439c401ba282006a0bcc50b0a122bf200dc01b238a05e438082ff060a327c3b28a7f2346262a64fc179060a0bfc380801b238a327c3b28761142e27548d18ee30a162a52848c1171915327e8f8801a93a716dc7be498b93a62a4c4c58a1503e6327c178850b0e260c5c3eb861923713b8e2fe91ca90230bc48cb417982f2204400d8ee30eca1b8c4ea8a81152a2ab44c681f30a1617f47db9091142d3b8e3b0801a9023006c8e285ad071e1c2c0bc8811236d39a68f1832290231d944088ee2917f1d943b0898c90231d843b286e321b247c41c78a95142e142c408835b238e1ce2408d0d9142e2a5445f90470e160e3c8e2866f15521c8c408917d151639a40ab85b721652a162858509150943668e283c51c5a43628f8c76123a71d94540401b80361bd48e285ad21470e3c85151cf8b5a3bfa8d9c39f1c5946c63b48aaea347170c45e401ba346006a8d7c3b51c59468e40891c49db329e43b48ad0902316b41c785c9208e204476c518d936607cc5014edf9dbe2aba88bc5b70be1300e2848719022e42cc2aa81571056067c40f8c02a22b17f40f982f12365362e1c791c502e635e46c58019016211e42e088b28037411c8e2838f0b5a006c1da83e106fe0adc136801923e247ec37791b6a22717347be401ba38a16b41c7801b0dde428e3a78e0f0d71426e2db85f2a09b20fc4345047871e0f240b583809cd316b41c78811116a17ba707d1c5122316b47a4401b871e006c48891fd23f2383c8ff8e69078a428a734ce6913622abc5678a43080e411c84d4e698bfa39a453c899315723d0c50e4e0f803624448fe91c5071e16b48ff8e0f0e1646da707c9db1cd24132488d1c5071e16b435c8e0e8037355c8fe91f900361c2c46289110ed242445a389b3162e474c52285fd23613d0e38c91af213524468e291fd23f2006c38588c5131e2abc54681f30bfa24440ab90911e862862848c38f22253d0e8d388350b1216dc27e8f7c92232a344c7838f21de424450c91a70f7d23164eb80898ed2280a00dd1fd23f205e48e29115071e45f400d91f30e060f141e385f912220c4404487691366291458b91b123a502262fc816b02f247144c78ab11432231454681f30e320bc48fa886d011221244348aaa922347fc1c791c5222a05e48be801b23e60f1c1e2816b02ae47f48fc8f430ed2244445a8f7d0b6e47da7a1c7030bf20e3c8e291f3078e05ac0ab81790b5a2ac44628aaf13ae47d445a91cf0112445c55581df0cda1af41948f43231a06648d151ff95061da457d51fd82f23b7676e8a96a3f70ed41bf83e1056e43f46fa85f690230f1c408837ea12305e48e2838f070235e41c28d8b22fa0f1c1e4801904923b443a188b505061734036875909ca357a044d1c502d622d41c7860f222e02247be85cd206e3f8c0239090a3f3142c2868adca3ef2bec5228b170a1642ca8fac3f507fe42428e7c101239d47ce87f875aa3e322d48c9c5ad0bed006e0b5838f0df2149400d83f507fa4244882c3c7220a0dfa848c5ad116a12e40418f7d0b9a02c245ac50109f202c20bcd1c5071e16b40b985c3070235e40bc88b321220f1c00c88b51b16464c05851ef8b6214fa580c577160123ce4798d3aa3db0d841ad89ba9dcb3b9418b51eb8d1a23cc2c551e98e521c0c7fac60d1fe9472e38991caa3cf183c10f8664a3cb10542a150738b6e41ca8e4c3c52391478e0fc82070045478639582230c1a10f433251df888219928eec44308b9476e28e860d2199400e203907d20053b0e28e8ec2a3b32cac8ebc767167d377e6ef84f0a33319cc8cc8d28a3ab0ed482a51d39406426c52251d18bb21d628e7c207065147366ab9056a3970bc41aa87711e8a186443d83170c361ce27dbc2f106aa3eda8e2d1412389472639390a2a38f21f48d0c845103e3cac8d0852ea1671c6485951c59aae41528e1cf130a6545768ae87ce9c07380c18d50b3822e42ca8e0c71905e221ca8dfc5090bfa3d128dec2f106a642828ddd02f200521d643a8318a37320943da4ee59e723b92859d0b30b1139ee73d849ca36f1ae43a750e98632)) (q (ReplayFast.packedGroup 6 0x2d129b1c76b14314d863b48aa4a6bb1c1c384935d26bf19c43398aeca6bb1c1c384935b95de4d663378af2a6af25bc3368974a6ab140c2fb52b5806a4ad29a9c72b069d47ae23991eaa6a30bcc9a7c24f06e14d36358860b0d494d2e1be81dd21fd4d2630593478d7e1a929a2c1bf0bb938fe384839b1c7d4d0e90d8022a6831c241a3834b037648ec4708124a67f0e4c1dd8e6ca67b0f148434c938d76324a99dc6bf0cbd4ce601f8096a66f1afc80a53358d6a083c7e45333840a4cc635a8634a1c316bc8705235a46a008a997c7250bb61d72927c1b9249d4cb639186bf0cc14cae28d83fca653179c0e95327809a02f415280a080eb0f4c1548074a64b1d243a581a08033008400c8013071e44a24b3c67312cd4c8e38485a30e9d4b3e2d085ad02fd49b62d892ce807300e493653219e6616a498fc0470a79366e6be85091b354c762868f24a6371ac4130838306fe1bfc07288990d5135d60228d75021205ec1c053198ed613ca98bc6b30c754c5606c80dd0b314c4e2d88542a62313f482a530f8e161c0a986c6ad2259488e588857115e9103637c922280171914005400589aa00121f5c02d07d6126420680b5816a017a3c9c1ab01861e4a985c6cb09d61d72984c2c304e54c1e111823ea60b49e43ae4bcf8b5e15121dbc3b7220d2f369828bcd026e04d45ee4bcda60a2f340a68bcea60b052c0a4813319154c0e00e81089233246c3b08918a6030e540d052ff9de609aa97ec1b706f6390a97dc4e31f254be62d485f0a5ef16040bf52f59de6361287dc4d921f54bce17b836c930b25e46ed8984a5e306f40944c4f8282310c6274219855a0862925cbf5065e2fea401c4570bed1e4606f924a886f00ec087400d89c20fdc223400b900610dc005800d0f214bbe1f89150a5631ab495852cb8c064b2a10cc76f04314bb61c98e6ca5d716842e18598a5d3035c0934fb1837604a26f8c0f51f610a561c483b1052a37c41ee52e781f23cd2946c5c9251a17d2971d2e31325379605e8de500bd4b96178835521414b8e3b08990a2af0124109473f8412455c191874b0e7d4b861c58328a5bf113412052dd8412180c191874b0c694b6e1c892d987760f7a96bc1051d7d4b56923856a87ff1bf42cc859d07fe4542969c7250eb21744968c4e30911480638086fb0ac926564ca9200a59f34cc29e4e9d87720f8a39fce9d0e7d4b361c88e32a59719f431a52c9841238ca963c4870b2d4b1628f8566a58734bc11f4ea58e9a17ca629c04918a512a62548ea4a58317449164da99b521622687c6490c86343a95fca3f15560d444fe4de7809a379a95ec4d31c2d4aee263854f1c2d4ae626683ed08694ade137826b03d21a8a95ac3e90a56102a73fc6ad0d0e39fa959c6b10d0e18141028634a56318143524ff98b463fe2957c41b1de93c3e1cf8f0ea55b1a0433152ab8c163a02735c6fb0df205cc45e838f1cd51f1e0b9838f0701075626a81d50f8d4aa6350848aa54f07cc43452a58b62361a097c12f025a2f5a951c2f30ee14a8617787709d8f3b1c02f487585e221d419d4e7d871a39f294fce8104c24352740c6b11d013e161c98f849bdb16ac6f64e4b811a392a94ec5ab1e9147ce2d391f2a3c31a048f0515b8732456a47dc6b311f530261c68c0880f302e403c490b8d5e242a926c5a7249907fe35a81fe9fcf0e2c7f34f9b8b523bfa798c06b1e6112ee15e82ec897312ec3a484b88f8f19243e38f9a85c30ba417080b0a53716a42fb52998b9217d293ac5a124e94a5e1da83e105d2365a94ac1c91b5929066ab8a40a5270e5c1008322a5231c8c364875aa51f14340b08588a51b38b443b8eff077e0ef426f874d016203441f2528b9c9e1d7a944c63321a23d9a943c0f91bb54a161cb874ea507173c2f952819b82364c6ed527f8eb60b0c882838301ca05fa520ca41148549f623c859694831d845204dad8a1603c42978dad1b8149ee1ef9279877e0ef40585277877a1d6c15e8f78a4eb170c2f9527389be1d62887c389221d28563b28a14a20f0b8c1f1405986120c1c39580590c0647847b39107245549c6352809b0cd13f1e08f8fc6a46b48ac91a526f8df21bec074526d818e024a935c607083218ca898ca0f2261449e893910da21a26d2505ca0b136d49a61a282290c6a499e37f86f70691196632c87029ca70e5472952658a1614ca931c72b0cc9498628a8519030907fe30481ff0c6940a68148272a4bf06940d080d91da94976023810ea4b70c240c25259804605bc88e51618a3a100288dc72d22c1311e127827e97a7446c4d34bc598862f4c6238bc4a4af236c3475255871e4832929c7d9110a1ce2928c4190a2e150a79ec7291e79493e0df8380a49b05c487a42b7856e09ba7c1c51b1f053406127836a99933324618827d1a01492e0da812491a700cc469524983b609c27f3c2ff064905167f3814502622f3a923c1b501be048a859c1b703093f0e57f90b31629314e1f88022978f491c6298fc3178d491e9238bcf027e31e2923c12d025e2f5291bd23712f50ff61fe8488a48b0d2c1a381bb024905a60b4819ea483169c29181712482490e8a8859ca483169c90a8599091605c405450bba3f242ec570523f82da166291ec72b24561c0a91dc34b2473038c3815237938e093c50052358e5a3cf2919c6350dfe181c30483292463) (q (ReplayFast.packedGroup 6 0xb94840546381f214d2a30c61f1e7242a2a2fd45f13aa280c1ac89bea8bf517c50b835f1489517e1a88355156151763948566a8b7175471345d38ba631a2a2cc6bf1cae1aac358809aa8af1c9c92254558b5e14f212ac06904a9514e2b380d723f5514608b833aa89f045c89850a985e60c6a434d0a910d151363428720a89732d463e813317b1512611e9447858a089a10cc1d7043151160b081c90742370474192f2a88711cc479868ca8830584979543f8bf6504a3c4c6ad0f11503e72386a5073e503aa1ec2f710dd437e0f988451b7a437c30f543b83e621146de938ba716187aa1cc1e3061d50de17583e4a86b17ec38a86eca3fb0bcc8fe4d7f8c0a4fa435987891216076c020828f1afd50ce3438d52a8631c8c2e6942f8d8e1d6298bc41d262d3ed63378fb4a85b05f40c181b90b2d32465fe8c90a857004c00e810a9c430b1471049df820203ec7fa4925924a03c407789de9daf1c8c3ae4dff9bfe1d72267c4cf1dad3ef680184c71f7950a60d0803f033d37ce6f992b882bb01ac0ae5427849e447aa12c407230d40e606e9038a7a74f4c1a24f0b8d1e3c2c1b554238c663894303905ca84303640bf5195807e0242898c0ef06a605448ca8f34941f44c45074f958d520a842728f94941f283c4f945c58b8a31a27e0c6af1f81507e3778fc4a83b0084135827105863fbaa0dc6830c6d50663588261071a0a82967d2cf0e9d505e3718738a8070404a015289875e422406f8348a26b4a2486886831ece44d2807cdb50d0e403aa0ac6370c761bfc3a58328a827101c30e541188523f828aac6030cf64552a07c24906d550361cd819ea817110c956c2232559502630684450cbd501e2218fa6a80b0e5c1008e32a80708349705401877638b29ffcd8326a53f5e7eb837e9d1b176c74653f9803e00540844fe59fca03c407a89269fcb254c07789e095a73f949fc857d0afe2b4a572c57d15c94ff64ba80ef14054fe67f293f9160d4fee27e8d58a7f33f942bd8adca7ef0e241ef525b860a496a9fac23107c54fce37c870106913ee63838fb89cf7184488d4dd388e639ec98e4bd5855a374a5e6cbcd17a94fc607c8e990a691eee3dd8316a50b1c2c94253ef88362f3a448c39911214fb62b7906aa7d71ac413086a8a7d311fc71453e7841a041c1944d7f811e02940658d7f04d94f96065808ea7c71bfc37b8346828f1ad410292ca828b051409e814f028d4f8602a922480eb063c03a53df872a0f82403c0c3100d4f761c88dbaa5c30bfc9704dd1805a400a3c4c6050c7119760688dd08cb31a84984400380061e22255c4ab0e9d195632a865d0e05194e3298658a7b73e746c183868d3f1d4c34f87029aab06b46aa4dd1857a37429ecc23b045e198a5f7cef304e52f9e0dc875c97cb2fbc5f2814d17cd4f5e05f8de6888f13a422353d5858e13a436553d3845e0f8a91cc0e1247135562648d54a7a3015406680b09d8b0fd4762523f837a049287dc02b200702fc02f4fd3818a1b742794dd380d23f4a002c2b30009002625290fa8007000c0048dd291db23b46ec4fb3873602040d24e8b864636ec022810a939327241b0835d14f127264e4836313b52b8e2be857f15c531e67f6824697ab3a2c5ea8cbb027231e2745cfb30276053c63b4951871a25424bbca83129203e44eb4917a4563a2a48ac977122e03d448a497781de03c44bb4c698b4e48fa632c50d23152fb60f9900297d32fa46324beb97d631a424c8bec97d7126c24a8bea9ffb131c7fe53cf809210ba9bfc03f0221310e02187070e12310a627c0470221310e1f8937e969304445a449519ada06dc1bf492592a203d449246958a161a542c34bcb81ca05f25e2c909072a04325e1cc43178a313c5e1813117953ca63008f28a79b144c86653cb844e09029e4c1611e193ede3898fb6a78f088c12253c58a1215bc29753c38a1603c42974ec7809a3b1a9e0c5a912113aae2108eab1d5d4efe2108e3aa77b16a47424f858d6a3e128c5c4732316161a6a5c6b71a954eee37d86ff0cbd128e03984a2a77318047a8c50d215905762668f5082b305640ae878aa01f1bfc31b48058df6403a3c9c8050f254ede39593b58446199437f8346a7670e241c1533b8e46182c99d53b18a36167a44ec6b311394ebe010801f061d4eb63598632a757143423991a710c21a327ecc5af084e3f6447d50db8e46436a9c4c39b27113026130838d18124ea615080c901214e9e1cb820105354e962e88deaa7471d8c3b08a32a7431d142fb539f880e3e029cec5d924f11f1614287c50c414e6e3b489d6a7274e4c4f153998ec227529cbc363139d11ee23d86a2a72b39342b250838de21bbc221908293eb47d44fa867113ed4e4e20389daa72310fc2b3538f817e02f45cc538d9bde1982543c765150d4e2e37483168fa31f443ee538985c20f829c3d38701ea1c14385857b0afa27ac9b989f2a70f4e1c384870520ad4e1e382870926e62b743b08adaa70b17ec41fc83f0c394e0e10a8240a7031d84540537f895a10ba731c4b11cc54df62fd90ac94171c1482a49b7941626dc512835115054dee3a285cb0be14de61108346a6ef259407c8aeaa6eb03e44b253738e8a3bfa9b8c7070e0a1c249b4536f8afa4d72572c57f15c94db62ed8564a6d7255407a8928a6d32bc49b3cafb0cda2bd29b2caab0ed2) (ReplayFast.packedGroup 6 0x148aa8ac6bf1f0d544e20a9454aa230dec0c0523180aa0404918550f81ae049291cd239024905265e8814918f52f5e09c813517ad102e1f4840a83ab0fa40ea550d85e63ed2a85c39507c953fea7f8328aa131ac435255078afa03c483e428580e60a12874c11705e243a2a82c2ff268516d62da874e80af1c1c356874e80ab015c02a8bcc9d27168c749550383da39faa80c581091153fe38085428f33067c3cc819aa0ff41fc18c54fd8d7a27faa7dc41d261953e63408462a9ef04141cc93130e020c92a7ac0eb278953ce0f68d6690a717ec42954f188424c32a77c0eb0a8953b62fd866d0c3953ae380852304d20e1287bc5151a6d04ae72690f7025553a63a492ff8d461aa416192fea9cf1d9c53a54e58ec22992a71c41d2759538607893c4983b1c2490d85391b6d005e00f80171d7e307471954df8de61bd407445ef8e8a17baa6ec74707c9536e0398be4a9b3139c3ac4fc98d663f222c8c59109c60ff2a6bcaa50ed22cfaa6ac763165142de23990b6a9a71d8455154ab9e5621244419416a46b34cc2a1511ba23648d253ec50d14f9226600f8898992b1c0c291c5230a42008a1d0ca4515620e8453a4c918eca1d8453b4c018dfa52aa5fecbfd1922300424d8c94a7f71adc9fd44f387260f82265c4cb0dae13caa68c5391ac1533e30086bd231540068008c4f0c7153369f584e51d01532e3409068a99334d459a8b170ada2bea9cbd397154a0d744fc54c78d62184c12f86a4a98b0e3413088809faf3f5c1c354c3813637341a352a989ca4aa25e5c52301d10de60db83791795378e6f187389c131c247045343876a0e241bf4d1b80aa00ec9a14d0f807a10ba683c341288d33ee37c86f70b321d243524c3f9a36343c6704a1f943e15c42be8a2c943f287c2bb8a2484f333ec61f82791a0d53064bf835312f54e5e1b09396a97f26bc4d9866d135552f60cd81a50b4e42caa56c39704020caaa54c3b527bd41f6203907d28253fa625e8fe9096d434e04686b720b938162868161288537062728f929b1b1c9c2e1875c95d70e6c1c989490ed225d23b5c3cb252117a687086fd11f507361cd94b5297a17a438f90d3296a52f4a56871f0bd238141c6876b14ce0d743a681cd1b1a03ac5754d8d96360f5e0b08ddb0f9e1f5c3f287ab1bb20f5c6e041cd9636058429380f9250e36343e787d7146a36943f287ab0e5a07323b5c76b0bd352f4a5a83930bd21c7c54e45e9a95a0e4ca5e85e90e3e2a5a2f4d4bd072617a43b38ab08bd31d9c1c985e903ca2a022f4ce0507360e341c987670af6251c3b380f91b6620744138da50f5a292c0b08dc10bd244ea705cf131b653816a5a8397072638141cb94b51c154526a5a90549b1b363439e94a89397236429941cd9bb207341cf8b1b13964522575ce7315d5494e9298ddaa97b0e4ca5a83b291c348ac011861311c152ee20e8788a973251c07789d48223007c00a8110a96f047c07454af86ba52baa5ac5c929671d342f84da99b524bca6ead22b0e5a375448b54b18a263abaa57c363138d3a6674c8db2a6d74dac07880ef13c552b61c6839b14a952ae0748ff494c729943388a62a9530e849794c5598aa04bc63d54a785e63d7a8acc6ff06124562a52cb350af62bea48fd4a512520d8c48f54a586c20d744a44a558e9a4e5249eca55127a03e44e254a38c72112c31a53958a3617448028725272952863ae949f836e37fa157c2b1055e333aa4ecd2f044e0b1c958549b9b42165aa4ccf130635525e28d85d1200a1c943ae905f036e2f2aa4acaa30eca2cfaa49c5d906793bce3b187611609078637f86fb0e023bcc0f093090cc150b6a16859ca9231d9c56854598c165162a37c5a328dd4a261849288a01f08248074ffd81863ff29e6c7092799420e3409082a6370e3498d532780d24c9a96ec67d25b945c600e91708037185c00d5109815644227adc4cd1eb551e635b9478a83f140c2fa54098b56507a70bc4c71c2d4f9e3949408a7ab196c9ea5371872e4f9a9aec0d1097547962d791e4a65b182c996530d8c0a4c32990d35d26e102d601380b48953136425452bd8a964af27b4c5ab1ed1163e2d1858e9c4b1ab47124dcb8a264c8239fc1b51b951a16342873e9cc7032c731527f8b521512601c571180549661e3927ea4670e649195241871e496291dc309247545c60089240a2130ef48b849b586c226d26cbc3891b2d43761aa91089aef0c1c86e407f80fe35da6dbc0451b6d523e084810d008e3a9a73dc5ab0bed0dde02b81db01ae011401182c11b0a06ec7388377053a39ec092548d87b61d3aa45c10301fa3fd2a44c5ab0d6613f420e84b6a90f17442d1900720ce163aa42c357074252026a3c6b71a8d164e38086f921fa164c33c529787124a5a8c4c7250eba427c2b083bd2311520e1ca943687df119c1f78464940308940f549ffa90627fc6d78a00a90727fc38d8a00a9030bdc6d8547f824a035c0718bc09d6f16b41ca8eb71df544d63439134a8fb088411186caa0271c9c8778305078a404a8d2c0eb234951ee30188faa8f310747edc6871fb551de3439316a8eb088c1a2547388861ca42898560a8e316b42f8546f9d4e00242c7546d8d6e2292a35c577212151a65f2900b0be5519e2fd8f09880e3c2483554658e123ac2784cf0910453d96203850901e23d92840c6b50726))))) (q (q (q (ReplayFast.packedGroup 6 0x5712aeec7651515576693186732bb256e2aedc76b20923e7aaecc07f0ed656da03fd2630ce619bc03f95d78ec62cb2ae8cf7b09d6405203fd5d1030e01fc1d94a9b8eca2a6a03fd0870cd6412403f55d58eca2752ae8d2632ba219ccae9c76312c55746a8d83b2ab9f0d8c1b089d4ab9b15fc2bb8b04ab9756bc12155b98eca251a931c7612b7256b471683bb2b750d062218e2d0b92409c2b1834124c5012602482409ee316fc7b855b9ab5a56e43b0896916161d9455192db1ef655944fb85b70b8629ac1b080ef2b1a2c728aed15d1bb5572607f8022ab8f0bac1f155c5a5b21d34ae14f9f860a0f14837834f0b9e1e440928387003a3e7aae1d5912b8334e42fb53f7875e4fdaadfc5a10e123aa474b948f01b2486c30583feab7b1d84addc765154556e63b087652a362a8aadbc5ad232656d6ac88d3897970c141c790ef078a1e441a7417182e22f2a9c4c4eb271156ce2d8866b291556c636486c70161381e38490c51c0d522e8a3948b1ce5421e1d790868ab7156c38155afa55a4784111872b00c2018c915834706960f2c71755ad8ec25352956c4410d8e4ab29dac39f1e1535ae06b834a80ff4784111872b0cd60eec7bd901525b24a449da9475068e103490b84eb0e961d340de8d6b245602c4a16807f20cd56ae91d9244a28f088c8a354998a1203e4a4c852ea53f0e3494f50cda0724332ad4c7490a79569e28e91e8ab4b0364085528585960e7c9ef4f978fb64372769ced31c293ade28591c31bb5395e2d592848d833adca3841a38b66068a270c6c11f2e138472b55a385ee4162ad0c2f320b3093c82c559f860a06f40dc93db069d5676808834ea6970ed41c487271ef64d2c80a4d9f8a1a367a9a5d34b13b9566e039835b2b33045c5fd5597849e384aacac1610a1a23caac9c2f11f694a9638492a4a0b311cc286816120b21632ac8c5cf0be146d617e890703da081c0fc8d33246a46d498748f391e63c72654cca90dd9513e0e58575289d46460b09190ab1f07cc854558d9bb614348aec16122b9562ea498560a6174c2c3ad5589a86e49ea704c6af1c1136a60b085b71b51561e699853eab0b16a474b85c32b074c54a4754ff8e463fd438140e981d2504401141fd872e150ca7f85190a2e08340fe8022ab030b7c17380b0aaff16c42a281a500863af2abec8df0eb543a60b582e09a1b17640584d0b85e6465a617c71906a643a2615cc2f1a16125c24a8c2a9a17342c24d8c2c985f30bc68984991a1955ee3ad82bd07c1129e2e19275094e163aabcd0b3030a02ac05695778b9e1b2c3af5575a1660614ab9c5cf0eb912ce04184b31efa17342e780b124f20b8c7bc542f8e4a1764a17557180860692ab7cbe30272326aab6d0b3265e0612ab5c185260155a60dd856aaacf08740115565aa3e1c9c8448f7b2512173c0bf5103876a440c87e551d8b265472ab1c2eb0fe555860ee817f061a43faaafc3b5071239b2aadd4712ab6464aaaed4a905c651c42fb955b8b9e37d2a8fc5c32a3d55660648094a9d7463c25c405580aa53aa60ec055183948d602a923491bf015446f527b80aa49ea64ac0551929148e02a852298030154600511b80aa446a470c05511c136de02a8db69bab01546ea515980aa4562a45c05529153ade02a8eb6a8370154a0d503980aa40e27fac0551fe947a602a91e893bf01544ef4ec580aa3b12629c05518a5197602a865c922f015448b539d80aa4e729c4c055271148f602a923c8d07015434147f380aa1fca982c055260949b602a926ca253015489442e180aa0b8293cc05524f14a3602a928c852b015414a513580aa44d2920c055248148ce02a9232876301541d8522580aa4892917c055245d22d602a88b4a4530154914522b80aa48aa909c055242540f602a903ca3c701548f1430b80aa0c2a88ec05522393fde02a8ff6913b015444e4f6780aa3d9a768c0551da13a8e02a8ea29ac701546b14e1f80aa387a6fac0551be902c602a80b09a73015469c402380aa008a699c0551a65555e1e28e2c9fab407c1ae8fd4a2cf18448b35555a1de554e3c88348aaa30bfc94952858d6e4a12aa7c6571d01482e2e188ca8b37170c975920b0b3555360ab9004a09b17ec38a904caa930bdcaa4554b83e65182aa4c5fd049e3c2a721ce430b35262e74a898aaa330154391943126094c262d09518a1e70e7c6ec4e4b84e64c24160875a83470e6c0468e4b034611a487952718c1649c2aa3c39f1f994d1e3579346aa8b03d41a98e9891b305849e188d925e5550e1c890b785ca0f92824c22326590da62fe84730a16101c85b906b1e8a208c1b490489d4311cc750554180aa0f7c1df82e107c954fe35d85b71f0d54f699d932d2a7715a4a2c553982c201cc0ca43fd8df20ff42c88e26aa6f158c0dd8dfeaa6b1d2c191553380aa1d2ca1b927a9f9b1c8c7e650d584c243549f55531812e3d8c0208788a5fb07cc613447f8b4a11fc9f492fd0b354b1e02a8523258e008aa97c5a10b861bf437b85970d3a500aa96c6570e0554ae18682ff0211195e02a8656aa53168ca8c52ab8d7e4aaaa01c5c30eb14066a0190189cd30154734552780aa07e48f18611192954962e68e26aa470f1ca90c6c50eb5547e87e86f90b42547661e8596978b1d2c5e2551b87763beaa8cc5c30be1545e2e88564a033015480c88bd04ba) (ReplayFast.packedGroup 6 0xde40db8113064959462d8964aac9f04141cc94f7064a59362118411245d592e39484430a26514c7395643ac86081c0fc92308ba7174c28d924d21cd3d1e17b8f46ac9314748fd5647a072514ab22c701060647eab21c3991c7a0cac080922ea7cf19ac394844323ce4f9a918c399246248bc19253e7873219ac9f393bb24620c92b20c1bf0376158a89cc161227158fe2848f40ac7b01140114a598aee2962b1dc6e70c4124ce3b18932ac7311042ee563788061ccc78a54078e52501ab1ac3f5085d57b680595ecac67101ca31559785ee565a514c7110e2628a2b0fc0732c3d16fe2df92f8ac630e24751562f8b42526ab16c0f91e29526e37b949aac57572474b56278b86589ab14c4731871589e1bc875caac30e2439183b51b2e547c87e875b03725582b03c6032c0d588e1b089beac431cbc82b561f81e22f92b0ec7070d6634f20b6d57502da170c6ff5613928e03c45f2804702153f261048fc8ac1b3da4a8c52858806452a935d1c5146626945988a652156093c3ea87cf0f6e1f9462392851c29416e7f28c53821a2f924e7c5a11dfd26ee4be8935143601cc07c8be4885b0bcca4c434fa08a26ec1ac89ce8683416c4fb40498cd60124383872706820d3c30286ad1c4a49ac216922b0e064344699434f80920d043979605069e07ec10596210c064784a3f434f80920d0421096050e5e19ac8a5962086830d0439380490e0e19ac1a786050d5a41248068e25266643441048c5306121c0c07196290691314e35686050e0e314a1a7c727009219ac1a782fd04124b241938e3d0e961d346a980470216035c1a483cb079a5704b11434fac260d0402496232ae65834b13834ea4b735943ac45978b86500c2d085231cce165a1a7d6232ae6584c1a087270eba1d6c98585c3058608841a790bf0682588cab980492c265834b0e434f8f22496c1a7560d8e4e1c1cae883bb202a5834a3e961ea9371bf42e1949b280558a61dd9627878a5872b12c39b1f715876b0e87610eca2a0454589d51f52292ab11d6130e5e5886b0d9054ac3f4f8c91c560d8e4e58341a2561d86c20d8c4ea867113a1586e39383b787760edc98556198eca1d8c4c456178b9a02c2223c4471c621d62b0ac7651495105e20b93acac27012433587270446180c1a0870700b256aab08c06308cd56e63b095b8ac174ac439d95f98d86122298fd21b021513ce17084f2a44f3f940bc852ea2c3010402281a49fff093c4e243418e5e3ffcb0580491ffe4584212841324560d043938707023e1a0c82f85590eb90d0602483412bf23ffc8b08425082648acb07516180920d04397960b2bf21c9c3359161023e44d4359875d26161574af8845ca2c357e4393866b244e082c1a486ff24564eb421d875d22c217448b252278c6e1bfcb074fff9c5a55cc1e58d3925310d0639380490e0e1cbc3358603204a110c1a092271ffe3e9c36382251ece3d4c98f874b1b6e4152b07c727069e5836110930aac170eec82a5609a5b24152b03c4272759581621085a92bfd18261048608abff19ac31d95ff0a79580e699853cac033abc31d95ff8a2e57f628c95f69fb71ad47ed4d878b5a361a7b8c2e52a15391672290671ee12ba62be857f15d157ee4ec89ff08e627b2afcc72d0e0e19ac30286ad201a3894af9933321a2314eafb8c531d8a0fcc18292feabef082c0fd80229c3f0f941ef85f11c3e17daad4cd3908c1505606e925c8c7718dc31d86fd2b5118263358637282a181c30491e8abe302940578504a63f4c7c31b4db79dde0f92319c011085a57c4335926b0e0e18cc37e86f71b6d57d69188ebeabe71c1c3029226abe319ac31d8635085a1a0aaf7cd8f243555ce39383cd2ae52b562bb857d15a957b67b1803908cd2b5e2be857715ad57ae2089224abd316843a755e78022024aaf2c5130ad5578e7fc84e32b91577e1ca85a702da5766a1480932601174e28d85d2a56f4adc35355c98a2a168cadfd42d01b21672ac6d263069556166998702a45b48b472693b0a7ff14746875011860a0ebc84489dd20224ffaab2c7090a2a1c0aa3fc7091a6648f29edc0e70e054c7e11584609afb100c6be52ad879602c21e0c3c1078602c2931c2fd024a035c19251e9820e5722841c3052042554c9ed4fc781fe3fd2746d31f0a7d36de6db85429c0f1e446064c5d8a2a381a03fc1bf01610126931866f0ce63174024807f0eca500455440d18ce619bcaeb404998ba19ac8a386fd0446110c402940b21063f1c95686c91d1a47a4058806120ca118c068804898bb498c339866f00fe1b8c62e8b0f28fe559496d91f4aacb19bc339831106c2546c4b680ef2b7e2bcc7bd95652b0a16dc537958d164156fe339866f12da0d842bb86192aca29baa3fd2630cde19cc62e876515513e7e17995e098bb01fc62e82230e560eec7bd92d928ea4f8c2e7874724713176adf95d904461cac03f92630ce619ac3b287350ed641244ea8aad1f3e0bf4a02947f1496515c1a588bf29862a0406b824f01e23172a3fc2fd068e0d2c0dd947eabb703640c1461985e61424943861927e156feaef92630ce65774931867300fe57641b08311030e088c395866b2bb616a4adf876529722a54286876b209217c47cf85b722ba292aaedc67304461cac335876515023ea4aed8a4aabc30d8485055d9abb2577e03f95c5876e)) (q (ReplayFast.packedGroup 6 0x58b49f882f1140e558450b40038ec20124088866b0006254c49a897112d20d5417885fd0c66256c8ee8fe52c6d18ce2b785092395000e001929d00b918662bb857d15b515ce286927515bd0d3e97291d2800718f408880490cd60d3c20186c90ae61c8c39980490dc618cc39a80028ae737dc8a68729088615cc687400385e21864b16800315b50ac615883b50b9e13ca364cefd29290d3e02486e30c7a044433587350e6647741a787230c6618647f2800315b62c4c4ce8bed156d18ce51c8a411446286c4be80f917d90d3e77e834e80074b945598af70bfa000a30ccaef25ca2c2a158c3b51dad01763b0811100ba0ac430c84210cd6386c2d790250d663604260800d08c251e43b9461980ba0ac4210866b0ec61cd43999071157e3f6c4d280732bda30c2158d6630e660ac227bca330af2288a158c05d00921cbc15895d70e1e1d8c39a905520ae41c45198b3101f24b9c17886010faa1f3c78a877110ba100c28585091fb62c6477989a50ba24e948a186bb0c310ac602e870700921cbc30187630e6a415482b9071146603e497382f10fae3c544128403278a36cc7a98ef316321d242e8951d292d0176b31805d2cb5070e594866f1659017627b805d009253542d787090e5e1d8c82a8a3316623f142fe89a503e63edc28387e280bb18f408880490cd61cc43b187350e6641c45198b3116522afc39182f10bfa3cdc07787cf0fae1dc43ba850700063bcc221914d0ace017408a815280073cdc3eb87750f9e1f6c3ea885d01de0bc408b913110ea071c0e18db102a60e7c158875b00061aec8a944f7a9aa19bcaeb96630092535439791b915d21d8c82b8a3316621c8c77185070a16142458c8ef30b4a110c2e892d51d59044608884f70cc618ccb0289f48c671d8408884f72c0a398c08884f70cc651bc77b85a909fa1c24397965f0d922b0c35c82f11f1225b43198b3b0cde2d024b6c96d0cde25a2319c6330cde2c2c4d48b1d20b229aa319c9ad161e2c8459b959514dd13de89087330ec213dc08887091cc60124397866b2cb6108461184ff0b5e1acc98b93ad0c6607b42fc808f097e11a43b1873520aa3e244d28a33166242ac53187d5049e39da611ce6309ee0444aeb900b0ec641c455f89a5166201cc611948722be58a458c4c238ec62cc430080491466269439790550e6a1c3c77981171e6e03bc6ca88750faa055c321885d1b2e1866347824f14c513de3b08e630c3240940888e1b09fe13dc391804929aa0ecc93c9305252216dc81e81b90bae365c838965d0ec63bcc5198b31163229942fe8d9e8c331ccc3b090712be2398c80587230e5e1d8c82a8abf134a2cc430c807304de29941278c228c330e24b3041118c32044427e91208c33044427e861920e31d84ae946198e66044427f84fd09ee0124397866b0c321d843b1873520aa415caeb8a331662596c17892e70c024c5c20e93ad0f9e07b437b90ad29324c142858ef30ba22c6230cc11109fe13f427b8e630e5e409439183b3260a49e4948903d0372176c6cb87310ec21d8c39a8ef329aa299430c905682231d84731900b0e6a1cccb32811112f227648388926accb398c8058ab3132e41c44a9411182223bdc39987352cca599c972895aacd33c14ac85667a5ce03e43eb8825278a36cc9848afcaccb398c805804912fa24d450d907180e630c277bc4fb1bf6223a088ce632016012439787630e6a1ccc82b89a5146627c455f896300e64b9c07c87d717ca1eac41281111d2236cc29793c520e2055c58c85071dee3bcab2fc049147219bc51e52c381f24f12945d28b07c13aae2bb89e89cc7398c27d8eab0a06597a7c2c4fb0a0649e4a8c85cf252234e277ec393216d398e7558efd1fb6398c7c24efd8ec24b0c77e8e1b1d560e4ca6a866f2bae50bc6db4efd8ec24b0c3848eab1dfa1adc2d78d689dfb3bf4b31c76313e13bf6a6a866f2bae3aac02483930e4659843b18ef312c628cc53282e5022e03bc7978efcacc30ed487e84dd1dde0f82961d2c309fe13dc755965fa4f24bb2961c761237149ce26e9272a3732ba4a6a80490e5e1d8c39a9057157e258c519965f13e13aae33592c307661b2435a8eaa8d93198ca3784fd0ec201247cd8a292cc1198e2d4866b0be2173c69c86c925220b148dc86630dfa1124757566180921d9453b8aa313aa2ab450b8a95151619bc2fe82f10a1a11cc71c93ab2a7e2aa2a37c5c328dd4b0e96184fd07654b0e024866b2cc2051c7ed9333040a398c37b92c305be393c1d98d39261606fc3ac488f9c5a223c43b56618ec252526fdc503088638b42e48dfb10ed5256399834e9bf737ec2b1434f869e012439794950eca29dc54089d5128e285cb2fc40705e258b2513c7110e26289ab2ec7110e2628aab2dd5d70cde5352961d2c3053135b687b8d6cacb319ac37c91e71a65595e1788a06acab1cbc3b2920494430124511867314410d3e024872f28be19cc1a751b98cc6198422491b8a6db108c0228544a23b0424011841124692b660dd875c8ae70fcc8fd420d8af215cc56c407d841a01f415150eb88ca119c21e842e82eb0e3400f80112252447412c8175016138be3928e2e98f331e41224e2f816238bc9b64f2585ee3c32514c70f14512b962858f2494272b943378ae286bf0034875435986be0d541ac89d086bf284c1af89bcaca7) (q (ReplayFast.packedGroup 6 0x110c771850b069e2c62108c0e700ba00641088002869f17442e9421187320124397876320aa070c391844327ce0f7cb2183bf0eae007c28e90e681cf017402480e700ba000c1cc80490e5e1d8c82a8ef314660f7c7d88ab680bb000c2d6821100ba0064577866f15e62bdc2fe8a21000618cc4f082f115b6045c30c86e3069e3e147be92750b6e2b7c28691ac8c67017400c8aef0cde2bcc001839906d7215c8e9405d800616b41088003003201741b580492cbe26fc51595e10eca3e7c1778a17140e50c4823956329510dae02e86190032000c3b2836b0c1318244ea436b86d616b41ca8f851efa49d42db81790c662c4c4f48ee3161518ce9728c0313d90dae4fa92e512cd01760018619003224442ef876506d60e64371805d0c662a8c53b8aad151617f49f684070e46142408b881d1e8a20a417782f70aaa292c2db9047220a34e47be46338732215a02ec7650b5a2c14a8582e50d72242200cc73100060064574805d0c66000c02487630e6a2cc451989f101ea0bc478a831908061f3c3eb8fdb0fca20948e289a51b66299458c93510b4e5532319c6330e630064b10463380320124001805d01cf1d8c7798a3325ca27c202ec72f00ba415200cc0190092000c3b2873101ce1dd44ea863323a51dd67c291928e6316b410840e78eca0124335873101ce2a02398c765009219ac07389d50c67285c304d2e51515039e44483950b5a1c1c3a78fb90c66182437d8fa124ee4c2c08783b501ce07ec1874633872a1c1c2d6874f111200441058425285218dc37b949b24ee4c2c1da95788c130e542d68fb90e0e1d3c444860901ce043c00e80d91eee029417580632795039e1ca85ad1ca6067c04980cb0072032405285f3048252a41f08755044e039c0f14609872a16b47dc87070e9e2224318925f07be024c0658039014e17cc230875522fd00660018209073219ac19a832901f6456ca0d8f6701d601742d680490dc61cd43b2873323a6285c55682111516006408b8aa9182a1c8c21891e684233bdc1fd40198092017450b866b066a456c1048a8b022e006410843358dfe0c041818f6722c5084654585090c02012450b83990e0e19ac19480eb01f64f1460a941b0d06208c40e86410806104c381885d0ee21a343fc8d6105ee11a42db88b31495006628486010092017450b8209073219ac37d86f70652458c07580fb08063d9c9e28c151e8a208c40e86410c8a0bdc42e87db0d1e0cd45258249073e006202ece791b6a403c08086328007000c02e860900ba1cc43b2873500060124335872f04121dd482a8a17128e2ab454080f104222aa4300895b15163c842848117104620743b88c1510ba1f6c17b86410c8a292c3479169066908463b28947150203c498b8a770e16180c99a821122961c8c45f809700e6584c90d8be492b7172477b85f48c13108430447759cf236d4807942b06063d9a02ec0030ec61d9402e836b809228cc50b895b2cbd01763b2877500060dac2d4805d160a25b633185f680bb0e4402e885712d90dae39a87630eea000c024872f20aa2cc40e18391221e0f7c4dd8a65073e3bcc17b94810fba1f9caa1836b049e2692582caa30cde2aa255bc35b28d5298e09392e90a322f024ddc5132c961ca4221874d2c8a25c6a29832480bb0e447998dcb296203fc208805c92db0d6c0248967022e15dc6458fb107bd259e585866f161d21d61c8870b04020b94aa8929303c20a6a3bac76300061dd41c8872f12ce21d482b8aef10ae4d624b3c96310ae15ca43ac77500060e4443a896710ae597a4b3c8750eea03c4398873312ce25b459d8b37221e180453582f7137625c458549bb9c5a4c241cf88d9163925b6078866f168217f48878a6f05ee25b45878971ac7e3c824b6ce2d26120e7c46c8b2092cf000c4adc39110ad21d63ba800307221d8c3998735009228cc0e1910f14ca0f7c1cf83bf2ca6236458c8875160a04a484848758e46110c28d942f200a17442d2856b2762048c00f848a90af50c4ac44775809219ac1d987350eca1ccc551894715022ab450b866f1552134c54584431dee172477f91dd20ca40d42d583f3085d134e39180f11e42045c4688823103a209c60a85b709a621743ed879b1f0e1d740a886bb073e06b40e3919d17aa0cd2108c21122a918ce209922e8223137426f8f8680bb48bc73440038ec2000c088805d13ea58140868049137e27847f2835b0c6504463b0805d02224a6c0018927009226fc02e811113c204347f2857d2862215c2d5877490af1dd42d095fb091a31aa3bac3fb13d2426c4684675a83e54622b9c96d0ce2259a001c00300ba044494d425d84ba07aa001c7610ae6012402e8003022219ac4a989351fca0d54178857d25ca3c544ad888f080610fc22e45738006017408880490cea288c57b8af306aa180479b87cf215a141c3b28a810ae62b6c2e4918910ed19d67f2805d00060444335867506aa0bc43998f1508061dd422e843f111d1dd61aa92e70fae209493a92268ceb3f9408680492c4618ce2be8c6080071d84399863d0006185c33a88570f0a4094024805d028e1b2404b81110cd61cd4086863312a624d47f2905b05e23c544698c6c8c6704340a390250d92025c3198ab3132e3f94a6d46c984164552319c10d204a051c3b287070c66100c8a591dd0416025cb3389ba8c67) (ReplayFast.packedGroup 6 0x53842848945287a155452485b725c240640758db315252a8e2698ee3142a27fc4da80030e260bc439c887d0eca37c2269c76509a52836697823c92731a1c104931685730ae4113460984121a1c35a8335201d134e3b08a170ec2134c0018e790ec22a2c0018a0d0e7221ec43e881f0ec23b8c3048a810a124f140758aa90c025384a1e8a4b12724b846e58209154524e61cc838b127118263b086091501403e8ad92329dc740fc3b084d31dc6000c3438d189dc71d843b28a1700063b8c80750358b6e41ea807ca290e7221ec414887d108a1d843b283b3201e100c7c08aa2a01f16a475785070ec21d94545811722e617c26a9c6870842082419a95351aa505a6093816902510cd6343833480fb0e5c03e43c38786567a265c681228d005e1cc8016818b03142654e198186386277bc0c31ded227620b889c96771bec59d500b8cf6501a7fbc53928293cde1a98f369f9306dca884fc7871a43521f9c3f329a13ee639294929f6f007c8b844178c0e105a7cfc51723c9056603381589f2b3e54352415d80a60572745c2fd1d153dbe01e93e09ebb02ac92c4f4b805a37ca79fc6b32845201e0d6880698131ac46044f1595ae488a70cc4c71c313bde0d6932886b30d6495f40598d0201626f8cdf114fd3b8e0f089b5000639e2761c7650ec22a8ca1d88be9cf31a0468c4e778ec25752731c0471c392416974812706062412723c67d2295372e2fe8dca95331d8c54c4dcb8a124a848d04db58cfa3f22529c6b30c690d2e2be857714a507861a582011ace07826cfc2a305420b7c13941e18d0207826c0d5c9091602b408995e283c30d2c1cb90b703c126ee3978d3d20a907861a59405295a4a4c38086fb03c2110ca2941e1869650140f080032caa26ea678c2df047d303e3b0861896771c04b1392ea96430fd4580c047085d1dd63918d8083c30d2c100870b160235c417287752c9e091c0f08e511eb92ab63948aac96030d2c580872f25261c04757905496030d2c1cb8201084610447b7870b2c9a48a429c8ff6955b110c28991fa8d8f1b1c93d434b8696288633e833525b926ee68c89118ec2134a306c7010a32145c8f183268bb32444757436b8bb256221a5c36b0c1a0d2a4b8c8b50be5183617e872b04460eec1a3434b86d60bf43958223068e0d2c0dd87610e16000c306897124c60494ad5839901ae17e448381ed0eca2a8c5408a8b128e187c81794e092e31c2c1b582fd0e56088c1a58ec3023e0ecc2e494b31cd118361b582fd0e56088c1a3834b03760e7c3b0872f25ae4d0437e860d24c61e44092874d0716035c3b29055117e2a8c5568a4b128e46d412788430fca0dbc97581611529183639582fd04460d2c9a0860d023e2c02269c35b13750dae3b0836b09a60e4442b8ae9221e0f7c6e68763134a2cc45198a65049e0d6c67844d386d60e441ef83bf14420c0c091910f1b9a1d8442b84d30ec63bcc4d28b311466299408b835b1901134e1b5872307220f7c1df8a210606048c1808b3b221e37343b08857088a57942e88c0f16421d8c83889a5166228cc5328b1902c20d6c7a5436b8ec225c46cf86191b6a0dac00d95ba86d71d844b88d9f1b6a0e2c1d986190c7a1d941b58aa3142e2ab4545894706b6134a6dac6192cba000cadd91d30eca285c5568a8b14960d6c2fe850905ee3f2a6cfc3b312e21c8c3b080030eca2a8c50b8aad15160d6c2bb8d9f29e652aa6cfd65d00062fb43b28aa3142e2ab45258a8b152a17f417b85770a1a3f2a6c0cff52b09343e1cc920892e31c8c22189711ace0ecc2e495371c5926ee1b18a1692e326ec4b884430d021c8c385820704560ecc8a68f3f2c8a13f4b1a4c6d8e5e31ae7cd905492e3110c34087230cca201439791490dfa110c4b84c318b924152611c2fd0e56088c1a5870b023e3b0c8f14c1581fe39a2580d1e316012c4e38091e51625300eb21841529ed2fb628a85c329424baa59dd1e923c60caa590c513020a4c4c2d883992c86007c1f8819f258255b2589c30123d250449174b018a261c2c9e690db064e18348f44a7d8bee2b4a1a7c68108861ca48f3834e94f70f249278ed694df29f453d4a218e4625b43858d71120a1c0c1038fc692db0e4438085190a2e39a2488c423082247a46998bc09213457c22e48b3a73a391a444c3b5261521d62d68e5301b24c023fcca6f0cde29aa12ec21f04b9068e20181a28eeb1adc43a40038ec2000a398c7230eb20f7c1f286c705d649e2319c57f160114762d4896c869f59146b88905040e591a108c0a32bbd039e19a820925961d2c19486c90c061c1ca03821f2199017617b934e803350c42cd400380920174108834f01ce017400180190b621c24024872f0ec61cd482a8b2913e214747e289a503e649aa28ec05d0ec6012400c800301ce070cb288ef30e121cbc82a83950b621d3c5988b290bfa1c8c389834f13e21cd43358abf0d720b9428e86331d4e2c62319c2f10a1a11cc9d5953f1c7114761788b310806108c2088ee503da489410f92df23cd0d3e001964f003108463b18a3280bb006400180e700ba597c331919280bb006407380031f361d940248a6300ba464c27d850312224a9435c82e524f23de2073c003003216c421095fe80bb2adc54540198e5e017482b821101ce01745748019000601243b18b2903862cc4519872313e2)))) (q (q (ReplayFast.packedGroup 6 0x3e7c74986ff07ca0bac11b927b087211848af840087df10441c8870b06420fe46e48462869f002c12b81f9040e082438583ef004648bc28f905f069e363a1f7c01f0876592212bc391001607e410082572c8650dc88783df24f63614691425784ae19ac0058207041207e467383910e16443c1f786fb0dee1c8c19284770216007c781915b1bfa3ba421786af095638a223bc00b04020e4410383ef221e095c0fc8ce7100a104470487230cd60f7c3a98d8508ee003424192791b6e37121f7d10f04ae19ac0058207041208040fc8ce70e160e441ef8f031b0a31fc67a931f064a47dc6598db721d60fba67ac3df077e0ef4308860b1bfa31e421782eb207a49ec23286c329b131fe10081f907220f7c6c283bd040e1c2c402896d0822184423e8703064247dc74992792a7a0bac63c4257801608040fc839118fe095cb21910f286e0f7c3a98d851a3a49e212bc39118fe1bec19287230dee002c1038209040207e467389050d12355c8878cf515a6042c00f80d904ae1d4c3aa8d851d9a1aac67d8df7001a353c11c4cf599ea002c1c8820718fe1bec192910f0e4608240fc81ed19ce355c4028d711b5e1d9c5838a67146a2cac58d8b2f05ee344a6d7d1911b5b2cd42ba8b1684af441c1ee826b1fda08dc12b4d71890e5722691c6c31a3b120c23b4c7f8722002c67389051aae3c0c68e8c7e9a4350dc93c4bdf97be26ca68ec00b072207e4103870b100a25b420886110e060c842a04d138a1a413267ac39100163c0c67389051aae33d463fcad307ca08dc63f4cf587220f7c005820103f2443c6c2820719ce2414402861108fa025c3b08ef320e21d8c51989a52b362afa673c3911981339639286c323a13306392836b1c4e5622659c6ff08fa48ba658c43d0d024eea2bccabf0af22aca64bcafb12ea2c9c6d68a7497bf2b4457d8975167e3d9458b44818df61c040df95688473117411c845e88fb11f471444778c221aaa19ac40715f505260a4813b97be32f40998c8c817711043058eda80170e441f2870b07220cac6b886fb0dfe0c049668d131a36018c6d7833506061c040758d67047608bc17182e504d604ec6f4964f07be49ec44691f723722b4c64d800b0902175490a400b800610e426190b308ee100420784571dea2b0c0058fc3121202ec2398c398ece2c6a484cafb148a2cfc53a8b27168a2d1c38b836881772be45a191311679002e6728cf5196230e46908c971a460ab40d780bb001511de1f884771211326e64d8d19026a330212bcce719fa326c65982571a3937a66b38d7106020b8c172826b0e160e4419586fb0dfe344c68d806100c61c0470e964d07be0efc93d8379087247dcaf184011bd24792484c00d121146464ba8b17148a29d459a9191164d04ee21e813a9a2735c496683010722472c12386811a25472e8e592cd120a2f328e5d2cd07220cac6b882eb0df61c048e54ddd8df61c046ee51f78dfe1bec361875909c61aaa8f2c4e30eb1472e1ef888d23734e4493d4f3d8b8e17d262ac6830e05312e62a813f0266312a631c87709be223a5f5cf3d2b4e008a5f4cbeb17d2318a5e8c60b279904be0978bd0a36b49e494551ad946a454e3b38a44852b09b413880a5015602bc14a4c7faade3462402d22f22a512fe2d784be829f16a46b4413b847608bc40241398272337409d8c7c8273053c09c8c7e9a2346b432186451a2146b666b864119c54686161826a97af195c352414997ae0522598c7610ec62cc28b9c01f002a042a8b8ce1d065545a63b08a1aa2c70bf4395958c97df26cc3b389a6812302440528beea2b70914a2383dc9a2751241ee468b9a2e344c3458ceea2a747a4192514b9f624bc43ae514983760f7a8a3c2bd0d95398e7c285f69907045c6414c89968e083e3b38b3280b7016c1078e630655320e6478c890dae320a898c66d20fb17ec83e50e78d0e1084b0050d5aae61c9c2d090d50b86500c72184e50916166c00f817ca1ab0f146c650cd8e4e500a860c96902c22c726e5c5151b960fc42ce50b784461a04ae54ff38bf23fca84dc1ed0505424604785010bed41ee163875aa0cb180495150198a361c94a8b500f8dce14ca4c5c56f1315068e6d987b501d6068a7dec5a527293d262d58efe9dc71c1c9064d319a6221321d2c6b50e0e3eaa08dc3a502360ce273cc723150b2cec3814a6f950a29ba6f8c5fd107d372e28a92431ff134362d48f48954f101c75045298a523e0200dc01b154e31b63b2857d27012a9e3b2801b0aee2a8e397876118d62a2a372c3170dca1ce2328c6510ad52a86540898b14ed006e00d8a9b8eca1d8450b4a8987d23ef250acd8f20bd134eaf7810a80371d9454d80030e26285443e881f15120784269801b0e5e1d8482a894723a621dc44793c309be49d454a4a9b98da006a544c76500061c4c4da873910fa36f4269876113aa52e479a4a498e5e483482a4a1592221ce2269c01b0ec6473c3b08a9a8653176c686401b89a628542698a491546006c00181e11452134c1ad873910fa207c77190c10eca0824a70894507320cd4a7a832894931d94544401b9546078451484d306b63b8c6e590c10eca000c1ad873910fa207c5538a89154217eca708509128a50f400d8a489b972a8c10081e11452134c77180030e721d9443d882910fa207c5148a7f23ee2a9c5448aa10bf6) (ReplayFast.packedGroup 6 0x15940f082fd00161c2c2698dbb064e1d340f683b31dfe0d2e397834b24062b5490289950b2e1862506c72707964de2290c5212c85159616082fd0e1633ec506916700160b040fc82070e4e0bf4385911b23c61bf408f85650b920eca67dc1e10582002c719874d2caa305677f83b294ab4c2452a8ad2941b002cb2a81e08ab708b423144158cae008c7c686a30d521b1413541e185820bf42ad84150e56088c0f0860b268110562ad82c105fa1c2c20a838b1fce19a460a44158ab61cbc005869f0829165e1279198897f183491a930f1b1e33ea20ac59705820bf42ad92d7120e03fc506800b082a56f43b088bf0eca37fc551903f152a251caca8a76882b241c07f81071c661c9c96b82fd0e1610548f4821d1c36515a20ac74b082a3e3425f93e51cc928363938ecf2aca5724a2b821d20a1165e2ad872f0016165c34fc1f9040e10e482a45978582156c17e870b120e041c07f87270cae1c0c9a0821d1a65156e16082fd0ab60e6471e85970e56088c85383470376308c931459785820bf42ad8e3d03f20e6438585972bea19a639391c921de0f148b395528b2f165c16082fd0ab638f40f68ebf01d601240058669141a1d843b295bd207e474c54a8f2b205e36ca334c7610eca56f48e98a9522f629da2cbc2c10e4e0bf42ad8e3d03f23afc08080fb00161c2c334869f28ae0884397859720a91a7e7c19051258119a671e870b2a4d156e16082fd0e161c9c34f8223214e078435f83470376182c334855b24711a7e160869f0716404c877817b1d151a7e16080490e5e002c34f90550ec21d94ade8dff23a62a544a38aa90a164f0c0b085fb103a541c6d28a771eca162234fc00b0582012439790550ec21d94ade869f08fe474c4a38aa914ee03c483e464b8bf6192a689c1e118db1a0482448ef8ec21d943718aa12b791a7e6c695730b8643342d083cb1cce390a160c00b0e16006c16082ff0d3e327cb2191672caa002c488800b00361c2c16082ff0d3e590c6b38dc9193e3c0c6fe469f8582359c0fc8fe71c4e32f447782c107160bfc6b381f90016006c713820709063f9c304870b2b4a042c1c080dd0d3e21dcb2a48ef8582359c0fc8e271fce32f41608d6703f2002c00d8e27040e120c7f38f0305fe1c2c8b98e1d122237f2160ce270016006c38582c1073216b46fb90311a2631b44774d1387320414a7b8d13064923be48888eea06316b42e1924d2c86008400a92c68583002c48882c09ecb16dc6f642c18016006c7138ad905823d947cd8ee89ecb002c00d8e2715b20b047b285ab1f973bfcb2a4f65801656f40058e2700362b6416093090e6637fc3b291330eca1d8454d8a77152a2a0455482f70a163b6e20393849bff1d84b0a4ad98e461afc3058ad90d021982160c00b1c4e0b0447785ab003611fc3b087652b7a292c77f8eda91df006c47795bc960b05842c64ad98d7e1c8ca8a8e210eb528de51c8671146d2a7e2e8872520322b646ff4a69960a19cc3388a9e8ff329a43fc4ee98ec21d942bb8a8a9d9f168c9ca42c19f3654a4ade801b1dd21c8c35f860b2a2a45b42e783cf1c420b043348ecf1ea93c0e005801b0e5e1c2c1c58df71bd13ba63b28edb0ec2292a76dca290ec2285c54a8aa9160a2a2c17b850d0bf63f2a6b8c7230d7e1a046b84ec588063f82477c7610dc61d94550866b160a54f42e1951488ff170ca97920b08fe23ba713c00b0765120e2e185a109064b1a6fec7651bfa534a70ec7230d7e182c43b8f749bfb1d843718b05154137de3578d3c9bd3002c82a4dc98c221c8c35f83f9205608b432f40559cd605cc02a87028a6b36cc29a8407157907a630481e91b8b35e413694209a9f195cab24609870a353ca10426d815609b46a7409184121a1c98b870b072e1ad43048fdb266607fc21286fd0dee367c048896c9b6f101c81894128ac710ec2b14477808e00fc23b425d8c1e09726d7c7612b9935c63058ecd013619826a7c37f036e0e12691c619240d3476923819e98971ac49d348d994ea25d45228afb11b22c9a5e4caf1163e29b44b59295154904be625812f1791344e1cc9571012533ee3858ec5064d33d63a6935499cf11542fb4cbd820e10e264dc1072c0532362308eef048d02a61fc80a922fd31ee3b492068803326c65e8137191904f664d813d029a31ea049c303034a10040cf809301460612290c1730b4e1484243859c996709ec4d84505819e141263fc3f72c852836b21847d8c22507423e496da7520a6a482ce511419136e9ad8afa8573091c15c8242895753a4a1644838b4241d223bc4fd0d5e356221ccd330bb110be522840f822e2c5a200c2ff245e507465943ef803e168c243942c85db02ac05182ec8723491c446838080174b6c005434f9df60ef41df92791a72444a005c00b072250dc93d85cd09f617d214ac6231d6a101c5644257a4e617342fa42398cda26ba005c2390e4a24141c8800b07ca08d45e642398016095c0fc820704120e4438583df077a0efc11c8023100a48c49178f03064a4c7c06e8d8f0d020a5481e84650882195493c82eb04890a566fb90eb08c6136c6db423987220f7c005820104ae07e414a95050e16007c1a7943724f610e49398239081e3b1477a832129790d3e1c8800b040e0fbc1a789051e06007c0858bc287df0e4400582571e0625b420883ef064a)) (q (ReplayFast.packedGroup 6 0x9b419243f380723af411e432583c2002c6ab89ba81270e64192832b040e024a136d64f00b7355c1f9805b05fe4a4c6b3820903f20e2c005870b082a35ec136817b0d724b3c82a441580b60fcc6b3820703f2120c6f443f380b6359c0fc8fe7040e0fcc81c82ff25260e2c6e286090e16459c82f880503261a6443b85b487e7355c1f9805b1ace0bfc9498fe70412078400580eb1a350fce02d8d6700161a7a1a5c4210d0e18ea02dc2f900b6002c7cd85c9069630544478c631f723c7c7528e8a8697016c716887705921724672834b2ae60e5ea0f80b08697016c7168877059217240058879014606ec77f856312721d34900851f1cd10cd619a8ad084cb4c2482a410b8d521a8c3628ee680b7355c6f4930905f2355c132805b02161c2c1a582fd0e4e159410e839722e6134a1cbc34b00b6501413281e10016241c84b8cfa86970784132805b00160d2c0758dba8697002c0f08265021652b41a588d884cb099418fd2930e020c042ec42658216016c6ab85a903c2002c38586b9072e3ac418f83f30e4e09942b243f39aae0a8a1cbc5a900b6042c1cb82fd120e1c9c0fc8207097d0e5e0f0810b00160a8a1a5c7691a85016e6a9834b072e016a1a5c1e102161a146a9800b06964b2417e8a0d2ae61d2c3a69433080634e463485f30b6e0fcc5688a7515f62d1c593913912e90fce3b48aab14f229bc54b94cf155d0d2e00581e10d0a0a8e6a187691945099610e834a82170a8c132830307e6042c01d82fd024e2f32151c3f304ca0c0c17e812706021bfc37d87010e1652b420a8b3b0956121c0118d5700c20a8a219d60b07e21cea20ac265295a0fcc17e853504ca0c0417e86fb295a29241f986ff03c2002c195874b0d4a138404b8d57086510063b48caa87e7355c1f9413d827a10021f9c3f3001609941808a8e87e70994380800b17824152132cd5707e609944c4800b03c203ac488929317bd0fce6ab800b03c24a4c193909704ca32ac4c48bde84cb099400583f301fe041c6a7871b17cd0fce74b826485f701cc84c426585f603ac13289891aae4a4c00581e11a3509966ab82fb04ca07e40058a8e84cb002c17d905506461d343a580ff020e195c949870b12821054381802107e60ff45e485f10d4609942e78e3111be34e4031845e928303fc0838657197a1d343a5802112812f265eb85d3abf21aa217dc00b252607841938209212e174c17d8db919f528565868bc90ae22bc22e9d293064e0bec29acd57212e002c0f084339a2632aa17dc327040e07e421c82f99aae37a20fad0670ba507a60f49119285637120e7c51f1429054e3b48ad1122629145a2842f162e26cc59f8afb0e2e17ec2848535080e3d14411881d104e0be417d884910521e6c310855702a2054c0fa8433039e3b1a484c91118f61da448449bb93762b445228b45162e29d459f8afb240e1c5c2fd85091e8d37f6127847320a537be5468f21150536ee4888da38ed218426c7c227288e41ea6a1c98f1292286453c8a8d149a2a5cad18aae9a372f7c488c9111561344e3b488d899f732ac5efc76912ea07245ef4cab931e252453c961f1505328e5a38ad1148a2c5c4d98975164e568c53a4c9ba12e55643b98095012e09040528013044d31fe578857b165531a6ada8a7c98ab173c1e74c4b99461f72618cd431b9a1d6a484cad112122c5a60ac88f1c5a17240568e0097cf54a482a4bc782da4baa547ccbd20a929261358d852a41291e2d690548c2325d453a8611156123661d0920711b126ee3b48911954a48145558a7922622a0a353c98f130e25fc48d9445134518465229445164d138600a80130d8a1b0c13584890d510b7e35286a70c22122215cc181036e2f9a151cad3178d0786005870b03c2501400d82a30d7e1c8c30594c7295a0ae47f78d1b0d0241a49748bcc857307841cb82010016501400d86b105463f3c39186bf25560b7c996933b09c254f463f907705ce0ae46f742df8d020a8a15cc5d71f0d0a8e38581e10016501400d86b1072e26ec0f094050016006c358839705461c2c52442a380160784a02820100360a8c16f82e705720ecc1cb83230e0224e215cc00b0e5e415438581e10016501400d86b1072e3ac41008323167652b415182e7232a0a8412483011ace45c401d82b90cd659544888a4685470784005940500361ac41cb8201054624146254a558bae31a24cacc09007e506249cce2d19ca38ba2cbc76514d10ffe82e803f27ca023c25b80a7206d07860f0893903c226541ff92c90e9650ca1ffc99505fa0784964870b0e4e0824483804714aa359ca618e3d0e9a01240058a8f263e042cad2868701ae0ffc0a488030b2d2a3e385804701fe14e462a4a5593120782523d41710fa1f9c3b08765153637fc54a894705ee368a1fac3f51fb926560f0800b003626261048e7e928317c430ac75125a21a8a2cbc7650ec61cbc4a08cc5148e26246558a8e8acb1c9ca2b8d8f2b55134e30a8f748583116429e41e185821cbc0058c6b03c2002c774434b81fe041c385802307ea326a160c2c11a261594160834b071647221a5c2c10e4e15940f082fd0e5e002c385834b0026004400a96430c2a39a4381874d14aa3054292434b8aca078416082fd0016134c71e81ed06961cbc16082fd1c7a07e4393800b0e16590c88d83f91862409a269c2c10e4e) (q (ReplayFast.packedGroup 6 0x1106220870288c7182c21c870284e3292413843cd8e4e02ac1e6930a888b1d84554444183d634ca074c0e917a510e6a8a85911ea910be35f92b0882b0f3495644018eae52ca1fcc4df09ba1d7a1fac87d282d0fce3b08abe87432654970439994f22abc2398a968723077c720438b8d8a1b0c05841f58e4a4b042e881f483d31c640f442638e461afca8a875b04c64d121b4c76115d10c9e3918f8720d21d6c32f81bf2c710c963b189a486470ef4948431f86e2373c181c24905f311a439d42ed8a2a58bc73c42a39f0a49d2134c357003509962bf8a5884c71afc305844109c6516481540bb887a02ea12ecb2f0ece2d1211fc767165508260fc8a44840f1d9c58b4201a9ce299a0fcc769143107a64438d8883c3153419d41b7836e28b438a8a3e836f1c5c38c8b1082ef058465341538ec22bba083c5a924a104064cf8073157103fe8318ae681f72c54599856d15f103a62bf8577133502a622e846309b21412049c9750ece259203ed4911581016e3358e250005015605580ad077e55da00cc5771605005e8848ee68017016c00b933d00b619fc385805b002e0bfc00c91db00aa590c00540558e16016c00b82ff0032476c1c585d100aa0e149d88c111dd64b4a02ac0190e16005c17f851b20be17449238d5c8017005c17f80190716002c049839120aa016c054870b002e0bfc100825d0716182412c8e2d0b9250c402a83c90162560481c88c900f902a600b82ff07161c2c02d91db0e4607a4305921b1cd1015639188770b92194200cc05b0e46005c17f838b0e16024c05489df0202411c07487c702e6169c02a8c95078e07e412e91c51b160062074c70b002e016c39182ff012602a44ef870301f604141fa85252526005c8e2870b002e0bfc02d87231f1a0084823838b241a441407f82091b9203a207fcd67002d03a66bc86b9033222d425c40a98016099400b82ff0716024c054942b00b61c2c39191731ac21c0c30592931b8902a6385805b002e0e2c17f8093020e03fc3ba802103f20974304826904c6436c29c85371c8e37a4a188eb1092229ec35c88b5212212e2049cfe7002f016c33f8093002e016c61190b68127005c0058a9f0016024c054929320aa016c00b8e2d0b9222346ee40a98016415404980eb002e016c0f0800b10ee38b456c86bb073e02a48e78da30645024e0059055295a005c02d800b10ee38b443c81bb05da06dc049830309021114327865b23c608fa049c05b0e160c9c0fc82070125039e2d990d28153016c33e80e6812730045f5401780b619fc00b40918da2311a00bc00b20aa005c02d80a90e560bf411190a70e1656ac3c886fd25d5005e074800b00b602a439582fd04460d1c85381bb25ba50140f0870b2b5649148b1950f002e241c0f68a150c161cac11185f9214e0d1c0dd950f141a50c481b80930122187c310866b080656bc69c93c71cca556420040e98152016c39582fd04461c2cad592450c1e004421c40a9a612016c0a98db50152300c0f08e571ae21c8c618800b229603c4a6b9643003e55d4074898f14322a3454b8aaf14de48141278719022e17f4acb943d18e620ac2c1855481d305dc3b4842f136632045a340a982a6016c72b81e1001636d407493091ae203c4a6b80a90ed2263c4a48a19151a2a5c5578a6f049e058417b87190bfa32a2054ca45162e2d1c57d80a905ee142438c85fd1c1903a602d81531cae35c4391800b17da0ae4618914b00b635c40f0800b01e203a407586110d4e1da44a48a1905462a32074c05b0e163e7c3068b1321b603a2151ca97155e05847ac41538016016c0f082a30402051c1ab815305f2343c192415380b60a8c949800b06ae52b4075814703c22cec18f94d701e2054c3b4894914f22a5c5578a6f150605842fe94250d9a510a0a9cb1715f60cd4284815286af1afc9a6951522da096c62a431f863e0a8e005805b0e162b6417c82a30732483451086b885f350c439182f885470784005805b15b20a8a195c77729090c96a6b83250ed229d45228b17240e2d1c57d833505ee1c648df4325943229e45468a4d152e2abc9028a830e320da2191c98f154a28645269549155d0be62e185a10b36527c76b405b9aae016a136c8b51abd08ae28d905e82ef1da41ab8a4482db175c0bb90f482a72bec4e580a881e329343b48a7480b7002c02d9054815325d453a83a1148a5104593405ba53a016a049cab112ea481c0e48c968123212c41287691bde25240788a8280b7355c02d80911fce03ec6b3820703f20bfc949964307321c2c82386690246024c392903907f247142e4856a8127024417f92931ace082402d83990e16024c8db91c48127016c04882ff0e164a4cb2183991ace19a47f381e1041203ac64f800b0a42244463d815306ae487c51d8a1d147e44c452240919aae016c05494ad25260c0c1008d0f280a024c0f0800b0122415407586fb0e0230545e389088153355c00590550126016c1cc870b241a02a496486b881531c2c02d8399241a024c05482090d7102a6005805b07320c8c2d686fb0e160cac08080fb02da0c046c7874f07e60682049cd571bd2016c2d68eff05f2016c2d683990e1609b4818920d0d621ab4049810101f60c9417e8727141a515cab98e3316420874115822d015256a2192c05b0b5a40c43858399241a1ac404980eb0d5a) (ReplayFast.packedGroup 6 0x2cb231dcefd00162924095863b0ec6070e3398049000619ac0e189f1134a28cc391932d0d7e07cc389835505e2425410a875b20f21f3a59dc76114ca1b8c2b58de28c771d8c5978a4906c2505c43e943b0c752cbe0058a49224128de0248a36955b5734289878f155a03845e84b218c16532a524d5c514911fce1f195c70fe52c4e1119475242e48fa581cf9b000615fc33595ed14c60a8c33786730e5e2b0c2b989672cbe566c4d642a39f9a4cec99682a3076a54ea573c6bf10ed2acea4089c4954b16a47314a1b9446286c49a897d080e03e40f990851cb92a8e37189e113b2262c94689e8953f0e4c42b4a8f876a3f3253dc1f300e6305a52dceff1d5529661ad962294932924005832586b60c92524ca490b524be42e785cd2ac657041de83e288bf16a4384800b1d5e151437c87010a3245fc084806108bd2926524928d181d2926005810d111e3182515c0f51fa9118e391846294432cc464443ef8a2a0fba50ac5a31b9528363b28aa28c1f13ec94c43af8c1e0eba500c74d1789277e28b951293bb0e4caa049d18b5a067a4e5c74b2afd030e0618d5493770eec81649a1a69642224cdc72717952656ad9965093130c1c8ac495b88223dba4a0c5a32b063a5a49cc1a501b242ca488c0cb1d3e1b2400890b29213098498d88cc920f05844e2490583e6564a46cd3eb299a12222bfc70911b100662bf801889cb09847e393b3253e139487448d98d62053a3c9c79308690b2616483e091934ebc7c6488f8ec23f92095c4ab028e025e255812b0976025a342c38f21d912ee33e8685044643e412180cd097512ae255812b0f8f002c34f463587361ad477145218e0e1ab492a44ab8c6a0d2c25585ad1dfe04acb2a84ab0b5a39fc77f80972ae604ac00585210e0e505c43d87c726121d8481f87650dc637fc53789d5110f419455447998f3217da2e0c5c1090a163a402c36306c227423e3c727060a0f147c8960f1c0e48e2255c34b095514d601f85348d33142495144ab8256002c29084ab0d321a7e3b095ce8d33303c34c44ab825639fc39784ab20a91a663b095b90eca2a0430689d48c6b04ac1d9427b81f241fa095c09707763bec04b83bb0256108472386351cfe025c0058727202a3decae883cd2616451c16183e113ba1d3434c93bf0bb904ae095863506d104ae73f809700161484383869f0c06391c33d872b26623d8c0958c3104f518d61a58635012e5004607469f9cfe025c34f83e28c6b0d2c31a82e50c6a556473f8097001614849fb82b70d0e09ea3bbc22320151dd6b158e971d4e0fc46c046ebabce197a364c5ad072a5762353d21b20011a7e3939015057a4c2a13dc10d19fa33346208c6f04f6245234cc4f71d251a1633e9306875f0c1c500412b8e560c141d789dd211240446c18f8302564d4a1a2d217247e0d1233fc5d11ef5197e2d688752ad5195e3a583e48c6b025c304c3bb07c513ce1ca8faa891f0eecae8957309e5025e00580970cae15aa192c7612c45025e1a583252746025c247801b0e0e16b47dd83252612025c247801b001614848a087611482006c4df86e3140e1824929941701d621f48e7865e8c5710942099240891f0c949d186ad064a025c3838d8715350c96315848f1cfe006c19286b50cae42048848687205118ae04b83251cfe006c17294a8891f025c1d283258cae025c73f801b0cfe0c941ca85b1238a1c4c00585210e0e44843b0876316622afc5328b19134a11cc127874f0c6a123c7238b2d0c02565c34988db0dd5123e247862b19f118d6884826e864b19fc32b8e7f012e471438985210e5e1d843b18b3120ae0c9455f8a651632093c239850b0d0e565c2fc86010c6a18dc596848f064e351467c46838016448233fc0970cfe39fc32b800b1d4e169c8e28dcb02ae44843b0876316622694532805d0fd21f4c8638f348cff002c32b8e7f003619fc28d85d123124e9233fc72f0ec2415c77992e52cc5195e04b86570cd31b0400d465f872a20cc3f385ad033e055c32f866926a2297c5278f1114b519a64c889a11e22267232fc3950b5a067c1da94a902d6558c2e683f91ef9195e04b900d0f1216b467343a587360e92328c761064918ee3b089a48c331d844ec460d81f23dfc7f587388c13288c2b7895b145507863ee81e08bb317448a1457981f2470c9734537a8621afc3918fcf28063e4a27bd3f91b01025e29b80970d6a40ec840814705ca241204bc34b0016148434380970bb21d84b31860d09ee15e41aa8c330ec641c403989a48bb339fc1a58537001614843b080970d0e19442ec863b0c3117663048fe520b6176449a807312f9176617883550bb20c62328c92712f227640398c330e6e310204bc687012e1b2464d463b8b9221dc2f891890e92147c89a46118ec2598c306d3a306aa505c43e90711b7a0d5439792e720ad18265598a1b12960d5497385d99b7e505a0bbc2b9049e05da2dac5a929de35022cdc5b725f115b683887630ec24e8c79b89f08ad71d8c3b093a306aa27c22b2c0e120bd158e1c682611f29010e6048043283114e60dc80b08a6f39fc00d453592da465405282728a4b56747ce45218cd6403400145058b421662270cab500e6266226cd2b1051609ac0578f9289a7028c8b544638c164d1c23144bf8d063252255c5c918c617d2241ca5108e62982240c1611939)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9473b905515520d5c37681f3117d09a6193852905e20464131801b0d5e1a2439782692b721d843b290550b561cd43848e09114a22fc0f98fb51552371c9a4837522d909a6193852905e21c4c131801b02321cbc32887610eca41542d5847f152a1cd45068e090a1a0e741348aa90bf650d441f87d908063cd40758bce8e6b1cbc82a87650ec22a047e5860c8ca3098cadc452984c639da193ca9b04c7098c001866b02324a7406886bf0c163f04144c6bf0c160c9a131c00b02320a2438485af1f8a14a413186510e671d843b193a310222692328d1210a530464686828984c61cbc30c828920ae4e8c83882f10e2617f4973860d0faa1f3c42485290ee1098e77e826287631adc2d58d690dea1bc41d844b78ade27a2131c4b70c320a2459881190b5e1c243578f890ca21abc0f987610ec64e8c59d8a65052a42ac39b87cf0c161afc3f28fc1281e098a2a9c1091c2112de30c82890e5e2cc43b0876320e2415c30687370aa634d2144c619224109b61c485ab0f821bbc37a86af076a19e49a1910521fa1d6c0dc86a1116a09b425b828907c1186694e811887e71fdc44543b184c239f4a668ec10761046630b800b02310a8e17f826111c623644a881c3803e05fa08cc1c3023209ee3b183f28387046464881c3000619ac08c872f054635ba0e1c1191922070c08c827b0c320b0c0f6916905e21d847af8acc84f7070c08c827b0c320b0c0f6876112961afc3918fcd28060e7c1da8abb0f2a293a13dc1c3023209ec30cc35522d109ee16181ed22d20bc47da87611591070e30c81198eca046439a81190ce60b0c0f6827b03861bb6001866b142e29a4855932d0e663f320e1c27b023219bc33980030cd60b0c0f686ed0ec64e8c59681c321564cb497687338f9e08541cf8f968ddb0464376827b0cde19cc001866b058607b41518a3d21561f5c41287332c662c0c9ad427b823219cc4ea81190ce6000c33591f50546598a08cc27b136a09ec37688430e5e415416181ed0ec2006c54d86e305e242ac7da87d10faa2aa442487b706ae3f345738623131a0e7c5458409080a423c19b833902320862421d39904f70c9437682c3108609ec0f687610ec61cbc9d182f121563ed47af87d5165a2cc4424860b0d7e188c201840720ae3a9c3408326852b0bccb2b427b84f60b0c0f687611f360a545528a3d12560bc42bf8f5f168124ae58789ad287621f42bb9416852b1d847da82f305e258c4503427b858607b43b0827b052a24ac77e8a1a92570bc48558f5f0faa2124311840715ee220e34082a2852b2bcc51e8d31052909ee3b08fb51d6a0bc4425884d144620943ec840704f5210e89088430ec22a8c55289fa90871c3c16181ed1d6a212444187390ec22a8c3f0c5a914b51bb63768673128e41c4001866b054615ca376c6ed06c21bb43f09071058607b442182f1062e0b0c2d481ed0faa2124311840311df3abc2a28519008a0422421c76112691f8616181ed10860d54496892f1266101c946862312621f844254843858607b4838884311de24b2421c84311df42ac3b087d51092188c2038952908724bc20391fd0c4624ac42591af104a4fb449847e1904a4fb2376c761124d141e2d4850686db4ba45fd42c386da04ac16195bc8b6b07341ce45358a6a367a2cbc3611399141eae180a5088b55cc393838b0eb23e442e692ac85870b0c1b687c68787101c29942c385860db464842c380160db439785070b2e1bb482a844520de1c9c1e183c51f221c2418285b505862f04381942118190b0e2d483c5060a14647eb82c32b851bb6222872706da1cbca9190550d0716a4ae145978a0e11141b687610eca012439790550dc62a84aab96548a0f1bb4341859706da1cbc82a836d088a40fc2fe80490b5237fc3f08f81108621343ec8ddb01d61b8c95185070a7d1f86201927f1d5e03ac2838ddb0f9e1b8c95146ed8eca1a0c2cb844500920db43978dff0dda56e43f08f81109a1f6494391f08fc3101c8f846ed998a29fc4a290d5080e03e475b8a928d071d941b693988b2f1d942cb45b58e121454b178a848b2f11141b6872f1bfe165c3b089d505e64154adc8a0d0b5254a42f88a950b6e0584286915d1b5603ac1cf8bc12b860884206459782560db422280490e5e415447796552ae621dc2e4941f071515b62c0856886af4aac1ab4445888a0db41d945538d7e2c82222c00b06da1cbc886836d1922111431e800b06da006c344876515361d846e389d50e263f347c3872315ce500c1cf85b715162a54286856d0cd61ccc996933b042a10c486e87e10aa515b61b687610eca006c5738a8b0e462a6c389898b23e216a456c95232b8511161b68c9106da04ac2cb836d0ada1d94222456d80160db438785fb0eca2a6cadc876113aa0bc42b691f1141a54a454a850d0dda20fc3ec84030b6915b69738f3928250db60958a492b5a0db42b6863b8776088c9f18f7b0e46132c589456d9dfa292431d836d0ada000c3398aad15d115b61b68a490d0257b434187630ec241c455f8a7b13490db6524800b0c7628cc172933f0ada0e4c1b68b2e8adb0e4c67b436d8ec628143b090710ada2ba4ae68a650f9e3b3c3f28b1902c23cbc1b64a338ec618ec5248683221e2d1239bc73714652f160b08194968b1cdc3b089a5165a29940f9950c94671d849d189a5120a) (ReplayFast.packedGroup 6 0x1a2c00582b30fce236428487d1052622942fd8715092213e422f891089231a2c00588d90526229438a888d0fa20acc3f38491122211e41e284e50e661da410a8f9126d60d744eb86bb21be213c32544918e2a17ec284845f8ed2275c765901e85271a2c00587d111b2415430b872b087231b48f086812ae64cf4a18876b1c9656bc85b8d3901624f1c14982e724ea455c24884b90b1d0ace82a8f9b0e12415415983050e4e55cc1e284f91cfa3e441a487912472064c1c342b38d164154282800b11b222942fd89110fa22234a94888b08be204435e82b31a1a2722159c00b1d42381420182b3123d117e345800b11b241542829529111614343e89573114a244422287c7014e029428685a90016247c0b08d390be2117c2db84030b124604a7647c7814e029490987690f8e275a282c68b0016244446c90550e56088c21c876b18da09cc40885fd0a0a1f4434590550ed650c4ab98d0d0b1f002c445850d102217f448889c9091a11cc2c7891f0302058470288f30daa0d74ac08cac8b1f222c239891124260d741278f1d196e21843b487d313ae0504ac745058a2a43342e18d8d0a0a1aec2c7839f02ae1e4423490a70d1a0bbc780886692574dac6db89c886bb263c1ae897a922352bc526490b8a2638ec7468411122e047c47048d993d60d7454648a595560d744fe488d8fa21cdc33691c6911727bc1ae8a968853277c912842902061512265c2230996502ca39875727c5210e54e835d13e520464ff835d155d1fde34082230e5600440308423248a090c38090c28fcf2a0c1ae89e28fa3428c50147c781e21da4179898f15562a343cac1f320991cde501866d13f914c6298884a885b280c58b94c9231a25d42168a748e6b571cad84531904a14c223cc72708f11cce18283c51cf905d61e081748e6317747bd468b8d1657143e3468b80160d8489046558446429a328c3bb1b190c1e183872703c626ea30cc0450425165e1948f7a89f31c9c1e2908289cb1c9c182838f078a5552261c5b1291512d628f94b6883f0884678408b8116107c9fd44af8e56182ca3f93410e023a32253c0271bc911e61e2902086c70d8c2cb404b810e080c03084230206012a21cc01d060e08749224405abd649b2159ceaf24fe1be437e87010a32145c081956726810a266de87e70d11083694e81d58766073e00580d081ff083407f40e989fe370a068c37501a2073c32840d181d20754001866b01a21c8c144945b13b9075607481cf000619ac1ba80d10c160e5439186bf26760a24996875b0b4e087c1da8d850d4a10e43a186551f4207520e7c37501d2000c35792a5039d03a61ba86c101d108662ea927c839f1abc1ca83df1a921012074c56b06ea08642d981cf0e123f1407441d5a8721c0a074c1cf04320dd41ca92a51c12383c07484b30672129c0e2c5cf0cbd03a61ba839507be073c10c8e1b06ea08640e78e0f072a382407481d50e460dd40e2950a81d31cbc132801901d2342c4f241d5839e0dd410c85b3072a505c43e88451c1e0efc1cf81d51f7e0acc075819f24c23b12159c76110f61f6c43e8dbd130a50ec4df8ab313d1075643d87db10fa07544de89e72902270a0eac7e71b7a50ec3448980838b0dd410c81cf254a383c1df83952ac649cc0ea84b5056636bc0e242b385d61b1c39884e727b21a0423041c586ea08640e78e0f077e558c0ea9273025228a40e241d58b660e547f1930101fa49840c285d508f248520e2ce0f072a38246e683bf254a16cc24984b5095e071493090d6838b505c43e885f1b7a21141ca819f01d613e4a558e6f038a1aec3b0919d130a50ec7ff41c59f02130c3ac8cf30d16139c118823b1ec2071465f8c8f02662f820e2c0370c320acc0ea93d7184a071465c408d8b661adc1ca8ef11f8a1bd43768d491a9a023475c930101b21ccc27283e08e6742cc7e0875711951bb61da904721fa4e243ad44f993fe50ec9298982839f13e41ba82190c2e073c399461997b207545ed41cf8e6e1abc3a183bf2ac60ed42d983950e6a186425781cf22ea3e843768794839f073c3cacc0f1a3232ec645823b02662f720e7d2c1285e55b476481ce8c330ed41df85b3072a3f8c98080d924ba18640c247378b660e543a78bab16f208ec5aa813316ea1cd64468d1c8e67542c1ba46eda85e073a30cc5d508f212e490a86f924e510161da83bf080a020c1939278880b16cc1ca84051fc513e677d837489cb3bc43ae875b03720af46fa81850b2a12f2204c4e52989101698080d924ba242c0c24339872a3df47b4951909f246d210cc3751ee21bb41ba86190ca21d843b186e304f61ccc9d189a50e6e2cc4178943b03e6460c31e87230d7e1f743ea87cf0eb621243f2839f076a188c86e833914ca102420292f31c2a035410c46ed8dda0dd2328cf710ca11bb636091208ca351c48c993090b9a173cab193df2952244432f4619a82e21f430c943b0ec2194477e89908ca31d8c3b0941710fa50ec43d87db1b7a21141ba8e951ee20dd430b899712fa26949528f9b1e6a1ae432880eb1f7e1bae201927e8d13376c8d28dd88ca30bc44ce892b2a8e36c230cd41710fa0dd41ca87612242276474a8ea313c114a636486eb030911ee0058e7686eb002c13186190ad50c9e357838b08f509a67a783e284c7002c131801b0e5e185c13486730cde)) (q (ReplayFast.packedGroup 6 0x2bd428a847f25d62b2c0ab90e491e7100ca588f8e91b31b0412e43638e0e0d8a452d5c504b9227620e896f0f1235fc0f68b231bae058428687cf1dda369417cc24905f21632446c059136d222e49b80f91449183e07c860e90a71654968407f89ba01fa427c73713f109ce28682729087004c9814811948a034451c473180161cc4090459785d6165a402c00b0241119669c843f08c91fde61591570c5e345424b8c328fcf0fe43e8c5cd0be5023e1ca808e885710ac3c4912a8ac740cc6ed40438d6a181447e82610f12158c9f480428f8f03bc0e592808ed7093c92b8dda8e1f180c33e8a5302551a7ea1895730ed602c2345d24b06620ccc60d413198562fa40988bfc8a8306eca8744e5839e006a25ac059224d10261c683b508122422255c5fd1a76510c41a8837108e203430e86cf230912463598d98884b07cc212442d83e6388a212c00b1381107e221872928a50f3e05280a3079d0fee0148e5e877334cc2a04345a7f204249158d6a855b035c5e6413ba8ee12aa090c0152b8a0ee2030cfd909550056ae28121002a546c08640159b720484569801500c20164630933f0e4e0eec7bd951b08720d143b98915045e084c6644121802a018439392d90776546c21c874d223a048418480d70691048638480612b0e08740eb853e802b36e402c872725b240541dd8f7b2a361aec1a28b13042a00545698a0118c224949b589230e1e01244298738802b1c9c1dd8f7b068a2c4c96c874d0e8e1d2c21c951b221e574480a933f1b7201643049563228e08c421681bd27e6499c1a492ff0612447400a92d10242012409d4121aa36443c09091d884ab223c9b541d78df212420ced2190721025e00e801104250146028809680b3002c02c41499a723cf204bc1d7055a0952047c7070339016604780590b5a3bfc04b4059883e01640a486b5040a025c04781cd0e62439c7ed91351c8a04342098425023e0fec48b8fc912d9107e02c8149012e023c0e6961c83ff56f49b0409780b2023c6ab81490e0e08140a386b521ce51e47ed92b30d0e04ac89a840303fe4ccc20f85f90dee025c25a84bb11b220443f386bd0a12483c3f3881109764dac299882310ba13920a4cd5700b2052499f939689cb1a343b490d5073112eeae787d0896b201445243438d6a1c1c6b442738b72462a04bd081251209ca047c343011e513482a408fa67e016602c80970d3d01060478011008222721fdc30909690d762d495c080b30d7402c868b289a025cab98f9b1c5a0f2c1fd8687239e1fda1fdc5ab116a0fea1aec68b012e1c1c1ae872b044612ec301820b03f648ec8f0802286bb1a2ca2680970fa24e6c04b80590d16513446c87c70fce1424452835d0fa21a1c20b87f709ca24443b482f3240a03d485a8823104e21743ec94270636540c55747f793920d7448f810d26d6195220bc68709fa522420e835f082e4c3493a8d651ef91f1e02c90e70d17052404b8db929ad0d7e812835e8cab01ccaf68be4876f425c123435f89fa5224359841d06be35621b1c6ad1b0d025eae28059812e19541b183430d161cc4396865500b20eda345cd5720aa0ee41a1c1492b5a195204bc7630ca90166383872b23c2409402c82230c060d0c04b46559aae052432a8b2b0eee355c32a814916560ee442146558d16355c32a87778e621ddc6ab872d076e4152398d30d1cfe57cc20995f68d17355c345905507731a1c383872725b240541dd95d10e9644d41dc898921a2004490b8c950c0a51f2345cd570cab05248eb43438caa0d1cafb80e306850ee67bd83bb0b1e0ee40de92691d390fbe7bd83bb0e4e19f41f7464b93be17a4afe90e0833b16cc0ce463b871a43ba307d0850c4517766c981968aa72bd407c896e8a63055c87944f9933203e448d42938d7e49c20a4c2932b8a0522265c0ef123512be0b089ee891305846ec4481849201b44404239847226ca1f7d475276e1574589414982920a4c31d961a82930524149901507764cbc1f7414982920a4c216d015077612bc1f7d5c7071505260a482930d16546c6dc8ad3001604349b5933f202a443c1dc86bf20ae31bc216866d04b905266dc814887733decae883bb202a13e42ee4229a7f23e7a0a4c1490526586c39583bb1ef6132c589414985261a2c29883ef1d52192c090c48902420ee4754800b267e1c9c80a8f7b057248740de8e9d27a608c4114825d09022cd4336814889031d9c53a8975164e46340e5848082430ee42d7800b0e56088ca3a840d242e04843fb855289133aa470d858e87df0a4c1f7860f27ee0ee405680ab267e1c9c80a8f7b25b24cbc21c921d037a1d2c13592671d3a4f4c3548231045215a424483f11919192e1c490128c1f0a4c1dd829307de163c782890a8b1f574439843ef85260fbc257c5d71ef50fbe14983bb052614c4345870907de0c1473e89a087df4b6430b839307de002c39390152ba231741c5956300c6091c3358e9701d6080412e85fb095e1d9c4f9954b134d12be501918d28c10fbe28a85a30e12088c8438d7707de12ba298d51b052514160818423262513e69fa921c89231bf438095aa856714c4a7642939b721a2c00582b320aa0a4c2488e2d079621dc27c860f0d9513e682a82931bf61a04ad7914c89231f9c57388a5111a17ec4e7888b0a163bfc8e785ab1255117e8dd83c28527) (ReplayFast.packedGroup 6 0x30e24d8ddf11a502860198cdf019e336c0508ef707a633440668582814300cc66f81ad019e336c2f384c90f5e20f42de407981c20cfc0914053818e512a019ccdd196a00cc03186ff0df6028c5c58137247231f2019c053196a00cc66b855d007b337409b8c7c806700f466a80c7183600cc0678cdb0936151c70b87ff10121e1403c40538a8e00f466a80cf19b62f640298cd7005a2a22029c55d027100f60678cdb007a131c66b855d089a512a01eccdd007a028403186fb0e02014c226856680a7018c37d8701067e03842ae91fa807b32d466987a517b200f466e87a517b2033466882a90456306c032854700c6033c66d80a3028604dc62c8c7d0aba0a7466b922b00a60f9c3c940a197b2052c65a4063996a160c66e8063019e336c05980a3018e306c65a85eb0186335424d80a1030e063c0c58c59194a2364a108cd90b0213141f9889a8143031c60d80cf19b6030c66a849b0142335c66e8cb50bd6033466880b311a61e1c40d84f50dba114c67040c38142113466b40a1818e306c0328cb5019a334466e8063019e336c0598b8b0186335401e811d0926125c66c83f10b224bbc97d88530b0232940c581a90142059c06980d52a5a31f42af923e8143131c02985eb0f461e843ce881b01421ebc7fe82d103a504760678cdb098e32d40638c1b19ba018c0518e19102e205440088090f0a225c62c8079000e10d42a3854f2a1e31f203cc0c7183632d444b8c590166028c03b8079030e062c2c080c5a8423292061ccb5018e306c0678cdb0166126c0198e19102e205440087fb0f0a4aec20592b500ee31f42938c59030e3fea03cc0b30146225c03b8f5b11e5018e0678cdb19be018c2f08cdc80c7337c0318cd70456306c65a806500a6033c66d84c9016601e4061880710261e942788bd90936033466a8cd10dba11646704079823a033c66d84c90f4a2f640668cd105520a946698ccf018a205c40a880110121e1403c8cd907da125c95c84cf08ea1544652858118fa0dec39f4079819e336c05980a50d420fdc03c8cc303b639c432c827506f6125403d43f78926126c95483f119a903160678cdb01662e2c2788fd30926125c67080c519b10476671811d11490dde2c08f92823b019402980cf19b60aac36b80c319690316954876d0c9a3e32031c0cf19b6337c264806306ee33641fb889d1836031c0648bd919a20aac15280c519c6333c40b92a9023a12b447e489d99be018c1bb8cd9019e336c264889d0f0e206c06288a4913b337c031837719b20fdc44e8bd9019a334465a82ab054a338c66792a90d42124c6b98079112e16946618c59262a076cb1e4495831632921bbc0cf19b6132424a8817102a0474404878506ee229666880cd1149160e3d28bd886ef033c66d82a9054a334c66783771836160c66a80b5089a2f622c1c89b11a616042c181871f9232921bbcccf019e336c5c580c717b232d487d813f2896330c62c828f06ed23f66e88cd4892b033c66d80b309e2125c24a8c1b19aa032447e8cd080c7018c60d822b818e2292062c0cf19b602cc27884930ad2033c66d8b8b018a3f4c6718ce10c9e3684115800c80c7018c65a48fd9fa6112c670406380ca033c66d8cdf099223f4031880691fb033c66d80b3102613c424d8cd519ba11340a58bd880c701340318bd891e7316466c88d9830e062c65280d91fbd033e06788a597b2227665a87a5829633723baccb517b2512c09f829d18b117765b8874e8437086c6c745bf8ed22c5a2a9ced12af915366658a02869b48ac1a64303a50e1f3c6d287e51b9e0c0c73a447f8a1603e485841fd8b6204140fe425d84ba4d921acc25d00b2002c1ac426d9f8e4c6c61e425d9dfa09720a7c709029d09a60778f370396177212ec25d11b2229451f800b13fa0bc42a68b39234609a42a9891484d34a742a68b3904d22d0c2fe800b2346229451f89fd05e226bc46c896f159601cc1368b2308e6426420188f3162206dc93f850d01d6380a136c8d904d2547c3ba42698016153459c91a3135e229451f89fd05e2236494e8acb0aa609a459185bf08fe2c42134c8d9135e25bc00589fd114a28fc178854d1672468c94e8acb0aa616a4039826d14e2058477f92f9162216dc28685891b5620dc1cf87b704d109b646c87a504da2b2a3d2c3890016153459c91a3114a28fc4fe82f111b23a8c2a9c49315ea154c7c7831b210a1f5c3108825201d153600589fd11b225bc4d78707121624445a186050a9a0e247c4961d0b522b2ca98855300e62f94800830d01b219e22a6c911168618144859309164623f4588850d11b225bc4528a3f001627f417889af14e2058444e8acb2a6201cc2a6929b25f213742db8dab073e173c3f9454d964625bc53881610a1a27f457a85531d222f943d387a52bb640044108da501ae36cc2c4854d17e1227646c8911168623f458888a5147e002c4fe83531139244647e8b1126122c8c4528a3f001627f417888d912de26bc4888a7120b2245694e8aca9223242c47e8b110e0e002c4fe88a5147e3e242d491bd15e9242e9848b2311fa2c444528a3f001627f417889af11b225bc35686b316862b2c82c910f14e123f69848b231e922b2c47e89af11b225bc039800b13fa058477f874d0b522bd474887a51b4a44dc6608b4291fb46bc538447f92de3cdc3eb88251eae))) (q (q (ReplayFast.packedGroup 6 0x340728a251eae209c3ec8135147604f602c89c1221e215c504839321521094a60413581f6043402c81310e8227040068147298201640988741001a03ec08e8a2d144a3d5c41387d91046203450f80ef01ca31bc09a81ed2596391c52286b30806287436c84a2826b0164854910f141104c60058059064900360058059064a1d041ac8059036e002c0bb89c101f60474077813d143e04345168a250a123d5c40e8829104e1eb4006805918de18fc32286410ee2316c6388313058e3fb462b400d801601644e080ef145a06dc2ab8115026a065c0368c67001a05142268451026212e450e413d8e82002c02c817706b203948738a6314762044336813c82ef1d0402c835b036e0d4c07d811d01ca002c4f5811702ee278c9b5810d0a123d5c2b888d1103a16dc4148557086205f4005835901f601645018efd298206240c589db0e9a01cca1b809517c9062e07d8059298206244ed807328d106264f5850909fa0d7c23089f908060aca0bec00b06b60d4c08e80591dfa53043b98be500e637b44ed417780160d4c3a0805921ce298c063813c826f173493c411d823a0d4c1ad800b1251047602c893706c2002c48e40fb8d8203963a080e1801612d2068c89910a5017673b80d100ba1ab408e89ed0e0e03ec4f080e1104244846c389270afa4f0a070c137138a034402e8731137e0bdc08e89ed01f62784070816102ee249a070c8350fd20c7a06dc6bf06461c8c06d405d8e5e039402c945f1dfa04dc4e2811d13da0624493816101ca01644df82f70e261cbca2f89ff01f62784285897900ba1d8c3f487ed13e2216441c8601226e03844fd960d13b103964ff8137138a04744f680d101f627848908e7702fa26fc0c4892702c203943f4883500ba44dc4bc89d907265872072c137138a05f44df82f70dc644844ff80fb13c204744f6850b01a2216430080e513f5062673b9121000627fc09b89c5023a03443838d87011e1ad409595fb12f24924316824f19f245948af8f7c82fb39dc8908003026e271407d89e1023a27b428580d11ef650042db89e90ade505c43e88330b12161c0b095fb011e249a021c205008505de1b1912082cf52ec0954137a21e39da08ed30922410466201805a81a327dc07f80d113d203ec4f0856f023221f440f906b13b24a7489041198e22046439c40d18ec627c44fb8e772802034208cc04901a239da07dd1210fc203ec98489ec81ff1cbc02c80d128bd03ee73b80ff026e0b0c4938f9b13d214342d48709023227dc08e883510fe04e407d94168273108402d411d93b2160408e89ff2bf634ec8888906823b1ab43a78f890239046616181ed023201640249417295621f44ff8845266e3ad44fd41379cee04dc4fb951b01a104de2d48e77254a0e547cd89e90a1a03fc4ec83632c4a27fc00180fb282e21f44198d3b263a055c2db8f770342032c7be40ff826e03fc35792a51ced04de32589f701fe1394a8d8e7681ff192c4fb85af0e12249c1ba805901fe27b409b89ff0eca1c9c4ea8fc5134225e46188177138904de09c841b026d04e63b189f108ee4fba09bc5af00664fba08ec28d138a11a458240ff8eca275487189f704c6194489040fb80b22962072d0250cf650c498480e501fe172425b80fa81ff1ab429b8e2481f7000c24695fb1a490396a0f95150d3e546400d40e18b6e170c2c489ec81bb00fc06c81990211036e30186ad085e49c477394a2819f142c0d1403da65600f2063c9f5109d031607f80fa81870bcc9e440a1916637aa03dc0a5057a4e3203cc39b243101de1c5954e80c7370426c40538b02354201ec5690ac100be06b803b005d00060008cb48067043408480dd0a7900c657494a4800300f40008c5902863372000c7a517b200045c5803b01ae002c21b81090b6200c40198e2b247e36e42ac919f058210446708049132a0d3412e8d631a2100ce5c587a517b200ec00580d7086e04240188cd719be00cc22b84591fee336c6708cdd0bea179c2a5895b1fe2049c21c8db90092356a019c0d70f4a2f6401d800b021210dc2d8919f0a82049c206853c806316c4226853d233e075c8b7402f8016043a000c0a300c61bec65a80011836031c5ec802f030e04fc3ba8c5905fa00fc1a2402f80c6000460d80c717b2032466880cf19b600cc66f84c9196a06b401787b1264e333c0f3805301c2028c052813f0eea316418282fd007e09ac0408108805f000460d805301923344063803319be32d40678cdb00c6028c77b83d319a60cfc3ba40018066337c65a80cf19b6179c26480b300ca02842788815102620643c287b1005e3bdc03b80010062009c4038cc317b208d466882cd00f500be0178c59196a01e4051818703160312050c0cf19b6126c0508cd4805f033c66d803319be32d42f384c9016600bc0c780c319aa02846ef8076814301e40678cdb014e124c24b8f9319b101e62c080790142329406d8c1b031632d206dc03300c61c042c080a10b3216943a687491ff2167c6528079030e32d40c48c5901b600fc99c937f06420bfc9178301090e14d2050c079030e018c05180e502fa0c140508c1b018e1dd2050c06300f2061c07280a302fa0df4667806906f2334c157803319be06cc0508bd9196a063c62c803b2a5502860678cdb0066337c264802727ad01e665a80630146028466980790079) (ReplayFast.packedGroup 6 0x102c070800d0c5a18bc9e088ee803336bc0e980190ec2079e2bb8b0a83a7303c68685a900160f7c9b681e72c4a3ba48a08262803315dc0e9800b0032303c68685a909ca084c4ff872f04d6000c161895903da4db40778033063a100c7e841d38ec257342729573181e16a4686821304ca074c774872707762c4c7bd426580160172109cee907763dec190901483a713943938617181e1c24005872f04d6099400182c303da4db47af803305de100c20890cb072234dc109863b0aee03bc0e942138e4e002c21c821284cb1034753842104ca4c2431942659d4e3a5c2128a1501b2100c075842900061cbc7c0826b109a1f64984800b291e27940b98ddb04c910a69848018884b3aa4206c72f26122b4a205c0590cd10ffe6ed8324845308a41ff43139d2e2582096c0eb0016031c07780f5080204b420585b11ce61034189927f08461e643c888031785103609680eb0016031c07a80ef0816109420090550b6239cc2148b3502421032214c5b11ce60e540cf87910851109620085b11ce609743368425072a067c3c88767165610a693f919308ae2f0a212c25d0cda07fa206ce97164d0abe41682af0b0a07a2096c00b018e03d420080ef01d615cc2d88e73028204b2115d65f0ce628da0a0c22b0ce60504b2f422b828628dc08b8b08828719bc3388a370283045c4b3412d81d6002c06380f5080201240778573084a04b4005822b18ed04b600580c701ea100407780eb028604b40a0813f081a15cc0248c8b084b16c47398424881b10342054425a48e04a48b7819b281a028c9579312881b322c2d893ef17ba47bc28987910336503401c440ba6ae25aa200c4db26be4da2189d3ef0626136c9b4820d0ce22bb21bcc67304b905c60b8837887ef19b4a3343f3a74628d21f6c9ff00063caa1f3c0a70d860282019c0330a890f7e2f4812a876f0bc497e427b8b6210a203ec27b00f903c66ff80f0875b4c24aba438580b24112115c72f045504ee387813a8433169410c41b7945206da1bec05d14050de638384be86bf1bdc30a435995c631fa08dc71902350d0602c8340856b03e4285816122ba3c3c47642538a163d049324251840a51e409541b1a242355c4f9418d80b2073c5074071878a0c1487f8e4921dd01be2398161250223b46ed81ab0faa1f3c3eb885d1b4a1f943d58d3b0b1639d40ca86e70a1e1444128825300e201bc34684d70f1500d60f985fd05e6093c6eb8eed1dca1f543e780350f6e21743f288bb188e1a3c3498e150172063424c82b509a206c43c142ed85da05221a7d3af22cd0d368879054868b253c98e433f9e4e324c680433d8ec20172192d4e51aae299a190c5b10e12464c6c393df1396197408181b90e3a4c0218fc66d04b90406080895c862701249b440898eca0222181d36b06ea248a180c3752b790bfe52e81171411075e4f781d713d50bf6a7e8a0285db01641a98a3485833c9c59241d783ae276a0c5c18b12fd0ace1c992188243062400590550e121d9c58b82b315a2048452282af1b120d4ca278473105625d45108dbd0b620e5495290ab24321ab48c68b3e8243002c090905485671d9c58b81890016415438485af1f8a2fbc159812114890ace6c48353289e20ac4ba8dbd011e460c59f42af9a5a362214ec07304d10a3647d812a84d701640e780e084cf139c19e4263aa5251c48c985cf1d3e197a115c14501c1079e21085a9277a011401941d7a63a27fa0e9c957124224eca53895883670c1429241ad890629ca0d4c2670739068e0b083028333344461f418b884a28ea0bec7470dea0e120bbcad318c105260708efd02fa052400589ff00b2530433589c101c21a0412e8a0302ee443c4e3417d801601640a480e10312062c43b81992a160f8c1df83bd1f62280c1ae817c83330384005805904760b8c175834f03320f7c1df8fb106ba04345e141998e9a52cc1ed87e7031f173cab1418b8d86062c175956324f259a20c5c3e308020f920c4c00b229d05f602c89c113d6045c9b5810d188a1b546264177849e0bdc38b86010d7a509c4288f0a82d34ba48b78fe0829b4ba40b44149829204d41a9835b0016448a0a4c135001a1d041a9835b001627ca09ac00d00b204d40a487411469052602c8361001626e20a2c059039e47b209ac00b026904f62d893be826b1d0402c813506c2454a09ac0590e82003489089c081f70e4c97694370b521c246b492790b9a13ec47240dba35e0382006c00d296a036a072d36b18a5036e00683ad01c2036c07283e505c60524ab140e58b9617d41ef84512c81036ea1b80e501b602c4ab183dd058a0912072d1491799036e0578464801b002c098800d0e82039406d835301f62a7c4bd40fb81b604c43a0835313d6003407d811d01ca09d409a89e326d60434468813d0caa276a09ec5b72c1904d694e827501b604c43a0835313d6045c07d811d00b2276c03981352ab204f402c814d14c62fca09ac74101b60d4c09880fb023a27ac08b8a0313b601cc13a8059026a298c60386db17f104f65318c04826b39441db40db8262003407d8741023a039402c8a2d138203bc09a813d1476051cb0394c100b22874384910f01b60bb45048a432b4228c209ec05901f6443c42b813d14120e4c3eb94c10f564a743848a1d05da01cc5e28a30826b01640988741138203ec08e80ef145a)) (q (ReplayFast.packedGroup 6 0x70c34686bb10ee1d6458b8727238229120e1c00b06fa1ba418c8f7d0a99070676e87b51046203424e84ed094201b442e850b20aa124c36986d90ed22abc8bb8f2903fe0974a18867b091a10fa0bec18102fe00440e1409181221daa0bdc28505963eba04cc3b5072a102413088cd253e02041c181b9071502366eb88db1e3901ae9848ad3203240143bb924680d3276c494807312f5019e1c5875303810196046876500ca07b404c406582f60234035806511fe073c00588a700b2019c0348eed27ee22da04cc17b011a01ac03288ff039e002c453872700b20a1c033933f2a36443c44f82b903e63282032c08d02fa002c0bd88a700d60a8c14388e70e0e019c0348eed116e0e24453808d0ec6026447a9465241a2354032889285470234005805902f61cbc151835506f90a8e0bd88ae850f0234984817b0ec623d2134c00b06f905f60f6813a82f71d84046406b811a1d84460406580ce01ac0328830811b355c04688c70ed2244a0a7c8e304c20c341c183c900ed02366ab8353112a05ec486891302fa228c04688d704d2019c03280691d221ea43db885d202e0a02046c353112a05f4451817b121a02340a789030e0e0d6c033806b00ca01a42d493c11f1222a445c93510fd61edc406885d05da0a0c7f9869282fb053c481870706b60234033806b072657a4474817d107211942c5859b11ad05f6489835b02f6243403487ed10ca0a1c455911f11721aec1b983b522d9053e1ad817b121a0234737886502fa228c1c98465029e235a0bec36104d105ee1348353112a05ec451806700ca01a4188809902fa0e2445c88eb0fd61fb43db880d0f5622ec748890311ae0bb484d878882fb05ec451817d06a62254046806700d601943a795e90b5223a441888d682fb0194034870b0e861c243a387071152235c48184650f8622ea0bdc353112a02340328069072615fc35888d708ca1fb414388b90762098415195e90e1605f45b288a902f64dfc07c8b6a8547233c44a806700d601944748dcf10761eb474888a905460e842fc860503da240c2039098850f0e4c1a9808d00ce0194034836511d60dbc1b888a9073e0bdc38588b12bd238cc9ee95db07ba1ecc1438c0a88cb0d4c44a808d00ce01ac03287ab10723a446e788a911d21c2caf4436180ca01a474743538d820232134c00b115102361a9808d1aae23a400588a901320d8446b826903961192134c08d06a6355c474800b11520d8446b809900ce019413488dd0a1a16e47c58465a54a22521b0c0f50af621c2134c00b01b60d4c0468d5711d2026445480650e124a940ce889504d21f1c45889a111710d6e0058098811b019c032800b06a6355c454835b117223ac3f587ed0f6e20343d5808d112a3a440ca809911ae03ac74982ed0e12168c6b488a285db100c035806500d222ec4819093084e233a046c00b11520d6c45c88eb0fd6217440687b700ca01a41768903117639bc451890d011a233c277891285db0e54005870705d90d6e0058389076a164c2ec88dd06b622540b991f31cd622f452a83830eb6237c350929686b722a4033806501324c8c46b80f920c23a421a9cd5711f10bb604c8faa836f146428a85170862012c011418d826a58620a4c72f00161d8c0c64135826a0ecc0e7951b20e104d60c383750ec6002c0d881f300b201243b0872f026a052418e87d510923cac75a83b3202a2cb435f8a208293061c1ba8763001606c439780eb01f247342a2874d2c1104d609a8763001606c40f9818706ea012402c82750c2e100c8ab91fd043a11e41924135830e0dd43b1800b036207cc02c8049287621f40a48761058604d4201860f083647320a4c04900b21ce437286e11e7504d60c382c306ea0da400581b100920164a2a8bcf0a2603ac00c831d0faa31b44248eb5165904762d28fc481b7036c1a9835b1aae052206dcd5701b611941b0825d0d0204d206dcd5701b503ee77d9309077e14a206dc0db0d0e04d206dc46506c2016452280db0ece0bb206dc0e101b61b0408e40db80b211941b080ef01b628942d480e100b228ec09a866b036e03ec0c541b78bf60164a308a090712387a06dc46501de03841b08059147617ec09a866b036e036c50494611dfa062a0dbc36100b228ec2fd80e10c7a04d43358a2d036e14247ab8823103a21249518eb51412557c0c544659aae098c0a443ff87fe06c21a7c00b069d112e63582e50895070e89481c30705118625789c6889707341f2431381d603bc8f78312887f349462084971a4d10ee0e795ac833b3bf40ce443180421ac4309825f0861047e08f810888730c5c1be4435a67e06721d5c059065a33bc65783ab1a1110c62e986a4885f1ac471f4309862e06c20cec71f18d501c6038875a823f002c08684210e5a0c2408f851f0f1e10bc005810d0a761c2400e801f22ae07340ce442f823e1cb4962844b089a004400f800b021a10bc6ea8597048d10be6dc8c6a88530bac9ef432987ce1c9498280a10d8a0ca2212c7250a3619fc2e89019274a401c87e875d248e06ec21d843f245a3ab4775812309161a743a28564881b2db43a7403b899625ea019c545007600ca205d2f10be10a26a4082890fb90e4612493428643101c8bc83c284d70064001872f04cb505c43e8dbd063a098e3b0837c8427258c58c88f100dd074e1ef85a90e5e) (q (ReplayFast.packedGroup 6 0x5c4887805b017621dc09383930afe1ac4a63810d15aa050c7f79409011634f415c914b29be008a0a1c72f00160c0c170866b2a7a054c4fa8e990ff1049e21d8877001605140e78171221e016c10882c303da025c0c181271106289c005876100ba29ac8608b3703ce378c0a18c7484234a7421d4171842210ec0b895d1202a451c1dd821107c20e4c09a421182e2586c88781cf253a4a341084171a21e0b241dd81cf02e20ba494e821085d3172433a4211800608420b8c17105933b5c16485cf25da04d63b187612b5a04d44d242c98e461cd43ad42118016006410882e0857b0af416442e1858607b409242b1a8620ac2092c00b0e5e505c43e87611b7a04920b6c2e105d205b21a0d43106461c8c28088b502db173c982405b82da175c2ea956300b618240e742118ec20d020fad5632a1505deab193de82e30eec21d416d9ef6073c02dc05b261256b2092c35b00b904260058019093101ae00c861080b705b4a8d81770e0e05b4279863100b6042439785a700d618b4984808f0d5a07d47db83a5042204940058ed5238a185c10581fb0a460c3c0b8930901520fac11a92150eaa3de2054d067015105b6212810907be002c08693090e5e05b21efc1092612002c89080f5239905de084812b0e5e002c047810d261211dc0b6800b111d05b606d817682130f7c2d187072612002c0848389076a3e243188e93238a35d2084d0c50b4614540058e971d4e438420c86290c62307495295bf021213dc4a0816d090a1d543f941f58cfe07d224cc56b04db002c1369416892f1c5434c44959b7a4a1a248c0f91e2d122e8f88d571505121e7618e7688cf375c6ff43eb9a4a2f8c68f846707d63a7c620433d80160cf223cc48b090e11e43b2876100921cbc02c905500161c9ca0b930900ba2a542418c6b239e47c415a95b889071cbc241905489171d8c3b0804900b25714a0b95cd15d210d44d28777026a2ca2243d10f00921cbc02c9055282e555c241d6550a0e006223cc7650ec2292c3b195c5064905fe8ff928d20ad05f639283892286365c1da85d9238a3d742ed817f204605f223bc5d91f79084e38386a680cb0194109403580ca00d2037c06500dd10f6032880687bb01946f343af80ca3e8a112c0650f19003e032800e809f0194027422387ba2e9a071c6030e0e1cac33d80e3044648ec7d3843d2bed038e33d86030e0e1cac72392cb22aa4cc480684130e9648ac91e8477089a038c7b38225075e0d1c8e48dcc81c7038c90d8bc288ef180c33d90a488eb0c943b1820088cb0e6c35885ad261248347788c210de21d64a8484638b9a154a17cc7e51b4a058417c8e74887303e4705831a86c3002c0d88b07239a52644b24279a6921d0c23140bb817604e46ab8b2684db1d8c43e8dbd06c104e6136800b13da10fc13c83b5071211940e78a2f163a11d409581ed087238b457e914112be42543eb87d9104a22149618adf02725194a0b86ad003111d6b0e843888cb4fdc13cc439001627b421f929d04f110fe02c8355145d09e613c84398ec62c6213cd5c5039e2c740958279251a2bf213cca5f001627b40f68dd70fb222143eb882504f2505c09c805b1afa2b7a13cc547003215bca788ade84db1d9454a41678e0e059c186812b0dfe1bdc3039489231e496a05dc76101763bf413c4099876a026413642799aae09e2160c7bb1a5102ee05d8d570ec209e63b48a96817710e46ab910f01760b043b08a6105e609e41a58ae107721d9c58d91cf21422bfa13cc6870016018c06d81ed14c2375c3ea87b710ba09e2160c0bb0d0e1d844d18a6112c20ee421f82c10faa1edc42e827900c707ec34386ad0c0a4c3408594e300c509e63b38b1b03da268c5308b252492093c623942705060b2c36d86df04ba01b47c28278887f1a1c8069317164a2af4127807306962b8494387d50f6e203442e8281284e1b7c12e928509450ee600580da858307b40fd820b215203ac07c8ae108420ee205dc0bb0ec22c7a05dc00b01b60b040e78a3105e2268c0f99183184e1f543e7825d10ba1f94391868101762c9419f8a61076a0e2487e8d970eb613ac0dc86bb2ac646749ef824902f902ee39186bf265a4cec3ad80bb076a026a160d0150d76443c02c8761134629840f982f31bae309c3ea825d10ba4cdc16044399aae002c3b089ee881f0e344844409a6e234ca1eed38716d90ec68ba810c86b3103c408431f8062284c18f8358802b002c21a801487430e8468186dd1a2d0e8636786d119fd0dce9d5899286df2c944b98a73251e2c521b0c1b1140a0c22062d4c90d7a03121adc29508710d4e3b095d6861b124409542ed8ebe19742f942a3a1fa440c1c4924e850f137429c41ff95e22c7c4fc8f171475070e9848b2a8383002c0e187b5103a369471b85b71046203424e84ed038207fc7be82a3050e06c2151c7b5103a369471b8823101a179424e42879c6e16dc28591111ef60c94aa28a3483ff070c3da881d1b4a38dc2db8823101a12742768da7038217942fa850b12ca0584888820083872c9c0e1885d164a3db412e880d10c62c6c24e84ed094201b42499431091a1b4c36c917d163e19ec21f41c3904614b43da90bd001627bca318961239e30e20e0c00b0a4e415476e87b50a16208c40e8827104a203442e8da50fb2127471b84ed0b6e07041be8b470976) (ReplayFast.packedGroup 6 0x42ec391825d020e1c9c38686ad0d0e4c348688403082652747a28d9b06be191c31f8ce8819f04bc17880670e361c9485d872304ba041c38691cd16362b0406785fb0c022cac599871b0d5a041c392868725664c3473f90d103da018c1b091d50c55033e1788f450806101c595930d166a2ccc35e93aa80cf1c6c392812f0e460974083872700ce03a409a813b022a4734067817d903a407a09dd0bb15ba28b4856881d2169045638d872304ba019c0748135025e1c9c37d8115144a28c409d82f3141205f4759881d1b4a37840ab867926c505f61798a09238a222a09dc71b0e46097403380e9026a04543938a250e4a42ec097870d10e620947d241358bf6180459e4115825e1c6c39290bb05e207a405d40e98dee0192067cb07146a2c6c9dc8b3280cf1bdc357912f019e1abc38d8725217604bc391825d020e1c9c38686f7026a2cd45228b17167e2c9c17885fb0b72469c8e08f451c7220d4412882f080611a46f08eb30aaa1a8c0ab8ccb022a1d440748066826b033c38d8afa819f1c6c82b871b019e1d9c6ad40cf8e361c9485d812f0e4609740838727019e079c11f40cf8bf602ec09a8767146a469c8e08835104a14bc0679374826b1d9c51a89a705e21e52097c71b0311049637b86f91f821d4446541098e36415a083c7250e362b4a050c71b20a9022e0ce817c80d7081c6ad4061945a2c5c4cf83b71619016e32480008083027430c8be4802f022c1288016803f1d8c18440178116005c035801f083a1a1cb08401f80d6022c00b806100b60494047801f01421acc383841d225e1a1c37f804129d501ae045801700c2023c02d806b0142137c93c932f083a04ec343865d0f7237e479f406b89fe005a030d10f024a022c00b808f00b604bc083800300c207b40844061801601840354107811604bc08386030c0e049400b86b3011e016cb0e85ab00aa04d41de83db116a17cc7308d650ee639943128c78826b022c0838603024a015400f81430fe504be04580e32b8a04ba083c107011501ae001800b00d504be092805b025d0186359947b051a16bc0308427045104be1e6858e824b022c3028107802e0196359912e802f007c045870700b6002c095910f00ca005c356860502160ff446481df04e2582a00bc017020e443c032808b1f360064001812b03da074c0924107802e007c12b812f026a041c94c8016826b52d400b4107802e04bc43b8107077e19741f2412f8116443c032810724f204ac0f6805b2906002c371812e820f022c00b910f00ca04ac0f6801f00b6002c3ae875b1c5a173c39a8a29228e4f7c0974065ab8a005e00b80652ba20eec0c18eef07c501960458017020e04ac10581fb026a443c00f870700b6002c69980650e06076c18784210e92486c2a14065801615ac09586290006002c0f6872f04da448400c8e870ec61d84510807d01d60194a7241db802e041c04584212259005e02d808b0256443c00b801f0e0e002c35686050216582c39888c88307016c8878003011604ac0fd800b026a425c00f82b9002e1cbc1e880592ba20eec80a947d000212341d587f700f9041e045812b221e041a09ac05b011604ac8878017003e1c1c0058efb077604d4356860502162324b054135803e443c045812b03f6082c77d83bb026a041e0f6800b01b6041a09ac70700164a942d88d330c62189c2a1921b2441041e001800b06d2505c3b1887d03623cb4a72401f820e007a097c0190ec2017414a812f057a10fc1aa8439144504be02e801900061cbc1328de31279041e04582110256060c391870700b60e541b185ad241a45048b0805502a63a7c75e8f7d0eaa4f7a00fc08b0306002c09a801f27f2041c0979134826b022c108812b03da060c39387230e4a1be402d800b046e16a488781352c1601540ed862f0a8603ac098826a83b706040948019000604ac0f6872f001a0994075926f2bed04d604582110256016c773924903b646841de86ad026908de04582110256060c392805b046e003488782c900c6492211bc08b042204ac0c1823707c63be43aa85f0825f002c086808b042204ac0c187270e461c94356862d00060154094812f046a195a164c12b03da1cbc005960b0006006444782648423060c2d5959104210af602e8355126908460c182111cf60fe43f942118b560ef41df875512e1060e37b808b0306443c10883bd0ea64ac4773830c815b02b41934211a21e060c37b82110116016c09580170866073c1f142118116060c0f3c6ad0dee44ba0e7c6ad1c4a08dc31c41838e4e002c2b5800b00b61c9439187270032000c386873910f61cbc3b18761224228849d183531de64ee458c41718d724a920a9c1a11d760692055c0cb0155050e880875c826b0d7c3af408b811604d421d40ab872a24e4980408b81163dc4045814301560efcaad93de8287022c02d8143028a0ed432f85290196464a0a2c5ad27be05dc2e682ec8287022c02d8143028a1d7c2e68176828b0ef41da88b50cbe3df4041961682870e5415e88b51efa17343ab84290161022e0458135ab8a4cfc09a41279ef60eec70d87e30b1e06f49f9408ba21e016c005843b01164a740e7872f0ec20174408896914d643044d490e51589022e02d910f039e002c0a2843b02e2022c36180bb0afe4a740a18ad50e4a3bfc0b68ef88117002c0a2843b039e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e05680e900cd04263b084ba80cf1bbc03280ad00ce005c05093090e4e1c940848d4b06ea0e1408c856f0eca2a445088491128504661ba8a86822b1d9400b94d2815b02b403380170186019439386ef022a48441804115815a0426033801700161c9c39195bd0ec21d9445f8a9b01fe241455440ad80ce005c06180a100ca4c24005871b0e4e1c9438686ef0d5a04ac0f6810924aa04543b08dff015a05e425d852d0232378a08ac067002e1c94b2a410980ce019400b80a12612002c38d87270e4a033eadc87610eca595454d80f909763c5c54a40ad904e1f6484a8a9a80cf030c0338e7f0e36019498480ad0186019c35687252176028400587270dde07b4102930d00c6100c2199255221e0924067854d111613e44bb82f106a20b02067c533104e1f6418e831b09760bc40fc40ad81d2019e38d87270212082408480a100ca4c2405d871b0e4a42ec391825d01861c9c38686f70dde002c06785ab1bee13f4ac88cf5232602b403340cf85e23b64a6b85fb1db6101c3368253019e48442a6410980ca4c2405d81090e361c9485d872304ba030c05087270e1a1bbc00580db01ea407c2b8881d022a047451d8a452262287208ec8290fb60bc47a881170676191c2ab41158016036c7d485ab0d5e3e248de8a0882131c6c3928065261242ec391825d01421c9c3868a2d161a0bc42fd87710239030e050806526121c9c39187250e361bec00d825d2176030c09a8109022a0494335812f162e19b4586412581420194984871b0e4e006c061811502121c8c12e81350e4a42ec386800b01b603d409d9409024a407c2b88823103a07fc42490ad03163ad209dc0f5026a04ec80f881d215a290451d9425143904ee58a8b0d284a2ae2097c01b001a407c7d48823103a21748568a41148a28241c8911e824b28b458a8b0d222a267a08ac71b00160df4005871b0e4e006c06189f900ca4c244f7872304ba27fc35e866d253a0492084c7270036030c03293090e361c9485d87230142002c0848115273504969c98ea113b5045600d825d026a0454856811d8f9e46aa08ac01b03f1042638d872700361c8c12e80c3026a019498487252176028438686ef021209a408a86b71a7a2bac07c8a4521622ac208ac71b0e4a1c8c39380652612006c85d80c304d2097409a80ce82131c6c005837d00ca1c9c00d871b26121c8c12e80c3026a1c9485d80a100161c345a38b3f148a2c5c59384bb15a20cd41788473275607046f8886f1c72190c0f040cf967e291458b8ab11e8626ca00dc0170035030e03280a12612002c38d87270e461c9412e90bb01862d1c1be8a45162e1804856817c8187019438d800b0186033c084811512f650249cd411580ca1c6c392930921761c8c12e8727022a51e44bf41158c021c34178886d10ba3db4234948882131c6ca3c89b0819f1c6c06791b10e36033c06181079dfa26c2067c71b00ca4c24061872521761c8c12e800b0e4e1c3406781071dfa25ea083c0cf0d7a1804984810705e221b442e911f1eda09247e1908106e602ea083d309020d033e98480cf0212041e51881071439042630082f110da21747b687690731033e005939a81870194984871b0e4a42ec391825d00161c9c38686fb018627044f782fd13fe180406789db08e6510cacb8157138e19e49cd40cf8c024c24005961d0ed2275c04783891252118479289c681870194984871b0e4a42ec391825d0e4e1c340678a4114621af40838a1d2c3a07e438d872304ba1804393808f071224dc0618a08820f1af43008f2908e62184432885910721da41798a1922222822067c06526121c6c39290bb0e460974050870d0df60bc40678107237a2c52083c60110da1da442e911f1eda509c1248399268606b2067c0650e4a09d420b40a180ca4c24005871b0e4e1c8c39280a1020e01ac12e8ae113c62b745128afb019e2be430086bd2756105c55a40cf80ca028438d806b15f61bbc35681091b0e033a084c06b0e3602843938a2500ca2bec9848ae10016278c4aa876909161c9485d910f14ae0be43e78f36820f01ac77e871b23fd033e3b4848a81431c6c03580a11dfa47fa050c71b0e4601ac12e806526122b843938a250e4a2b7400589e315e217ec7a887cf1332036c8c1406b802e47c2033c38b01623b3412d81a880cb019400b80a080cb1c6c37b806b020e019c3b380651655019e0848107019e019c0358125025e1c6c107871b0e46097433687250e1a1bbc3b39055160e04742849115134d041e38d8afb00ce01ac08a871b020e2cd208ac1250e361c8c12e8601168d041e067806b00ce04bc38d800b0e4a041c58b854d0a1230ec8e041078df2086452a871b03ea4152067c71b0e4e46b2035c71b0e4e46b438d872304ba041c392806b239a2c1c5608b35019e0fdc59540cf8dee033c3439332819f1c6c0358b350e4a2c1c8e68509025e0bc4033872304ba041c37789a7019e2ccc356905509e6540c1b040cf8c02469c82a8861284e443c192406b8e36415c03591bd025d01ae392871b040d019e38d872500d61c6c39391ad01761c6c391825d025e1c9485d80cf00ce17ec17881e880cf033c38d80670ece2bea033c0bb019e1c6c8eb871b025e033c17880670e4a42ec08a85b90e361c8c12e870d1442180471c847300f9045638d812f019e16e417880670e4a) (ReplayFast.packedGroup 6 0x52c5bf40378dde1d74035808517362d840028b89017a01d401b8b7f00be1dfc3e5824100d62e6c5d883d305521bd43a390090182018c5c9827516d20afc04d80cb050e0e02042c07500d61d1c38283e12622001401b844f010a0284035874707c2021c5ab80b916a9021e035874707c2052c04340a1970e2d745d78bb316fa02f415481ab00be0f743bf84d5099a1f2c5df8bb720121db45c8408796f602e45bc408580d61d1c1f08b97010a02e45ca40858e0a4c4201bc08516ae00dc5a64075889211540028b8917622ed4013cb61005601ac5cd82a90e8a1c1c3a387090e862dfc0d58027099a2ee462183f1094a2da458080750bb9009e5b0806b173602f41ee4005815e001403587070e8e1d0c3858b55173e028411681d91756455c2248ba1010e18f43209321175a137c16386cb004e310c3b6829e804f2e9c5aa806b172a02f4378874317461aa41478b67004e15c46f94087973e11245d0806b172a02f43a287070e8e1c243a1870b010e4f3c1f88ba307f6412c206408780d62e5405e8b9f094a021c7838ba2814300145cf806b08aa0912002c705019a038c002402d8dde363a002c0a100d61d1438387470e0a1c243a1870b172a2d545d682ab005a00141228bab03b21b446f28275013a18642068ba70a5610045778afb278e06941ba400596aa02841168001089e01ac5ca80bd175a00145d040a18142033407440a180d6033c12280a10dde1bd45ca8b5500022e8405e802d054e0fa472c86810ef21dec5d387fd257a2ea43ab8347173a04243b68b8d042e1dbc19980d31c562dd2084cba716aa00b40358b95017a2e8c2668f4b07ba151c0d3854f02522dd2074c70501c74c4406140cf8142100c2ad40cd80d65372061c06b0e8e0f9405cc7070e0a1c243859397111a101c4e440a180d61d1438387470e861c2c22782450cb64f540ec87cd014201645b38b9516aa2eac72d93210ef61e145d3852b081a186413a88811caa1db45d140a183b21c1c385809d01964f543788743051e07dc3e686a9088a12a2043cb9f09622d9a042c02d00562e0a035c06b015e021411d8087018501ee0998b7480d71c2c06d806b00f6021e5aa8b790e8a1d1c38487430e16021c09f81b5081a035c1d8407b8e16036c5d580850de21bbc117800100f62e8432286650e0a1c2412e8ad7174d01ee3a287050e12114453e8ba680d71c1438580db1756021403d80c3019a08bc000806b04ba02e4050406b810a1c2c06d8bab00f61c1c024812900d501ee38580db010a030c03d86f10dde08bc8ef93d081872de43a287470e862d54043813f2a1e103205cc6450c862e842748bac8143028405840af8e16036a043c08716e902b6382870b12f6433c4c7407b8de21bbc057807a81431bbc15d8e34810f2d540998b78810b1c143a28eff20aa1bbc3a386f32b120dacac540818e12006203bcb4f16b219245b14071878a41bcab9872700e1018e05c827d05b1017600b83b2807b09841c786b100ba0a84a6282e7040600f202ec38f0102021c01ec14f02de05ac03b401b836238541924019802e1cbc82a805d007a002c00d847900c6006443e8085002e47c440f8db301ea39da00dc065007a017400d80a10d8a56da050c5ad00f21bc43ac8e810b9e1192035c14116e9019e35885ad2612570c94e80af0d8a096c16f4019a39e0062031c7332ae64c24610844480bb01748e7803c80bb019c00d930901421d8402e80632612059a02ec06b002e019c02e95bc8143019c03580a10ec2017600b872f0016017425d95dd041a1d9445f8a9b14ee460c78993ec814300f4033801b0a420452033c03d08f221f441980672aae41bc1c790ef0b6e055c3b080850b1236442858ada810b4c243b0813880cf005c0058e770ec2005c033808508f221f46de8059025607b42334085aae600f40428e2d0b920f2c45a8f7c810b005c39780f100ce038c98486e3002e11e443e8dbd10f6016401e80651bb6375c07581ed085602143b2903f14de221a042c707088a181423e8501010648ac7be93db0335019e00b800b08f221f40248059090d00f604280490262005c005803d2b7247c473b84830c1900f6042847910fa0124098803d0016005c0339557073a58742434085810a0dd408a4085803653ec01ec00b002e1cbc084833d058607b400b803d08f221f46de831d010a03e48f84085802e56e201ec03d00d6002c00b93090e5e033a01ec01b007a0194a918e2d0b9233941e48396807b021403380a119ca172471682c303da005c984806508ce1f64442847910f206ec77f803d1aba1d2408540a1802e006c23c887d23e256e424a8dfe810b4c240058017010a012439780cf23e1021600b80ad10fa5954a0b40678016019c02c847910fa02843998085002e39dc056c2c303da36f42334085a612019c00b80a1015a1114280808508f221f440f86b11ab2100cb2a8765091629bc29640ad9e92005c005806701421ccc23c887d1b7a016416181ed08ce39da050c06708f221f46de804900b2005c397800b23e239dcadc860d250e0064aab80f080cf0dd4128811480cb02b4074806701421c8c392871b0016097403280c70016276c4f589f90bf615c4784406582323bf438d806700160194074811901860d8c034953101c90466033800b0e362312074d29d00c902b6005871b04c6)) (q (ReplayFast.packedGroup 6 0x70a055c5ad1efa1d7493980ab24f1046635c80b4822b535c59f83b5022a1bec8238145047d04567d783b521fa050cab185cf047d043e35a90c880ef1adc2d58076821307cc18e40e98b9e118a073c38d1eb903566ab80d481c7008400c40d595161d845464071a61202ea000c00100e1034e00088c8819f00041a74079800201e2066c001060d031600092188187000427940c1800253fa05ec001088102e600087c0816b000490640af80025582056c0011b0d02860008d3c813f00047e2409d800251b204dc0011a8d025e000948c81230004329408780024bd2042c00124a90206000917e80ff00047c4407b8002078a03bc0011ad101060008702804300847a687e280671c64a28402180160084020841b1c3605a42d78033179901d649b871912b9018e00082b280434a7401086af005d00860208ea900c609ec01085af0836386c073853d0df230c438086fd02d200bc82a8657179a08d411781ea80d700043a740639a1a3aa420d85af1c3614f437c87010546415202fc18b148a28ec43489c080b71e9c0ca81610401013e4f580ef12b901362fe8ddb0faa1edc17981f30122465a020d29d1b72415494e841b1d4e049a017d2a520a900b62d280ba805700046a5402998da2b62012c4072c760f0a003cf73094500161098be480031bcc3a187090e0a1d1c3778745000a0004031802508b611446758007000a009422d800100d602bc03187050e12348c5d68b950da22eaa012c00500c600043a286f10e0a1c24014802f005a00948348a7c804b00040578bad0e120014014802f005a01ac03187070e0a0094018831f005500969b9802500c61c240028029005e00b422e870b20961c145698e310bdd00b600280af00c6000437787050e121bcc229868104662eb45d0856700b63c52014c7050e12018c014854727422b4a015cb9b0dae2eea014c0af0445009600284590002113467580630e8a1bbc3a387050e121d0c3798025000f151c2b39387005e2dcc5b785dd26de001a012c005015e1164000806b08ae018c38287091a460e845d540078c820972000c0af00022e9c0038bab000a1c1c38287090e161bcc5698547044610dc06b878f063d001e00286ef0e0a1c2438586f308a62e9c56985470ace088c06b843680034e8400286f10dde1c1422d845117562e9c5d0800700021994322936f04b9001e002845b17562e9c0358b950e0a1c241638d3926f61b6c6914005804a1dfc3e58779000a001c015802d008201ac11e80af174a1b5c5d68001054e4e3c02687070dde1bd4385804f16f20b6421e82751752025c3ab83471c5601ea012c005005a01ac057938f0e8a1d1c38487430e16017c0128029081a0ab4087404f85a20b543bf87cb0ef22e945bc86d7087a03045d68ba90eae2e72020c02b0e161c1403594dd09762de41ec87050e120064558403780322bea016c00516b600ac382870b16aa033436f84ba805701ac38580db1729001e0028007006e00ac020806b048e2e9402c802c808301ac5cc938f0e8e1d0c1168ba5170a1fc402c877f1a5e1f2c5c7829b054a09dc16c83d10e0e1c143859397015a0dd48c98148805701ac0208007006e00149c7802b0dde086c03587452b865374505402b8e12006402c8b8100d62e54015805900d61b7c5ca402b8fe21e0440d877f0f9600ac38387050e160df459f81f31bca0b7404f9318808300dc003800500d600b402c8b95045a01645d5808103b201ac9c786dd00ea09d4020804f051e2e745b382a9094d01d63828707167e1d1438487430e16455c04e8b9f09820cd2027c2490e161c1438380c700b207b41cf83c51da629d2020c22d00b22eac36e870501020974990870b0e0e031c11081d903da2e341528041073e341c5ba87050e0e2cfc2fd8059065a1d143a390ed14ea375c3be87cf02ae06bc06a8da5092e2c5c0279005098a132471b80ba808301645c686f10dde1bd43a387050e860dfc1a48b9d14ea0d9c5bb930b0eba1cfc2ca86a8805b0764003802c806f001c002806b0e8e1c143858b5316b601045b086dd006e07645aa805922b612ea01bc037008300145ad806b16a6001c3a387050e121d0c385822d16aa2d3402c8d2f16a20a6c13b807516c60b1c1138019002600744bd8041015901d638286d7010226ca020c3152a162d22003c681000e1c2c06d8baa800f010403580070e0a1c2c5ca94dd097501060358007000a1b645cc4007800a1c2c00386dd01b62e92003c041055618f403a8005015e2e9403b8bad10aa1fd432d87fd0f022e84801800710d5010603a8005015e087c385806b271e19ac3838ba5048e01dc42087f50f921e0416d9003016a09d4014804080ef18f438480190ced01d60028b5b0dba2d7433580050e8a1c14384914d0bee5322013c66d06f10016013866b0009009e0138063815e2e9a013c027029602bc5bc4005800a00de0358246804f009c3a286ef0e0a1c243798b6116ba113c5ac80370eae00645af85610a9617c45a585e3160d00de3828b61089e00dc31e845516ae2d7401386f10dde1c243a186f316c601dc1628b5500b2030c69784fd09fe1a9403f8561018900de5b087050e121a0400c825c804f00dc00280270d022e22013c063006e009c3408bb4804f01d422a8027176101d601b94f900c700dc03186ef0c9e1d6a031cb61177a) (q (ReplayFast.packedGroup 6 0x8d4553943f00922b9c108423589161da401b420ba0aa38b48e78c6b0c2e19ac30d8233004e08bc10542339dfe16ac2e48dfb23ba427c9ff914c845f415498480bb0a16002c1be84bb042e063475b857901e20f14098422d835a1da40d7412b892611a423980bb2b9204aa001c00326ed02ae00180aa80eb000c03a405b8006016a02fc00300bd08ae0018dac809f000c0274229800652fa030c00300c105fe001817e8127000c0494069800601a201dc0030075088e00185be8443000c1ac421f80060c4a0c5c0030315075e00181d68243000c090418980060622080c0030201086e00182fe81cb000c07242198006222a10bc0030a990846001825c841f000c270420d800648da105c00326cd08260018238840f000c39b420580062fba101c003231908060018cca83ff000c9c941fd80060cd20fdc00315d507e600193fc83d7000c4bb41e9800647e20f3c0031141078e00188f683c3000c48741df8006230a0edc003162d07660018a2c83ab000c52e41d380062c1a0e2c00313d5070e0018a4c8383000c54e41bb80062ac20dbc003143906d600189da8367000c55c41af800629e20d6c00315a106a60018ac0834f000c4a641a5800625920c6c00312e9060e00189d682fb000c4e34179800627020b7c00313c505a60018a1882cf000c5124153800626620a7c0031365053600189a68297000c4c7414980062cd20a0c00314a104fe00189868277000c53a41398006282209ac00314ad04ce001897e8263000c522411580062522083c003127d03fe001899e81f7000c4bd40e3800624a205bc00312b9024600189368097000c4aa40499442000c00589ff009225cc98480b7077203bc18e87cf1b4a012c7cd85a90122445c1b7409180063b845578091009616a41a189b1009225cc00589ff07124fdc6cb961d1486055c8728ace8097000c00589ff009225cc1dc80b701de0c743eb88251dc22abc57c804b1eae29cc8d78b14816f000c0488ee1155e01244b9800b13fe02dc539838927ee0ed4b0e8a43159e3eb416582e5024e26c205bc003001627fc024897301de0ee498480bb01223b8455781611bb6012c3e787d70b521f943d583431cea32cc0ca409180063b84557800b13fe02ac04881f3020d02460018a21261202ec0248973012229cc0b0800b13fe3b8455795c514860bc405580db01de3cdc6ca804b0efa3bb494087cf016e3e6c1d48da50fb62c541b780330a1a16ec9be8bd48123000c770910f155d020e1e28f912ae64c2418287271f3a039c0d98d3701224c2a025c003261202ec00589ff009225cc08a8af88093288400180490096020c7708aaf011e02f6a4180fa8107000c024804b26122d1c3b48aaf015a1ae419c84b3038901762d69309016a054c04186b88097000c7b88ede8093000c8a08ede808b43c40cd401f8a2a02ea00cc3050081005e1c781328007005c00195bd0032439c02e40158b5601fa001c0ff000601640a4813109c9000e07f872f01c600640018701026a012423c887d108a36f402582c303da188c30f84030dd2005405e801f081234cc022831724fe413a05ec135009211e443e884501c6012c16181ed0c3e1ba46de800b062e0fb2025c13508f221f442280490032000c07180ff073616c40db813f0096188c20181fd07da199c075813b052e0692025c1ed0282052c09a847910fa217c00c80030a2a02ec38086fd0df204e407f85fd1e3609240258d33043a02f20a5c003003203fc07181b7207d05067b880fe827f03fc71f80188277000c3808019112203fc07181b7026a11e443e884500923cac31183ed0806199c3b280eb24fe2a6400ac135003203fc30b8014826b006400180e301fe13940db8374803f3a9c218400381c603fc00182c3026a3dc400f413581fe038c00182c30736006427281d50a0a1ac4202843104be17042e295810535007e00c80e300060b0c2d880ff0736012423c887d108a031400c903f00ba406c7c0400383da000c07f8019085e07b400c8375009211e443e88450c46100c7578375009211e443e88450c3e1ba46de800b003d000e005800309ca11e443e88451b7a04d209cc7610eca038c00b8a768263019c1ba40b9872a16cc05c40c3818602ea07fc01701fe1d9409840ff80161d8407f413188f622fc09881f30ec2292c1798dd71f6a1f64554888508f200a42724131831a006409c85ad071e002c05a8f9b0262053409d8e77117e1cbc070943b1dd20fd209dcf9b0c2e19cc28e822b156e259a09cc72f01c2185c1ba804908f221f40058486826b4e2c1f64133816a04c687683c51336360c097c6971f2104ae50a8e92823b0c4406d40aba9ae475c595929d0155045603282b4815704bc4b5811d022a475c59580ab02562c32055c7250b9202aa097cac7001627e409889ab00e604cc51d829d1b2a070c05d812f02c229b2099cb3f0ece57145954131a67e0e4c00589f901de2b1c06d8b3f120228ec1788f370f9e1f94172812f14da1d9c0e180bb02c201bc6ca837109022cf2097cac7001627e41da838907c20b2c17289ab024e04544b541279e6e01cc3ea8d950f6e055c1408249024d04ae00589f92a3628ec09591bd15e104ae08a8a6d2a3628ec1ca800b13f216c48eb80db16560a241cf92f90b9e0512093c3b5276504962868d910e2a367208ed1d90bbe) (ReplayFast.packedGroup 6 0x8cae281331e6a1f3c3f287db05e224640f3807105d6025497180630b523e6c03f80ff027e36c4286803300de4a048ae81611cea0ea40e385bb00a1018e6ab800b01f6036c01195c502663cd43eb8825123201c4032815301ca0ad47ab8101235e04fa01cc2e51aae002c056806901c9008e00580390046355c12a404f80ca173493c957b016100eeaa38048807351c407585ad072a067c0dc80392a16558c2e38804807303ac2d68395033e3dc47299247007600e45e1403b81d602b42598e5280474be42e785cd03ea355c0758f33001601c40fc802301c620140bc80630092027c01d804f0422015435e8601015e01ec9e4817c80f7355c071809f00f6365a057cd5705de0bdc0be867900f743dc5e0404f9aae038c04f806301d63ccc0278179022e1c8c057914b02fa0bdc03d409f80e2355c2d4809f03fd01ee0388d5701c602bc0be8161064601240758f33009e16a401d826f041a416463981b503020d0494140639aae05e407180eb1e66013c038850d00c602bc7e6951502fa0e7c6d440638042018a03cc6f71c51018e6ab85a900c603ac799804f02f2045c034927f277a339c7b1840b025a301a011cd57004601d687380aa8047355c07780eb1e66201404882f100ea002c0fc8071009e0ee401187dd1b620e7c03c803b076e460c10887d50f9e1c8c0578fcd10ba1f940838253009101e66ab81fb1cd9008e1788d5701d63ccc027850d077236f443791830bfa00ec2bf8048801b007c10f4009801a198c21080ab001a13b433584030042108c208844909a6008c06e8149035a076c00485b91ba60442004c0210806003421080ab00f2108c208844909a6008c06e866b003e09ac29f80eb0012055c03d8173020a04ec06d837d11da031c1cf817680f7007c135853f0cd60034010844908461044269800901b2044c18580c0801309ac00f800904e5008e010866b0a260674394810f28ba048c1358e7301ae3fd4011807b2289048e99d80490bfa08141a68093031201f40f9818102560bea06ec44908460034b2c8403001a1084211841108920374135853f0cd6048c004d33b0011048e135866b04e6036439191e700450376055866b09da0374088d33b00910376010807d0bfa4614239880b10b61b3434640798222003685c800d00f24152063c1bb029207441158cba80f342e400684210156009c0a480212be2134c10885fb0846115c00580c709da19ac20181f70b62546c202813101b604b400e82f1032a048c104819d05ca01e40ed822b0442066400482af1892037400f827283ef009c0108d6f042219ac0c6800704124cfc0fb8c78800f001c21641f785ca41520ccc1f704820a6410e8d2e820b04148f74175803e09ac29f400d8892100c22b842102ea355c19682110156002c103802705e2003425d81bb1d3608240ce81db14c604b408b8319191632143e7854926f9003600580ab040e0bc401382110cd600340968195041215fc0ce8f7105ca01240ed818d1e6e1f3c86587db03da4e0c019419582123ce4216417588420654ae2866b0842115c2118411032a1c8405580270016031c0108ac300b2140c27d85a9089209ec0c681990046561c09680d9048605d41e090bf04520924039919a848706340dd813b07ae01c20ccc66b0e42084402c821d0486066412281f726b909ee9159225043a007428184fb1f3655cc3938415115906566ab80ab004e04c20b6c17902fa0ee403880e302c24bcc3f487ed0fbe1eaca408195038a3e6c12a407786fa098c03b8071031101de03b81b501ce05f40718161031207fc3a485a902de0194285827b13fe123c13e82112a4a123c0bc871701ce05f417b8065072605b41f0839f25e61fa442c85fb256602aa13ed4311f9e034e069950084f70e4c1be80e702fa11cc89b8837107621743f78f6d042250c40b683e1073e0eec979817883ff039c0be8161036a0df4031834313fe02ac2fe81ff033a071470286bd1cc608420ffc1b502de07fc28584aa80ef01dc0c4411f823e08fc05d407786fa01dc13142778b0212320c0c581030106162c081848177166405d42738b3a02ea138c5d7017505ce0b980ba84db169c05d426b8b4602ea134c5a10175047e28d80ba802f555c00b40838e66020a023c047023d022e7cd808a84cb3dc436440af856202ba0e7c605039d075e3918292821f130cb2840af951e02ba073c38d01ce02840c440e78312039c05581b504ca01241be93090176043c10880c70d7a3ca4553886502de20e422585a9222e075a087c10f06f9039e073821106fa44940d8810f8562098a073c6b5036a043c032818906fa099431e838d261202d4073888904c5043e1be826500921af430086b5071a112ca3281c5036209cc08780ba84cb0df404c82638ed2060a12fc80d0e7611a424f425da5b2082a12dc71708fd095e0f98dd70faa1f3c42e87e504a70bcc19f425185e60bc409c42478eb21d7435d93b4847f174405d423d8e320caa11dc6cd042d08e67d480f0846f42149328621104e1ba484640a18d6e0282105c20b20aa31ac0059309239e38b477f8235017616ac285822d080e08bc3b481eb08be0c840248ae7004d082e105884b104a4154635800b2612473c7168eff046a02ec2d5850b045a101c1e1822f0ed207aa105d05518d64c2443b8eff01761aec2d5822d0416)))) (q (q (ReplayFast.packedGroup 6 0x6bc0e180432a6202b6a6d814a813f024404f804301e1027e04b87490016181452385a900ca084ca988769013706b40c6820129b6053a04bc00b012902460058091012b02240c1409181c209a42d48a47012202543b48114812b09a42d481a3046902460c681a3006d0106393922b0081021635d95b1071608447948048802f005c1a64079814605ac7bb406da852024200bc00b010a383c03c80ab007a0e3c03881190076025400b8131035a0df425d81bb040642ac17887d50f9e1f6410587b71b4a1f6c0ed811b0a1a1c647a194350bfe0844a8a87231f9a50c42db81bf2a460e7c0588587066e02cc23583af17aa09fa00bc03d071e383c08c803b0156005c1318085071e00f47078119012a00ec03c80ab023a01b43b4807102d20edc10886bf286209e47aa8cb12a0101b62d68079071e092434b803f06f606844e8806d01d6466a04ac685078a04ba00bc079007a03847cd801704c607cc04a80230ed207cc06a81690e32045c85582f1076e1f3c10887db215e3f3204ac8690ed2084454780d5006605a2048c5ad26023a7c7be407b8446035203cc03d029e4504030c769029501561c7805480bf142c0bf81e8807b026c030838f21de05cc0ab8727060a1bb41e2805f015600f42fe807b20dd018603083b520aa01841e483c70b5a5702030d55f013601e412c80610ebe00fc82a85cf06b901fe038905480c301e4124805f015600f42fe800b01ce1aec347886110ca20e4030815702e601fc105809128861da428681da812306dc8d481b280ff05a40d793ab00fd018602f80ab007a01e435d800b01ce0e3c1c086fb0eba16dc030826d00d60a4499240618bfa0924347886510720184105822d0ed231940ed406182d206bc9d58ae500c101fe89b806080f3017c055803d0bfa0e3c1c1837f02ae05cc37d80791ed61d7403dc75b0b6e1aec8f5822c80f30e3c1bf86fb070605ac0a19580807b00f402440638a16367489d40618916067406a405f871e1ad402ac0b5238901460e9804b8ece076a01fc0650eb500ee00885f500224be428184fb00ca4c1201ccf87042100ce038850d05e23cd438c87cf0fb64df43b88db1042217f401d40158db21b6c01084fd021a317a008c01107c60054008950b1aae002c06d8023073e06fc03885c91f5e0eec1de8757025222d40198251007e0c62019c0db06fa07146418178802b00cc77e801107c650dc1c4839f2a16355c00580db00e217241dd803904a2005401fc7cf0fb61f9401f8db103aa122405b403f8122122409c403980d205b2019c011026e0f8a00ac0231bb63cd4ae2813880230044175943124f2063c76b401185c600543a480110d5e0154ab188b50fa1004600a82eb05ca00cc04a8ef51d7a0994008803f009605ac93f8065075900ce6ab821105c600ccaad8038809701c40a283b5030900e6172804b123100ceae280711aae0844172800b01b6008c0c3803301f6018c0998f9b1e6a03fc3e7850d26fa01d2019c1872b8a355c10882e50016036c011803300ca1c94028805f00e600e202fc1870046355c17295c500660194392805100c2002c10880db17ca4ba4acc805e80a3002c06d806902f207145f2811706d900ce0c395c51aae0b9400580db006601a40bc80e51f3607148a595988067061c03082e51aae002c0198f9b00e2084417180db004657148a5805100e62f9442193f9044e111c03c805fa1ce017a03ccf35022e1f3c5ff8bf50c8e3d42028c00b01b600e60d681b7076e01d2019c0150e92355c10882eb05ca002c032803900c6012c07295c5006500e613288752aba0eb2019c2e51aae061c107806300c201cc8de81b6802b355c10882eb05ca002c0568033002a02540258079007201442d480e5041e01cc8de95c5036d014601c8033002a355c10880ad009601e42a382e505d6025400580db004601fc028814100e657145f2821b06d900e601980151aae0844056804b00f2151c17282eb012a0b8c00580db004600e403495c50b522f940bc809710864ba461482270d1501e617280ad05d602546ab800b00c200e47cd81c480c3002c6ab82e505d60254ae2807901b6008c79a873d00c101e60db81d900e63e6c072406185ca0bac04a8d570596018403c81b3024e075203ccd5700163e6c8d780e500e60502030c07102c212246ca839f1c5a0402025c00b05d6036c01180e3031a57140488f35076e1f54055885d009602dc8d78329020e509c024404b8016038c8de90e7009500560198d57015a084400580db0b56005404b8e2d00c2038c05b818d020e0bcc7d492fd0096192c05540618b56025c71680150066002c1728d5700e2084406d802300f207140ea81db2b8a376c03087d50f9e2174a13804905f2073c21381e880f316ac04b80150066002c1728d5700e2008c03d817d2b8a05840bc82f700f22074790802102dd01e60be850d1b4a1f946c8858d06e216dc2348249041a01e43ae407b842200542d5800b01b6014409d95c502720edc8de80ab0c9604d2028c0710a1a025c10880231bb60bcc8ae87cf0fb250d42db80ab0ebe17cc17c8e4e8067002c1728d57015a01c410880db004603ec48c95c502660bc479a87cf1b4a1f6c3f2807b0b56005404b813f1c5a4a0424481611cea03fc0d581c71b223d4401985bb0c02014203dcd5700160b9407d80db015a) (ReplayFast.packedGroup 6 0x16dc7c886bb004e022c0ed800b06fa06b40a78059007a09241a2809b010e0122007c03d004e018401c803301320f147c89573007a025c0078835106e211c3db880d10ba08b40398085014a02c436f849f094611cc201804918da084405d92a7015502ee3db825f0f12092484d40b180e600e40c380b10e960f148368727050a0a040f681f3049202ac85f92cb01a21cec9854097807a025a007c03d045a00e401983c5013241b42db8f912ae60c1402c803d011601cc3b480d503be3644695931d02ae056c0af846b08de01241c3838b049202cc043809b05060b3c3df82250fa60c7418b80f705ea003a04dc07305021efc3e9806b0639021e0f681f3010d026601e9054812b00f4041c5df20a900ce01e800b012a00f4019809a80ff3cc42c640338072022c01e8032800b019400586050d5a54c4002406b830e00e407580f9046a16a45e095910df21c0487b85f10d0602941e380e9070d00ce17883b901de415403d90a1006601d411a403da21e00e623a803b01e1009e04c80d92abe00f4024802700fe01ac003800b01ce0e3482a822d00f601c4a32850d08e61ad405585fd01061da40b482f10e324eac71c80ad0d7616dc01c4083826206ec38c90b080ff009c003800b01ce0e3401e804901d601fc82a822d00e2519423986b5015617f403d850d01761da40418130817701c4286838d28ca1ad405585fd01d6002c073803d02d2020e17887191c2609242d48bc12b221c046b6407f807a01ae0419054804f01fc82a803d0092009c35a80ab045a11cc2fe800b00d61aec346823510c221942858407154e2084407918507861b6410b406b8bfa019400588770eb2036c0f485b7106a462c4238821046a4e7c11d83c2804f00f4041800b01ce0e34024806b017611cc11a850b004e037443280fd0d76036c41a8821018103f6239917d1e5202ac072c1470421037600580e7007a020c1c6806b004e02ec11a850b104a030693284031fb60302013c00b042e009c10c40db80ca21dc3ac81e9227d02ee0d68027036d026613a800b0d620364073838d0132036c05d85df015e01aa06dc6b101320e34a32905481b33bf407840c1878602aa05dc09920a902a613991510175026e098876902d100960f98407063642143eb88250049022e045910f20aa06ec00394b5041602ac77f961d0169022e04593f72aae4152045d10f000e1da482a81691dfe009e2d5802680fb095c024404786fa02ac101802f0135001e0f28007007631aa003c007008e144c20f8007033a00840f2800b0182108409e93bf0d0e0d2ca78933904d607b402480a900fa06d4034847301b630b203ec00701d601f406d831c80fb001c07581e5033a00843e99055040a01f4049808b00e6016a060c00b000e03ac0f2819d0042011c28980ab018214f47cc826b041608140c4807d012607cc03980d90faa1f4c3db817b00b503660558205031207cc063831b0ece0bc41f940c78156080c1be908b02610306003840303ca084405580eb033a082c1028189085a07cc42687d9221e42a423a400783ca067401085131e663a2474391ef0156100c7b1800b018208442fd82050126062403e807303e6001c5f287c50dbe07e2060ce7304d63a1c20181e51d1202ac28991ef1e66067401084430f1e51cc34081bd0245011e023944d008e030463583ef2c3503066358731008d029e3b381f8808f002c38f804701561d3412e40478e3e02ac10580471ce6040c07e84350042467c20888e102e1011e73980471c75026e7728048810f39fc055402fa0aa0c4401780870c0a1ab4a9894f1013601941094087810e443c09d4087829e02ac0f9802f031a05240d68dd70faa1edc14282cb0c1206340a7829d026100be043802f0155021e1ca809102760bcc0a781f3062e1f543e788490fb64b6409880870c4610b4310866b042217e437087230d7e19843ad82152081021e0a4840303fa467c7cc8121003d00be35683950292024409d82f3005e01ac01b8f1904d9007638a9052802701c413a82f30622124c1b2874b0e9a0e7496582110e2a004c6fe804880271c9c03884450c0a1e2405280a706ee4adc35491a1002600741d68798807f00ec35d8365007e012435e82111f0e45b487c86030e463884821403f892601c435d836505161ab42b681d70422124c35d83650d7a012414592b1007600fc3938f910eb21644043403fa1ce00fc03283cf01d21d6205bc36500e200a478e8048813f1c8c10840898312022401d81828123005c3568054804f002c04a82690016019417880270156024405b8049035e122c239850b015a027c10840ad8c02331c7b6409f948e07ac0d781150e924b2c3018147212e084c0564027845a09a411a850b0c2e002c52384070ed2027c0f5804924ca461c2fe88250cd6009c8e0823301a902de3b480b58016291c3a681ad031a00dc25d837d042e415413483d70a1603c405881310af2100c05a8407015502d63a4809100923d4c108860104b502c60418000815f019404f800b012202ac5238769031a00dc0a484bb029e07f413482b501e208bc207409f801602440558a470e9206bc0dd809f038216a4134806503d6122c28584070786208c42494ed046e08440f9934918da052c130827c813f1d9c0dd4091a0aa010e2d48091013e1d240058605148e0194109811503d6)) (q (ReplayFast.packedGroup 6 0x6ec00d814f00160df400780290262004c3ea87cf0f6e1f9473a8e1502ae0f5402240138006002c25d801b029e0524038850d06fa06b40078dd703da080c0558013002d00a66259484804f03d401b81e1006a01d200ec003029200ec00181db0036053c0a48071001e002c1be82f3035a12ec6ed87d50f9e21746d287e5003a0124239824f263a340481a8690803b007400181db0006003c0a4836500361a1c019401d8006076c00d814f029201c4286800f00160df417981ad015604741018109011a1f543ec804910ba50d41088029016d006e001814900e21434007800b06fa0bcc0d68efd097600640338635009202ac23985fd0036376c3ea87cf10ba36943b8917d263a1c34839401b8006052477e801900ce012431a80ab0bfa291c0dd80710a1a003c005837d05e603ac7d980f5047a00dc098869f042204b438a86eb107d0066001800b097606ec0a48071001e0df40c681f907ad000e0018efd0006006482a801b01561da400e820b01a900760078049003602ac005822d0ed2060c03884730bfa143400e93ab23161a340b485b710c2219c393875d0fa61fbc0138e050229009e1cf800f0736291c08e8688803b01c402484730d761af436a86cd042250c47c382770b9e56043408d04803708b431a804901ca003c03884731eda219c3f786010d7a002c3b48077022a1224702839f1c5a01ea001c01900064154030800f00360bcc024824f01c2007411a90a101ea01ec8d98562803b0124007801b06ca01c4116847301c2093c179800700f6143400e82110e4650c4618827719d9006e0058262800700ec005801b001e0d9402c8027003201240d881a9029a28141f9824f007200fc77d81a500e600f414187bf0f7a1f4c3f2885b215239d4348800302ae04aa01ec0730092093c1b281ed062a0f8c16582b72ab20a0460f8be50f7a0cbc198885b18322fdc348868f0462393406b85f90c6e04ac627403983520064024800f073e34043f587b710ba509c1088723007207b4965874b286e1b1c93c8267203900e61278283188e01cc165950b0349006e01380190092003c005803903620534179824f003600f410883ef07e6010c029839f0ac634043f487df01ea36c402691cc80a71c8c76b875b04e210a4ad840438032009c01c8049001e053400581b1007a08441f783f30036093c0f181a906ca0694039804307fe158c3ea87cf073e0e9c3db885d0fca00fc14182811cea1a440f881ef05ae11c423681588087002c0d880eb000609ac742403d8036006401380390092003c0a6800b03620bcc35e86010ed63c340758157007a000c00f826b24a202a201ec39504da067a00dc019004e00e4024800f029a002c0d8824f05e606a41b28473007a218443387d30fde376c6eb8e75003603ac0f6815702c20e7c0d283952a360fcc01f80430422180405693ab00be013600381d2808744f4965403f8d761af404f875a807b0124239800f049e0d94a138d3f04221aec391901d0cfa30c483386cd19f100e6007800b009201c40118039049e00f40da803f01c601a4a9c87a90f6e217414086d51a7d00fe0078365017900f6007824f004601c41b282f31bb6158c3ea87cf073e21743f2942706e208440b0916d0d7634fc05e81a68073008c038800f001603ec97181e7007e376c23987d50f9e01bc42e8da512321a341ca85ad0dce161c2c685b702ae01b2013c00f0016006402480ab077200ec0d881e3029a00d402640198772006401390548033009c00c803918da0d5a01cc01900ce002c03b8211003201c4013800f05e600e401e874d03f6058495980ab0ed217ec03880d5222e049201ec6b104ea0314a3280ae807309d400381cd015e0312013cefd0033003c1b2800b0032009c179803b029a00e405592fd03e608446eb87230d7e182c7c387cf0eb61f941cf801b04921aac9a484e30e96348201cc019004e00ec3568039018653c40a681a9034a01cc0018004807300643568605004e00ec00783650072074c003832907ce05fc05181a3034a1cc40bb80cf073e540407a86a90492158a01cc019004e00ec356800f05e600e40d292a52142473201cc1a329e24732014c02300e20d9400587230d7e50c47e6860b266e0e7c2b1824901a61aaa013c00b007606c200cc00b04c64154013800f06ca006401480338d5a1814038900d1c4a042c1bb8053222500a63438019801e0bcc1b28018804f003c179836500160e7482a8017003302ac014821125fa018200bc04300ad003e01c800f00e20d32007c039001e00f40c68091004e022c887807b012e43640988033007a00e4007818d0032439c00b403d8072003c00c910f012e009c0458769022a06bc06a80550122143403c804908e643640b482f1015a0844a18827701c204a46434033a37a08d200cd1c50125003e0138039011600f401980590e4e0c141e28095001e053c0d681db03760524039850d1f2241b40a186bb0b6e0214043815702b6057c1c3824903260d1400c80490b2231b40408027029e06ec16682d3035a01cc005837d030e0f541ec806b032e466c3d380ab0fa654c418e81ed013501ae005806b06f9026e61b8c13186a07c40f7815c810f0f647c54085807200cc1e28095001e052483695730e4e061c04290bf25ee077406f92670031021601c8033078a0254007814920da) (q (ReplayFast.packedGroup 5 0x473c03d4005877201940018005238a11d482a802b011e02e4102807d015500161a690570002019423a80f50772000c6ed87cf0fca014400280f50772376c3eb88251e460ad40d24005805a08fc003811e80030ee400080051f520262002d0570003000c2d584fd250617cc0008e0f001a00ac04780b9072a01740274001800616ac27e85f30022002c0868255000616ac27e85f30b6e151c03881e9000a30bc004800d000208d43a5800309fa01c42d583b90016407c34a90a11046209c23486e910921f64a448fe91cca12f418e80ab0192100c10180150c390006001961d000205a40b3818b1455002600185ab09fa17cc2db854700e207a41dc809d014207ec8ae8135038607240048c50801b0ee411c82348013177c1dc84931f52407c34a881d104e11a42628da50f361eb43ec94891b2205440aa80ab017e042427888150f3e1e140b2869b032d00162a38003253a2b4a001c0030ece0012003c5310eb90016003800f00160df41798037000a0ee4850400580263bf400185df001206240018767002e061c00782f3000e06b4100814f006e01cc0068049000a0094055400d835a005c0a78073000e00dc0c38201001e0bcc00580650026093c0068ddb215201640f681310036031c00c821080371c5c30082470b6e08fc0b08062803350bca9992ca801b001c03280030bbe003c1b287cf0fa61f9402d800d1a01005e00187670032005c02440198006177c1dc802e802f000c3b380130bbe024ca8d8131040a001c82b800f00ca093c01883b901ea55142b1800d847e442a004c04b0005001e00180070096000c2ef81890012002c00180a70016003c00483b9000e004c00185df1bb6024c09087670fae072ca27826b003e05d43d581311d1a4fe40c890150082055c6d082728013000c2ba80170f2e003c00185df000e048400c87d51092007c2d8853d08063a340c4800d02ea1d9c1798013072a0ee40058421080a02ac02380cd018a0884974804902a23e042f680091931005e00185df001e36f400b8019877206240068dda802f001c00185df0241004e0418003800605240098007002e06ec05a8efe802f000c0a480131c5a0e7c2e481ad00e2002c1be800f00463bf4a38814f031a122474195388027000c0a4801300760062009c00303b6006c0a7814900e2002c1be800f003a03ac01181bb097603b407980270092005c1248013026252143ee8dbd2306427405581ed0f124ac439d86c306ed004e00780030036053c126824b03760524038850d035a002c1be81e1088a02cc00987cf1b4a1f940148dd902ae058c0cd8f310196274c2c3402987460d9c03f40178006) (ReplayFast.packedGroup 1 0xd570002008400140018002002c0444001800a00ec0008007011601ea003c00b000e0014000800300f616d4105961d0155001e002803b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33958 : (runProg 6 (evenMask 217) (s33958,get4 s33958 0) p33958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h80 h84 h92 h100 h108 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z5413,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z6911,Z1706,Z1706⟩,(R u57 Z2518 57)⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5614 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,(R Z7228 u92 92),Z1908,Z1908⟩,(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨Z483,Z4685,Z483,Z483⟩,⟨(R u121 Z1270 121),Z5796,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,(R (R Z7693 u92 92) u108 108),Z2071,Z2071⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z649 u69 69),Z5230,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1496 u125 125),(R Z6362 u92 92),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2295,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),Z5467,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1752 100),Z6976,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 Z317 7),Z4245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,Z5639,Z1127,Z1127⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7310 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2761⟩,⟨⟨Z538,Z4943,Z538,Z538⟩,⟨Z1322,(R Z5829 u120 120),Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z7819 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z702 u80 80),(R Z5289 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1554,(R Z6542 u92 92),Z1554,Z1554⟩,(R u126 Z2377 126),Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R Z5503 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1797 100),(R Z7032 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2619⟩,⟨⟨(R u7 Z342 7),(R Z4459 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,(R (R Z7484 u80 80) u108 108),Z1976,Z1976⟩,Z2863⟩,⟨⟨(R u12 Z558 12),Z4984,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1384,(R Z5863 u120 120),Z1384,Z1384⟩,(R Z2186 u108 108),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z754 u80 80),Z5325,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1590,Z6731,Z1590,Z1590⟩,Z2429,Z3531⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3805,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1058,Z5564,Z1058,Z1058⟩,⟨(R u100 Z1867 100),(R (R Z7133 u92 92) u108 108),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2661⟩,⟨⟨(R u65 Z427 65),Z4627,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5766,Z1210,Z1210⟩,⟨(R u71 Z2016 71),(R Z7595 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z609,Z5034,Z609,Z609⟩,⟨(R u12 Z1410 12),Z6022,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R Z2236 u108 108),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u65 Z849 65),(R Z5379 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6847 u92 92),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2459,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5429,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1731,Z6919,Z1731,Z1731⟩,(R u121 Z2542 121)⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z1105,Z5621,Z1105,Z1105⟩,⟨(R Z1919 u69 69),(R Z7252 u92 92),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2719⟩,⟨⟨(R Z487 u76 76),Z4703,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),Z5802,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z7736 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z653,Z5240,Z653,Z653⟩,⟨(R u126 Z1530 126),Z6394,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2318 u46 46) u61 61),Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z5476,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,(R Z6992 u92 92),Z1756,Z1756⟩,Z2596⟩,⟨⟨(R u71 Z329 71),Z4307,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5644 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,Z7337,Z1954,Z1954⟩,(R Z2770 u125 125)⟩,⟨⟨(R Z544 u76 76),Z4950,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1339,(R Z5840 u120 120),Z1339,Z1339⟩,Z2138,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z707 7),(R Z5300 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,(R Z6558 u92 92),Z1565,Z1565⟩,(R u126 Z2386 126),Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5517,Z1023,Z1023⟩,⟨(R u100 Z1845 100),(R Z7049 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2632⟩,⟨⟨(R u71 Z363 71),Z4531,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5744 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R (R Z7527 u92 92) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u12 Z563 12),Z4989,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1390 u92 92),Z5958,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2191,(R u126 Z3207 126)⟩,⟨⟨(R u12 Z770 12),Z5341,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u127 Z1595 127),Z6746,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2433 127),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z5572,Z1067,Z1067⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,Z2665⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨Z1222,(R Z5771 u120 120),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z7630,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z626,(R Z5044 u120 120),Z626,Z626⟩,⟨Z1464,Z6094,Z1464,Z1464⟩,(R Z2240 u108 108),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u65 Z856 65),(R Z5387 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6893,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 Z2464 64),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z5437,Z910,Z910⟩,⟨(R u100 Z1740 100),Z6931,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R Z295 u69 69),Z4103,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1112,Z5626,Z1112,Z1112⟩,⟨(R Z1923 u69 69),Z7266,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z491,(R Z4722 u120 120),Z491,Z491⟩,⟨Z1288,Z5809,Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R Z7753 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5265 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R Z6478 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2332,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),Z5486,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1765,(R (R Z6997 u92 92) u108 108),Z1765,Z1765⟩,Z2605⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4363,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R Z5650 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z7384 u108 108),Z1963,Z1963⟩,(R u126 Z2807 126)⟩,⟨⟨(R u12 Z549 12),Z4957,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1347,(R Z5847 u120 120),Z1347,Z1347⟩,(R Z2160 u58 58),(R u64 Z3076 64)⟩,⟨⟨(R u7 Z719 7),Z5308,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z6594,Z1581,Z1581⟩,(R u126 Z2393 126),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5540,Z1038,Z1038⟩,⟨(R u100 Z1851 100),(R Z7077 u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2651⟩,⟨⟨(R u71 Z370 71),Z4563,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R Z5750 u120 120),Z1191,Z1191⟩,⟨(R u7 Z1993 7),(R Z7578 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2885⟩,⟨⟨(R u12 Z569 12),Z5016,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1395,Z5982,Z1395,Z1395⟩,Z2207,(R u127 Z3254 127)⟩,⟨⟨(R u12 Z777 12),Z5347,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1606,Z6762,Z1606,Z1606⟩,(R u127 Z2439 127),Z3564⟩⟩,⟨⟨⟨Z265,Z3837,Z265,Z265⟩,⟨(R Z1074 u69 69),Z5579,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1877,(R Z7169 u108 108),Z1877,Z1877⟩,Z2671⟩,⟨⟨(R u12 Z453 12),(R Z4661 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1239 57),Z5777,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u36 36),(R (R Z7648 u92 92) u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨Z632,(R Z5051 u120 120),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z6162,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u12 Z2246 12),Z3321⟩,⟨⟨Z881,(R Z5400 u120 120),Z881,Z881⟩,⟨(R u65 Z1692 65),Z6901,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5441,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z6959,Z1746,Z1746⟩,Z2563⟩,⟨⟨(R u7 Z302 7),Z4227,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1123,Z5634,Z1123,Z1123⟩,⟨Z1931,(R Z7283 u108 108),Z1931,Z1931⟩,Z2752⟩,⟨⟨Z509,(R Z4934 u120 120),Z509,Z509⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5820 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z7764 u92 92) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z683,Z5275,Z683,Z683⟩,⟨(R u126 Z1545 126),Z6514,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2344 u125 125),Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1012 84),(R Z5496 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1792 100),(R Z7023 u108 108),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2611⟩,⟨⟨(R u7 Z337 7),Z4415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5723,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,(R (R Z7446 u80 80) u92 92),Z1972,Z1972⟩,(R Z2821 u120 120)⟩,⟨⟨(R u12 Z554 12),Z4966,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1364,Z5855,Z1364,Z1364⟩,Z2171,(R Z3095 u58 58)⟩,⟨⟨(R u71 Z746 71),Z5320,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,Z6666,Z1585,Z1585⟩,Z2402,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5552,Z1051,Z1051⟩,⟨(R u100 Z1860 100),(R Z7097 u92 92),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2657⟩,⟨⟨(R u65 Z418 65),Z4603,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5757,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R Z7591 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u64 Z2895 64)⟩,⟨⟨Z602,Z5025,Z602,Z602⟩,⟨Z1401,Z6002,Z1401,Z1401⟩,Z2228,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z840 65),(R Z5370 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1626 64),(R Z6808 u92 92),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u127 Z2444 127),Z3570⟩⟩,⟨⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1079,Z5606,Z1079,Z1079⟩,⟨Z1899,(R (R Z7198 u80 80) u108 108),Z1899,Z1899⟩,Z2694⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R u57 Z1250 57),Z5784,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2058,Z7676,Z2058,Z2058⟩,(R u121 Z2956 121)⟩,⟨⟨Z641,(R Z5205 u120 120),Z641,Z641⟩,⟨Z1485,(R (R Z6310 u80 80) u92 92),Z1485,Z1485⟩,Z2254,Z3351⟩,⟨⟨(R u84 Z892 84),Z5406,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2507,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z5415 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z6912,Z1712,Z1712⟩,(R u121 Z2535 121)⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5615,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,(R Z7238 u92 92),Z1909,Z1909⟩,(R u100 Z2706 100)⟩,⟨⟨Z484,Z4687,Z484,Z484⟩,⟨(R u121 Z1271 121),Z5798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2074 100),(R Z7696 u92 92),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z650 u69 69),Z5231,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1497 u125 125),Z6370,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2310,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z952 84),(R Z5470 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1753 100),(R Z6978 u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R Z5640 u120 120),Z1128,Z1128⟩,⟨(R (R Z1950 u46 46) u54 54),Z7314,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2766 u125 125)⟩,⟨⟨(R Z540 u76 76),Z4946,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1336 u92 92),Z5830,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2128 121),(R Z7833 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z703,Z5290,Z703,Z703⟩,⟨Z1556,(R Z6546 u92 92),Z1556,Z1556⟩,(R u126 Z2380 126),Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5504,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u100 Z1799 100),(R Z7038 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2620⟩,⟨⟨(R u7 Z343 7),Z4461,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5738,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z7491 u92 92),Z1977,Z1977⟩,(R u127 Z2865 127)⟩,⟨⟨(R u12 Z559 12),Z4985,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1386,Z5864,Z1386,Z1386⟩,Z2187,(R u126 Z3204 126)⟩,⟨⟨(R u12 Z759 12),Z5335,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1591,(R Z6733 u80 80),Z1591,Z1591⟩,(R u127 Z2430 127),Z3533⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3806,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1060,Z5567,Z1060,Z1060⟩,⟨(R (R u100 Z1868 100) u108 108),Z7146,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2662⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),Z5768,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),(R Z7596 u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z615,(R Z5039 u120 120),Z615,Z615⟩,⟨(R u12 Z1413 12),Z6026,(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R Z2237 u108 108),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z6879 u108 108),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2461,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z5433,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1734 u36 36),Z6920,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2544 121)⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1106,(R Z5622 u120 120),Z1106,Z1106⟩,⟨(R Z1920 u69 69),(R (R Z7253 u92 92) u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2735⟩,⟨⟨(R Z488 u76 76),(R Z4711 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5804 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z7742 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z654,Z5243,Z654,Z654⟩,⟨(R u126 Z1533 126),(R Z6410 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2319 u46 46) u61 61),Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5478 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1757,(R Z6993 u92 92),Z1757,Z1757⟩,Z2598⟩,⟨⟨(R u71 Z330 71),Z4351,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z7341,Z1955,Z1955⟩,(R Z2771 u125 125)⟩,⟨⟨Z545,Z4952,Z545,Z545⟩,⟨(R Z1340 u92 92),Z5841,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2151,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z6562 u92 92),Z1574,Z1574⟩,(R u126 Z2388 126),Z3456⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,⟨Z1025,(R Z5518 u120 120),Z1025,Z1025⟩,⟨(R u100 Z1847 100),Z7051,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2635⟩,⟨⟨(R u71 Z364 71),Z4535,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z7554,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u12 Z564 12),(R Z5009 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1391 u92 92),(R Z5970 u80 80),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2194,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z771 12),Z5342,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u127 Z1597 127),(R Z6749 u80 80),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2434,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5574 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1873,(R Z7159 u108 108),Z1873,Z1873⟩,Z2666⟩,⟨⟨Z440,Z4651,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5772,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z7637,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z6122,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2241,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z859,Z5388,Z859,Z859⟩,⟨(R u1 Z1666 1),Z6895,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2472,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,Z5438,Z915,Z915⟩,⟨(R u100 Z1741 100),Z6950,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R Z296 u69 69),(R Z4111 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z5628,Z1114,Z1114⟩,⟨Z1924,Z7267,Z1924,Z1924⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z492 u76 76),(R Z4723 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1290,(R Z5811 u120 120),Z1290,Z1290⟩,⟨(R u121 Z2112 121),(R Z7754 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5266,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z6486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2334,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1006 84),(R Z5491 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1779,(R Z6999 u92 92),Z1779,Z1779⟩,Z2607⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5714 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,(R Z7393 u108 108),Z1966,Z1966⟩,(R u126 Z2815 126)⟩,⟨⟨(R u12 Z551 12),Z4959,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1358,Z5848,Z1358,Z1358⟩,(R (R Z2161 u46 46) u58 58),(R u64 Z3088 64)⟩,⟨⟨(R u7 Z725 7),(R Z5310 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R Z6638 u108 108),Z1582,Z1582⟩,(R u126 Z2394 126),Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z5542,Z1041,Z1041⟩,⟨(R u100 Z1854 100),(R (R Z7078 u80 80) u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2652⟩,⟨⟨Z387,Z4571,Z387,Z387⟩,⟨Z1196,Z5754,Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R Z7588 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 Z2886 64)⟩,⟨⟨(R u12 Z570 12),(R Z5018 u120 120),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1397 12),Z5986,(R u12 Z1397 12),(R u12 Z1397 12)⟩,Z2210,(R u127 Z3255 127)⟩,⟨⟨Z782,Z5348,Z782,Z782⟩,⟨Z1614,(R (R Z6783 u80 80) u92 92),Z1614,Z1614⟩,Z2440,Z3566⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,⟨(R Z1075 u69 69),Z5582,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1879,Z7176,Z1879,Z1879⟩,Z2677⟩,⟨⟨(R u12 Z454 12),(R Z4662 u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u57 Z1242 57),(R Z5780 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u36 36),(R Z7650 u92 92),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨Z635,Z5052,Z635,Z635⟩,⟨(R Z1473 u61 61),Z6166,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2248,Z3326⟩,⟨⟨Z882,Z5401,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z6902 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2504 u80 80) u128 128),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z944 84),(R Z5461 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1749 100),(R Z6961 u92 92),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2576⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,(R Z5635 u120 120),Z1124,Z1124⟩,⟨Z1937,(R Z7288 u108 108),Z1937,Z1937⟩,Z2755⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨(R (R Z1313 u30 30) u58 58),Z5821,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z7768 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z699 u80 80),Z5278,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1546 126),Z6526,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2345 u125 125),Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1015 84),Z5497,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1793 100),Z7024,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2612⟩,⟨⟨(R u7 Z338 7),Z4447,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5729 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,(R (R (R Z7449 u80 80) u92 92) u108 108),Z1973,Z1973⟩,Z2825⟩,⟨⟨(R u12 Z555 12),Z4970,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1365,(R Z5857 u120 120),Z1365,Z1365⟩,Z2180,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u71 Z748 71),Z5321,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1586 127),Z6682,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2412,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5556 u120 120),Z1053,Z1053⟩,⟨(R u100 Z1863 100),(R Z7103 u108 108),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2658⟩,⟨⟨(R u65 Z421 65),(R Z4610 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R Z5758 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),(R Z7592 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u64 Z2896 64)⟩,⟨⟨Z603,(R Z5026 u120 120),Z603,Z603⟩,⟨(R u12 Z1404 12),Z6010,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2230,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1634,(R Z6841 u92 92),Z1634,Z1634⟩,(R u127 Z2446 127),Z3572⟩⟩,⟨⟨⟨Z271,Z3858,Z271,Z271⟩,⟨Z1082,Z5608,Z1082,Z1082⟩,⟨Z1900,(R Z7200 u80 80),Z1900,Z1900⟩,(R u100 Z2695 100)⟩,⟨⟨Z472,Z4675,Z472,Z472⟩,⟨(R u57 Z1251 57),(R Z5786 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2061 100),Z7680,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z644,Z5206,Z644,Z644⟩,⟨Z1487,(R Z6318 u80 80),Z1487,Z1487⟩,(R u12 Z2255 12),Z3352⟩,⟨⟨(R u84 Z894 84),(R Z5409 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z6907 u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2509 57),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5424,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1718,(R Z6913 u108 108),Z1718,Z1718⟩,(R u121 Z2538 121)⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5617,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,(R Z7250 u92 92),Z1911,Z1911⟩,(R u84 Z2707 84)⟩,⟨⟨Z485,Z4695,Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5799 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),Z7721,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z651 u69 69),(R Z5232 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1498 u125 125),Z6382,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2313,Z3373⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z958,Z5471,Z958,Z958⟩,⟨(R u100 Z1754 100),Z6979,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2589⟩,⟨⟨(R u71 Z321 71),Z4295,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5641,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z7322 u92 92),Z1951,Z1951⟩,(R Z2767 u125 125)⟩,⟨⟨(R Z541 u76 76),Z4947,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1337 u92 92),Z5833,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2131,(R Z7838 u108 108),Z2131,Z2131⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z704 u80 80),(R Z5295 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1559,(R Z6550 u92 92),Z1559,Z1559⟩,(R u126 Z2382 126),Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5506 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1805,Z7042,Z1805,Z1805⟩,Z2623⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5740 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z7506,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u12 Z560 12),Z4987,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1388 u92 92),(R Z5866 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2188 u108 108),(R u126 Z3205 126)⟩,⟨⟨(R u12 Z765 12),(R Z5337 u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u127 Z1592 127),(R Z6738 u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2431,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R Z5569 u120 120),Z1062,Z1062⟩,⟨(R (R u100 Z1869 100) u108 108),Z7147,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,Z2663⟩,⟨⟨(R u65 Z430 65),Z4635,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5769,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),(R Z7619 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,(R Z2238 u108 108),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u65 Z853 65),Z5383,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z6886 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,(R u64 Z2462 64),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z5434,Z907,Z907⟩,⟨(R Z1735 u36 36),Z6925,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2547 121)⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1107,Z5623,Z1107,Z1107⟩,⟨(R Z1921 u69 69),(R Z7255 u92 92),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z489 u76 76),Z4715,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),Z5805,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z7743 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3018⟩,⟨⟨Z657,(R Z5244 u120 120),Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z6454 u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2320 u46 46) u61 61),Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1000 84),Z5479,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1758,(R Z6995 u92 92),Z1758,Z1758⟩,Z2599⟩,⟨⟨(R u71 Z331 71),(R Z4358 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5647 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z7347,Z1957,Z1957⟩,(R u126 Z2803 126)⟩,⟨⟨(R u12 Z547 12),Z4953,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1341,(R Z5844 u120 120),Z1341,Z1341⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z714 7),(R Z5304 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u63 63),(R Z6566 u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2390 126),Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z5519,Z1028,Z1028⟩,⟨(R u100 Z1848 100),Z7052,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2644⟩,⟨⟨(R u71 Z366 71),(R Z4543 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R Z5747 u120 120),Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R Z7562 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 Z2883 64)⟩,⟨⟨(R u12 Z565 12),Z5010,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1392 u92 92),Z5974,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2196,(R u126 Z3209 126)⟩,⟨⟨Z774,Z5345,Z774,Z774⟩,⟨(R u127 Z1598 127),(R Z6754 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2435 127),Z3551⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R Z1072 u69 69),Z5575,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1874,(R Z7163 u108 108),Z1874,Z1874⟩,Z2667⟩,⟨⟨(R u12 Z443 12),Z4655,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1232 u120 120),Z5774,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,(R Z7646 u92 92),Z2030,Z2030⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z629,(R Z5048 u120 120),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6130 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2243,Z3318⟩,⟨⟨Z864,(R Z5394 u120 120),Z864,Z864⟩,⟨(R u1 Z1672 1),Z6896,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u64 Z2474 64),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5439,Z917,Z917⟩,⟨Z1743,Z6953,Z1743,Z1743⟩,Z2556⟩,⟨⟨(R Z297 u69 69),Z4115,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1118,(R Z5629 u120 120),Z1118,Z1118⟩,⟨Z1925,Z7278,Z1925,Z1925⟩,Z2748⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨Z1302,Z5812,Z1302,Z1302⟩,⟨(R u121 Z2115 121),(R Z7757 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5268,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z6494 u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2336,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z5492,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1787 u36 36),Z7002,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2608⟩,⟨⟨(R u7 Z335 7),Z4403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5715,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R (R Z7413 u80 80) u92 92),Z1969,Z1969⟩,(R u126 Z2816 126)⟩,⟨⟨(R u12 Z552 12),(R Z4963 u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1362,(R Z5850 u120 120),Z1362,Z1362⟩,(R (R Z2162 u46 46) u58 58),(R u64 Z3089 64)⟩,⟨⟨(R u71 Z742 71),Z5314,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),Z6646,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2396,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3793,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5548 u120 120),Z1046,Z1046⟩,⟨(R u100 Z1856 100),(R Z7080 u80 80),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2655⟩,⟨⟨(R u1 Z398 1),(R Z4579 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z5755,Z1197,Z1197⟩,⟨(R u7 Z1996 7),(R Z7589 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 Z2887 64)⟩,⟨⟨(R u12 Z572 12),Z5019,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1398,(R Z5990 u92 92),Z1398,Z1398⟩,Z2212,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z814 1),(R Z5349 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1615 64),(R (R Z6789 u80 80) u108 108),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u127 Z2441 127),Z3568⟩⟩,⟨⟨⟨Z268,Z3840,Z268,Z268⟩,⟨Z1076,(R Z5584 u120 120),Z1076,Z1076⟩,⟨Z1893,(R Z7184 u108 108),Z1893,Z1893⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u12 Z456 12),(R Z4663 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1244 57),Z5781,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2056 u36 36),(R Z7674 u108 108),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨Z637,(R Z5054 u120 120),Z637,Z637⟩,⟨Z1475,(R Z6194 u92 92),Z1475,Z1475⟩,(R u12 Z2249 12),Z3337⟩,⟨⟨Z883,Z5403,Z883,Z883⟩,⟨(R u65 Z1695 65),Z6904,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z5462,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1750 100),Z6965,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u7 Z310 7),Z4235,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,Z5636,Z1125,Z1125⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7293 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2757⟩,⟨⟨Z519,Z4937,Z519,Z519⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5825 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z7792 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z700 u80 80),(R Z5282 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1547,(R Z6534 u92 92),Z1547,Z1547⟩,(R Z2346 u125 125),Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5500 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u100 Z1794 100),Z7028,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2613⟩,⟨⟨(R u7 Z340 7),Z4451,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5730,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,(R (R Z7451 u80 80) u92 92),Z1974,Z1974⟩,Z2826⟩,⟨⟨(R u12 Z556 12),(R Z4976 u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1366,Z5858,Z1366,Z1366⟩,(R Z2183 u108 108),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,⟨⟨(R u71 Z749 71),Z5322,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1588 127),(R Z6694 u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2425 u63 63),Z3527⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,⟨Z1054,Z5557,Z1054,Z1054⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z7108 u92 92),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2659⟩,⟨⟨(R u65 Z422 65),Z4615,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),Z5759,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z7593 u92 92) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2897⟩,⟨⟨Z605,Z5027,Z605,Z605⟩,⟨(R u12 Z1406 12),(R Z6014 u108 108),(R u12 Z1406 12),(R u12 Z1406 12)⟩,Z2233,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z845 65),Z5376,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z6844 u92 92) u108 108),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2449,Z3574⟩⟩,⟨⟨⟨Z285,Z3859,Z285,Z285⟩,⟨Z1088,Z5609,Z1088,Z1088⟩,⟨Z1903,(R Z7217 u92 92),Z1903,Z1903⟩,(R u84 Z2696 84)⟩,⟨⟨Z473,Z4679,Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5793 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2067 100),(R Z7683 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z646 u69 69),(R Z5219 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1490,(R (R Z6334 u80 80) u108 108),Z1490,Z1490⟩,(R u12 Z2258 12),Z3353⟩,⟨⟨Z895,Z5410,Z895,Z895⟩,⟨(R u65 Z1703 65),Z6909,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2512 57),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5428 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z6915,Z1729,Z1729⟩,(R u121 Z2541 121)⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1103,Z5619,Z1103,Z1103⟩,⟨Z1914,(R Z7251 u92 92),Z1914,Z1914⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨Z486,(R Z4699 u120 120),Z486,Z486⟩,⟨(R u121 Z1276 121),Z5800,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z7725,Z2083,Z2083⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨(R Z1499 u125 125),(R Z6386 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2316 u46 46) u61 61),Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5475,Z969,Z969⟩,⟨Z1755,Z6986,Z1755,Z1755⟩,Z2593⟩,⟨⟨(R u71 Z322 71),(R Z4303 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5643,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,(R Z7333 u92 92),Z1953,Z1953⟩,(R Z2769 u125 125)⟩,⟨⟨(R Z543 u76 76),(R Z4949 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1338 u92 92),(R Z5835 u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2136,(R Z7844 u108 108),Z2136,Z2136⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z705,Z5296,Z705,Z705⟩,⟨Z1564,(R (R Z6554 u92 92) u108 108),Z1564,Z1564⟩,(R u126 Z2384 126),Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5514,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1817,(R Z7043 u92 92),Z1817,Z1817⟩,Z2629⟩,⟨⟨(R u71 Z361 71),Z4463,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z7509,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u12 Z562 12),(R Z4988 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1389 u92 92),(R Z5869 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2189,(R u126 Z3206 126)⟩,⟨⟨(R u12 Z769 12),Z5338,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u127 Z1594 127),(R Z6744 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2432,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z5570,Z1064,Z1064⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z7154 u108 108),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2664⟩,⟨⟨(R u65 Z431 65),(R Z4639 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5770,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),(R Z7628 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1461,(R Z6062 u92 92),Z1461,Z1461⟩,(R Z2239 u108 108),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u65 Z854 65),Z5385,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z6891 u92 92),Z1659,Z1659⟩,Z2463,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5436,Z908,Z908⟩,⟨(R u100 Z1739 100),Z6926,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R Z294 u69 69),Z3955,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,Z5625,Z1108,Z1108⟩,⟨(R Z1922 u69 69),(R Z7256 u92 92),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z490 u76 76),(R Z4721 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1282,(R Z5808 u120 120),Z1282,Z1282⟩,⟨(R u57 Z2100 57),(R Z7752 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3020 57)⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨(R u126 Z1536 126),Z6474,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2321 u61 61),Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5485 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,(R Z6996 u92 92),Z1763,Z1763⟩,Z2602⟩,⟨⟨(R u71 Z332 71),(R Z4359 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5648,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z7357 u92 92),Z1960,Z1960⟩,(R u126 Z2806 126)⟩,⟨⟨(R u12 Z548 12),Z4956,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1346,Z5845,Z1346,Z1346⟩,(R (R Z2159 u46 46) u58 58),Z3071⟩,⟨⟨(R u7 Z716 7),Z5305,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,(R Z6586 u108 108),Z1580,Z1580⟩,(R u126 Z2391 126),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5539 u120 120),Z1032,Z1032⟩,⟨(R u100 Z1850 100),(R (R Z7072 u80 80) u92 92),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2645⟩,⟨⟨(R u71 Z367 71),Z4547,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1186,Z5748,Z1186,Z1186⟩,⟨(R u7 Z1992 7),(R Z7568 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2884⟩,⟨⟨(R u12 Z566 12),Z5015,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,Z2198,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z775 12),Z5346,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1600,(R Z6760 u108 108),Z1600,Z1600⟩,(R u127 Z2437 127),Z3563⟩⟩,⟨⟨⟨Z262,Z3835,Z262,Z262⟩,⟨(R Z1073 u69 69),(R Z5578 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1876,(R Z7168 u108 108),Z1876,Z1876⟩,Z2668⟩,⟨⟨(R u12 Z452 12),Z4659,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1235,(R Z5776 u120 120),Z1235,Z1235⟩,⟨Z2044,(R Z7647 u92 92),Z2044,Z2044⟩,(R u121 Z2949 121)⟩,⟨⟨Z631,Z5049,Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),Z6142,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2245,Z3319⟩,⟨⟨Z869,Z5395,Z869,Z869⟩,⟨(R u65 Z1689 65),(R Z6897 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2501 u108 108) u128 128),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5440 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,Z6957,Z1744,Z1744⟩,Z2560⟩,⟨⟨(R Z298 u69 69),Z4223,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1121,Z5630,Z1121,Z1121⟩,⟨Z1928,(R Z7279 u108 108),Z1928,Z1928⟩,Z2749⟩,⟨⟨(R u12 Z503 12),Z4927,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5814 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z7762 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5274 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z6502,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2342 u125 125),Z3433⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1009 84),Z5494,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1788 u36 36),Z7003,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2610⟩,⟨⟨(R u7 Z336 7),(R Z4411 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5722 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,(R Z7428 u80 80),Z1971,Z1971⟩,(R u126 Z2818 126)⟩,⟨⟨(R u12 Z553 12),Z4964,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1363,(R Z5854 u120 120),Z1363,Z1363⟩,Z2169,(R u64 Z3090 64)⟩,⟨⟨(R u71 Z745 71),Z5317,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,(R Z6658 u108 108),Z1584,Z1584⟩,Z2401,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3794,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5549,Z1049,Z1049⟩,⟨(R u100 Z1857 100),(R Z7091 u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2656⟩,⟨⟨(R u65 Z415 65),Z4583,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z5756,Z1198,Z1198⟩,⟨(R u7 Z1997 7),(R Z7590 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2888⟩,⟨⟨Z599,Z5023,Z599,Z599⟩,⟨(R u12 Z1400 12),Z5998,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2213,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z823 1),Z5350,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u64 Z1616 64),(R Z6791 u80 80),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u127 Z2443 127),Z3569⟩⟩,⟨⟨⟨Z269,Z3841,Z269,Z269⟩,⟨Z1077,(R Z5605 u120 120),Z1077,Z1077⟩,⟨Z1898,(R (R Z7192 u80 80) u92 92),Z1898,Z1898⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z457,Z4665,Z457,Z457⟩,⟨(R u57 Z1248 57),(R Z5783 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2057 100),Z7675,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z638,Z5198,Z638,Z638⟩,⟨Z1484,(R Z6254 u92 92),Z1484,Z1484⟩,(R u12 Z2252 12),Z3339⟩,⟨⟨(R u84 Z891 84),(R Z5405 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5464,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1751 100),Z6973,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u7 Z316 7),(R Z4243 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z5638,Z1126,Z1126⟩,⟨(R (R Z1948 u46 46) u54 54),Z7308,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2758⟩,⟨⟨Z535,Z4939,Z535,Z535⟩,⟨Z1320,Z5826,Z1320,Z1320⟩,⟨(R u121 Z2125 121),(R Z7813 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z701 u80 80),Z5283,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1553,(R Z6538 u92 92),Z1553,Z1553⟩,(R Z2347 u125 125),Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5501,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u100 Z1796 100),Z7029,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2616⟩,⟨⟨(R u7 Z341 7),(R Z4458 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5735 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R (R Z7452 u80 80) u92 92),Z1975,Z1975⟩,(R u127 Z2862 127)⟩,⟨⟨(R u12 Z557 12),Z4977,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1379,(R Z5860 u120 120),Z1379,Z1379⟩,(R Z2185 u108 108),(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u71 Z751 71),(R Z5324 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1589 127),(R Z6698 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2428,Z3530⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3803,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1056,(R Z5563 u120 120),Z1056,Z1056⟩,⟨(R (R u100 Z1866 100) u108 108),Z7123,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2660⟩,⟨⟨(R u65 Z424 65),Z4623,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z5765 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R Z7594 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u64 Z2898 64)⟩,⟨⟨Z606,(R Z5033 u120 120),Z606,Z606⟩,⟨Z1407,Z6018,Z1407,Z1407⟩,Z2234,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z847 65),Z5377,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z6846 u92 92),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z2454,Z3575⟩⟩,⟨⟨⟨Z286,Z3860,Z286,Z286⟩,⟨(R (R Z1098 u30 30) u54 54),Z5613,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,(R Z7223 u108 108),Z1905,Z1905⟩,(R u84 Z2701 84)⟩,⟨⟨Z476,(R Z4683 u120 120),Z476,Z476⟩,⟨(R u121 Z1268 121),Z5794,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2069 100),(R Z7692 u92 92),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z647 u69 69),Z5220,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1495 u125 125),(R Z6342 u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u12 Z2261 12),Z3357⟩,⟨⟨Z897,(R Z5412 u120 120),Z897,Z897⟩,⟨(R u65 Z1704 65),Z6910,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2516 57),Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33958 ok33958)
