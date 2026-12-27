import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28060 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503894947532996662) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 828753600967917590) (lf 1466419) (lf 1466419)) (lf 123710025195679) (lf 3178773)) (node (node (lf 2214731785) (lf 8634112177562782056544) (lf 2214731785) (lf 2214731785)) (node (lf 21475344416) (lf 1044936279357980704) (lf 21475344416) (lf 21475344416)) (lf 131407277777063) (lf 3473755)) (node (node (lf 10268893321) (lf 7305676339897124077576) (lf 10268893321) (lf 10268893321)) (node (lf 120410282221763) (lf 882806693846089776) (lf 120410282221763) (lf 120410282221763)) (lf 69826438324327) (lf 100065759117336)) (node (node (lf 15235113123) (lf 8560081960708442816524) (lf 15235113123) (lf 15235113123)) (lf 1080987069898670224) (lf 8121147447) (lf 131956025983066))) (node (node (node (lf 4630585349) (lf 9372062982216054931510) (lf 4630585349) (lf 4630585349)) (node (lf 1351829) (lf 1044936278686892054) (lf 1351829) (lf 1351829)) (lf 1585320401457348640) (lf 3244321)) (node (node (lf 1204243) (lf 855771897982861344) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 8781587015776552484896) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 3441003)) (node (node (lf 14631002258) (lf 8781505937789120135176) (lf 14631002258) (lf 14631002258)) (node (lf 100344827939109294114947140) (lf 1071961177267748926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407411994799) (lf 8486484142194890063896)) (node (node (lf 100067236438178) (lf 828744804740546580) (lf 100067236438178) (lf 100067236438178)) (lf 102762974726246480931749908) (lf 1693419988264583272) (lf 136355548954736))) (node (node (node (lf 1122313) (lf 9150611993433217990732) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 828750302701420570) (lf 100617327796375) (lf 100617327796375)) (lf 15504007363) (lf 3473723)) (node (node (lf 10182981044251920580612) (lf 6493920521460625080328) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412670172895966150788) (lf 828755801064947750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117024664621465828) (lf 3424633)) (node (node (lf 14966595743) (lf 6272559594774731063308) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 1071971072872398928) (lf 6375989323) (lf 6375989323)) (lf 13577312605488510992464) (lf 1917034)) (node (node (lf 2885984269) (lf 6494019607249497178132) (lf 2885984269) (lf 2885984269)) (lf 15034122392) (lf 140204310257855) (lf 123159530176596))) (node (node (node (lf 385055) (lf 8486511200076538052698) (lf 385055) (lf 385055)) (node (lf 172627486720026) (lf 8191291202118238208026) (lf 172627486720026) (lf 172627486720026)) (lf 127558718603428) (lf 3260747)) (node (node (lf 100615985504407) (lf 6493974564656153624584) (lf 100615985504407) (lf 100615985504407)) (node (lf 7047012361) (lf 7231916403891613597738) (lf 7047012361) (lf 7047012361)) (lf 129207784521898) (lf 3408255)) (node (node (lf 1008894837821472912) (lf 7231799293808627335180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6510223437) (lf 7674737355146901635140) (lf 6510223437) (lf 6510223437)) (lf 679987) (lf 125358016593996)) (node (node (lf 12819243183) (lf 8191264177221939052564) (lf 12819243183) (lf 12819243183)) (lf 999919527894007962) (lf 3178761) (lf 139653010145376)))) (node (node (node (node (lf 1161964990027153412) (lf 8412697182392592056374) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466515) (lf 8781415873493153955862) (lf 1466515) (lf 1466515)) (lf 140202699612319) (lf 3162391)) (node (node (lf 5436088337) (lf 9372063005305799114848) (lf 5436088337) (lf 5436088337)) (node (lf 5033730115) (lf 7674701306558673305632) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 3440993)) (node (node (lf 101715631349897) (lf 855785093397463048) (lf 101715631349897) (lf 101715631349897)) (node (lf 129207314800843) (lf 1044936280431722544) (lf 129207314800843) (lf 129207314800843)) (lf 110621361574202983892762670) (lf 123155503644696)) (node (node (lf 15369281669) (lf 891813890684928012) (lf 15369281669) (lf 15369281669)) (lf 6107603027) (lf 974951) (lf 126458870415456))) (node (node (node (lf 4630683653) (lf 8855392030659290234956) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 7305793441184017317910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025113761) (lf 3227943)) (node (node (lf 10134659219) (lf 114361558278224) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 7010528450110397169700) (lf 55531042086981) (lf 55531042086981)) (lf 7047274597) (lf 3309935)) (node (node (lf 2214846487) (lf 7674737322161552801800) (lf 2214846487) (lf 2214846487)) (node (lf 114912724033677) (lf 1044942878038360132) (lf 114912724033677) (lf 114912724033677)) (lf 140203773452463) (lf 8855464059666025971736)) (node (node (lf 1035927981531652258) (lf 8559964871516177481748) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 117112149942421) (lf 16712130745) (lf 125356540198966))) (node (node (node (lf 83572548509828) (lf 9150666036628746534988) (lf 83572548509828) (lf 83572548509828)) (node (lf 7010591510958326464662) (lf 828753601236353050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8634112179769926238370) (lf 3408193)) (node (node (lf 117108257235091) (lf 7674512142180183867400) (lf 117108257235091) (lf 117108257235091)) (node (lf 6912860231) (lf 882806693175001126) (lf 6912860231) (lf 6912860231)) (lf 136355549880548) (lf 3539321)) (node (node (lf 12819095703) (lf 7231790286609372577804) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 7674728344649111994430) (lf 7449862223) (lf 7449862223)) (lf 132507192074449) (lf 112162400469046)) (node (node (lf 3288719403) (lf 7305703368091958116372) (lf 3288719403) (lf 3288719403)) (lf 136354475966616) (lf 140204243140798) (lf 131955623329876))) (node (node (node (lf 1302673) (lf 9371954915616207143002) (lf 1302673) (lf 1302673)) (node (lf 1040447) (lf 828753601639006240) (lf 1040447) (lf 1040447)) (lf 1892455) (lf 3342673)) (node (node (lf 100065759912082) (lf 7674566185375712411656) (lf 100065759912082) (lf 100065759912082)) (node (lf 7047094281) (lf 882806693443436586) (lf 7047094281) (lf 7047094281)) (lf 7315742797) (lf 3539327)) (node (node (lf 123156108083344) (lf 7010456379322219577356) (lf 123156108083344) (lf 123156108083344)) (node (lf 6510223377) (lf 8560289157077627813956) (lf 6510223377) (lf 6510223377)) (lf 2023603) (lf 139651667968076)) (node (node (lf 16040452267) (lf 828747003898052630) (lf 16040452267) (lf 16040452267)) (lf 6510321749) (lf 3293449) (lf 139653278580836)))) (node (node (node (node (lf 1335443) (lf 8486529194683838267446) (lf 1335443) (lf 1335443)) (node (lf 12416606373) (lf 8560081966206000955414) (lf 12416606373) (lf 12416606373)) (lf 9371954918371161129118) (lf 3293463)) (node (node (lf 14026940557) (lf 9150666049822886068324) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 8191237162221244547104) (lf 14161584323) (lf 14161584323)) (lf 135805726941351) (lf 3424613)) (node (node (lf 6789122479188201341064) (lf 999900281473581064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1053962173398221003) (lf 8560181059691454447664) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192090799) (lf 136349643374616)) (node (node (lf 1324087980348203042) (lf 7674737324360576057356) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14295916691) (lf 16712130791) (lf 128658162139236))) (node (node (node (lf 13221568645) (lf 8855419052257054507084) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957911) (lf 8781532967083465801750) (lf 101717107957911) (lf 101717107957911)) (lf 6913040483) (lf 3375405)) (node (node (lf 10403111059) (lf 5903588682303826657288) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 8560081973902582349860) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642341) (lf 3539313)) (node (node (lf 4228112411) (lf 8560226073697495678984) (lf 4228112411) (lf 4228112411)) (node (lf 112713499443340) (lf 999907981276201030) (lf 112713499443340) (lf 112713499443340)) (lf 9372026984762365821102) (lf 9150666008041444212760)) (node (node (lf 11678343330) (lf 828750302298767380) (lf 11678343330) (lf 11678343330)) (lf 1540295950055653446) (lf 208914994790492) (lf 139650191573046))) (node (node (node (lf 1155085) (lf 9371954912317672259668) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 882806692369694746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 107598678076773038304280644) (lf 3522881)) (node (node (lf 14295441557) (lf 6493929528659879837704) (lf 14295441557) (lf 14295441557)) (node (lf 15436669122) (lf 999900283486847014) (lf 15436669122) (lf 15436669122)) (lf 13355938164705535475786) (lf 3391869)) (node (node (lf 1318945) (lf 8191020978444014092300) (lf 1318945) (lf 1318945)) (node (lf 16040730831) (lf 8560181067388035842110) (lf 16040730831) (lf 16040730831)) (lf 132507124957392) (lf 125356540198966)) (node (node (lf 3154468903) (lf 855785094202769428) (lf 3154468903) (lf 3154468903)) (lf 12765570287955625000986) (lf 3195139) (lf 128657491050586))) (node (node (node (lf 1695903) (lf 8855491117547673960538) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 828759099197227040) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 3473749)) (node (node (lf 18143619768341) (lf 828752500516749320) (lf 18143619768341) (lf 18143619768341)) (node (lf 1663051) (lf 1044936280029069354) (lf 1663051) (lf 1663051)) (lf 925805) (lf 116558433779736)) (node (node (lf 11208532131) (lf 8560027917512914272268) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353743) (lf 8560226107782356140102) (lf 132506252353743) (lf 132506252353743)) (lf 135255098540210) (lf 126458065109076)) (node (node (lf 1450033) (lf 6493974572352735019030) (lf 1450033) (lf 1450033)) (lf 6510338139) (lf 3260685) (lf 139653412798566)))) (node (node (node (node (lf 1089541) (lf 9371972910223507357750) (lf 1089541) (lf 1089541)) (node (lf 12013838485) (lf 891813891356016662) (lf 12013838485) (lf 12013838485)) (lf 53332690051105) (lf 3277083)) (node (node (lf 11879587985) (lf 9150666053121420951658) (lf 11879587985) (lf 11879587985)) (node (lf 15235342531) (lf 8560181050895361425440) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394278) (lf 3424615)) (node (node (lf 120407194820755) (lf 7305766411889671651336) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535388921925) (lf 909831590682116158) (lf 44535388921925) (lf 44535388921925)) (lf 140203907735759) (lf 8265060162915189489688)) (node (node (lf 10847144912193109418018) (lf 8191291194421656813580) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1744981) (lf 16577781943) (lf 136354877866086))) (node (node (node (lf 11074183301) (lf 9150593979034708475980) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 8560199059796312801302) (lf 135802102669479) (lf 135802102669479)) (lf 15772459235) (lf 3424567)) (node (node (lf 14161240211) (lf 828739306377019400) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276964839618) (lf 936849888569327652) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132506789404901) (lf 3539315)) (node (node (lf 6375858207) (lf 5682263784414951669772) (lf 6375858207) (lf 6375858207)) (node (lf 5436465223) (lf 1044946176573243466) (lf 5436465223) (lf 5436465223)) (lf 62129856913489) (lf 1785946)) (node (node (lf 128654538793122) (lf 8560009907512451268628) (lf 128654538793122) (lf 128654538793122)) (lf 15101239449) (lf 1720444884563640382) (lf 131955086458956))) (node (node (node (lf 13691388045) (lf 9150621005030519259220) (lf 13691388045) (lf 13691388045)) (node (lf 16711622809) (lf 1044936278955327514) (lf 16711622809) (lf 16711622809)) (lf 128108474425509) (lf 3490121)) (node (node (lf 2080579607) (lf 7453160220494521352200) (lf 2080579607) (lf 2080579607)) (node (lf 7047012421) (lf 8560145025396877279270) (lf 7047012421) (lf 7047012421)) (lf 131407411765419) (lf 3506557)) (node (node (lf 10625756950164884619280) (lf 5903633720499123699724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14966972615) (lf 8560226103384309628990) (lf 14966972615) (lf 14966972615)) (lf 132506722107568) (lf 139650191573046)) (node (node (lf 7449468967) (lf 1044936278552674324) (lf 7449468967) (lf 7449468967)) (lf 122060489244874) (lf 3449251) (lf 125359358771296))) (node (node (node (lf 1140957193) (lf 9372026973210245202010) (lf 1140957193) (lf 1140957193)) (node (lf 139650795946142) (lf 855785095008075808) (lf 139650795946142) (lf 139650795946142)) (lf 128108608643271) (lf 3424599)) (node (node (lf 10268893333) (lf 7674593206973476683784) (lf 10268893333) (lf 10268893333)) (node (lf 12175328519692063703115) (lf 8560199070791429079082) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1957999) (lf 128653061865496)) (node (node (lf 11476983971) (lf 7010528436916257636364) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353681) (lf 8781695125257353756746) (lf 132506252353681) (lf 132506252353681)) (lf 2023543) (lf 139652204838996)) (node (node (lf 16107577518) (lf 7674566193072293806102) (lf 16107577518) (lf 16107577518)) (lf 6376087583) (lf 3244303) (lf 136355548954736))))) (node (node (node (node (node (lf 286725) (lf 8486457137089800208438) (lf 286725) (lf 286725)) (node (lf 450611) (lf 6494019608349008805910) (lf 450611) (lf 450611)) (lf 140202833862863) (lf 3195157)) (node (node (lf 3288473609) (lf 9371981940512506298464) (lf 3288473609) (lf 3288473609)) (node (lf 21475229728) (lf 1071957877122252832) (lf 21475229728) (lf 21475229728)) (lf 135805324288199) (lf 3277151)) (node (node (lf 12416393367) (lf 8560054936911655288840) (lf 12416393367) (lf 12416393367)) (node (lf 129206375243971) (lf 891813893100847152) (lf 129206375243971) (lf 129206375243971)) (lf 69826438291535) (lf 112160387203096)) (node (node (lf 8338730055520019054755) (lf 8781442889593360089100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1080987069898653840) (lf 8523800679) (lf 136354072559706))) (node (node (node (lf 1409392645) (lf 8043735291414593568844) (lf 1409392645) (lf 1409392645)) (node (lf 101167016476820) (lf 7305766419586253045782) (lf 101167016476820) (lf 101167016476820)) (lf 1585320401323032608) (lf 3277089)) (node (node (lf 1543675923) (lf 101166210785318) (lf 1543675923) (lf 1543675923)) (node (lf 5704884293) (lf 8781695102167609573408) (lf 5704884293) (lf 5704884293)) (lf 1908841) (lf 3457387)) (node (node (lf 119857371898002) (lf 7305793433487435923464) (lf 119857371898002) (lf 119857371898002)) (node (lf 114912724082885) (lf 891820490707484740) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485263) (lf 9371927857734559154200)) (node (node (lf 126455515504802) (lf 7231799298206673846292) (lf 126455515504802) (lf 126455515504802)) (lf 12544308438262509764628) (lf 206716307161204) (lf 139654083887216))) (node (node (node (lf 1188963496839159812) (lf 8855491109851092566092) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 105015642742935) (lf 7231844337501482516506) (lf 105015642742935) (lf 105015642742935)) (lf 15504007331) (lf 3522875)) (node (node (lf 1243039678052057092) (lf 828743704423596040) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1026937276964839556) (lf 7453250308979743342630) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957033582820) (lf 3449251)) (node (node (lf 10671579287) (lf 6493920523659648335884) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 1044957171689521246) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510992432) (lf 1966192)) (node (node (lf 3288637453) (lf 7305676346494193844244) (lf 3288637453) (lf 3288637453)) (lf 136354475966616) (lf 140203773386943) (lf 125358553464916))) (node (node (node (lf 647199) (lf 8634085152666482901082) (lf 647199) (lf 647199)) (node (lf 172627486654490) (lf 828752502127362080) (lf 172627486654490) (lf 172627486654490)) (lf 1044961022799544484) (lf 3293515)) (node (node (lf 100615985488019) (lf 828750301493461000) (lf 100615985488019) (lf 100615985488019)) (node (lf 7047094341) (lf 7674638261661448142890) (lf 7047094341) (lf 7047094341)) (lf 1071985919098699946) (lf 3441023)) (node (node (lf 123156108132504) (lf 7453160222693544607756) (lf 123156108132504) (lf 123156108132504)) (node (lf 7583965261) (lf 8560181070686570725444) (lf 7583965261) (lf 7583965261)) (lf 13651122103079349665842) (lf 128656551526476)) (node (node (lf 16040468655) (lf 8191291198819703324692) (lf 16040468655) (lf 16040468655)) (lf 6510321755) (lf 3211529) (lf 126459138850916)))) (node (node (node (node (lf 1204357) (lf 9150566945342316298294) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 828759098526138390) (lf 12282388643) (lf 12282388643)) (lf 1144037465621479630) (lf 3211543)) (node (node (lf 9731940489) (lf 9150621013826612281444) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 8191210140623480274976) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 3490145)) (node (node (lf 10805780617) (lf 882806691161735176) (lf 10805780617) (lf 10805780617)) (node (lf 129207314768067) (lf 8560172052492199690288) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090855) (lf 125354526933016)) (node (node (lf 125355399856260) (lf 909828289194442764) (lf 125355399856260) (lf 125355399856260)) (lf 745555) (lf 7986798647) (lf 131956428636256))) (node (node (node (lf 9463472261) (lf 9150539935839179931724) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 7453367393773962166294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101206689) (lf 3260711)) (node (node (lf 10403094675) (lf 891817187676307518) (lf 10403094675) (lf 10403094675)) (node (lf 117111747289283) (lf 8560054952304818077732) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642343) (lf 3342703)) (node (node (lf 4228128799) (lf 8191246156226359771144) (lf 4228128799) (lf 4228128799)) (node (lf 114362968260804) (lf 1071964475802632260) (lf 114362968260804) (lf 114362968260804)) (lf 9372026984762366017742) (lf 9371972893730832941080)) (node (node (lf 1400875) (lf 828747003763834900) (lf 1400875) (lf 1400875)) (lf 14295802005) (lf 16712016057) (lf 126456051843126))) (node (node (node (lf 9664798852) (lf 9372062994310682837068) (lf 9664798852) (lf 9664798852)) (node (lf 9076653869361651925158) (lf 6494019610548032061466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 3440961)) (node (node (lf 14295408787) (lf 8191020976244990836744) (lf 14295408787) (lf 14295408787)) (node (lf 843847) (lf 891813892429758502) (lf 843847) (lf 843847)) (lf 1925227) (lf 3187075)) (node (node (lf 14966579351) (lf 7305577262904345001996) (lf 14966579351) (lf 14966579351)) (node (lf 14027448523) (lf 8560172060188781084734) (lf 14027448523) (lf 14027448523)) (lf 132507192074417) (lf 116560447045686)) (node (node (lf 3288719399) (lf 7674638249566820237332) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 140203706269886) (lf 136353669906516))) (node (node (node (lf 1433745) (lf 8855464095949909688410) (lf 1433745) (lf 1433745)) (node (lf 8523341879) (lf 6494019613846566944800) (lf 8523341879) (lf 8523341879)) (lf 61029942616135) (lf 3375445)) (node (node (lf 100066162573463) (lf 8560009900915381501960) (lf 100066162573463) (lf 100066162573463)) (node (lf 1477237857751449668) (lf 891813892698193962) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 893035) (lf 1245208)) (node (node (lf 1335331) (lf 828750301761896460) (lf 1335331) (lf 1335331)) (node (lf 101553901350691461298487312) (lf 8781650085962545086532) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1859795) (lf 119860995244116)) (node (node (lf 12819226791) (lf 7010456384819777716246) (lf 12819226791) (lf 12819226791)) (lf 6510321741) (lf 3178765) (lf 128658296356966)))) (node (node (node (node (lf 1597587) (lf 8634103147273783115830) (lf 1597587) (lf 1597587)) (node (lf 12416606357) (lf 8781442895090918227990) (lf 12416606357) (lf 12416606357)) (lf 1144037465621381278) (lf 3162395)) (node (node (lf 10805715081) (lf 9150639029324633423974) (lf 10805715081) (lf 10805715081)) (node (lf 15235326147) (lf 8560172043696106668064) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 3457381)) (node (node (lf 1269787) (lf 1044936277747367944) (lf 1269787) (lf 1269787)) (node (lf 1053962173263995074) (lf 8781587024572645507120) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 140203907735783) (lf 139648178307096)) (node (node (lf 1324114368627269666) (lf 8560181039900245147660) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14698569923) (lf 16712130743) (lf 136354743648356))) (node (node (node (lf 10000375941) (lf 9150566957436944203852) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 7674737329858134196246) (lf 105015777091751) (lf 105015777091751)) (lf 7181475939) (lf 3391789)) (node (node (lf 12013723795) (lf 6051162634893771505672) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 855785095276511268) (lf 117111747289221) (lf 117111747289221)) (lf 7584161893) (lf 3391859)) (node (node (lf 6375596059) (lf 8560289124092278980616) (lf 6375596059) (lf 6375596059)) (node (lf 114362968211596) (lf 1044943977549987910) (lf 114362968211596) (lf 114362968211596)) (lf 9372026984762097385646) (lf 1490998)) (node (node (lf 128654538793122) (lf 7231844334202947633172) (lf 128654538793122) (lf 128654538793122)) (lf 1540295950055653398) (lf 2089087) (lf 116561923440716))) (node (node (node (lf 1207006482650996740) (lf 9150611997831264501844) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 9076653868811560468630) (lf 891813891624452122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 107598678076773038304280612) (lf 3547567)) (node (node (lf 14295408773) (lf 828744803935240200) (lf 14295408773) (lf 14295408773)) (node (lf 15436726471) (lf 1044936279760633894) (lf 15436726471) (lf 15436726471)) (lf 13355938164705535475754) (lf 3416479)) (node (node (lf 2214846489) (lf 8559955859918876213260) (lf 2214846489) (lf 2214846489)) (node (lf 13893198023) (lf 8781541996272953114686) (lf 13893198023) (lf 13893198023)) (lf 132507124957360) (lf 126456051843126)) (node (node (lf 4228243499) (lf 882806691967041556) (lf 4228243499) (lf 4228243499)) (lf 122610245066955) (lf 3227907) (lf 131956025983066))) (node (node (node (lf 1695919) (lf 9150639022727563657306) (lf 1695919) (lf 1695919)) (node (lf 105015575691422) (lf 7010555469509138186272) (lf 105015575691422) (lf 105015575691422)) (lf 108203214782563847118798918) (lf 3490133)) (node (node (lf 13745439023113) (lf 7305649318299359805448) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829979623499) (lf 7453340383171314171946) (lf 58829979623499) (lf 58829979623499)) (lf 7315693645) (lf 119856968712216)) (node (node (lf 11476967587) (lf 828753600296828940) (lf 11476967587) (lf 11476967587)) (node (lf 132506252353741) (lf 8560289158177139441734) (lf 132506252353741) (lf 132506252353741)) (lf 991349) (lf 128657088397396)) (node (node (lf 401455) (lf 828750302432985110) (lf 401455) (lf 401455)) (lf 69825498701915) (lf 3326221) (lf 131957099724906)))) (node (node (node (node (lf 872488965) (lf 8855473083357955145782) (lf 872488965) (lf 872488965)) (node (lf 1515685) (lf 909828289865531414) (lf 1515685) (lf 1515685)) (lf 53332689952801) (lf 3326235)) (node (node (lf 14027071633) (lf 9372063010803357253738) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 8781541979780278698016) (lf 14161633475) (lf 14161633475)) (lf 8781695141208057757862) (lf 3457383)) (node (node (lf 10604470418) (lf 7674701293364533772296) (lf 10604470418) (lf 10604470418)) (node (lf 44535388921869) (lf 936853188446388286) (lf 44535388921869) (lf 44535388921869)) (lf 140203907735727) (lf 8486421091800106762264)) (node (node (lf 127005338427555) (lf 8560226075896518934540) (lf 127005338427555) (lf 127005338427555)) (lf 12544308438262509879364) (lf 1144050661371723958) (lf 139653412798566))) (node (node (node (lf 13221666949) (lf 9371954907919625748556) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 8560226081394077073430) (lf 135802102669463) (lf 135802102669463)) (lf 15369789635) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 7231754255613330292744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 954875284410613892) (lf 1044936279626416164) (lf 954875284410613892) (lf 954875284410613892)) (lf 136904835916005) (lf 3252619)) (node (node (lf 10805829787) (lf 5903624713299868942348) (lf 10805829787) (lf 10805829787)) (node (lf 6376005711) (lf 1071967774337515594) (lf 6376005711) (lf 6376005711)) (lf 62129856913457) (lf 1835104)) (node (node (lf 3288686629) (lf 6272631656766815633428) (lf 3288686629) (lf 3288686629)) (lf 16711852185) (lf 1720444884563509310) (lf 136353133035596))) (node (node (node (lf 13691363460) (lf 9150639019429028773972) (lf 13691363460) (lf 13691363460)) (node (lf 136351858475160) (lf 8191210137324945391642) (lf 136351858475160) (lf 136351858475160)) (lf 125909316706469) (lf 3162443)) (node (node (lf 3691192343) (lf 7674521149379438624776) (lf 3691192343) (lf 3691192343)) (node (lf 4765294601) (lf 7674737338654227218470) (lf 4765294601) (lf 4765294601)) (lf 130857656139978) (lf 3539325)) (node (node (lf 123705863954585) (lf 6051207673089068548108) (lf 123705863954585) (lf 123705863954585)) (node (lf 16040714439) (lf 8781650082664010203198) (lf 16040714439) (lf 16040714439)) (lf 974947) (lf 116561923440716)) (node (node (lf 7449600047) (lf 8560145015501272629268) (lf 7449600047) (lf 7449600047)) (lf 122060489244826) (lf 3482023) (lf 126458870415456))) (node (node (node (lf 2214731789) (lf 9372063002007264231514) (lf 2214731789) (lf 2214731789)) (node (lf 1144019320927797406) (lf 882806692772347936) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 128108608643239) (lf 3490135)) (node (node (lf 101715631349911) (lf 8560036922513145774088) (lf 101715631349911) (lf 101715631349911)) (node (lf 12175328519692063694914) (lf 8191291210914331230250) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129856929895) (lf 131951596797976)) (node (node (lf 12013854883) (lf 8191120057635816423436) (lf 12013854883) (lf 12013854883)) (node (lf 1080987069898670284) (lf 8560289163674697580624) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523817079) (lf 123159932829786)) (node (node (lf 131953275027600) (lf 8560009908611962896406) (lf 131953275027600) (lf 131953275027600)) (lf 105785658228184424664121374) (lf 3260687) (lf 139654083887216))))) (node (node (node (node (node (lf 286739) (lf 9150539923744552026166) (lf 286739) (lf 286739)) (node (lf 1499315) (lf 7453250300183650320406) (lf 1499315) (lf 1499315)) (lf 140202833862815) (lf 3227925)) (node (node (lf 5435957257) (lf 9150639026026098540640) (lf 5435957257) (lf 5435957257)) (node (lf 1597507) (lf 7231979448788838760480) (lf 1597507) (lf 1597507)) (lf 135805324288167) (lf 3318163)) (node (node (lf 10805780629) (lf 828759097586614280) (lf 10805780629) (lf 10805780629)) (node (lf 129207314784459) (lf 909828291610361904) (lf 129207314784459) (lf 129207314784459)) (lf 110620845065368920025317422) (lf 116558433779736)) (node (node (lf 1351717) (lf 855785093665898508) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 1040503) (lf 139652607492186))) (node (node (node (lf 4630618117) (lf 8265096220299510841420) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 7674701301061115166742) (lf 1499191) (lf 1499191)) (lf 15101321425) (lf 3162407)) (node (node (lf 1812111379) (lf 855775196517744678) (lf 1812111379) (lf 1812111379)) (node (lf 6778626117) (lf 828753601907441700) (lf 6778626117) (lf 6778626117)) (lf 62129454243941) (lf 3260783)) (node (node (lf 1302559) (lf 7674728314962298044424) (lf 1302559) (lf 1302559)) (node (lf 114912724082829) (lf 909834889216999492) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485231) (lf 8855446045267516456984)) (node (node (lf 126456052375714) (lf 7305586274501646270484) (lf 126456052375714) (lf 126456052375714)) (lf 14295916741) (lf 206716307144808) (lf 139654620758136))) (node (node (node (lf 84122371432581) (lf 9150639015030982262860) (lf 84122371432581) (lf 84122371432581)) (node (lf 135802505322647) (lf 7305631313796454940698) (lf 135802505322647) (lf 135802505322647)) (lf 15772442819) (lf 3350935)) (node (node (lf 1243039678253408260) (lf 7231790284410349322248) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1630279) (lf 828759099599880230) (lf 1630279) (lf 1630279)) (lf 136355080093924) (lf 3473785)) (node (node (lf 12819095707) (lf 828743704692031500) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 1071984267011932264) (lf 6375989319) (lf 6375989319)) (lf 13577312605488510795824) (lf 2031736)) (node (node (lf 1351139265060618276) (lf 7674611227969055965204) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 16644735128) (lf 140204243271902) (lf 126458065109076))) (node (node (node (lf 647215) (lf 8855446081551400173658) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 7010501426313609642016) (lf 1564735) (lf 1564735)) (lf 125909249589412) (lf 3342667)) (node (node (lf 819742003801809042) (lf 7231844327605877866504) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 5436383241) (lf 8560081977201117233194) (lf 5436383241) (lf 5436383241)) (lf 7584194667) (lf 3473791)) (node (node (lf 123156108132496) (lf 7674521151578461880332) (lf 123156108132496) (lf 123156108132496)) (node (lf 62128917192781) (lf 8781541999571487998020) (lf 62128917192781) (lf 62128917192781)) (lf 2023651) (lf 131955086458956)) (node (node (lf 11745452199) (lf 8560226080294565445652) (lf 11745452199) (lf 11745452199)) (lf 6241869909) (lf 3227913) (lf 131956697071716)))) (node (node (node (node (lf 1335429) (lf 8486511180285328752694) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 7231916392896497319958) (lf 12282388627) (lf 12282388627)) (lf 1008928926708908190) (lf 3227927)) (node (node (lf 10805715085) (lf 8855491123045232099428) (lf 10805715085) (lf 10805715085)) (node (lf 13356277955) (lf 8560145022098342395936) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 3514795)) (node (node (lf 12416458905) (lf 891813890416492552) (lf 12416458905) (lf 12416458905)) (node (lf 981897982156300482) (lf 8781532981377116962864) (lf 981897982156300482) (lf 981897982156300482)) (lf 140203907735787) (lf 128653061865496)) (node (node (lf 1368103) (lf 936849886958714892) (lf 1368103) (lf 1368103)) (lf 14698586323) (lf 974903) (lf 136354475212896))) (node (node (node (lf 10000343173) (lf 8265123241897275113548) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091763) (lf 7674728322658879438870) (lf 105015777091763) (lf 105015777091763)) (lf 123709957996704) (lf 3309863)) (node (node (lf 12013707411) (lf 1044939575007182910) (lf 12013707411) (lf 12013707411)) (node (lf 125907840311491) (lf 828759099465662500) (lf 125907840311491) (lf 125907840311491)) (lf 7584161895) (lf 3457393)) (node (node (lf 6375612447) (lf 8560181037701221892104) (lf 6375612447) (lf 6375612447)) (node (lf 936861435992506508) (lf 909835988728627270) (lf 936861435992506508) (lf 936861435992506508)) (lf 9372026984762366017710) (lf 8634112137980363456536)) (node (node (lf 385067) (lf 6272613642368306118676) (lf 385067) (lf 385067)) (lf 117112082825364) (lf 136905708339384) (lf 131953610063926))) (node (node (node (lf 10201669764) (lf 8265123246295321624660) (lf 10201669764) (lf 10201669764)) (node (lf 9076653869361651925142) (lf 8191120065332397817882) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 59930162520133) (lf 3473729)) (node (node (lf 10268876933) (lf 8559955857719852957704) (lf 10268876933) (lf 10268876933)) (node (lf 13826056386) (lf 909828290939273254) (lf 13826056386) (lf 13826056386)) (lf 61030211084331) (lf 3219847)) (node (node (lf 14966841503) (lf 7453151215494289850380) (lf 14966841503) (lf 14966841503)) (node (lf 14027448519) (lf 7674737351848366751806) (lf 14027448519) (lf 14027448519)) (lf 132507191877809) (lf 119858981978166)) (node (node (lf 4228259887) (lf 8560081965106489327636) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 1148553160883421374) (lf 139652204838996))) (node (node (node (lf 1695889) (lf 9371972930014716657754) (lf 1695889) (lf 1695889)) (node (lf 8523341879) (lf 7010528447911373914144) (lf 8523341879) (lf 8523341879)) (lf 61029942616103) (lf 3391829)) (node (node (lf 100066162565266) (lf 6272631650169745866760) (lf 100066162565266) (lf 100066162565266)) (node (lf 1477237857080344584) (lf 909828291207708714) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 7584194661) (lf 100065759117336)) (node (node (lf 2617548835) (lf 8560009903114404757516) (lf 2617548835) (lf 2617548835)) (node (lf 123709085573325) (lf 8781695121958818873412) (lf 123709085573325) (lf 123709085573325)) (lf 1859763) (lf 123159530176596)) (node (node (lf 16040452263) (lf 8191048005539336503318) (lf 16040452263) (lf 16040452263)) (lf 6241820749) (lf 3195149) (lf 131956831289446)))) (node (node (node (node (lf 1597603) (lf 8855464076158700388406) (lf 1597603) (lf 1597603)) (node (lf 1466533) (lf 855785094336987158) (lf 1466533) (lf 1466533)) (lf 1144036915530023070) (lf 3195163)) (node (node (lf 11879456905) (lf 9150666050922397696102) (lf 11879456905) (lf 11879456905)) (node (lf 13624729795) (lf 7674737335355692335136) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 3506533)) (node (node (lf 6107160603) (lf 1071957875511640072) (lf 6107160603) (lf 6107160603)) (node (lf 1053962173398212802) (lf 882809992917844030) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507192058063) (lf 9150404799263056248856)) (node (node (lf 1324114369164140578) (lf 8781541968785162420236) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 14698569875) (lf 17114783975) (lf 139653278580836))) (node (node (node (lf 11074117765) (lf 8412724216084984234060) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 8560181045397803286550) (lf 105015777091735) (lf 105015777091735)) (lf 7181492323) (lf 3359031)) (node (node (lf 14161207443) (lf 6272523563778688778248) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311429) (lf 882806693040783396) (lf 125907840311429) (lf 125907840311429)) (lf 8121032805) (lf 3424627)) (node (node (lf 4228112407) (lf 8781650052977196253192) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 1071965575314260038) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710) (lf 1671244)) (node (node (lf 15704899755) (lf 7305631310497920057364) (lf 15704899755) (lf 15704899755)) (lf 1540295949250248726) (lf 69826438225983) (lf 123158993305676))) (node (node (node (lf 9664831620) (lf 9371972926716181774420) (lf 9664831620) (lf 9664831620)) (node (lf 12416639129) (lf 936849887898239002) (lf 12416639129) (lf 12416639129)) (lf 107598678076773038304034852) (lf 3408201)) (node (node (lf 954846693886673028) (lf 7231799291609604079624) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 126457663250626) (lf 1071957877524906022) (lf 126457663250626) (lf 126457663250626)) (lf 131407411962059) (lf 3441021)) (node (node (lf 2214797329) (lf 8781316788803793485836) (lf 2214797329) (lf 2214797329)) (node (lf 14966972619) (lf 8191264200311683235902) (lf 14966972619) (lf 14966972619)) (lf 1085498367650955440) (lf 131953610063926)) (node (node (lf 7449468971) (lf 891813891221798932) (lf 7449468971) (lf 7449468971)) (lf 122610245066907) (lf 3318163) (lf 136354072559706))) (node (node (node (lf 113261375897744) (lf 9371999951612480929882) (lf 113261375897744) (lf 113261375897744)) (node (lf 139650796011694) (lf 8560081971703559094304) (lf 139650796011694) (lf 139650796011694)) (lf 108203214782563847118798886) (lf 3359063)) (node (node (lf 18143619768329) (lf 8560027915313891016712) (lf 18143619768329) (lf 18143619768329)) (node (lf 12175256455500821782594) (lf 8191210146121038413866) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 893029) (lf 125354526933016)) (node (node (lf 12013838499) (lf 6494019602851450667020) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556881) (lf 8191291228506517274698) (lf 123709085556881) (lf 123709085556881)) (lf 958565) (lf 131955623329876)) (node (node (lf 925745) (lf 7231844335302459260950) (lf 925745) (lf 925745)) (lf 8523620447) (lf 3162383) (lf 136355146301546)))) (node (node (node (node (lf 1409359877) (lf 9371981917422762115126) (lf 1409359877) (lf 1409359877)) (node (lf 1515669) (lf 936849887629803542) (lf 1515669) (lf 1515669)) (lf 53332555735073) (lf 3178785)) (node (node (lf 14027202705) (lf 9372063014101892137072) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 8191291205416773091360) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 3359083)) (node (node (lf 119857371898002) (lf 8191210127429340741640) (lf 119857371898002) (lf 119857371898002)) (node (lf 42336231399437) (lf 999903583229689918) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485287) (lf 8855355973274968883224)) (node (node (lf 127005875298467) (lf 8781695091172493295628) (lf 127005875298467) (lf 127005875298467)) (lf 12544308438262509879316) (lf 2039929) (lf 131957099724906))) (node (node (node (lf 13221798021) (lf 8634103159368411021388) (lf 13221798021) (lf 13221798021)) (node (lf 105015642841255) (lf 8781587010278994346006) (lf 105015642841255) (lf 105015642841255)) (lf 15369789603) (lf 3359035)) (node (node (lf 1220629) (lf 8559919828922833928200) (lf 1220629) (lf 1220629)) (node (lf 1026932878448541828) (lf 1071957877390688292) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136905372803303) (lf 3375481)) (node (node (lf 10805829783) (lf 6051198665889813790732) (lf 10805829783) (lf 10805829783)) (node (lf 7449747535) (lf 999913478834339920) (lf 7449747535) (lf 7449747535)) (lf 62129856716849) (lf 1867876)) (node (node (lf 3288686605) (lf 6493992585651732906004) (lf 3288686605) (lf 3288686605)) (lf 16711950489) (lf 140204310388959) (lf 139651667968076))) (node (node (node (lf 385041) (lf 9150666041026793046100) (lf 385041) (lf 385041)) (node (lf 4228210715) (lf 7674737332057157451802) (lf 4228210715) (lf 4228210715)) (lf 128108474179749) (lf 3195211)) (node (node (lf 10256632915856673923090) (lf 8559964864919107715080) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7047094343) (lf 828759099868315690) (lf 7047094343) (lf 7047094343)) (lf 130857656139946) (lf 3359103)) (node (node (lf 123705863905425) (lf 6272568601973985820684) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040845519) (lf 8781695118660283990078) (lf 16040845519) (lf 16040845519)) (lf 974931) (lf 119860458373196)) (node (node (lf 11879702699) (lf 7674737328758622568468) (lf 11879702699) (lf 11879702699)) (lf 122060489179290) (lf 3514795) (lf 131956428636256))) (node (node (node (lf 3288473613) (lf 8486529217773582450784) (lf 3288473613) (lf 3288473613)) (node (lf 4228259873) (lf 891813892027105312) (lf 4228259873) (lf 4228259873)) (lf 135805726957799) (lf 3391835)) (node (node (lf 10805780631) (lf 6494019600652427411464) (lf 10805780631) (lf 10805780631)) (node (lf 113813212455107) (lf 8781587021274110623786) (lf 113813212455107) (lf 113813212455107)) (lf 69826572574827) (lf 136349643374616)) (node (node (lf 15235080355) (lf 8560054939110678544396) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322190992) (lf 8781650092559614853200) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147495) (lf 125358956118106)) (node (node (lf 131953275027600) (lf 6272631657866327261206) (lf 131953275027600) (lf 131953275027600)) (lf 123710025195727) (lf 3293455) (lf 139654620758136))))) (node (node (node (node (node (lf 548899) (lf 9371900852629469298742) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 7674611229068567592982) (lf 1466531) (lf 1466531)) (lf 140202699612367) (lf 3277077)) (node (node (lf 3288604689) (lf 9371999954911015813216) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 7305766425083811184672) (lf 4765294659) (lf 4765294659)) (lf 128108608413863) (lf 3408225)) (node (node (lf 10268876937) (lf 8560081958509419560968) (lf 10268876937) (lf 10268876937)) (node (lf 129206509461699) (lf 936849889374634032) (lf 129206509461699) (lf 129206509461699)) (lf 110621361578709332299202606) (lf 119856968712216)) (node (node (lf 15369281699) (lf 882806691430170636) (lf 15369281699) (lf 15369281699)) (lf 696403) (lf 8523800631) (lf 125359358771296))) (node (node (node (lf 2483200005) (lf 8634031101774372962380) (lf 2483200005) (lf 2483200005)) (node (lf 34638307581975) (lf 8191210135125922136086) (lf 34638307581975) (lf 34638307581975)) (lf 15101321377) (lf 3211559)) (node (node (lf 1812127763) (lf 101166881873968) (lf 1812127763) (lf 1812127763)) (node (lf 6778691653) (lf 828755800930730020) (lf 6778691653) (lf 6778691653)) (lf 66527500755045) (lf 3285391)) (node (node (lf 2214846491) (lf 8560172030501967134728) (lf 2214846491) (lf 2214846491)) (node (lf 112713566560397) (lf 936856486981271620) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452495) (lf 9371954879332323426328)) (node (node (lf 126456052433063) (lf 7674521155976508391444) (lf 126456052433063) (lf 126456052433063)) (lf 14295916693) (lf 16712130793) (lf 123157516910646))) (node (node (node (lf 83572548509828) (lf 9371999943915899535436) (lf 83572548509828) (lf 83572548509828)) (node (lf 135801968320663) (lf 7674566195271317061658) (lf 135801968320663) (lf 135801968320663)) (lf 15772442787) (lf 3375425)) (node (node (lf 10268876947) (lf 7305577260705321746440) (lf 10268876947) (lf 10268876947)) (node (lf 647239) (lf 855785095410728998) (lf 647239) (lf 647239)) (lf 136355549880550) (lf 3506553)) (node (node (lf 14966579355) (lf 7010429357724455305228) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 7305793463174249873470) (lf 7449731143) (lf 7449731143)) (lf 13577312604388730732592) (lf 2080894)) (node (node (lf 1433647) (lf 8191120062033862934548) (lf 1433647) (lf 1433647)) (lf 16644833432) (lf 140204243271870) (lf 128657088397396))) (node (node (node (lf 1216014783430770704) (lf 9150593986731289870426) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 516151) (lf 7674584212968361459744) (lf 516151) (lf 516151)) (lf 127558718357668) (lf 3457357)) (node (node (lf 86871620378770) (lf 7305631303900850290696) (lf 86871620378770) (lf 86871620378770)) (node (lf 7046995977) (lf 855785095679164458) (lf 7046995977) (lf 7046995977)) (lf 7315742821) (lf 3506559)) (node (node (lf 1008894837821472912) (lf 6125012663782550487052) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7584096337) (lf 8560226106682844512324) (lf 7584096337) (lf 7584096337)) (lf 2023635) (lf 136353133035596)) (node (node (lf 12819226795) (lf 8781695095570539806740) (lf 12819226795) (lf 12819226795)) (lf 6241869901) (lf 3260681) (lf 136354743648356)))) (node (node (node (node (lf 1597573) (lf 9371954895824997842998) (lf 1597573) (lf 1597573)) (node (lf 1515699) (lf 7674638250666331865110) (lf 1515699) (lf 1515699)) (lf 1144037465621479582) (lf 3277079)) (node (node (lf 11879456909) (lf 9150639028225121796196) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 7305793446681575456800) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 3391845)) (node (node (lf 12416393353) (lf 936849886690279432) (lf 12416393353) (lf 12416393353)) (node (lf 1053955576194228418) (lf 7674737344151785357360) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090831) (lf 131951596797976)) (node (node (lf 30239724199971) (lf 1044936278015803404) (lf 30239724199971) (lf 30239724199971)) (lf 14295916739) (lf 17114800375) (lf 139653010145376))) (node (node (node (lf 11074084997) (lf 8634058123372137234508) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 8560172038198548529174) (lf 101717107957927) (lf 101717107957927)) (lf 1859683) (lf 3326247)) (node (node (lf 14161191059) (lf 5460866824533992112136) (lf 14161191059) (lf 14161191059)) (node (lf 125908377182403) (lf 7010555471708161441828) (lf 125908377182403) (lf 125908377182403)) (lf 8121032807) (lf 3482023)) (node (node (lf 2080595991) (lf 8191291192222633558024) (lf 2080595991) (lf 2080595991)) (node (lf 114362968260748) (lf 936857586492899398) (lf 114362968260748) (lf 114362968260748)) (lf 8855513644349823500462) (lf 9150638986443679940632)) (node (node (lf 876587) (lf 6493974571253223391252) (lf 876587) (lf 876587)) (lf 6375923735) (lf 893021) (lf 136351656640566))) (node (node (node (lf 10201727113) (lf 9150566961834990714964) (lf 10201727113) (lf 10201727113)) (node (lf 9076626847213796245654) (lf 8560081968405024210970) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731139018789) (lf 3506497)) (node (node (lf 117108257235077) (lf 5903633718300100444168) (lf 117108257235077) (lf 117108257235077)) (node (lf 126457663250626) (lf 936849888703545382) (lf 126457663250626) (lf 126457663250626)) (lf 61030076604459) (lf 3375485)) (node (node (lf 8191210140627843104918) (lf 7674512144379207122956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14966989007) (lf 8191246185913173721150) (lf 14966989007) (lf 14966989007)) (lf 132506789224625) (lf 123157516910646)) (node (node (lf 7449485359) (lf 8781442893991406600212) (lf 7449485359) (lf 7449485359)) (lf 12765570287955625001034) (lf 3162371) (lf 123159932829786))) (node (node (node (lf 1433759) (lf 9371981937213971415130) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 7674611234566125731872) (lf 140200551833775) (lf 140200551833775)) (lf 57731273252903) (lf 3424597)) (node (node (lf 1253401) (lf 6493992579054663139336) (lf 1253401) (lf 1253401)) (node (lf 1477237857751433224) (lf 936849888971980842) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 7584194637) (lf 112160387203096)) (node (node (lf 2886000675) (lf 7010501415318493364236) (lf 2886000675) (lf 2886000675)) (node (lf 132505178595533) (lf 8191291226307494019142) (lf 132505178595533) (lf 132505178595533)) (lf 1728691) (lf 125358553464916)) (node (node (lf 16040583343) (lf 6051252714582900473878) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3244301) (lf 136354877866086)))) (node (node (node (node (lf 106663500726404) (lf 9150611981338590085174) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466517) (lf 882806692101259286) (lf 1466517) (lf 1466517)) (lf 1843297) (lf 3244315)) (node (node (lf 14026940553) (lf 9372063008604333998182) (lf 14026940553) (lf 14026940553)) (node (lf 14161600707) (lf 8191246169420499304480) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 3408231)) (node (node (lf 1270064574955216914) (lf 7231979435594699227144) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1679437) (lf 891817192172601406) (lf 1679437) (lf 1679437)) (lf 132507192058031) (lf 9371765728147973521432)) (node (node (lf 1324114369164197927) (lf 8191264172823892541452) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 981901281160872082) (lf 17114783927) (lf 131956831289446))) (node (node (node (lf 13221601413) (lf 8855446073854818779212) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 7674755344256643710998) (lf 101717107859607) (lf 101717107859607)) (lf 15504023779) (lf 3408183)) (node (node (lf 12013756563) (lf 6493884492663606050824) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182341) (lf 891813892295540772) (lf 125908377182341) (lf 125908377182341)) (lf 8121098345) (lf 3506547)) (node (node (lf 6375596055) (lf 5534689831825006821388) (lf 6375596055) (lf 6375596055)) (node (lf 5436465227) (lf 936859785516154954) (lf 5436465227) (lf 5436465227)) (lf 1974385) (lf 1736788)) (node (node (lf 15704875170) (lf 7674566191972782178324) (lf 15704875170) (lf 15704875170)) (lf 16711950549) (lf 1720444884563640414) (lf 125358016593996))) (node (node (node (lf 112159850864772) (lf 8634112170965712289876) (lf 112159850864772) (lf 112159850864772)) (node (lf 16711622839) (lf 999900282681540634) (lf 16711622839) (lf 16711622839)) (lf 128108474425541) (lf 3457353)) (node (node (lf 1237015) (lf 7305586267904576503816) (lf 1237015) (lf 1237015)) (node (lf 5436399685) (lf 7305766428382346068006) (lf 5436399685) (lf 5436399685)) (lf 131407411962027) (lf 3473789)) (node (node (lf 6509830169) (lf 5682272791614206427148) (lf 6509830169) (lf 6509830169)) (node (lf 16040714443) (lf 8191291221909447508030) (lf 16040714443) (lf 16040714443)) (lf 132507124760752) (lf 136351656640566)) (node (node (lf 4228243495) (lf 936849887495585812) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3350935) (lf 139652607492186))) (node (node (node (lf 1187857) (lf 9150666044325327929434) (lf 1187857) (lf 1187857)) (node (lf 139650796011678) (lf 8781442900588476366880) (lf 139650796011678) (lf 139650796011678)) (lf 131407277777123) (lf 3408215)) (node (node (lf 18143619751945) (lf 828753600028393480) (lf 18143619751945) (lf 18143619751945)) (node (lf 12175328513094859710530) (lf 7674737340853250474026) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 893005) (lf 126454038577176)) (node (node (lf 15235063971) (lf 828755799320117260) (lf 15235063971) (lf 15235063971)) (node (lf 132505178579089) (lf 8781587038866296668234) (lf 132505178579089) (lf 132505178579089)) (lf 958549) (lf 136353669906516)) (node (node (lf 11879694480) (lf 7305631311597431685142) (lf 11879694480) (lf 11879694480)) (lf 8523604059) (lf 3211535) (lf 139653681234026)))) (node (node (node (node (lf 2483101701) (lf 9150666024534118629430) (lf 2483101701) (lf 2483101701)) (node (lf 12416491669) (lf 999900282413105174) (lf 12416491669) (lf 12416491669)) (lf 1585320401457348688) (lf 3211553)) (node (node (lf 7674638256168252833928) (lf 101165808132128) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8338874188302428700867) (lf 8560226086891635212320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266164902) (lf 3391851)) (node (node (lf 14631026843) (lf 8560145008904202862600) (lf 14631026843) (lf 14631026843)) (node (lf 44535388872717) (lf 1044939579503476798) (lf 44535388872717) (lf 44535388872717)) (lf 131407411994831) (lf 8265123213309972791320)) (node (node (lf 127005875364007) (lf 6493929535256949604372) (lf 127005875364007) (lf 127005875364007)) (lf 12544308434414017740820) (lf 1693419988264583272) (lf 136355146301546))) (node (node (node (lf 7231862348606289805445) (lf 8855464088253328293964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642841239) (lf 8781695096670051434518) (lf 105015642841239) (lf 105015642841239)) (lf 15772475619) (lf 3391803)) (node (node (lf 1243006692703223812) (lf 5534689829625983565832) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1026937276495052932) (lf 7674737337554715590692) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905372803301) (lf 3408249)) (node (node (lf 12819112095) (lf 6124985642184786214924) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 1044949475108126800) (lf 5302214727) (lf 5302214727)) (lf 62129454063665) (lf 1884262)) (node (node (lf 7315267627) (lf 828753600833699860) (lf 7315267627) (lf 7315267627)) (lf 16644833492) (lf 140204310388927) (lf 119860995244116))) (node (node (node (lf 647185) (lf 8412724223781565628506) (lf 647185) (lf 647185)) (node (lf 172627486720042) (lf 8191264180520473935898) (lf 172627486720042) (lf 172627486720042)) (lf 127558718603460) (lf 3244363)) (node (node (lf 100615582834835) (lf 828747002958528520) (lf 100615582834835) (lf 100615582834835)) (node (lf 5436399625) (lf 7010555475006696325162) (lf 5436399625) (lf 5436399625)) (lf 130857655943338) (lf 3383707)) (node (node (lf 88521290481808) (lf 6493929530858903093260) (lf 88521290481808) (lf 88521290481808)) (node (lf 1712209) (lf 7453376426261984362564) (lf 1712209) (lf 1712209)) (lf 811091) (lf 123158993305676)) (node (node (lf 11879702695) (lf 8560181044298291658772) (lf 11879702695) (lf 11879702695)) (lf 120410617757850) (lf 3383707) (lf 136354475212896))) (node (node (node (lf 5435957261) (lf 9371972933313251541088) (lf 5435957261) (lf 5435957261)) (node (lf 21475344432) (lf 936849888300892192) (lf 21475344432) (lf 21475344432)) (lf 131407277777095) (lf 3440987)) (node (node (lf 101715094462601) (lf 828755799051681800) (lf 101715094462601) (lf 101715094462601)) (node (lf 120410416455883) (lf 855785096081817648) (lf 120410416455883) (lf 120410416455883)) (lf 69826572574823) (lf 139648178307096)) (node (node (lf 12013887651) (lf 7010555458514021908492) (lf 12013887651) (lf 12013887651)) (lf 1080978823360118928) (lf 991351) (lf 128657491050586)) (node (node (lf 16107577488) (lf 6493992586751244533782) (lf 16107577488) (lf 16107577488)) (lf 140202833862875) (lf 3326223) (lf 8486421108292781178934))))))
set_option maxRecDepth 524288 in
private def p28060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16921cdc577073511562ba845488a315d422844538aea114a34cc6c30d691a4636186988cf31b0c33c468d8d861a4232dc6d30da118ce369863280131aec00446058d7618122fac6cb0be9173e36585ce8ca71b2c32d46518ca61942321c6530c851a2e346868a8cf71a3433d46738d1a19ca32cc68d0cb11a8e35786a28d371abc34d46678d5e199a32bc6af0cad1a4e35786928d3b1b7c34e46458c8a1aaa334c6450cd11a1634286a88d071a9c34146238d4e188a2e8c6cd0ba116c636d85b08dab1b642d846d18da216c2367c6cf0b611ae636b85b08d6f1b542d845638d72158a2e9c6b70ac500262e980088ba3174400445cf8b9e0022618c0a718613336045802b008d328e1a68ca2977f026c5df4bcf852a2f3a665c02f1771332604b8c3c998f00c40244cc583de318a661c13d01d533062228016997f02a40744c518106314263cc131044e31e25e1c429178532f601a8cbb811a015265cc549196f10ac1c041618282109c0b04cb58856058a659c50d0b95286e566822714351996322866497bb00bc5ee46138d96184a658c0a301e20372657c13d00e932b606f80ba995705c40c54bab80622eaa2fdc1e90a69019e2fd806699530274653c34d00e9329604e860d869e01d2303c6a70c0d17e603385f90d76183464580dc8d631ac432986510505328e24382d299430a2c6464c9f90ea0fd44314c37986e019a610c1d11841327604e8c9a8cbb1b3432e4c9b83ba01d264cc7ed0fe614043fd4c9783be01d264ac34f0829324e1138004992301b40fe45ff8bfe019a647c3ab01f20f22646c4cf05f5322e11281a08beb17d40334c25984a064a359c6d30d66158a644c01f0085321e07a80810396001261fc255049930b6034806f0b6a141c316c53703f900162f486850c5a06440028003185917a62f48611187d30de61b8196990b153c0fd4c8383c614d2640c14b01cd31fe2a581fc9893312403345f78bee019a63ec1e30aa130a60b88c2898f717942f74c79814e03721e8c3e307160fc41e84c6b8ae631aa63bc26904fd18fe369863e98eb19a432285f298e7023c0fb4c4d811e3132325c6c10c95175e2eb866898e3077c0d045a18b4231be2d886bf0da61b42636c1df182d31ae2bd85a08cfb1b4c33e46c18d861b022fec5fd00cd19b633d868d0dcd18f6369866c8bbf09fc2ef863c98d30dcc2ab4c678b0a0fd42dd4b9b894e2e6a632c08d18351b7636f86dd1805318e1a8807498c30d742084c478116311a62fc149046a039262ec09302bd316e017804c98b305bc23881988c531aec31445e58d76179262bc6df0c79315604d842b02cd314e038827a98a3007402145ed8d9a17b2627c5bb174316c45d086dc989b00d402a4c37986e18a2625c12700ce014c624c5f50d9617aa623c02b00a9311627e879a8baf019c2eb85fe988717e40334c4182de064a61fc0430002037261ec02f009530ee1a58074986b30d40334c398d76183261bc6bb0bf130d62fd8bd701b9182636586089867007c04080f5183b010c0338c1d0bc130a60f582330341186635386188c4b30a43124c31825e0372617c6cb0c4918563668614837305cc0dc461d8c3a0562315c06903ed183e30786a70c5530b606e804318571824614c6cb0bc1309e05f86038c3e1b3430145d58baa18b234fc6d30d3d309631680670baa17f2611c1e7036930860b78190983f02c40914c1d8d9617d260dc03300a93066034806b04f5305e0b881a0982b095c2d64c1383d630460b881a28d5b150c2edc5db0d59303e2bd85b9181b2e4c2cf4b9780622eba13bc57b172d09d613b806f04e9302e03882789813144c2e34c0786ce12dc1c14c0582f605f42b84c038af616ea5fccbf90c79176636085d90c9609fa600c58905960ec2323c0730825177634585dd0c9e0a022efc5df0c8d2ffe2c385ba97fb191c31ac6df0c69168e2b985a28457036c11546b58d6a158a337c6c30cdd2fee2c785c697f31b7c35e4bf7813207da31cc5d90c7208aa5fac3b10cd619d636f867497e715c45f8c011002611225f7c18117db07a40d94beb83ce06c25f4c1e503652f9e158832a97cb0c1419543838b3e107c36086c30d110dee1bd806d07052f8e2bb838707352f86005801305752f7e0b981b097bb02540234bb5852a2ed25edc353052a0c525ecc06d00e205825ebc6a70c1d0b3e1678bd588f2120c2b84bd38aea11545e8c5b10d221b0c36a417582ea05dc2b84bcf86a60b325e6c35506292f2e2c7840a979315442ac81e3178f0d7403a4bc5815e0e5a5e1c34f1783050420641698126042402340498126042c024416382d201a40b14bbf88522ef61a78380977701bc0b24bb9812a012a5dbc09903f92ed61a9830c97530a3c5d44bb3869a103e14682ce8817103c038840a97630d341c04baf812e012a5d6c34d059d2eae04b804897530c8c5d3c34b06192e961a682cc8c9316c413f86d10da619225d1c189030e005a5d0c6df0d9d2e7e0f481b4973b05e40d84b9b8ae616842298b998d7e1a3e369868e9707124c5c14b978b422e562dc8b938d7a2e4636f86dc823b02e408e4b8f8ad6159c24e849703da06825c6c5730b02168a5c5c38f0722005a5c4c4eb0fe52e1e27881f50a8d2e16101826704bd2e0e0bc81e503512e061f183f107160f3a5bfc1f509e207122cfc5730b3d) (ReplayFast.packedGroup 6 0x397e09b85fc9cbb0a742b84bb587ae2ed20ccc1d10331259e4b385049cb736442d24e5986ae135414e830e8d471e041f287748d031a8c3404e578d7e1a3c2284e558a26394e2ca85c49ca315f42cf4e4f854e393621984509c9704fc6f64dc98872340c6e484da9c930c141984dc588c2117c01e8dc49c8f13ec21a84d0965700dc02d49159656245416d8b349c8b0fd458e4e4391ee2b24720c2db159538fe5608acd099e2b52505ca0b158a089c57f4e3d95e2263c0de8b089c7719ac33ac675076530262ca8c089c7309942e34977838625da4b0ce3912ca0c644b04e3986360c745164e378b2216b271ac3650d9938ce2b584608ba7174c718c67307352bce2858552955f0d0c4b4c50712cf1a142fe42778ae609b413b495792ae259c113896892ff07040dd897e92df25bc0de8aae95870bcc1e7422b8b1a08aa502c1af05e62bcc5028227158538be23b85708a831ae42ed85408c831a8c32046ad8d5a1ae2716c6b90d2611426c4cd8909a52e865d085b88a8b1ae42ed85448c7318e437146998d321b8a6d0cda10d6d38ae6df839a9c5314342ab45a18ae61682713c10301c938960f28179034530ae61580dc9c47077c60847b38f860a943d94e2189d6140432d86e11c29387e0bf81810ae1387621384128b9f05b42e74e1b868217d270cc1d70272310a70bc4cb036538562c185b89c2704fc03a4e118a9e07e2707c099028201d2706c35b05a5382e0ee8bde9c1304fc6f34e07802637745c580d49c0b024c66b46dd8dba1af25cccb990b3d380e01e8d0a9c030c6c18c89489bff07d43244dfd8bb61b126fdc09b011a253a6fcc01b0636014a6fbc3cd05e937d624981a89be718642f880529be307ac1394def8d161b526f6c1e700e937ae0f581a09bd3028c05389389bcf07841394de5816e048a6f1c13f04e5378603582729bbf00f400b4ddd8882376e2cc85709bb301cc03681a31baf00340254dd5828602c40764dc786a6371a0ffc14503ce09ca0fcc1ff00d607e26e9c26d171a2e4c2dd4dd186fe10b26e7c43108a50e761c3839c9b9b1a2c3734dcb8b2612fc2d64dc983d22f7a6e3c29505a90b0e34686a085730ae400782c280af024402b4dc5851e0aea6e1c56508c1370610d84609b7f19cc36a4dbd871a0eb26dcc57b08720c141ec8db909b536ee1c682b1075936e627c83ef0b6d36de2b5846108be00f414882ba9b6b08141114db3856211926d8c0ab023536be21c84da9b5b0c141ec4dab8c7a0fd46d4c687083d369e21e80169b4b1b1c2d14da38cfe3686337839c9b3f15ec2d14d9d83ce09e26cdc43d0876005a6ccc38d07b1365e2b383d89b2b051408d4d938a3601d26c8c64b0501363e63785a29b1b0f742b385c91b1705146ad4d898d461ae26c3c43908c1361633386809b071b043504d818d82168a6bfc34f06f201d26bec3570a5d35ee04680749af300dc02b4a5b86220c54147833293d727ac513c12f144d27ae6bc89eb026e296a6bcc135026204e44f64cd38136334a513c1330262289a6bbc141013618326bac6090bd535ce21f84da9ae30784642402b8056015a6b7c1430162046a6b6c3d5023935ae21f85309ad302dc08d4d67812a3596018804a9ac704d411380dc9ac3117415e4d5f8156357609d811a9ab7046c08f80b907b135661d583c49aaf02646784d55812a013a63cc0e918f22e926a9c14901cd07f604e81fc9aa315341c04cc1888e33026a2c1e31a89353e1a784128913122424785709a9b11a41694d4b889215c26a4c09902bd351e037815e9a8b15340fe4d438b2e17126a0c09902be01bc0fb4c79846208ec14cc299052e15c2307c22718f2183c0c84d3f844e028c610860f01b92c6608681669437286c58c4d3d8db20aea69dc5190b8934e61c483ce9a6f01bc315462582da32243128190990b02746424d2186b20b5259dc33d06722cec6908b2c9a6b0cec2fa4d33851a2e92698c08f183534be00d804299e304f46784d2d8a461712695c00b008d34a621c845e9a4f143426f4d25805a012a691c1e303ed31fe0f18c7e9a4311fc16a4d1f83c22fda68ec07306f9346e0a682729a3307840a68ca4978f05345e34d178a1e01d268ac1e103ed344e01e82ba998b05246624d1181ce343e00982cc9a1b056402985ed0c3d342e36c82be9a13091411f85709a0f072c236853b0a092f1e0f78bc69a0b0d641694d0388721382680c6050bdd33fe0a48cfd8152039a67dc359059933e622c857099cb339405f4cf7805a013267ac31f00a5312e6258c2099e70d341be4cf181f6057a677c0350d7533b614682cc99d70a3415d4ce9802a0af2673c1750315339630486008c3b17d430e4ce38c86158a613cc2702b133860a6840c99ab33541394cdf8b8609d266ecc2f1896064266dc23519b305240754cd7805e011a66ac1ef0b89334e214816499a302a40724ccf83de32c61ad8074990f029c09385ef18720374625c22504e530ce2f78605017d30b6048832900ad1b7e22e86db851a0afa36cc293052215c236bc043185630c2369c13f02bd1b4601680468d9b1b54345841e8d97026c1be46c381ea30c235dc09100a909462d584c6849309242b482508d6b0d2461646af80f6312a355c12918651aa60948cb08d4f04a4643439f8aee0e7a1d1c57707450e862bb83a0873b15dc1ce45a58ae6)) (q (ReplayFast.packedGroup 6 0xec433c867e911b13c427a888c9f770fac1f1882e8f2313d43c84fb9897a145c24d81df0aa53ede2cc8fb5888615c27d9c78d07c61e0a7d6c56b0ace3eb27d8c361083d3ebe1f187389f5b06742504fab85420eb2789c4af1e263df27d4c4370972117a7d3c76707d61e327a9c26b171a3d4c35e841917222ffa771c78707d61d82348c5991dc511d6350869108e93e0e1c6803d00720eb23b6c76b07c61db22ecc5d90b3d2e662738b991c99393e27a865a8d2b1a547264e31854e393c34ace310d2916de2db8f83083d3e9627982a91c553e8e1f283e90ef53e6e1a58f9a9f4300f415f4f9f8a02160c2db4f9d871238aa416c3e507da0fa44164f9b86e60c427b1cc7d1ec53e661d789509f2f3a2c49f4f9587ea16da7c8c2cb095e3e427c9c3e90e9d3e462d186c50d3611ca5cdc4310afa2e6a798c4350a023cc26d3c46708c20ad46d34c7d98fa1562641cc830ab13e3e0ab8dee9e671a2c33d86730b0a0e1c1fa8f329f1b16641274e2b8aee38aa7c5c37308593e2625e85ac9f0f0dcc2a84f858b1e17127c1c35f09f215427bacf75061d3e0601a805a9cbb0a6c72e4f7f897e15427bac07300da3dd27bec4350a0213427bdc5510aa6077c7bcc09d03ed3dde1ab8074907b13d427b883c9eeb07dc7b44f73857611927b8cf710eb60fac3b64f7187da0fa43af4f6f853a11227b6cf69061d3dae21b84b908c13da61a583570aad3d9e1a5830e9b7f36fc1d14f65852a0d4c1874e158a0238527b1c3570a693d8621984e708a72f442294f5f83de155a7aec5490b893d6e25787e29eb3373420f4f57862a0d2c1994d818af636027aac6a10d1a3932794c2671e513d4e1358f289ea33a742334f4f8afe363a327c14504f10a0e32782829e9b19f46d44f3789da3cda7a5c58704d616e27a4c29d06293d1e2ca843709413d1633986949e8716542504f41853a0a3c22f4f3f830205cc2304f3d8956394279dc4b70b3d307e0a18c1e9e73026c1c04f138af63c4c3504f378962196c35f85a49e6b12ec21b8f349d5712ec7554f358b22125a799c39b07620b5c20f416780de059a36ec6dd0b453cc616584729e5f19e41d84f2d854e2f8a795c2cd09413ca66c88b8c9e4f13fc70a4f25827601d2791c65b0d7e31aa790c1e90aa53c7e2c785c89e1b04ec0b24e61868639826e9c5871ba5358601e8d609caf052c0764c79820631e2686c4a71cad25fe03d8d0c92df25fc4b74d3f826a34fa307c1d70c1d3bce1af8ef29d73029475c492585c22492727c4e71c9d33d603f8cf49c3b050470e4ca1867e328262cc1d518b105ee0bd8f0c9e3b00f47754edf866e3b7a76cc1471db13a6e0a38e9a9d77008c75d4e75816239d2723c4e51c8d37d60f68df49e3709ac5ff439d87d20e72669c14119a53b5623d8ed49e33079c5ef4d6d828e35b25f7c4d717dd2e760f28b9c9e2f0c44187838d051e0eb278ac35919d93c4e360859e9e23077c0d34f0f83be31ca786c22f03493c2e0b881a49e1313b42284f0782523c1607a849e9bfb151c6fe85a49e0715bc1274f018122016277fc35703d21364297419982de066277dc3e51df53bf659c8b45099e2bc277dc3ed0eb93be62c4857f0b0a225a77bc4b31ddd3bd62cc82d09de70b7c5b04ef18b3210dc24b4eef896e1f9a776c10119993bae22e8ee982e6062a773c38d07b53b960a38db09dc715c436c8ee18886005a606c57b181a16da76fc28906320bd276ec47f1cd92fa60bc8be89db700f40c54d4384f2350c1394ed986aa0f5c2084ed784b216b2296c4450606136a295c52b00e614b276ac5650ad630140ef81a29da700dc02a4ed18062011a767c04f009a01b400782cc9d9b13cc2284e578afa10c472b859e9d97086c2324ec987ca0e241cd4ec78b6e2e4c2d14d0d804634326f7cdef08453b16285849a9d870e5c2b8464f8d16193a0c7c3b902bd002601180a302523aec03d85ef0bd630e400485f5031e0372760c1f505052d865b082e505ce2dc25b0cb6105d22d8a75fc135093d3af61cc82ba984f028c0948c269b4b0ec433d8da48ba305bc2e84ebb80f6014a75cc0230181185e30286169a03008c03d8d009d6f117c75ac56b07593ace47288e905ae239a758c2d711b5249616e89249d5f0dcc74e4ead844e1a9a755c43708bd175e2eb836a9d5306bc5c246598cb20baa63dcc7b19113a9e0b78c24988307446204ea58dba31aa751ca7f05be29f2750c3ab01a9249616c89249d3f10dc23046598cb21b1a74ec4c9098e10dc2324e9b87ae048a74cc65d0c4d324e2188450893f075c649449b893e159424d4a17942e03d453d4e9785ce0b6c5994e9585b62c9a575caeb037a2c0a749c45d03153a4602985ef0bca010a747c57b0b6d3a3618284da9d1705b473b4e8987560f22601c26918053a1e14582f49a03014c68080c09d0b3a0c48648c78b1e16b2462c8c705ae2312741c2df05ca2c8a6b5c2df05ba24ca4d8c49d1ad6127a469c0f111a526864d880f501ee26824d8c9b101e627ca740c8db01e2232273fc26b17fe09fc73ec6510dd1269e07a80f7134d39ee21b849c9cf300340d04e77839630925fecbfd050139d60a18e738202039a738c16d03b2064a737c031009939b61ad82d49cd70a3c1864e69814a045a733c5970b8d39960e7807d1885398e60281a09cc30bdc28286850cc5) (ReplayFast.packedGroup 6 0x89c58b50fb812e013a87cc78902ae1bda87bc0970702311c1bd834b066143d621b84bb08c143ce0bc81e5034141ae058906a9a5703ac07480691a5543c63c781570dfd3b5676a8e2308c943be1478fe2a1db0d24284487f860a0f7a42ac3ff07b51cae3958855077221fa875c1ed034d43a62898496a1cf095c872c5930b59114e25884ed0aea16842ad8452a1c715ec6c750e18ad60f6c1ef829d1fc51a6634c85baa1bf0d541864f699ed2143c26d50dd8a1e1372372c69b0dc9196632c859ea1b700f482e50b5a16a367a5bbc34106760d245bb50d988e211b459946398b0e18e45ff50d7890e103a86ac14d0c19434e0528127022d06060da81b10302136a6bacebb1aea1aa2868c097084a409a4cfc0f701ea267a867c43909b943362868552a197143426e50c98c7a1952863c5ab13f543162c2863918cd430e5908471162d430617884daa17f136418750bd85b62d9a85dcacb21730ebc56850b781e603c447550b58d7e42ce31e8be2a1633ad42324a5b9f36296a857ce1f03653e8e249902289a3139c268476d9f461db2726c4e71c99381e00a8e068d6b076c35a4b3b866e2cea727c5751c9d373620f8dcd0b7536fe1f485771b7d42b61f386b6a15700ec5f080d4a153163c2e281ef1e3d429e2ca85290b8d429672a8513181212e468c8552a00b40146044fe187da3f82851c03b05754286202842ca13f026c631509d83de09ca6f1c5c50b9207bc6f14d919b22167a6c9c5191b25426e0f18e0ea1330ffc2164c839906154284bc06b00da14c284ac4dd173a12826d5c3e91b55424e06f824ea123159c2b480baa11f10ec157845ea11b119c230843b05753e761f28f9c91a303dc07888d0a11715b42b2824ca11318542f14491892215c2553c4391b8a2a9a843c14d04f1421680c8110a107166424e5081871a0e44091416780d6059a83fc3f707ea219a7b9c43d1ee541f681585569bbb08146ee507b847615c24d0c51120e2155a0e2c1af0389234e4d088e311a6230a83cc1bb04fd3f1e1f18fc6a0b30abc82ac38f07592b7628584dc9553418c2aa4aa7a09241624bcc1ab20a925de56e8977154d25be4b78adf12f2070c55450778ace3f0a83acbcf093541ce0ee81b4a0c701cc831507183ba078c26e506f9b8a36ba836c1dd03613fce0348ff2a0d7050c0735069807a117a579c4b915e5419e81a8d14a0cb40ac691506380da07da67ac02519e941860b981b6a0bf050c05880e4a0bb0a3c00b505b851e3da418650599b5e10e48178f73801a00547b9505785360c326a9c24f1aa6092a807c069201d415627c84dca0a7092c0818252a0a307ac0d14fdb9fb60f7a827c1ef0a6941361338820a09709a41405049887236bc2708173205d411e1858dae9d473a8c4715045975a39b42aa47bd89ee1ef2821c599208340a42b8503fa05a15c2710c5771c4140f634e84d2a077099c3d85039849e40de05a8570a06b01ac03482789c4309a47105033835e226a5bdcb731ad62dea818c2dd05d22432817c4e10a2206c2816c2070412005a814c20b205130b601b8c2ca05701ac0368534a053083400b5027869e0df2812c8dd075e24b2811c1ed03452e562bd8b949d8f15ec76350218ade092a80fcb851015407648489d101ee29e238fc3f507ee1c7a391c3f10e45406e05680af0ae1406609f82789e4f09a47934a2d87260c3a514c1dd03f50bf61978a5b05fa2f3246aca2d11aa0b7c5145017851a0b42268c43309a140562bf85a0a02709ac13f4f378aea3cda63acc7506d5404673e85b88d2b0a9c2598694a01f01b420a437586ea0f941f3882a86eb213c1f6883286db0dd41b680749dc31104770500d9f6e005a155c2ab0759402e01e82bd201300540c54d818b0a036c78d866d8cda0eca36ec57b0db91b8e6338d810dc519d633a86bc9fbf0fbc7ef5007807a339a2ecc4b103ea1762802c5131caa154c68c85509eab194c2f54bd19eaa2f426c2cd850641400e78f900308193e262c982571f112236275888c97a310cc26946b197a239322a3c6b10a8d3fd60fa8b871fea09fa801cbfb06ba3c7a800c35508193ffe1ab8e5d06291a0634084d09ffb00541cb483d89d620f27fdc29905a93d862ba8f6088ab0aa47648f4508a93fe60f68e629fef01b42094b95972a168a7fac5db0c993fce038837c9fe302d40744fef8b2a171a2a2c1f50a8916de34386e10b6d0c461aa83109fdb0d2c18846ad83ea1ab26d5cdab17c516de2c283f50b6d3fae1508ec89fd30a8c7154fe785463e722a1c1f50a853f961508e2a9fc70d541874fe185462f8a7efc4f90b8920b60b98fcc88c710dc2314823905a208a426c4f709d6209a412c00d002a0aea411c82507d60f8c4114825904a0f9c4264fdd8aba38aa6edc4371bb5200e2c0857d10053f6e1aa84129e7f131c79f43d187c60f427a6c57b0b0215f440e43d187a20fc47a64fd986223f5e1aa83571f093cbe21a84fb09a5363e2b98d8e8d133cbc3444fd58492166a7e9c4fd18193f46036840c9f9f10f40c14c9180e632427abcf5706613f360ee81b29f970304301c60302b138d61f58e349f930a3c187484789d613dc4234fc787e23d345c0484389d6210a7dec4eb1f793f1627584f710893f0e24e84991f830d6c1664fbf853a117a7dec4f11131210e27884f7108519fe14783128cf3))) (q (q (ReplayFast.packedGroup 6 0x1c5a4afc2692099256e4ad81c10376257a4adc95b037a27fa5b0ca1712152afe1ad8fa30926005416a4a5d801e0b5251ac0a3186923ee2018d3a858300f416046f786921aaa1e7c3251ec90e2647d86ea85070e246d183ce82f705ec14184250b5a1bdc12c83c093370fa439b48fb82ae1cea47cc0f31a7d236e0ef81f6917b043c87d46d1812e1b42141c17b229e1094141480784ce201a37bc17b229e0d3c1db8c7b08163fcc0a391328a1f41c4210c5110aa50a0e2b3834f1796104c7f9814710fd06a60ab8283084105ee2ac8a351ace15442878c7d0ab2142c68281a9146a383c46d88bd05c20b74474817b07760eac46480f105961bda0bdc5510a1634140d488db117a0b74170817b0b52243a0bdc5510a1634140d4914f11f6053446d88bd05c20b7448d855918fa28d40bd88f908de089c60a8269103923ee63e85510a1e28d403a914f14b9236e47d85510a1634140d4899b05c20b7446d499b91f615442858d050352266c16f88dc91f7154451a850f18fa453c0a58a5d00e922f62a8850f18fa15642858d05035228d4707899b05be23ac8a788fb123e2f1c0a6808f183231ec45e82250b2616b45b7803d0076361c46682b9062e35d247dc5510a1634140d4899b05be28d42ac8c7d16c2089c47d8abf12252d862a8850b1a0a06a44cd82df122615642a8850b1a0a06a42878c7d146a383c4cd82df11d604a40448339157e23ec0eb82cb186d266e63e85591262266c0fb49e58bde30e41338c30933715642a88b3f0a1e31f451a8e0f153e02048a78069011e31ec4cd8b6f003600f401d8d8713ca0ae407b83171d2129768078a5d082528d62a8850b1a0a06a451a8925124e2d9c16d8930924f0b7c16b8926946b15642a8850b1a0a06a44ef8a35167e2a9e16b8b28946b0b6416e8b2693bf02544c9c10f009d06a62a8850f0ab2453c0d483bd1a6e104a0d4c1a90aa2143c63e8559154e24b45b0914f15b62ccc63d8075011e264c7078a9903e20fbc5b7800b007a00ec6408d8713be28d415c90b7062e1c4c73f8d7498f70edc2094b6f96de318610d8d8696df0ae415f828f065d2b6e69b8558957f05ec1d29116954f06a42ac8095009e043c59941a98ab206a46aa8d67021e2c8c1718b2e8c570ef420541a98aa2143c2ac914f035224a417189230c5634dc20a462b8c5629762a88559076e10045e4808f14ba0c1472c89dc94bb0cbc15c8dc91b0d18ae8a785590aa231f4287862a93bb371415c462b8c56104a0d4c5510a1e0ba45b0914f035227741d28413081605340a38b4d07be297426c825d15ed27762a8850f18fa15647078a95154e0ae418b8b6f157e2b6c040803b006e27744c880f718f63aea5b7c03d15b70afc00a8293051e40ba553d14f0ab2361c2a88d3720922a9c1828c60835315442878c7d0ab2383c1748a9516c2142c1db8b6f15b605ee7118d8702f606a40068015057d05ee2c985ad034605ec0068d0a96df0ef41748551165e16a460a808111a2337c5198f07169924be49782e116dd45c62b98648a2df09546da50e98ad6159c874516d835e40f60fa85de97f32e345fc8b849b7f0fc4366468185e613a434083ce937b0aa46df4631838206f44de44978ad215b424b41c5838a06bc81e86309bff13c46ff4aeb98ae2e1247eca7901ea2852477c0f313a122de25182e116c122d65758988916722d447788b3037622da477c1bd038223ba227c93d089e2522476c3ab057d22d645a88ed038623f289ec595087e44f28b5cdc7175a0cba8b4c2b11d6a36ca7dac5951f69431e86389f2a2cf12d42bf8b98a2cb004c1c9916387be267c1ec51618eee0fa43c6515f87d21dba17fc2ff07fa0f62808c2692022412a8aec1ef09b906560b68194a2b70c94048834b06fd45662f68ebaa2af178402146b189ce1ac28aac5811b211c8e84d85508e3f1c7c3918726a2a71664129514f8a1a453c2a85151897e3dfc8a7d1310aa545368758f110aa53f5e7eb8f41061d452e12b8dcaa2932b4c5108227163d451e21f91458a3a13728a1c27101cd450614d83d3062944fe125824f029240e40734ee587be3b941ec4e3984fe13e471c513b8ae21284602913aa27b147424b4ce9801a33a289dc1eb047a068289cc03300b544de25e9004a14b144c25c90a50aa1426e1ae909aa26b165428e84988d2340a43485133871a21fa898cf851a322fea1c1c57f07e20e0a336c5850cda16ea897c3870b0a319c1fa866ca25b13dc75d51118732105c0119111082e008c03d80c50c0a18840ac812d0dba0edc8964fcb814604a47e5511180f64442896c77707721bf2888c12b222205625facbe3070e2fd2895c26d0406097a561c38b15852b7621f8adc815f02ac05783daa2530dcc19551278a1635ca892cb1708de2b1a891c1d7032d40862b39020a24305c41218deaa23f14ac297835d0b9144761a682d28bbf2e1413385dea2370a947665119974a003c02544ab894e1f9c3fc84a50fdd129e25387e509561f8a253c4a709621fb288bc1a70346445611c8c04a227387c0d851118c421814062510f93ca0b7c4ef510d86aa39aa885c1790902068a884ce1f17d5441e23d8570a20b01a4038837ea20702d40764fc986963f22880c11b21ff002c87f4261840609824cfc147023523460a580ea9183267c46888c0a1ff004c15e50fd9596) (ReplayFast.packedGroup 6 0x3e8c4a58683115e03d449d86b582823e62355c069001a1aac8bd80468d571aac02e8936814f24ec09f89470282254409d893900de1aac0d181a11a0e11a4112895518620d240ed8611014e1a1404186b48d5724ec09f8947027624e40bc8bb680bb22bc07a86ab12aa341c0b88179127a2504717805d0376333a355c8af01ea020409291770d561b5c000801f186a24f40e781d523b7250c70589408daf0fec09280810d561b5c60e893903b605144a34e7980d201bc73c4dd7990a250a683c06f034612044a98fa3129601a46838dd720ab0b844574dd792a6011c737802f08c6113c3854d0792a601bc0d080e1126e0ebc4a8814d028224ec8bd805c999f254c66789428def01a4027468381de013a1fdc3fb0dee24ea1fdc0ef00de03d449b894507f6472c49f43fb80e203bc8bb8dd712a603d449b89450b5602040928149128e076c0a180670d0617f4342814b12a216d468390ed0996254449c812500e20f1c1e284171dce0fec1e6894d062a0a3c82a51d9852e0eb2683c46908e20b4c4a546f7a2ee375c4a9806f027a050409f893712a2251c37b91d9010602146838942a3b3076c2da812500e217fc32283af0a0e35366a6894aa39708dc8e54dd785c20b9c174894b129234cc4a746b58d6a250a5dbc25d12811bde038806900de14dc5db89430a7a32dc4a746ab844a01a403781a121e605c44a0893d03aa1aac37b8dd7115d1aae11290f31282075403781a102e224f400681a700d2012c457805d0d56254c1a384871295341e642894e999f01a463f4abf824a076c1a383af12a2051c6f48c3480bb341c02e8955115e02044a38125157e0894636893d003e43ac8798043092625042f2894b234e0d144a8814723852afe02e8955115e0204667893d003e1b5c49c814712a20ebc55f894a999f01744aa88af199e322a725c6c31271341e0be89468bd309f44a3405d928e01740bec27d12850176457808102fa24e40a3805d12a20d242f4822518da341a2f4c94712a20d2404081250bd21a1435a84691c46341e355893c999f01bc2498c1082fb22bc0be8c8b85c2252a0bec15101ae044c0a7805d00e213e44578c8b002a05f40b88179127a0b5424a86ab180a0d0c8a0894c991701740538343129a0a5403882cc814f029c092806f0bf10176038806900de22bc02e81d503b6073c4a08947128605e47258149028a24ec49b893901ea382c49e801f19161b5a29dc0751bda071c0f581e1128224fc4a1816f199e064c317864505d2341c4a784cf0a7625328ebc34d23130ba44a746f7827e053449d86f712a1450626e91409c5f05e44a08171127a38bc24991bf2312252a717c179128205c449e80151cda252c1d7895106ba2f1c2e1814d1c5e38748d2809ea3ab124c73651d383aa25540e48943237e38ba8e8c14901d9473e8798940a39b025446d4e9382e23a4a8e5c1a1002203a28e4c2410ae21b6405a8b8b072d471e085804ea38b0b9c16a828d1291333e237846d1296333c4aa51c384ba24e28e0c129025624dc1218946a37f01b4034806b237e22bc8d781bb128546fe249894b09020b844a951bb816640da717c077012a22bc04e894f013224ec717893f00d646fc4a591bb034546fe04a88af013a46f616f894ea377005403682d4a37325346e3894a9c5f03d409481d10c4a1aac24f822506760cf44a38e2f12a146de07780f501ca24da8dac3af231930a64a28c29127946ce63d8baca36311a423785330a96254a8d7c09500e946b616f8425129d46ae09581cd0be946a608d8938a34f074c62140fb81f6251284dc05f00c60ce419b833b067a252c4a6895112aa371c84d9133128532760e581d1128632744a051a586a2170c2128412a3470a645d251a1852a2e926efc6d91bbd467e6448043127a00640b88021002e1b644a4519d928a08dc49b519b8162040464051998796307a8cbc9df128946560948127126e24e45e5906a9f2f341423484871f2d442e0e381c90396073c4a0893f221625528c9c2d7129200c48c8d17b0099463e8c28dfaa31b03b449b518b801a0054166806d009546265e38f9882c3042c0b05187915e0426049804f021225128c2c2df05ae22bc6638948a30708dc4a24e799cf2012a8c0c355228145fe070824c9c1f08cc4a245c1851235944a440078bfe3094332800705f50f5601e8125025a04ac094812712a2251c49b8939069e10940588413081a37542e083d5047e05d4707517d85be22bc5b3cb67128945ee08789449f930c8c7e45179810e04b48ba4bdba2f22504620862f0c8a141426584cf129a0f5c5ed517986b205346f68093127604a46b78936a2ef0d1c1a19117129545d62368e8b83963094745816f127a3c644a0453b86a614ec23681cb1bda2504620862f0376191449e850509963d94191894905ce30f44574d95816236528b9cbcf129544ce0a0835908fe254c8998d7700ea253c04982e9115d44ce249893f039611a40f48517128205bc6128bbf129e0cdc88bcbcf129941360a4904981d63c1e08189449d230494748893b01f603aa748c1271272040c82f4e2f99be2552707c6d9002d368e6ab893a98f7003c5d74bcb81fe25125b7c5390a76253c4a181e119512d9e0878c5a88fb11f471749ff80ea364c69d834f0aad1f3613487cc903b099c40e481984ce206238bc26704d2)) (q (ReplayFast.packedGroup 6 0x14264a68955066a074c2ff86650bfa1a142658daf0a120f344a88359069e252c4a78471051614141b182f68a130cd4009800b05f60be41448317057a25220ebc33500220d6c1ae8357129625444a683cd0516075a003c0b11272074c00881310a121864003833506b60d741ab85ff129625444a68665079a0a2c12e8e1705f5001e2848619016224e4098851f127e02d405981d30022017472f84690912252c12e894103663e5c26584d912a225341a283cd000d3e5e0d984d709b215c41ef8fa29cbf1424058893900223e5c4a68e5f20f53e5e00985091f2e39b44a58619016224e40e98131016602d402e80750cc217fc332801105163eb483dc1b3176d3eb602e84cb05f60f2c7d1857109ae2eda7d1c5bd08293e5e2848619016224e40e98131002602cc05a805d00ea19842ff8665002225447cb894d079a09744a081b309961a9617d828b0d493e5e49c8e5f1e0b0f6c18a4e5f89b22eda330c66112a20d14352ce6d1295198602e8e6d12960ce44a78661067e2532330c66106ee0de47f1850d08251986297853309aa16f42b8461980ba01dc2ef807506a2253a284c0b1127204c428f893f03a60284008805d12aa142403b85df00ea253c1a6834f0696252c4a8894d08e216d41e686190d4a19848768ca11c2f132c0d989408c33177c4a7834f12a20d2c4a683cd0c32045a284c9550a1202c449c81d30262147c49f8e5f0bfa1a140098f0512a2385c23882d11295385e2da81d321da132c70b4f059cbe004c690894b128a3c1408188d09e0b147c49f8471016224e40e981311cf3089461b4e5f868e0d0c8dc450992aa02c400984691c2e1b5c265846912aa24e409881d30bfa1a1413485089c2f02c449c81310a3e24fc0e980110366250475380130daf0cf41a3894f174a252a28fd1831cbd125624684950ae1075e70b82fa83a7071c00881d7034239e44aa86d71296074c0eb805d041a3c1428e851f092202d41ca8937082a3e62782c1d7038e00440d14e7983ae071c00881a103b63c144a346d783ae39e436b81d70026076c8ea89549e0b383c0eb4e7983ae071c72fc0110341074e0eb81c7002206840eb81d312aa076c36b41d383a60d441ad8e4b929e38be4a58c2985be464c45741d383ae071c008805d00ea06cc4a081d3128e068c8df8c288923122c24841d7927e075c4a381d1128200445f54c9d83b2255402e83511939388e2e2856509b537a609c8e91046a251a6ebc01505a1368e1058fad1f6d35c619e8347129e32a44a54d6d9276250c4a282330bd1333e050811b1bd132e609a85e50bbe469c4a085e10bea075c0e6893f128647344578e25092631ee16f894a81bb0b944a486d905be0ba44a58953090e0b42000c1350bbe000400f80dd127a30e471182df1296124c4aa833d03b6310a63cc947026a24dc0958da298c7083405a907a97af0d6c02e8bb983c646ba5b3c1cb010e05b40c985d516ce254419d8e5e96cf341478a847f12920b8c4a949939cde0b5c4a446f783c6318a35ac0fd18a90fee6b6913a852b33ec00783fb12a62ebc0078bb912860a544a6894f066e1a0e084893b010e46547cb8b6712790fee67d828d12920fec171894e87f731ec67d405f80ba071c0e791af128501761fd805f129e01744a580710c1f0b9467689488bbf02140448cce80bb017c4a7805d05be22ba02ec05d126e040437b405d80be253c19c805d127e049435a893b01120ebc4a8814d028e251c6f481d7044e30d407780f50dee22ba1fdc8af00d2264c4a2405f80be22bc071c8bd1289017e02e893f024a017c4a980e3128e04fc0a685df12762544040860f12960fec6b88d33128625240e5802118390fee1a4834112aa0fec4a6460f81c6251c0a6895102920ebc49b43fb852a3b72120c27d1275038e0718937027a24ec02f895302fa01bc64240e380be254c038806901c60fec07a8955197224ea071c05d127e017c4a9812500de127c0418dd680bf017449f805f010224ec09e813b027e24dc49c8947044e038c120860f0c222f5c00185d50bce1a0c234912281c7017c040893b0106250c038806907f625542158d5080bf322c02e893f00be049407183fb12aa177c4a38e2f126e3f040098c79128938be0eb8227186e11a470645df827e052449d80f5126d038e5e7894d00ba24fc717895100be049407182e71912010c4a4893d00062ecc2348c251cee07448ed40e380ba24fc09285e10bca182470d8e1903a2072c4a385df01c5017e02f8e2f12a20d14725894a9c5f017449f8125029605340a089371c5e251a725c341222d38be782893a9a0f021c0418ccfa30e24ea355c08319111a0e021808505ce0b844a789491766252a120c13d027624dc618893881c704fc0a481451276392c49b405d80ba038c45791831cf1038e02e806f01c603bc8e5894481c7038c02e813d127602040a589510292251c092806900de010c2f28241034243cc0b88941127a06ec8d3894306920cec0fd89550a9a253a120d18300b9038e02e806f003e008449e894902e2068c0d085990482038c6ef405d80ba01a4667894b0d061aaa667ce7900de462c0d18599128a01c41178abf85320b32355ce79044a042449d86ab12aa24dc8e68943010e2afc36bce0f128d029e24381a280bb1aac4aa8937115e0fec02e80a68d5724dc03486ab1a0e) (ReplayFast.packedGroup 6 0xebc49b853b8206039a298c09b0a920d4465b4509851a3b72244c1e3190a254a17dc0fd01cd0b3e4578c8b059e22ba07dc0fb000e017407342cf8bbe253c1738d33129109160ef86608483121c6eb81a283af048c49c41d3825a386a0b7c09d0ded02e602e80b903c6329205cc93b128617a449d88af017224fc02e85c3008e383c13d40b98d4e3ab41128530808f07b40f7893f1d5a251a003c013008e252c0eb8939016e02e40038335068e0d1419f833912aa25444a6894f07ae0c5426a85710b7a109476c4007859e24fc1208951008e252c02e80070bbe341c122894f128601cc212850903c607742068955128211c40cc8e990911001e023894b000e24dc120895103ae24e40b781291276042445781d31aee46f20e9c42700d63c320b7c2cf127e011c4a586d7128e074c0f081e703de250c4a0895502de11c473b41d383a6089436b87d1128d074e36b8947008e252c0038937059e24fc120895103a6028402e853b0bf225541ae91a505f6170c5e38c350c32253c8d880ef1326027a36bc0471296001c49b82cf127e089c165861983a60b3c61b893e8bf30b3c49f80471296074c6fa453b859e24fc0e98c430c5214ec4aa81e91842250229dc0471296074c2388196859f09044a88007126e074c02e82cf00e607940f581df03da25044a3894312aa04d468385ff0cca122429d893b084e103229dc2cf03be250c0f585e88913075c49c804712960f2c1eb8ca112990b3e16781d7127202e4023894b0026002c00881a10346410c23d82dd12a50bee1ae85c31c390b3e1208951048a001c49b81d30142004402e894f1aee0d3c49d80750252025c45780f50bf1091602e80770bbe01d41a7894e8483001c49b8047075e252a0ebc1d709122554167893f000e24dc09780471296074c050805d03c618641208075235e026404e88af1276253c07a8339075e30d44a882250a7509062448955000e24dc023894b06ba3e620ebc94303ae251c2448955000e24dc023894b00ba0ebc4a8835d178e170c8d28e1d129e464c04f41d7848a341c2448955059e24fc0038937025e011c4a581d30022017436b85f704ba19741d7894112a2075c0d984cb09b2253414582fb0796103421382408daf011c4a58007126e017419a833900ea253c04b8dfb115e3ab449d4245891209144aa4489859e24fc0038937025e011c4a581d308e20d1c66284891286341c70b82270dae251a244c489198b33140038937059e24fc70b8227128e343c3e84e17808e252c1a38007126e04bc0e982cf127e37d62388c369a1f011c4a58347059e24fc2388007126e04bc0e98225186e3316023894b000e24dc02e80770bbe01d44a7834f1f31312e1a78bb7884a1032167c011059e1a960f586619c1e0682167c947059e004412e81b1128106561a6894e808f001c49b8013008e04dc67d8950808f001c49b80470d4a24fc11389470cc20654234822503a6017436b82728fa3017413946d783c2079c4a189411a0e3a9a352c047044a00440d081eb04ce251a14ac097052a253c19d89508cc3011c1128007126e004402e917712aa37d449f8227213a251a29dc2270a63337c4a3451f928e37b44a04509800e24dc02e8d19013a251c64b8227127d065600982d0808f004c1688d0f06b225440038937066a04dc1a6894f0bbe02840e98c3501de17f42ea806d001611a402388af128a0ba44a984870b5624fc1e28199032a0e444a0893d1e3a0eb226bd0d712a5001604c893b01ea0012122c1ef128e07a45db4007800e09144aa81e9128207bc4a380b1238509160588939000e09144a1848983c2251c0ee8bb6848b091449f80b11272001c0f58947059f07945db424580261b5c683824503a6001c039801300ba0b344a58471186e08948244245800e01cc03580b1127202d4059801300ba018c09981270262254449d8947178e04244aa88af048a252c16f86b5129d091602e853b059e254a003c0130a12001c166894a800f09144aa805d0a1201d403b8007128e147c49f80b11272074c23883471895091602e850900ea01dc00389470a3e24fc0588939016a02cc0e980130fa214c470b894d09120914330857109ae09ec4a082251842189c314865d18860454352424580ba001c12289468913017405980b5000e251c2988e17129a11a42448cc51295385e26a82450ae114c63e8805d0a1201d40038947016a02cc009904f0a6211a4244847d1296254c662894d061e0ddc16e894e998b0174284807500ee001c4a3851f127e02c449c81d3067e312e6258127231e24ea625cc37044a41323e8c05d0a1201d403b8007128e147c49f80b1127202d405981d3002600442df85c30ae2254409987d1129a0d041e685fd0bfe175433286a50366312c4a046a5899610fc35247d189aa3c12122c5bf048a09ea284c51f127e3a4470b8941016224e405a8cc512960d641a9835b12a20f844a6895502660f3426785090fa133166628c29129d33167488e1712820cd40368007128e147c49f80b11272074c1a68cc5069e252c4aa895108e204cc7534e9180ba177c4a78e91115e020435a893a9d23177c72fc0e3129d385e00389471c2e251411a8e909c2f002c70b83530696252c72f894e8c5b18b42824e5f80da0b7c4578101008d385e058893903a60cd428f893f0bfe19940eb80110366)))) (q (q (q (ReplayFast.packedGroup 6 0x4e40958951127634145df84291812104a0eec17d22e5011e0cb8937066a05f44a580a700be22bc02e917712aa07744a8833b0682253c4a68c3b1b8e011c28b81de83bb45dc4aa8197126e018c0be894b014e341c02f8f15129207744a780b9226638320eec05f05ca22ba0cbc00700ba07720bec00700ba065c031817d03bb3c1c0734197800e01740cb8225231a079402f88af00ba04dc0948951127625148d68b18832f07940cb80d981de001c02e80d90cc1065e071893f1852253c0ee805f115e029c0e581970c5e19140f28d0705c209444aa82db1292001c02e8625127a0f5449d82fb126e04dc4a8834f177e387429b85b30a0d0796071893f1852253c0ee80a70396341c003805d02fa39e407641dd88e211bc128895482fb24dc05380e3127e072c02f88af1a0e05f44aa8471068e309461b85f50006036c8ab417d9852253c02f88af02df0b8412840e380be22bc0b7894f18f605bc4a780e300e6017c457817d21ae066e172894882fb05bc4a7805f0fa222ba0b7c0e303ca2504053817d02de254c0b8805f115e001c1738949007a005c1468c8a82df05bc651894a82df038c0f28941033605bc053800703ba05f20efccb7127507760b8803d08ba3c2c00b84c505260a442c982050ae1066e02f81dd115d05be07181e5014e12140cd816e83bb0b6c4a4416f9282017c45782db129205bc0bec1bb127905be003894501ff08446ef40e381c603fc4a540e381c6253c02e8ca681ff038c4a7805d01fe18344a840ff800e01741d7816e81c7017c45787d1048238ba053c05f115e250c0718953089e0b3c4a780ff127e077c24380a681ff0b3c4a7894300ba123c07f833d12aa078c03a40ff928603fc0be894103a20b3c4a785df03ba310c3148199044a123c4a2800700ba01d40f08947044e389c49b41dd928a07744a1448f82fa25040e88945059e253c2ef8943089e03fc039833506b20d4c1ad8951129a25542478de9026e24da247c4cf0bfe1914316417d82fa250a167c94301c60b3a231c32306fd113e0718e4b059f38444a941dd9a2a31e20cac6850a0d03fe071895301fe38444a7417d83ba07da084d1b7127503fe071895318fe255407f893f08e2252c234805f115e0b944a49063081d03fe02e81df20c601d2071c05f115e038c23480ff127e1b5c64581df00be22bc053819481ff038c02e846d08de25544a581e31961038e07189550946017c02e810902fa24fc24d80ff193601d44a082cf03c231044a3862900be22bc17389491e2a45dc70c895082fb113c0be894a81cb03bc072444f80be22bc0ef805d1952462214acc05034505f602f905482df46748da410980be22bc07f8c8b00be471445740ff80be22bc17091d71295038e02f88af00ba05bc0f1894f00ea0d6c63d405f80be038c4a5405f81fe017c706895481ff0a544a0805f12aa2f5c4a18493127e123c234817d012e253c084893b000e03fc49b8945089e2d9c49e444f805e05cc00b821105310a5602f895517ae250c249893f039611a40be8d07021224ec07f893702520a54753417d80be25541ad805d00ea042449d805f12aa07bc4a38bd702f9017e341895300be11ac4a5846d127e11a4227806b2316068a227c68312a6017c234846b129611b449f804b1bb22972196c1cf1885017e72f805f2326252a02fc05f0a72250c084893b06b225441a6894f08360cb421687da865b0d4c4a6834d129e01b4341895319963594227832d1c02118c3db453980be0d4c4a6810912760d644a8812d069a253c20d868312a614e42ef833500da073c2eb8d651c01017e02e805f127e17044a18095192d170602f893f2316042449d86a50bd1017e084893b0b82254449c894702fa17044a88939128e16d4084893b025a0d2402f805d012a326c4a08c411d4e18bc2ef8645129e43b426791a1129924e61a4868312a6042449d805d22f2250c0f091ae8b831a0c4a9805f021224ec02e85c100c604ac093894712722dbc5ed45c18d06254c084893b0b82250c683827d128e45dc8ba45c180ba025464d91af128207844a38c410c4e197404a800700ba097449c812307960f5c4a683430b82323207fc1091276001c13e8947128a03fc62f46838d062554071894b1dba003c8c840e381c6464c4a74683a32e250c34180e31766253a341c0e3129e0cf48cb894317961a0c4a84bcb81c6253c2ef833d179624dc8cb89432216042449d8129128a14f420d85d7222e038c4a78e01021e39ba610c4871bb20b4a5dcc35717712f2e003805d1796039a5d9c94b0a7a073c084893b06722ecc49f917d08e224f4738862f0c8a141413e81bb0996251c611894097670b744a98109127609f44a389450466264e2d5810f04b503ee0968137127603ec49b40a7814e1f461748952814f375c05346d780ba1b5c64b46f78dee470411289431a0e001c02e8945046e08e41178937233e333c61546f781ea467236bcf11013a253c06ec945047208bc06e4619846609ca2fccbb31291122621c846484a317e404b88af0912250c4a98549128a14c430c893f039624ec683800700ba0944234847f129616ac26482db1292117449e816d032630bc2f08c8901de03d4330c0e7126d09464a9854904a2251230cc06b090235b40d345f992a625142a48351000e01742d58381098e109423f89511296) (ReplayFast.packedGroup 6 0xd4402e4473886212a42394899871a3e0c673489585720afc01b832e89ff13fc44a8501113113fe27e84ff1125227644b889d09f6226a47ec8fd121123b61a88d50915f04b40958ea49113356c1ee487f8a3a35ca430c5970496450c12747d1887e110c0d947b389c2136c0f485328e471c8c2ac472788561b2a37bc03b11d91896312895b12b91b5e25f84608d87093412781eb05291a9e5348a0101ea23da352c16311a51a0e044856b10fd106613490e31b3e1b7436484190ca2412a330cf790aa119161348c668c5f0fac7d84563886216242b1462d87c636fa314c48121d5100e2ca84030a4e17120cbc355032d189e08d8121028e0f622f4c961145517062e085e90f6d1896028895b13fa070c501461980a206f44bb460f801a004406a460d83d6346a2ffc06b1a8d17e60088015104a369c15f45e985461eca2efc03b1a15170615387b28a7316542e4451f99aa1722288c1491be114161a08df689cb072c60e44d7827e37840b244d389461184255449f89a6190412f448f840a12166ee900c88eb00cc02b444f85320b42209c88907761c9a207c39507262e8a1eac36706c220c21cdd07f11110cee25684b30fc50cb625487e4862700540d881b703d214b217cc3051a4d0b3e22380888553241458382e516010096012807b1be6045a128c1070da10916008800b03150906205814d1811084614e831283cb14342e341df8a22345a0eec2a91d9907662b58189056e11920ebc2b3075907461028255019a088a0e6cb1f15e2097452c41c58af61f5a0cdc333065e065e1478314832713bc7f4419183da3dda003c007130225c40dd897c82fb28744eb80f3121d05e61fa886082df051c800416d8ace15bc126416ba046137208acf7d086a11d207dc06f0345038e1f384e905e6361456140dd83a23a9a06cc4e51e5d02e627c90ce814f09945ca409f870e0aa41f6839a81130c1427040658d760cc2031c56d0aca092a02fc4f109f610d40e2405d83de384a023c0870659001e0038ae503822ac2003c1c3037a2aaa002c0891a69000e1938d7880030004112805d127e065c49b8003008e0014636893d23a6473a002c05f115e001c0018005008d000602f88af000e000c0238001000b250c04f81cf000a25540b7894a8003017449f8003032e24dc0238001128e018c4a091d3127a05c412240638002251c02e893f02f22faa000c047013a253c02e893f032e24dc02f88af000e24ec07a800300ca01dc0ed800112aa32e4021405d80ba000c0e581f91285017602f88af000607644aa8c9d129e072c4a1854b0fa1001e0238099128600148c7894a800b000c0e68947039225040e78955039624fc7078b828007011c0018005213637ea002c00300be0014023809f000e25340539172800f065c49b805f06860d040034005800a000c0318197126e011c03b806b00be22bc02e809d013235c44a7893b12aa0cec05c80f512a224fc66f849f128d00160018063032e24dc023807700be22bc11280d9127e0014001822501b224fc06e835f008e017c84d809e81bb065c49b804700be22bc4a78dfb013a24ec353894281b3011c02f88af0172253c6fd809d0dee24ea05cc0a712960cec19e895112aa124c68240a7832e24dc023805f06720d1c1a2894f1bf6001e4aa80b912a1000e001893f01ba011c035805d0c322512001c05d000624f40b6804700d603740038cdd0bc1001e001893d00be22bc00f8197126e011c03b806d014e010a001c003000e18a4023807701b2310a003c047032e24dc02f88af000603d449d8dfb05ca252401e800701b60642003c05f115e0b944a4800702d6005c16f828d1295000e0018047032e24dc094893b1bf604dc4a8805f115e0b944a491851e2a252a001c04700ee01b402f88af18863074314800303260b2c6a640dd808e01dc02f88af032e24dc4a38135188630e42fa85e101ba01b4071894901f624fc1138c37022a11a416f840f129503ee06e805f115e03ec00f893d02e2011c084c06b034103ee06e8197126e251c09a805f115e011c03b85f50bc2038c4a4800700ba30748db893b01f637ea071c05f115e0084023807700be22bc003805d05ca010c6fd810881bb251c07180dd127d03ee02f88af008e01b407d40dd844a065c49b8135008e01dc6218c3901ba04560cb8937008e017c457800700ba37ec49d86c3235103ee8c7894b05d2135a072c1711bbd037602f80dd115d038e0cb8937128e04d4023807700be22bc24f8197126e011c036805f115e029e07a893b1bf60b944a48ced18f5011e0be894b008e029c1ac80fb12a1029e08a894f02fa252c02f860f115d011e08a894f00be22bc0cd817d12960a34023817d1296029c071893f1a0e0b4423480e51d16251a08ac04702fa252c05380e3127e072c02f88af1a0e01741a6811504a201d40f4894103ae3a9c23482e70bf1075e08a817d12960d3402e807503de077a08ac17d129607940ee894d12aa05f44a5834d00ba08440ef8ded1282133c071893f008e029c0e580071882189c317865d0c8a141429b837f062e0be41e5811503ad08460be894b069a011c05380e3127e072c683805d04223a9c072851e842305f44a581e588d24472072c047014e038c49f81cb00be22bc683800700ba309461b8003044a089c60e80e5126d077e4a3834d00ba)) (q (ReplayFast.packedGroup 6 0x664234906303ee078c16a8b4118b22cba438c13f03c22dbc13982050b2e093a435c0ef17ba05f2434c9d7131a008c3048a1d00fa21c40b98b9d17be2fac0f48acf00de071c58d8b41026a089c4358a5510d2028c6728c3090d718244eb8a1d0146047c4348c3506860d24435487190e22632435cb3d07ae2cda434c0ef18ba05f2304c9d7143a028c4548a7f01e204a4435898d004601ec05f86010c0a18242f786210d52014c8968159044a0fac43688691636192478c8871837a2bba436cab90446070c0e08207160e41b4577486b94fe219c6da886b00d601a40478273160e09f458d486b90ce088c2b6856f14fe311c08889d7143a03c402a805903ae00dc59384650dea0a9c3784867806a219c02a4869814602fc300827d0c122c1c6b18c6d159d219e0468a7f13ae022c48780f7003a023c5838869143a35bc52a80a510cd21a6046808b14fe275c051890f01ee00740478b0710cf02fc30385e718a1010e00e808101ee010a432c1c91885218e04e838089ff13fc44e485f86e61564197808f10970cbc769832a907713d427b884085d72f8c86482ea907312a4218911a906f165c1ff85c8906b2afc2504833841a32b2417c4c71b0d1ac62ba86b090332e5c87b480b812630f2325c2690c9513360ea84cd1cc1202613c81e11ebd192e140864b18d514862908d728b6b05b40f585b48dbf00f436f47d780f234ba3e7c0bb1dc11cae13382608dc709a481d46dd937242dc4fd46b38ada1b0a344cb1b15fe14f459046799ad22fcc08d4677999a39bc87d83328cb30dcc2ac45bb93a229e40788a1489fb43fc8b144cf9cb20f62209c2690db90f560a28d68876310e42308dc51b910e6e134881885db15a42b790ae838b02cc8e840cf840e2f3c7e0856d09b6033c0e280c907760ee4077856f05da0da60eb902c85db0b141768369058a15fc1c583f11b490da61c583f106d2211444d862f0b0a1a221b4c3f106d2212c1b082f31f8d0da61c58585076219ec37382690b750bb65e782cd06b2366416282ed110a0e6c20988390b0a0da2176c2c505da221c1fb857b07163692176c2d11f822e942b98201058a15fc1c583d510760fdc1d886770cf61acc36384331e7620d4176883687ab15fc2b78399058a0da41fb83ad0542459c81682b70e550da61c58679158509ee1f8836101c5071606787cf059a03245e783591b320b447e08ba507760ee43eb81c510ce35cc6cc856f10c609ec1768865096e3f4a176c4b90aa109ee42f8fab22cd07161dc83bb179e2e947e082d1059a0d646cc80c90f9e1f5c03683d5224e13f40e28b7d181a0b8c1748b6b1aca24d20e2cbcf059a0d646cc83b907762e947e080c90f9e0b443eb80ef07aa449c27e81c5066a01c403680730ade0e64162827b17ce0eb40eb82a12052005c61281b31bca028405989eb099e3a942cf81db0d8a195c17582ed06d219644f6826d1869196662186050cb209744e34659803a0302267c4b5101209b4371427b9b32449c064856d0ad20e6407781b3099e379432c827b00b2202c4be8131105e3a9411e84a31f8509ee6cc9127099e379432c839901de09ec417897d00b2202a417c131024e289c07e8a8a899f278c4e384cf13c1202e4cb8999099e25ea32cca4d14be2984267c4cf06c220ba27ecd9900e615bc43984fd0cb2075c419836110da2dd232cc87300e640a461281b3101609b45aa84cf15e913f62b78b7d06c220cc0eb9029184a202c1368b5a87ab2f3c16683591b323f045d28c2907aa21cc43b836709fa2df21eacbcf059a0d646cc80731f822e942b782c5038a0f545f383ad05421964438916710d5196625b83670cb10f566cc83d516ea2df4434886d899e06cc57d48699f76301c43847d78ade0b1443d88690afe1f5c43c84b706ce30aa3ebc56d0ad215bc8938875075a0a848b3886d1ed612e415b84990aaa40a463647cf859a2f3c1ac8d991f820ee42b48bdb0b9a1f3c1fa87d698573eac32c4c298ada136a5edc0c91f822f3c2b684db179e0b341ac8d9907760ee42b780cf184a0eb415082b717b530960388073205209ea067c2cd06b20b447e08e5281930324067801697b7327c5ed83f510da459c43d4bdb90be0e6c8b388628d23037c3484971824e25c22a1c4f10a8524de04d8936865b12b41964bd7829a46925e8c5851f290a0e1f28282924f0b74493430186024592561c3e715852aae2b58aaa91db0cfc7434511813a23b2121c2430a212f2e0178caa976702746a246b5827a1ad217dc13d05f52e0e21f913496df078480c4b678aee3d3a2e9c5770ba51a56106903889cf139c34a454589e2151259dc57f1f212c662c88f2a801303c40044ab1866a2cea555c39320ed115627984549507139c5e8420b84163eda52ec4b51eb528ae14691d893fb2f3c699832e930302346bc497d9cd2185c75c416f87ae05ba4b8c07b02b1118e1a5846292d305146f641b983d213640dc45b58ace3c0a09cc1390b6a25a24aece85165d256e2b2856d089d25560f581a692a70fd46e6495184ce25022a0c65b06ce1a1c2a08fdf083d253e1fa826d189d253627a85a09297101c69d49498b223cd473d8e9f03da305a4a3c53d150525161f48f32928706740c14941840608aa49fc5771b4124f62c2826918ee39f42dd46758cea167a49dc5731e4524e627886b6926f) (ReplayFast.packedGroup 6 0x130c46349cf8a4a06c202dc05b165600cc1d649c9860a362c1ee49c7898e11824e1c4c71b8926e61ff856b0aca0f6426a81dc933333042b8499782ba42620eec3ff0b89027e0ee8f45013d265622290de817306ac05c45dd8a3a394a211c5dd084526468dd80e689df13bc6fe4983835e2a0a218c2a708623cb47a28f0892fb15bc1d6497b84ce41e45c24975a1fa288a467c8cf05b627da4b0cab7154a11c455e49318fce12a43f7449d90ea24c485e8b7084f71f7c3fa87d504f61eea24bc56d0ad215bc24e8ff9092d24b626d84e103d2444a493c1e705d921d67798927125920c64688cd91e3d20a61588eb68bd30bcc78944d1887a05c423042c39c9a0b0c26845d7829a394c13a43fb80c236d21fcc77b07ee1e3a11ec23d096a3bbc3f2423d9dee1fe2097c03100960a34084c06d059901860178171009601ac0368c1100c230842468ced047901860b8802f0212012c0358c1100c21204245812f005e012c1028599110e316c46d85711716025c0368c47206a44f411e819b1a7908f6017811c825f00bc0b8804b00c204240358c11091608142cc88870902472408ec45f0315018662d8107047a311c62d8061021e2622030c3f9047a0474030802f009601ac6088c5b02e2042443a847b0b3203bc11280771016175c4da8a9b01460cf461a812f026a04dc5228a8707f62a5a2ebc3f9047a04740178c4702e2042462d8ccb009601ac60888751d260184077822500ee175c4e481bd173a270a2ebc129014635d461a833d12c10fe611e802f0096025c6658c47161e26440de8b9d15ed08f601781710212316c12a802f009601ac6088171021221d462380971d2608f44c6802f009601ac6088c5b02e2042443a880b00ee025c112859908f60184749811d047a041c07783f9136e2a840518347186a04bc09b897b148e0fec54e43f998b603bc0b8802f02120894025809700ee332c09483f91626272c1a38a3487f3316c0778171005e0424112804b012e01dc1fc8347037a2e7457e43f9825230d405189d6847b05c4017810918b6202c025807700d63044030811d067221d423d859901de089416b8107021e08f44d980a3186a04bc09a813714862a141fd8a90847b0ce40948c350146274a08ec02f009601ac6088171021221d404b8ccb12ea047411e8a0f0316117416b8a0c847b00bc025806b182205c4084887512ea047404b818b08ba08f451e82d7146108f6017804b18b6043c08e8097143a25d41a3802f009601ac6088c5b02e2042408e853d11b600bc025806b182205c40848875031611747d484bb00c225d408e847b0b32025c03b806d188e08f489d8887070a2e2c1df84170666415c2f48849105220c42eb857f05ae3b241fc8e3a92eb316c08e810f143104760808c5a80c301845ce8c5b020225f2030c02f02e2012c0358c1118b6042443a847b0b3208144438bcb08ba12ec077809700d2332c4058c4701ae236c89d8b8b023a265403081d5039e292c4ba8ae314d62b846438cf480c301840778c47020e0efc20b81f313062c4c53b8b0d139e0c7c4bf499582e22faa4becccb12fa28240e48a1292fb332c0ed81d5039e280c8908ade92f704a409a8a8892c70f4c1aa905692c32d9418f8994928f1e941fb8782926b15d42bb885291df2e2c1d648db8b322272454d0231ccd22761028c3e910f15c4442c3950726005a43dc94714e10a6e14d8ddc8f9f15ac3e745e992c217a44b1831f146d21e62e3841490ef1d6c3b38efb16cd21d67788caa90e707d43fc486383fa01cc4314871887221b629087b290d701c4186486987d61cea433c3790aad2036034806b07fe350c2e546aba1a642240214621a04a24ca309c8ef121118465ce8c230495182e1ab90be8c1301ac0398dd08c0f0b2c40645d580d201c41c045d1971a2e4c7a541e39e7a360c06c41098212012a0cccb4521b22b4a0bec1e722b904c63bb83ed0ecd019e3188000804f275c454817d1ade295405280271b6a219c4c68023033202fc30086050c0e184c2f7862100ce099478c8aef037a2c1c0f08d1f03ee29fc03b812702b244b475d83eb0c91019e58d813104ba39a457783cb1c162f7c0f48b0700de01cc0e38b411cce01f4033841506922cf20ccc0ef033229fc07b8c5b121d066609e85ff02be2f7c04c8aef037a2c1a013c17d1ade29544eb80270022004c059822310ce26340cc80ef19b203bc6b78a551636097457786e317be07a446885ca8333078c5838e0b03322bbc0a4825d1635078e0528023017e18142f786010c2601f402981bd062e2bbc5ef8beb03d22c6c5a081311cca0d241a18e69167a2cdc1e590de804f05f407480ef02fa35bc52a8027044603b4037814917be2c6c12e8aee8333382c577825d1bce2c6a013c9d702fa35bc52a80a5042a081c55c8027017e181c2f3886d131a311c48786ab160e41b4577825d163605246f3417d83c62c1c0cc8609143a32f46238ab9044636d4487817d0ad2174458d813f04ea135c213851e8ba3020c75f8acf173a06ec57741e38332182450e89d7189a088c6da8207188e41b40be8aef1c122c6c69f8c71159d06664c681991572088c10381e3160e41b40e08aee83c726340cc81c3157106664eb898d0046182450e80a310d22c1c705809911b62bbc567886b10e22c6c1138d630c1618442e885d5050a))) (q (q (ReplayFast.packedGroup 6 0x1e1a65ccb2916660b5c59f4b738ace20d2499cb6916e60b6c4994cb796a2247c16d8b4a97bb15bc1098bdc904708a44119014924715bc491885497ff01c45ff478f8b2a1e3a644c26b163d1e3e7708bf28f0b1e141f1878e98db1d2c1f2874c97bb0aac1b44b718d92194436285db03ea38e42a14369840e2cf41b4441d970e1074760477f87fe378c84c47638efe0f9c3b1499b8b2a221a43bc015052e2e3a40ec013061d1d7e1f1875e8ee71dcc1f687628f173bec5ee88768eeb2dc43ba43e98eea0fa43c5480384d220722aec55d1b1d1ffe4cd876e8abb15742c0857d10061ffc7d2881082f30fdc0bc47698ef20fb43b44b2f9f261d2a434c8690e69266e1f6876082730d2409c481389d613d440945178a2e126a3c8c4eb0f2124a63a583ed0e91249664487368fd731b44cd87c0845312bc11480a70fd627ac3d544cf8aca133a3c0c39117451d963b283e70f01248e1ff83d50b9122de45b892512460b8c49447ada062243c1708b2e8efb1df41f38760845308a405384b70f5a27ac3f94b7187da1d92114c0a704523dac7d490a509462dc427c857f0b461af45c885b90e8d31b61f4873a8b7309a42dc4b718aa631b42a88d33093527ae0d78bf88453167411e89eb16e211a405384b504521ea2658cb8b0ae2116c4774ca98afe363c653c4f709d61d8a652c45b1725133e2b583ff099e0772651c2ad08bd3286138917e993f148c1864c9da036035264dc19d0495325e21b8e7b051a3f0a4f6c4a30aa227b42a94c8d84de146c7334c79855e31e2645c2b108bd029e25b80a70e8532261f68734988710ec62141fb80d207ea031c5650ada15ac36180a901ce01bc0a48062990f12dc25787ec98ff09541068ba298f310dc15b8b66988329ac2164bcba01e10b2247c4010859029e053848f18f2128c84785991f523dac21b803d179508c61188d3c891f029c620848f18f131ee10d908c891f3ea47b5803d18f6004c148848e98f73ea47b5803d086e16642518fc318f640a40ce8f870cb2217c443850b0a2a313452d416b9c4a05aa426c63d0cb60e8c4264063887a068c0314c7b88be344c2304c41988231e6257873e98e306240e84c5f8946366c6ef845e98bb408c7bd4c5998b639bc2334c518946313e23382ad1b4d310e21e8b3c9053062423340c9a11e0ac4414845f087a03221bbc37706de01d2620c59d014e3ea47b5803d086e166425183bf211e2f2e5e58fc2987f01b4038816494bf165c1388a5e986f0e1c7d24c31854613dc7154c2f9f0e0dcc7b1885e814f029c52e4c2b802a003c0c54c29802a06c2612ce25088e13720c0c18109bd301e0888d6507592ffe6de91011dcd2ff61c68ee497e72e2c2b84bdd87ce1daa5edc0691fed2f2e0ce8b6697270e942b84b7d8a1615425bac38d0ae12d9e5c59042935b043407e824e8c63000431889ac968309141cb4b2187260e541878d5d07b92aa60078e06814f16645a08573094608140538aa916ce03448b78245113240145e58b71172613e428b850b1d1e1b845908491195603941c780351eae20f432d84b51dc52d9e053859d078d2c8612a82050b32092c127814904f12aa605384998b3a0efa053c0a707de2d045ba8bda814f2d0472a8b71014e13e459040a7814e0ee42518b410b3212640cf8aa916ce34dc2a94b3d81a62cf2053c59d078a2f6c5a085170a2a13e412a8e5516e208142cc8b7d014e09325bec0e101fa2df25edcb4117971664251849909463dea5ddc14707bd2e4e5b884b507ea1f625bec07506f210b224cc49b093211045d2855096eb13e42898ec716e312d43f44b6f912a44a25b5c659011e0bf2554c37115512d9e251807506f215546a4842c96cb42b43b54b5b829a01d25aac15d00b92d062ce823c967b032c00b4b3787ca1df2106c20d21252c960ce9082964309a45ca4b13910a123a587c0a9049d2c368b1840c95fb2e0c5ce914695f7457c3c34af78156035257ac0f11f9509861368b9118ae09845ff4aef81b64312130c3ef15de098231cc0db07ee18e2577c1131dcd2b8e8799074845309b4101857b0ba22e3479486bf0d7a1b246e9812d0c7e18d43288349225608a463b808701b929165228d72836f387c0db4ae18aea38b224fc267093d2b7e0a28ee69587103428f4abd86b22afa4cac1e5132a171255cd11f0b8d2a862ca8ee10ae12a76068916e95373c5c8b14a97a20a10b2548c42d220a147a545c5711ffe0e941954a8580d62eea541c48108ee44fa53bc5cb027e350a535c06d00e2057a0c7c18f02c929865308a6b06360c644c34a6b964a0c7c4c54a61931a2cdc18e8b2694bf10142e44a5584de429a526c26702ae25065fe894087070f8c1c148358ad615bc41a4a4b87fe36b2516c3ff10aa28b41ee42f98a1a0c1417c8e8d03021594523c1e703c929165e784a09487143465985c50ace15942cb83db03fe432a51ecd9703b928de28683ff03ba26e465985670b2e432c0ff885494630c141ee449f886606bc24f4a27840a2afa511c1732195284e2b4856d040e07945f590ca941b06cc5f681e70b8d282621f9094940700dc65d49fb8b0216824cac99503ce06044b19108932b349c4ca90ca93ef14342a890cd1c46136c68c856503c927b62cb8e671a3217124f5c4a32009278e0088ffc92c7159c82b89631a5927860a4851e93af) (ReplayFast.packedGroup 6 0x16044e4c2670bb1206e1ff8a4b1392333a408c57d0b0220442be85811e6e206a730c3ef1b31203e134880e8d0706ac08986829cbf055c3c64e4da056219a6f6c4a90db9060e21c81831bd9388e0fa8c769aa304c4711485b90b63aa44024b599aa21da25a5c3ab1ac5247e48f8b4b05ca2d62725c35d0829189631280f3116538ee88886fe9c1f15ac2b3883509420d64535834d0859233621f84a1087e11fc522414f8856053c1b6481f903e1cc236ec6dd1c1e23324edc91f151a03dc4ed44fd969213f265bce0d223a15425a3cb47196d38e683985529107371c0c08015110538be08c80ba9c57377c1114cd799ae332c7154b479c5e245c1708b469c5f0b9c16c89189c570de42ac4e1b82320f6a6f8c3bd076e358a6d2cd05223a310662082d299ab0adc66a4197851e3f240cb8c41062935ae21588fc9a0f16845fc8c6c8a4310fc2908bdf09c1098613086bc97ff0ad46834b5d86660cc42ea809718752d4e61f8f3890831c7c4204b498cfe43bc5ff8f1695cf03b40884ad7837a2b9a4fac2e705d22d22467c8e31b4a29ea422c8cf13e920064008ea9108924865ae8b5305c22482236c1af10b511ae236846b15ad31166228df1168e0b8c5a64c4596a2386c5ac4bd3888a0c0e1898302901f099c407492f80d601b42994883888a2a7a0bcc179110524ae49782e91ad624aa5a7c82b16510a7e185829e923b247c5ac82df16a1210648e8b4f05be2d5a415c82b1082214a413cc450eed1a362ba86b71ec22f4c34682a7104d201e13488069c4f159454f4e2390b630dc4224e1f89c207a426d484185460a9c420482b854a0a9c4154e1d8912417449648a182c615d43c388a09c370b5c5a54df185ba0b645a4481f81b6207a6a8c26b1251272e243890e8623272c21683111aa1272e88e89ca9b4b0b6c53e4bfd900612a41cd418185aa39b46e3807303012a7e81784da941f29cc29f8a88927f0e1c49f4a078a46172a4e5cfed053d27161858bfc86070c0c27049b59fb60f6a437c913150203d4510483f89e213d427b883e82f305e41f8886e910705e444147bf89e213d4448472989e213d439446138c2628521f9c7c107e61efa4d9c45d098926a66f88912844f287458d8227159d269646e849c934738540134965a11e2e8a46ec3ab215523566c187f4919300f46d248c5953e0b7c54c46dd8dba03dc07a89a88e3b231438e82db05ca2d32462cb49122e0b7c5a347258e4a2372078c8d511923acc07888c49207240c0798001139606f44e2490392ca281c0de8a0e919303cc48189a2918b231446449a393660b6c4da490381ee03d44d182db134923d647a89070376240a70cc32b1b8e127270bc013057d385670a836106ce1ee270ac7dd1c270d8c3da4063886e018a6d5c2a71b55384666d80ba9c1f42dc46e4e09882a10b2571c50b224e2b8c56e4d13830e11746894e078a162822700c43d08c928ee215849c8e4b28ec1728a2e8e3b246416b891a8e331c7439283630e31378686e830c946743cc31490ce91af378447b48d591aa28cc46b4dfb9f82155246bceb111ad37de01e82bc8e3b0d841b3871c9beb37d4236846f166937d6565846b15a937ce59f8b29063e263a6f8ce97142d37b6244905d1a0537a66ec8ee9198233948374de59dd23762277c6fb0dfa1bbc1b184ee9bc32b2c16f8ace9bbb2f3c23f8dae83d307a40d84dd9998213726ebc03b1939374e2df859a9b9b00ec15f4dbf8fb61f146d587f09aef44746bb8ba49b5311746d24b01954a25cc0e08ac0920b2c0c58082db1209369e58e8a1f044e2b426d2d009057d3686009800f01a9365e14c80169aef120c14c48b7a1b60a3c0c382be893b22dc24e4a3385ca0b6c5194d4d85961fba4aecd4d12ba0ba4171890a92bb244c1728b288f5b1eb46cb490f92ba35dc74a890e9b2f244c59f82df1665362e6828e0d1f09336666c8d8591a217226c1c7bb05e61f52622c3e50f0513ee27d8c449aef3a0c16b890a98a701cc6294d71966a2b542378b449adb18f41f88da89ac700ec37b801301a93546682829e9a9b2cfc48782e7164d157e2bb86b90d260a9c228855f1c5535268948315179a29ac7c54be797ce45a23bdc3eb07ce1dea5f3c2b120b23d5c01a805500da024418a8be696cb2d943ad4d4794be165c1ff81dd11120d5c1878a2d1a8b004c08d4d3f8e720f9439b4d3b8b2e077259bcb370edd265e52f840314aa0db44cb80748e931d241f3874c92fb25f41114d3584ce06fc5c2478181a21e021b2c365170d06fe0df827e89cb167c36084e49a5f311c47b41e3835e078a5b2c4e916c91e2e2d7878a933710dc4cd4d2d8ada08241038465055a0ad400b41ff83fe172a5f6c56917da249c2e34d198562345e0c38d13831223ba687c3ff1ca51e061588a5d05561e041d64b6b96d62f22683c2ad205933962808ba3189d27ae3a089eb0e65337611083ac99ab0abc8164ccf8ace172242bc2691c29209e42b8839104d1b463688c4385b6244a52ecdb3188645a23afc75f0eb90da62b78368926329744984ca386aa4502491c569124524d61b983328a0310ec651423f8ae624d20e2c23f03890aae1c782aa89cb15d435b40838106139208ac5010229252625d89488ac715d42b1461983e218622fcc00d0bf1331604391aa800b04b4002468187ce1a023c3c6f502ae)) (q (ReplayFast.packedGroup 6 0x40e0ff882f13d63ecc7de87a1020611b42bb86cf0d3a1e643cf8d831c8d040e85882b7098e11842b585651b3621ac08180ba8617079c50341ff83fe131c230856b0aca21ac08180bb189d07fe41789eb077211b42bb88271f7a16c436a86430ce62bac400414f829e096c111830b03fd18d61228de486170f1c1ff830b048a18d41b98f8b0efe20766ae88928c6b28dc61183c486170ffc20783d9061634641e2430b946e20741e28f1706e242620ffc25b0446053c0ff83c7048a03a41ff863510360c2a31ac24501d21c5411f883f095613043ba8a21026218d440f4715a01636f20ffc1ff078d182e1828dc883ff096c111814f081e0ffc42a8dd503fe0c2e4f5871512a2426487d88d283ff096c111814f081e21546ea83ff07b210e46d6830b0ae207fc1e28dd31e1636f4737845d0c161c443d782670c2507fe0ff90ce8c17321c3058dd315e227645108ad3122623e458f414f829e0f1a253c50d060e0914615886f094e2bec00684c51bd1129e2ab8c4d1c160ccc01e8dd8860f14340c38439219e129c1838a4a93533324199486f925227242b28a22909f4164615414f829e096c1118c2b20b20f120a7c14f0e5327ac3a245bf90e62c220a7c14f0789129e4e4844795f6432c4d08bde829f096c111814f0ad6159421c8447075a0914715414f84b6088c0a785bf03160914017803d01d20eb42b3844f1262131466d8beb1352432c39486f5094e1bf22dfc25b044606245d188ef1716344c158857112b22a5c6569090829f096c111800d002205cc0c380e90242213c86584e109ba12ac2608dc70a4a01340a785710b7e09cc09f886f0dd516fe2e483a5084a38620a7c25b0b7e16f40a787ac8abf12cc2af49979c36147a42ecd3b132e14746a34817887e14746848f43052e0e5a402c4f10d5919061b6832e88db201442e846d2079036640b864101b1291e2cb8ca08d73217c35bcbcd062a3e2c039851914ed1a4e8b086b6894b1ae434984a4935f31bc232478d847e1efc35bc6b70cde1ddc1ce878c894b1e8425287991b9e1e4a445c8271115216e06380cd07fe04146cd842d08ca0c8c6c68ee4874302f441382a10e960e8435b85b10cde190c1d1885a87430a843d0874b017a0e823a5c5770eed0e8641386b70b621ab4337864309f2433c0d5901f07160e845c2874a8da32ccc59486d1197123863988a4711c125465358d7c8c6b37fc36789af0c6a25426bec5ff0a5e29da6afc1ef0c9d34d6854852e99c33dbc2b8417d8aca159c0be864e993f152448748399bc22a7a2b1c82b02621e4c2b18387074219c4335869318ae200441c87989643366c23248e18a1a23840f2476587fe1d941ed856710b12246098888b895610c206cc88f1122222c06c81af111d2bae7f0885a902f2bac40b44fd871a13f46de4aeb9d52223a14fc29f002d2a461b38e1288631e643bb879308621e82222c56b088a0af41d649f789c2136c2928bde90b30ffc42c49a795d61b3a496c92d09ba25f42918e6a90b3336c548484f9bb2327c2704563900a213c42c885310b60e2c10186430ac526564d38e80903b0ffc5358b21145a0f6440e8d5c92b327dc49489950aca432a3abc757149a1e32458c001116203cc4ac4cdb884e378a252c799094a1e4a4a8c9510ead308e6de83ff1845224e2b38854886715d47e285b10d72190c3498801223620e4219889298472d246cc4ab99eba10b2398cb9f1846171a397c27315711c56398871522da1cba54bc8d101d604f454b4cad823e04ec0a38a9697d706c45f5806f00e6149443c85cc96cb336c6c2486b823e05140a385c883ff07fc1ed41e797d6079c139801510d526be1338714909313dc2788848860f0c1c29184da91c3346c2e248c1918226bc47080f313e11dce7ab80330d760154195806d1e911b062b985a10b3e1dcc77d86c116c92fe65fc874a9377019c4dd4c6f8db23b0a636c56f0ad224b41478923061a4434038851e940f0c348868a069737297c6c94b8d80aa023c7264b7186e6165c6468a5f11f6342c19580751cba057484c8314966f0d5c444429f910a0a7a3b0c2a3054e1d82181ccc10606005a597c1050859193e327908707b5272628689c91252155c2b2906d21952bee286837306de292c865856503ca33842e24a4b97be2fac03789cf881a32ca4e4c929174e389a4e2c9c5167925ee66089390ae200545e249399982005c72e84db139e13823cec597171623bc6ef80df195a0934138811e8f2f1af45c887970d7a2e443ce4811902216923cecf270e7d1e5e3d1879d10ae1e5a408cc6f16e21a8a3ffc83714be0ffc69d826f1afa22223bac5730ea616bc40885a30d921b0432884f5037e24e440a41bf97f2099c0df475393d6157440d8753166e31b41338b8d0d7e1b2431f865104fe07d44bd8b9b0f2d1d4e4088d8e8abb20fc2ae87750ffd1d463b688110b46363c35f86c90c7e393c3288d350ea51cae2bf83e98ae6168c35f86c90c7e19441f4876d0cb6393c69a875087d318fc4f5857307d2196c72787530d071cac3418b8487d32cbc57d8a4b07d11d263a48ee2932b1434866855120da00545d347659b62357c88290988e931d944e487488ea713c440a44a78afe129c37d89c90dd9129e2bf85a30d7a18d425389510eaa1d4c5b88d0d0ace3eaa494c50d13291dd63ba89291497) (ReplayFast.packedGroup 6 0x3dc46c784f109ee1ee20a7c14f01b20efa0a7c14f01b2017c06881ff0442297440041ff8fa627ac0c1c7570df9053e06c805f017a040c0a784ab047e060c39587bf0d25060e11f876d107e4054349414f8206036402f80bd0306033406381ff029e27ac7de8282829f2f4c4bd8ba3029d07fe08180d900be02f40ff884905071d2c34941ff80be060c06380cd020627ac21c897b029e270c4fb4183820603641e1414f898e370a081c05f01b203441e340d98206036402f814f07fe060c51b89eb03fe0f1459783731262131415c8b4e83ff0ee41d58da512621314368418380be053c3a98764829f060c02f814f01a2040c05e84c503fe0dcc7c3885f165e14342de8ffe83ff25644f5856283cf20fc255846c8307017c0a780d102060c220a7c3c50206017c0a784c5030619647c3885f20c634c42868a5a8307040c262893101b207e40c189eb0b7d060e02f814f17a60b4408184c5126203645a586d0829f040c0a7830b0e51053e02f80d301960364081872919821ca425584c119ee053c6e389a517521b420a7c4ab0982138426d85251c1a06c467486d08207017c0a780cd01a2031c081822110b6060c0f38373165e366c17e89af1a6216f42ab41e7830627ac02f814f018e040c1108c5110b603447de83a11ea1060e02f8103029e088442d80c718a2034406680bd12f612246c38579054228cc263818306e613f40d58b2f05e20fbc30388270f960e8c141866b18ae407a0a7c05f0206088452e83c482071ca402f8439020628dc27e90cb03ce32cc88682210911040e02f8221105d036610e805f829e040c11180d903fe017c1b8862f048a14342538a430c6a102401780ed02222a146698bf70aad0dc611f818506e21cac3df916109490dc625588911ee20c1e41f901480bf091402f8307098a20041c68dbd22c60c8c2ac8c7d1a6e332c5fb8ae6860f1c543ee405f848a06141838371071a458c182805e86e310743a243078e2a061441f83070fce3e9c2ba84a4860f12ac13dc57f0b6107fe06c8103044607fc13d862f0a1a10e41838e8d0c1109ee0ff8103044606240c380d9029e1e0482c83711eea09ec1c68dbd1b321c8c652845d0d4616f42a88553013a301a13dc27b11dd0dc621c90cb11de06c422e850e83ff03640818223029e0dc43c0874513d6182c0ff43718206036417fc37b134503660818223029e0bfc1228c2b01b20dc41b983e90efe207484c43e986e61b3c35b83b916dd0dc60a7810304460bfc06c8c2b048a0dc41ff8a371eea36348b14371829e040c11182ff0e9203660c280d906e2206c02f437187720c263ba888a81b306141b883b9061227ac06c8131107e12ac3464309899e0ffc12289f7061221642b388551aba046c0348dd086e320fc25583b908da222a17fc1030446053c1b883b907d20dcc20383ff081e42641ed82ff02ba32f4792833308ba31f2203c187080e27ac3fa87ef0f5e1f2c21a858904063aa42bb838719c5101e21c844687d30fa451b872887d31ca41dc81870a1a10e44e490cf00263c642ae8cb300d601bc4d08c3d01da10a4088405f93d6017c3fc437182061d142638c8703f22c240dfc1f50e85040e08181bf06e20be4394437187d206fc0a7810306e2101c2d1cf710b461f9c3dd8c370f95168e7b8857f0b461afc727873c89fb143469384db0aca2382203c4fd148613142868407219a154404e837c87d306fc0a783e902051c8e6b783df07ba102488146a399a61c8a304c50d0872433c6d7855d061218221f4c37107d21e04345c2f90c5f27ac3fa916109d61a8a1f4c3710e8a27ac2bf83e88c1301ac1be89a08abb2f7c7b981b087d3290c10d83ef1b0e128c2cf86c70d161cd4317873a837f053c0818371037e0d963a283650afe0fa46de82a10e7a1cfc27a8d0c86cb1d14255857f0b3e1b142ed8364837f06fc39443658e6a1d0c1b2873a86e30ffc1dc855d146e27ac304837106e628b46ea880d223a0ae44158931098a2d8c5b483af145d20361b984cf07fe086c23084650a923f2451e4609821a42622aec6090aba1d4e40d87288abb12ac26081f907720ae42ae882b10e62c2a304c3ff037e1824263821b19ca11841ca8565132d18261ff8859021a159c84c860907b20d2c1bf852f101906fe10d882e8207040c0df875310031ca4262850d219a15448318d37013a34544e747dd8e521f4e28689290aca432c26d81e719660d5486f840d002a01bc0d84753820606fc3a4c7290d9f143418584c51f0d0c2e2628958837f06fc0a7810306161ca213dc9eb054209ea185c50d060e12248678daf051e0c2c3c083be837f040c0a781bf0e891a8e3fa87cb0f5e06bc2bb89a6837f27ac2bf850d219e06ac1dc81bf1f0e086c25184890542181e2cf86bf0c7a341c2d78be317f106fe2868daf219e10e40f38cb3221a3b2a081c745020606fc20ec4ab0afe27ac2d88bd3098207e40c087430afe167c36486510d8a176c27885a10d3a10740fa860716211a7613381f504fd16c641f87490b4106fe2bf814f020612ac1dc85b10d46167c2d086c90ca213d40df88148b6313c43a9446d8afe1e2c2d041ff93d610e44fb82f1190e15fc2cf86bf0cfa07fc3e98b810fb907fe2bf876d09e2168202fc7f50fde21cc02f41038436053c0ff882f13d63ef47d9810314ba11b41c38fe51ea1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d4499830b0ae61d0c39e873b0e7213b4316445380be03c48b7884f0b2e31fa224c5751f1d107633085528813116c1d6438f833a2cf211fc4250aad03c607883c4846708fc3a28229102103c61e3805f040a03c41d380d3019608cc7da878e846703c4065805f14be039c1d38597040a087436141af8a26395455e8f4282d3170c2ab410398562d02078c3c7035e08cc081838f01e20f14615840300be295452f856b02d2165c102838d074a45146a48c5b157e13241b6849c81e308cc1c78245185606bc081816900be03c41cb91471a8d03c6119805f14be0e3c2cb81030ad626440d78403030a08141c683a518b62afc2048e55084e2edc07886ea8813132411e8a3b0dba1bcc37783e708390e3e0818233071e0f141c88964871f08cc68983c4835f0f1c204823300be165c1028245071e20dc60981ae871f0e3c1198409048a30ac02f810308a60e5a1c7c44900be297c1198409048a30ac1c78597020615ac4c882051a8e0e5c1d28931089e316c51d84468893040c2048233185609142b5816900be11242298089072d1126081856b00be165c102844916ea0f12224c2330812040c2b58169219612ac02f8a5f048a30ac1c785971322258c1cb84e3074a39b462d8a3b0dba13bc219c1f50df50e3e1198103071e0f12204c1030466017c2cb856b14be26440c3821b0ad6081489f85b503450e3e02f8597040a0e4426284c7030e32340d181ae84670f1c0b4810300be10cc6da84a5078a100c52f856b0812165c1c7838d074a3f0c166823321d217240fc823d176e112424e44a58866017c0818db5078a017c1d28e9d1812144c1198e0e88670f1c081805f081210cc1e2845394be165c1d284c50cee3864212836d04de1722219c05f0b2e040c6da8169040a10cc64688fb1ff60f1420483a5098a24c422990fb13be1562229c49d06f23c040fb800688670f1402f8103081207e425584c10b2e05a410283a5089e10cc224cccd000d10ce0fc84ab0982127478080068787065c0fb89fe835f086c6a9410382060f120cbc0691fa1040e1e3810300be165c10283ad200e36d40cb8233180a399c2489022832f0a84737810300be08142cb857102d206bc0cb843f080633b424d84f90a2607e411e800711ea280c616910f118a03dc38589830e19065e02f8597040a1b64737810314be15c40b48931202e0f0c5f884490cf2039c674885504a6065c13786411406111a1e1c05f0b2e26e421983c303f110ce00388f5140630b488788c501ee1baa0d7c05f0b2e081436c82a114be128c262847d0992233452a84031fde394c69d8265179a2edc2ab81f103ee023c3208745035e1df42bf8b990e8106be41e917082070f1c02f82050b2e15c421c81af1a8e040c1e241af80be08142cb8571035e116c1f4c3ad078906be1e2805f040a10cc23385970ae210e422982b700be165c1028ddb08ce15c421d84390d72065c6da842f02d2366c1f484f9035e11b60538744835f06bc59d873e88a705a43a283c5045207e423381031656001a219c05f040a165c2b8845708b242c41e2441d8dfa1bd422986fa87d3171c4358e1082d3017c2cb8205173a10741f481690ad644fa20ec05f0b2e1cc21e9c5dd07a621fa1e1c50d1f0e24a20b4c05f07d205a41c683c314be34ec1ff84d9111105a602f83e9083a15ac5ce859717d600340088015072e0e940b483c700be10cc5c18a5f0a76013449884478dba1baa219c05f0b2e131428e8a4482d3017c2cb8163197629ac2158169084e0ccc16685dd1252131c51d441d80be165c2048173081e2faa204c56b08ca101e1d283c487d3165c88491130a4a399a1d0c37b09390dc66a8888e86d321243dd87cb0ff21f7c18585771c690d9606380cd002d0c2e3ea83f10fbd0c266e38e6d09bd0bfe61f8bc0850705d46a5427b8a4a148c03a41af91aa1fd40d78af883ff1e0c1f3876683cf0e1c1c5876a829f15b43e740d9886e33545ba405f8e8a27ac02f859501b2238456e40d980be14742ca8afd099236bc5e78a0880bf1ca40a780d900be081c2b6856914262f4c70f84ab060a0da45f584dd047e13e40f3876d0ea21efc35687a083cf017c0a78bd306d2036450987750e89053e02f8569029e079c0ff827b129618bc4f582090ade458c78b80d1030509ee0ff814f0fb907fe0a781e713d63e9c06c84ab08661e4a0f3c14f01b2017c50981e703fe0a0c13d8890850707fc41f84ab0afe09ec7b885a084f7081c4e282fe83ff084c1b241e7829e017c50980d9095609ec3a2414f8e52017c06c8a1303f21304255814f0b7e07fc06c805f1426248c0f341ff829e036402f8a13095613040fc8207124615a45f5856f0ada07fc10c825da272001a0ffc3ad125a213c6fb414f81b2017c509883f095613040fc8207124615a45f582090242096c1dc823f08da1e2c3d081f50c922b9412e8a4e81b3017c06c82151a59040e6dd8be681b3017c10a80d900be040c317856d19aa1192081ca13105d036606c821500bd036602f87290ada31b4244405f81b2053c08181ff0d16040c141805f017a03640a781ff061220ec3ef87bb0fce26f43e5430993d60be42d141ff8506040c06c805f017a07fc8b0878c83ff0a0c08180d90e5607fa141c103029e0364141862f05f21822141c74513d610e40ff830501123cfc70f41ff8afe) (ReplayFast.packedGroup 6 0x35c131811303560bfc12a916f134231ac18386bd0fd634fc5c88b2f1b72421c07c816c860f02f42ce80d718d61afc35e863d17220e8c3e68c03181e0fbc27c8b2f1d1a0fca17fc59d01a60f120d5c3230a9236ba089c2a101a6249413790b50e6d034e08990b101a6032c590411382260a0c10282fe822709bc1318c6b0d7a2e44089873f10ae1d02089c59d1b0e131c52e8d8704de098c1348c6b0d7e18fc6078ea509f20fbc86781ab060e044c77343079b5e0b042ab90631cd50bfe2cc843717250b062a48ba91b5d0a0e4f5843904c609bc63586bf0d7a18fc5c8857b13d616e427c84dd035644ac399426f8b3a035c3a3424389ea090a131c4a31b0e08a2121c4f70f6d08ce2bf87690f7a16820d7c50b087e154c2878f7916f9044e089826282d312c43fd411d8b822c52081c44f01e31b8c5a340d9887226ba06bc11d01e2017c2cb81af01b2040c078811d1caa017c646820504aa291c2cb83c30206047472a80f1214a06bc615805f040a0954122818507de144c2cb83b9072e339c066802f006a00f412189351f1a27b406b81690f061ddc3c984550ecd05a60f38168835f040c08e851301e2017c2cb820522de074406381af12962afc6d18b12835f040c078811d214a017c102859704aa40140d7916f01a207445238c8d1caa0f0c5b8883d0a2627b405e82331056209c1b8893f0d62214a119c83d07a506be21f8e07090e06ba08ec05f01e2040c119811d04de09142cb820504aa3234608824f050622641df428387fe28dc6a382fb1f1509be02f859701e2040c119916f040a09545238db104de03441df426f92960ffc51b8a2d020a3e2a119c0f102060474119826f00be165c1028255191a30441278c2b048a291c08083c30b8a14347368283072e0e9449884c5094e24cc1858377107a21a480a426f80be165c10288fb1ff609546468c11049e30ac12283b902020e5c2628fa102ea0a0c24e8afb125108ce02f820501e209542cb916f07060c1a08ec05f01e2040c646823318220474137805f0b2e081412a824f01f20efc6528dbc84df047402f810304663234608805f0b2e08140788255049e03e41df8255040a061c0c4879c823b08cc110805f01e209541028597020623ec5238c8d04663044106811b0312061c49c89ad023a0ffc12ecf8b14590476078805f0b2e081412a8103191a08cc608824f135a097447d80d7030e06241068c5f1272114c08e8c4d1ef22e8c6cd8a5b066210b418883ef070a05a409887990eee1d9c165858905462fd20b4c57f0ce904762cb820504aa26b447d820d0496291c08e8ab9176e05a212ec3b901e108ce02f80f122de03441df80f100be45bc0688103191a08cc0d1838310b63dca119c05f01e20954102916f0b2e0c1a081c05f0b2e03c412e82330206036606c885d077d0366068889901b236f2081c23304420b04119826f00c2097402f80f10b2e081412184910916124c28e8fff05fe040c137825d00be0814078823300c2090c2cb82550582122c249851d1ffe0bfc293819f148e10c406f889d0222427c65e8b5503360da217fc06105fe32ac01a803d06620ee41d042ff994a117a160c23304de018402f825d01e21204110824384aa165c73385c50486044421382fe84df09bc110823284df09741378b8300be03c41198255040a165c10682c1086230ac1cb8aa1006a3ed46ef8f570e8a08a41844431886e114c22f42c180be03c412a82050466213c12e826f0b2e08347e1856b0886377c1d6426f8992097402f820501e209547c68597049608341608817094608cc1378a4717460a647a3852708620efa1b4c3691086208a218c5c316aa10b41b6830990860f4c3a242c180be03c4119884f0b2e31fc264423384ba017c078916f03a2031c11982c1033a2c4a160c05f01e209548b78205061108ce02f80f104aa165c102825d22de034406381d112f60b04446823287a715fc360430981f23e32160c5971bb610dc4d783d30c22250c4cd425d80be0b0412e8c1302e222a212ec05f01e20b041c1916f01a20c2471283bf03f212ac26087ff103609721c1d16f01a2165c1c182430b8e408c4f18c0487070954102889d0d86278c82843098582017c10280f104aa291c2cb83091826061c6088189113a408c03980df0b9a2e8c6cd8879072615c2184c05f01e245bc0e880c71b36271a183c0f9049d0b0602f8597040a03c412a824f01f2017c078916f0706129426084ab060e0efc61581f90ffe206c16085c10e8607d4585430781e2017c8b784a518560e0c12a82050b2e092c1378bdf148e08341cb8ce7050600bc01e8309077e34fc25584c1093a0db41838430894b0e0c02f80f104aa08148b78597041a061c0c48939094a1ffc1df44a580be08142cb80f104aa08348b7838308a6131c08ed16f0312061c6cd811c88a7116c637438381e2017c8b78597040a0e0c5ba889908b636f21c1c05f01e208148b7859708a6130425584a5005e00f41dc844f10ea1cec39c83830e89129622984c100be03c412a820522de213c2cb8a47049e339c1dc84a50b8a3484206834f094d129602f80f104aa08142cb824b04de45bc22984a519ce1304427824f1cda14bc1a884a782020e9424e44a581e2017c8b784530b2e339c12a8205109e092c1378bdf0c6a0c242e183b9095613041278101074a)) (q (ReplayFast.packedGroup 6 0x2ec8a888e11eea356c5d983ef07121bac0c988b10c4a070c4dd40ff81fe18d612d85ab0353086c23340ff84b616ac2c78b6501fe0f041d28cd5056e0ac41d581630ae210e46cd80bb1fae21ac08c8d5b03520e243758e15136e23a407989f883530fbc2ac81f1032721a437581a90e7503fe12d85ab0b1e2d941db821d0efe18d44128be101fe361c5068fd90326156463e8d3704e619063a087390e6a28143994193843a096c2d5858f16ca1dfc0c9863599ca21ac104821b1c6602ea0c9c25b0b1e0edc3bf8cdb16ca07e40c98405837e23021c5c071080a16ba0c9c7070e1e1c0c382838b032518be4c488b905b6261a316c98911720b7c4c6461186920d1c598460b93aa230c16d89d28b8b341470685c48c13285c07a82db14310e161c28ab48a670d4429944db8ace136a303cacb068a2b422ecc4c51262001a2e9c4c30b5917362cc85bf897616b22dec1f50fc910d61ac842c872f1fbc3fa8435072d16e63e587fd0fde38843fa45b59df22fd20d5d11d05a638340d545b18f761f2c1c38c3089fb143c5ef883889df09a43d2406580ca0dea271c3bb076e138c2c982050446061c0c48cb081f708142c984fd01f6081427743098aca0c220c9c3ed032516be69a8f848b4741448118bfa8b0b0fc439c45358b2e115c29a44159a6e418c20a43978ffa1eec3ea83970fe915161af85448ae7226c8198573112d160618291628ae710d46c4455f8b0a3e7c3728f30891324ac5bd4283928a1b9c322416b89e215dc40286d509f219ec14140d99fd634a2044c4390abe164c6a984eb1c4a05ac06c8489011220922b1c17102d5157e2c9801102d61a5214ac1a313c60a522aec4f11711156e15682b5205114ee2c98535856e0e9415790408a5b0dcc0cd45259a9e0f621f1c59907c5148e26087f28a2714745044261840a098444e44fd840a1114277c223048a13ae6a98c131822093403780e689cb091411144e3840a164c1e080fb81f6032c1d38c051aa5111630780fb81f641445878d5281f7093412580fb19f9019e02790fb20f90006000806703862702137c26f08e636c408d800b088909de153827689bf164c26dc56b0ade44fa17fd06b05fe11ca161c2a70585136632c82b9093913061c38e30896b13b42af4277859616245f18bf50ce20fbc34d82770b8912c61c385890ba50a0e7c28387050512ae5e789fd0661129e1c6894b153511ce1c689b4889703546da43e39f1a02a46a9427789f211ca135cc4713510986609824e830301bc038853482f301cc0f78f2a80bf05e402f84b10e85017e2ce805f0e8e27ac0c0843f04ee15ec0bc82610bb21d520c0c59d00be06040bc8f4d0b3e1b2432887b10d3a1e8a130c59d00be1b8a0c0c1810b3a017c0bc8f4d0b3e1afc13084db13d6098c2b58dad07de1b8c752418182f2112c20b859d00be3d342cf86c90ca21af45c884c104c227ac13a8bd303020f8c13590131e363d2c644915516a20d140e7825b025a021c077861c87c7167402f81791e9a167c36486511c461d520bcc4b50956167402f89eb04c205e426c89eb087e167402f83e3094e1e144a643e393d631ac35f827707c5136e2528e4e87c70f8c72744d9887e142c1b989a10aae2fdc5e581f682f312ac2ce805f1e9a167c35f84d902f2167402f87851c9d05e625584d90e66167402f8f4d0b3e1b2432886bd1722112c26289eb04c209ac78d8f4b202613e40f8852d208a136c0bc859d00be09d426ecb5108e22b6226dcc2503491366225859d098a017c13089eb06e63e1c32c885f04ea220c69b8bb9099f1b8c48e44ab8b3a017c4f582610e660c14225859d224e131442f84f509561e6c3c48f53127512ae1828d0d05422f9472486bb001a002c54f856b22c50f9e3418e8d0c8613e41f344a78b021ec21f1c3e30e9d12967d7873a87c70f8c3a6427798d61afc31f827712f244aa152c0d3054a1cf21f3c6e91e950e5e1fb8396854b1cd425384a50b3a035c3a38261014e31ac35f868f07ce08142798739054a3434228842f16ea166439f44a5894a0982253c261124a129627980a7054a1292130c735096a1674253892507ce1ccc39c805f0b021d1c130859e894f13cc2ce893b00be27ec3d844a58ae613942ad8e2c89271dec3af449182fe2fb2245c56b194511561dd80d688a70ef406b443196ea2a2a1f9c59915050f4e2c2894e8273076c09c43c380e621c21d1c58512a500960938024822b160c08a43a19a8a3d9a1cfc59d01ad0e5e1c5868082d305a43f4438591e20b6c55b4383801a0692188c3ed05460c421b8c1f50f910da60778e6e862315cc32d86bf1fba167a185c07318150c262b586b284df0e341378b74860f16645f481b5173e06dc039883485ff052c773428387de3002137cd69136905760ad815d03bd098e1828e8d0f6624bc1a8884a81a7167406b8283040a034c2cc843705fe09548b784651bb61b641b281e3833a250c7c6902101c236720d5d0630aad034e14180d308ca0bfc21e843b02270d948b740d38356044c150828301a6098c13782ff22de02f42ce80d70ae631ac35f863d03c60c1c32d87eb06e62cbc1f78ea50f9a0e1c1cf43078b5e0e8c27587c683c7249442641ab822606ac131859d01ae1e5c63541ab8b3a035c3fb87f103c61fea089c59d1b0e131c1378d8708720a8406982830b3a) (ReplayFast.packedGroup 6 0x8ac1c389f30c6e18ec0aa81530c7e19ec12f83b507660b1c16583ef0e7e03747c284811401064e11282750e6e1d1c06d83871b02285431c83ef20be3fc41ed8738829f11fc706411f80fa2192081c13f02823c7a07fcde703c207ea078c91f13ea246c171891681d7086c12d821d01fe079c07890f501d503c6081825a81d7079c12d85ab043a03fc10783b70b2203c41d286d90ae210fc0db811f179e2afc8d18fc11e2a01cc036807120c615446a18d991ca6212c0758b2b0325047e07883a50b2215c421f81b7076e058c12181f9023e20c41c486eb037630b43128630823f10fc0db811f029e3f242ea8524829f0bfc13a81f9036e058c1c481bb0e2e1c3c5078634823f10fc137837b0baa075c075811f029d09be0fc81630d0606ec07480eb001643fc034807100aa066a121c5910ae2110c21f83b7226e3ee40d0849b0a2a09bc17f82430ab23f241ec840b22c5090e17f827502c6144437586dd0486203c1348a4d0f6109be0db816304de1564616838904ea22cc00382e10dc62a1a137c51118e6066c13740f1876e16446de83ad0ad621dc7f8839b21e603c45e78abf23463f04039806d00e20d64831832b0aa20fe46a180590327064c21140f1893a03c480284b083cf096c2d580ff0b22079c695804f1d9e01340358069092e003400582730342046c1cd849b0cee10fc87087d11cb219020f3c20f04b603fc10e85ab089e0f042c882b30bf20ae432286d91a1603a401b89fd171e15c421f8449086a101420184731f92458c0f344738efe066a202c88d054211cc7e49163080a1bcc7ce86f088e709d4371891d0486084c2444435a00a3e2c32c837304ea0fbc0f886e3123a090c3768e7f0dfd0ace10e825b01fe16ac22783c10b2211cc1598435092603ac5b28ff100de01c473189b089270f042c88473086a1274212835f089e0acc078853904ca1014244c70f0e1612cc321440583f210120f3cd3f03cd10d655f91a308690ace1e0900501e22afc14c91a320c60aca078c27501e111ce535842b157e1272227c59108ce325c2fc81a103da01cc6768f3488931914535842b084e3574782889488471c5c38f871916ad0fe65fd860d1f090e6e2b888771f85079e0f387430e6e1cf42738740856f2a3c17088e4856737ec26c40ff843603fa0ddc6dd11820acc4ca8a6f0376299a159c2e905ba24040dd88f28487084c4ca8a8884270ba416e89188327001c45982e9120503fe27d825b01fe33dc081c04f1d9e39bc0358069012e36f413985ab076e311480186e281ff13ec12d84cf01fe1a040b185ab0b52084c1af821d020630b41d2824305662f741918571032620c48a783f917e2458c1c484a50dd622c415b89ef038627c20c9c35f0736064c8b18d99081738bc6a7439b84ea058c075806f1a6e444c1c486e3073629ca0c9c27502c6064c05d811f00de34dc88983890dd61b744608bfd073729b40dd8a648327266413a86e30f2222841c484a50325090e1af90ff1fe6046c121914f094e15dc28f424388e6124c13a86e311420e2412181939bde1cea081c21d042644741af825b0b5216ac340816309f6133c07f8dbd07362f741d6839101d2040c8a78389094a211415b870104ce064a15bc2b70846099c40984490f510fe62a69130873744747f9857701d6147c13a8b470e2e200c6f6839a8427096c2d485ab0d02133c07f82130ab234dc07586eb02c61b7439e84a90e7d09be24e90ff07f2458c5a48adb04dd0fe620584890b0a0fe2109c2131696113c24e468b8b1e147a341c40b04ea1c5c420468189f60edc12d4577832e409a27dc4cf0aee096c2d584fa8aef15dc1e046799a6e152c6f38bfa8aef096c26780ff0b5616a410781ab0aee0dcc32c885f093a35042fc842d02f646046704577857215dc1af86790e7a249439b82770e7d19e613a8b4716b2200c403839b05960a9c25482ea8aef12746828c4089f7277c45e8558899f03fc19684fb202e39bc261825b043a15dc32280e9088e133c0b146458016385a267c64504ea10ac26746458b1e336a2bbc32d0986096c1db857704ea1b8c31ac16307122a322bbc1631062111a27dc21b01fe130c27d89df199a013c026806b001a06c4196800689f703fc27d821d04b616a431a83c10986362c4188cdb093a0d7c2128f1f04ca0cb436e8642867715d42bb87c2865b0cb419d87ec89f7096c1db85a901fe130c10e8dbd09f609d432288bd1d9e1b8c622464584b60edc07f85a9043a36f427d86358986083c081c275020513ee2618d8b09621274027806b00d209cc80144b18baa312c28f42b781b61e9a07fc25b09f618d407f85a9043a0adc10d83c1097e0a846c38461185e10bc49284b0856f12fc1db8cd5055e0adc15883a5194a15c46c38d9b0c8a3dd47f980eb1a9e19d66ad80ba8cd70fd4389466197b23ce227dc25b0b56318431a825b0b5603fc29590171cde09d427d86e3124113ee64c84fb0e81196e0358d1c8c8b3dfc83285588c873fd438740ff84b606a407f438b8b1e0e2c39741a992aa43ac5fd40ff84b616ac07f81a883270e24211870881ff087412d85ab18b203fc2c78b6503260edc212851f04363c7c0a282a11b0e3f241c583dd0dae34fc21784b18e6e1cfc39982030961064e2c783c1074a335415782b70562058c6168571194a366c1bd8ff30872))) (q (q (ReplayFast.packedGroup 6 0x1b6c14682bb000a33942278c1b22d612ec25c8873053909461288acf07562b2419ec00505ca349447b431f9776353a128c3ab01a22b2412888f7000a0b9c7218ad3069a0e041e381b9897a4472024c04914d203bc0dc8cb5159d06e60dc8ac9063e01c4676833d06be235a19ec1b9159203bc0028ed0863f012453480ef000a057a171d06b140106e6077800505ca013c47b412b85f62802024c04911ee03bc08fc005009d012607b89bf009201bc0028221183607dc2538972809303dc4df80ef02a2010402440ad8756375a04ec0b305f5022e0838cf680ef02b41a4404999fa1a9a002c09d159e01b4002804915a60b8c03b4049800a053c002806d15aa012403bcced159101260248ad1013a2b3c19e807705ca23dc04a808b01262b144b98a690a7a0c7c0dc841b18e9012604e8acf067a001403b806d00d23c545e78ac9159a0b3417283190026003c47b8049012a022c7398a69158a25cc50081b9039e04a46244005813a2b3c03b88d715960254045809306720b5c16e8ac512e629a45648ad3025617ac2f6811f15aa073c2fb8005024e04a456881f39492466c50041d382022802095c03103720c6c566828f025506e60e18ebb154a26fc0838c5a823f00c40458973012629a404a8ac5013a2b3c19c811f159a0a3c7378107020226fc500812b0bde17ac61c8cc50d520ebc563822519be2b42095c49703861174552411f86d2022c4b9809d159e0c6c0498a69012a2b142528c5b020e04044df8a0100463aec0518c32813b024404b897311ee127c3eb849f06862b5404b88f7013629a40488973013a2b141af807700da01ac2f085e50ca604ac0dc89bf03a62b4408f8d3315920b9c569854908fe3b746e3852f050a2b34265831d06820bda08fc8f71596390c30382e10076047c5698ac11dd612920e9c8f703a62b2c72182e100762b4c0e18aa5037a11747748ac083a73c54564814f05ce2b4a0dcc5e70c46178c2f685e11146070c75d912d02b206f455283eb03e62b040dc86cd03a62b32095c12d02562b445eb8ac6893f025c47b809b14d201a4259434980763a821a1c097093e390c1a48ad1093e2b2404e8ac5039e025c47b809112e6006c04d8a69099e2f3c5668343063a1abc52484b50fad0d2624f809d158a073c04b88f7012225cc00d809b14d201dc1a4812d1c863074267c097013601b403480ef1a221a9a259c0ef0d4e03dc25944b58bc2027456281cf013629a403b84b5198a17d456381291b2a280225ac06900d60d1c1a18acb159a2ed41eb836d032d127e6998acb068e027456281cf012e23dc04889730036026c534807700d2127c73285e5183a010c07786a7096733f44df44a7958a12960e18aa4893f026c5348127025229246b78a00892f0af437b83171d7626fa249c58f1f0a346c2e3448194fa04a450c4473973e38e2224c4bb0891113e5d180d28893164c7558437056a156c2b8888709a22aaa21ac5930847095c2e940bb94d617fc7928caf01751086040861c8817117415c44058b16160c41043f9890207b460843c387ea3d645e843b585120c7428283b39eaa014a1cdc3a5057d000631280011375046608c839b05c20b74474439b952a0ba4473415382a62c6a187c5910b7d0bfe21b84bb0b223f0c60b807303da0b3479a42ed8096074402742c78436034a15bc25704850a760fc8ac4847316447c484bd03cb3b5c07585ac834313a47be4119918a23aa05bc0b70ab2154463e83571cb2117c2308e6b051e0c3c5be81191b8e10048d7821b0f5905d649e87a482332fdc21640b786960acc21c8d291b0e0a74735828f016e0de44ee850f1dce30ec08c8ba282e3103c81f40b7856634a46c3834b1cd60a7421c89dd0cb61b2c1be838d1dce025c05b817502e2436c05580b1182e14ec11c8111078d05d61598d87053a0d2c6948e6b087227740ba8ee7030e436c05881e482eb0acc694828f069610e46c38e6b13ba0e3414e8ee7016e0b34762837d012e1b2c0d08dd50b360adc1d585a9077605d215bcee71baa0eac2d483bb11a619ac38441759b4e234c38040b78ae205d405b90da85673d9c7e48fbe853b10e414e81a11a9e143c6bf429d869634a473584011fe5079610d8248834306840f2858f01ad09be1378465172e359c2ab426f9992332c2ab41a183420a3c14e845f040312fc06b41a1861e3f8c1ab85ca81bb035c89b81a101ba231c57e82590e021c348b6870e81bb035c2d580d704e6068489b90f5044615bc100856d041203741378bfb1e863e142eb8359179e2c32137c4a30b1e13e428e888d05660eec3f5873d04de148c3e442b38e021c3424f870a81bb035c22980dc84e718a41fc40dd81ba1c02137c57509da150425a87c08343035c13780ef0b1e03ac11188310782081c66d892311a643ec33b804f009a3b3c216806b02aa003c2898bcd05da0684320426f81de035c075897d076e20c473786a484bf03ac463424384b203aa115c51b0a52130a107c2571b6907ee41f8add1079079e46789150c5e2414308807b04fa18740968b1c83c339b45d6855083af05cc0d88e0b084241820ddc2b705b20b9c47341939a060f0c5ef415580d601a413940dd844a169c2d580dd19b6330c13a86e30dd6036c50a415385be2c5a06ec6eb04ce0edc11285ab0406064c41887370406064c10180db0b1a) (ReplayFast.packedGroup 6 0x1e41c0834d01472b2c0578e4280f3047c5648003159a006c4df804900f201c40a18ff31402028c067897302b2006c18b80ab00062b3408f8ac9051200ac1a0812d07de17dc1d7865d15960bd45d282d307e20fdc1558e5510a101e608f8ac9026601e447b82e71c862b4c1a682d300ff12f41df407980fe01e20acc0811a5d01fe055811f1592000c566802b068204b400d89bf00f60c7403f4133803642041d6412b8c2e434a055c005025623dc0ac80ab005504ae020811f1592000c1738e4315a60d34169847f09062b546b98abf03b607545638927158104a62a785490539047e015812914020ebc08f4129972e04a45249199172e23dc0958ad3025229240408003159a00ac1a0812d009234cc56582cb026610842fb85fd082e0fd432e868511da0c5c1bd85370a92141c56a4133828600140e3807506a22b540e78c85158904ae170811e825323dc00d89bf00062b3401583cd0d55047e6998aca819f0c74680407fa2b217da015cad1005601fc028807911ad01fe5688003159a00ac565833f003626fc002834f084a0df41c08317023e2b2472182d9019e2b4c2a78549158a2b5404381cf00fe17da08fcad1069e1094002837d07020c5c0018acd00562b2c145833f003626fc194897300f63aec2f5865305ee047c737810114020cdc099411f800623dc1708ad30a9e15242538f1d1c7d033e093812903e501fe2f68ebb00f100ae1ac82cd001e001400d802b159e3c54564804b063d00ae1ac842507020b346828a2b077e009625e8e3680072f3c03f8973025629a4028800300560094721407f819e01fc19281b9159d02ae055811e825705bc4b9812b06960c94393412b82562b3a0dcc00304a104ae0018ac9035a0c7a050c01b137e0284051812a835b00148e3416f800601440b78bcf1c8505be08590fa819f2f3c5654003800625cc0288bcf035901fe002805880a32b3c06781b9158a0144569853f0e8501460b781d300a2006c4df807f014a29240518a01007a235c14686df05a241ac6ea83a50d2106e60b781d3019e06e2028c0cf00a106e646b828d19220b32028c051000a129c5148b0082df06e40e9407f959e01fc00d89bf004601240b788f704822b346198df8848305bc47b8acf179e0b7c565416f83a62b3c03f801b137e01240188cc71cde29a40808a0104822b2c19c82e3159a0a3c0b78129004625fc57a83171d7905be567807f082e106c568835502de29241b08337803626fc0118049000a014c35789e5038e2d6c56342e380fe008c18d8c3300a509060e98cc714d239bc0808a0102522b3c00d89bf00923c545688bcf08362b3418d897e83a72b3c5648cf50bde181402482e511ee006c4df8023017e006c4df80a3014a280473a8a48819f033c29b8acf00fe006c4df802303a62b2c5e78acd06360cdc02985eb0be6194c334836b0482331c78a8a6908362b42120c417179e2b345678ac91dbe0f2c12083f115a109066828359048210320e9cacf03a6094616b8ac883a7033c0dcc0051ac9033e56788f705ca2b2429b807f11ae0ba45e7828d15a62b345588df9063617cc334836b082e405c2418479097a0a341df83c7074a033c2b84003800a000a0d6c34b064600ac3938a688267006c4df835f00920014500812902660c5c75d897f0bd6194c1e888ed02b344645654133940204a400d89bf009204cc564831d12fe105c08b4133940234cc56590d12171045e0028cf3204e42ea012c31705e20c8c19281d3159225cc2f88623004a29248d08116804b006c4df835f009202944b88fc70049045e08b814707ae312a08bcacb015e2b42015cacb0696001408b813311ee43441be8ad1035a00aa099c0810266179c311834b000a0df40248417084a05640968ad08267006c02189be822f2b2c00d89bf14920294093813304a2187c30a81170372390a128cacb026623dc0408a49024e0d2c024800502b2105c1be413394920d2c00290d106fa2b44099802b805625ca0e9c01b137e0c5c1928ebb12e506e61e58ba8835b105c0d6842b14d106b61a28049000a04b403d861d038e30ec0a183428267006c4df8345082e01240528133085629a403d89710c3a187c0e38615022e0f2c0d68ba718522b02090cf65079e12aa057c3af05c602ae1d781d280f3311c4b9401b815e094400d8ac907560a3425590a2803700140dc8d2511ee09444b9801b00f2012419e8acf084a2b441a48acd06820a2418e83b5149202ac32f85e50fad02ae0558acd05ea0f2c0904349979e02ba18fc2e511ed02be0028d2511ae2b2c0dc842515a20c7c56480af01f20d0e1d78a00815f0eac01d81b9084a2b4402488dd15ee03541918a49015e2b341e686f2863f00146928e4111ed0a7656a81cf158909460028c1a8373001469288f704a20a7456482e7067a390c18f8ad303722b3a128c251077d0c7e14e8ac9000a0cf47218bb1159d0a76128800507820efc1a1834906460d7414e8bbd097e231c2d68567063d0a7612883c101f2280414e90ba86bb0a745658251078203e450090b904a23734148834306920c8c1e083bf063e163c10b86d8863f0c7c315434981160a7446b4343811609441e080f914020a74565834311ad05ee25f8f7f02f6231c1ae830f19050d0e002902721710a7601d82510db60a7480b8437203616441df429d8076)) (q (ReplayFast.packedGroup 6 0x403c64a8bc8821b167406b805701a6043408f8229201e10542ac8553192a2f1c0a3821b0399043602b84b9073e105421285570302392a05bc4f9016e043406b8415016d044e23082150ae104367bf91511a6e3252067c7670f3e038c3c140b789f208fa057c0af040201fc1b980af213242847c5805716d502be03f8f8b06e602bc25f80a102f502be057807f1f163dac682837300ae02dc0678055188e045c60d800f056a0d548b48315091e0f1406981d11012257c38e40b7815e24d4158807f06e63e2c02b82fd078a3dac19783551906115c247828f23020fbc05b85571c9a17ec0c882b5207e2ffc2cd8fcf022502de0f880d302e902be03f8f8b07de0dcc02b80af065e24d4147918106aa116c22e803d0cb2320c0f8904313d605d2057c37300ae3134094855880ff01fc09e845d016e10ac057813d0aae01fc405845d0436053c48740af827a01fc22e84b9027e015c04c8ed51a6e347c6a0818f021a03f412489eb015d054e05386c0827f10ac25f85590132348c7bf413d8856156463e8bf680ff01fc36b84bf026315942d680a1a1ce090a03fc0a11ed6035c03f815b021610ac0868809121206ac0a940a181a6035c277407f9a8201fc2ab842910ce17fc0af813f027a172c1b980d321f63dac02b85370142096c05181310b71028606980a12116092423281a301462092050c95f1ad61c4203fcf6b01ae015c726818102bd015e02b80a100fe19640a1c45d028501fe03f80570872119405bccbd1269028603f805708720dcc4d08bf680ff028421c805700fe31340478465056a015203fc0a100ae0dcc21c89a103ee015c1b9832f060a3e2c807850d00fd02c61a3847112cd028602b8373014202c41978305087211941508db30cb212fc7148f8b15e60fbc06987ef104e0b2c2da87768163015c21c80a108ca0ab46d98659097e0dcc71485571f162bcc19384e110963894034900f078a07a4008817f0b02159c2278d9d20a61ebc1f387fc8143015c32c83731c523e2c22e8be5126a00d4807805480af015c0c4815880af015c050804b01262ebc7148bcb014210e457980b700ae2ebc71484bf009a02c406985631342103c10d82150ae2193c0808fd48163015c05b804d077212fc057c1310b61015e05b8057084a05640508af308723da416980b080af02dc25f80a115e610e47b482d300ae13e42868549085a05440ae83c50162034c23282af074a02bc2bc903e82830fdc3fe40b188ba086c4874057816e12fc0508af308723da41698417219e36bc2ab886700ae10ac0a080b105820c342328015043608845ef88ef038e0f1407781e6816310e40508f69219e36bc433814119662bcc05b8e25097e0b4c823815908ba05cc14f8885043605c41ed859b016209220acc0b7028712fc09b414192d23c64232905b051e3b9c15d40b79b0e02dc6e44139814e303205bc0a10aa615641bc81df0872143c22f80b713ba416c86a8ade814302842a590cf097e382c09bc0d30e8902866c38137016e347c0c48f410872117c83889dd20c63de4050830d2132357c2a84137887213846d7854b1c16361a099c2690452192c752815107de3e2c653412b9bea0662094c37308ba12e419980351719047e0b980c0822f0cbc42580cf811e41f2060c1b31f9a3c8205dc4390ade15a41048e1c8167217c1828c2e815724741098b4d05c2246a03ec07b00fa29d2051c0a301561d12057d0110ff902ae12b90f509c5028e05182570b9a138a051c7a10436088406b81870312081482c80a31a2e11740eb8b8b18f215c43f781ab18ba0f1c001802b21b202ac27e84e102fa02da055cf7520ca156421283d9072d028e2b58408814315ac5c5818708c102762d28d9f02d1021675590f5129200f4675407fa2a2035a03cc3ff03ba07bc2e440518afa1012024c079005743646b8401ba24a2c7a002cb6d133a0c745bc4003810a2b3c0288049059a0a5c1698003159201e447b802b14d2006c00282e715a610ac1c083ad00fd02160018ac900f20c7a024c003159201e447b8051069a0b94567400380a20a341668d33159e3f0480b807911ee00ac53480a10006027407e8cc309b62f541748ad2800701441ac8ad100f223dc6998acf010a2b5419a846900062b340248a01026e028c562853d039e04e45578c35158e16cc1128c5281472b54028835915a201e447b808508d200ac5348d1f158e04e429b8c9080f300ac0d68a6880a300ac53480510036001417d80fd016a02cc05d4051959600ac5348005140201441d7816115a1014647b80511402000c5668acb067e00ac53483af15a2050421388d705960b845df8bc31a9e2b4c29b83cb0b6614c409488ed15aa06543314051940201445678317005629a4215811680a30c5c0018acd005629a418d831912e62604564402b805601444b98079159200dc002805480f300ac0288973159e0b94697402b80f2047c01580a300f2000c055407980f2000c566811f15920a24015801b137e29241e690d30c361994151850480f3006c4df811f159200a40158003159a012403c8a49014a0f3409580c080f3012400d89bf00062b34015812d023e2b2403c8417026625cc0578a011dda033a099c31d12fd033e08f800300560fbc60f83d91c860e4c5d240af800600ac1d78acb01572e9400982970c4d01e608f802b000a) (ReplayFast.packedGroup 6 0x22203cc3ff0052426406b8f1f00ba16bc03383bd076e163c42a856f0a3e095c044843480cf0514518910480b700a484c805d0aca26e402d405d87fe0d2c1a88a3c80b701e429781dc80af00841bf404387fe28dc12e40298086248c1ff805714be165c02d8db11dce08742224023804600a445d405b906e34ec1ff8a5f166e2d5202bc0d70086165c03c842b1a760ffc52f83b7077a362c02b89b904f6206c0498923111215c41ca805b13ba127202dc5ab1aa63044111405780861ffc1de83b71a76165c0108b9b1246351c04c808d0cb224d42d58d0b0c8a354c00685a2808f0ffc023404387fe010c1ee83d90276159c28f404387fe010c023cf8501ad010e1ff83570086011c034868b01ad011e1ff8f2500ba333c42a404387fe42a406b402f95322a4c16d88ea80570e846ad4021805e12fc06b8057015e0084015802f094612fc25c87ef0b121d9c3cf87a51e621a5c31e869f1fc206843bb82f11cc2157a017c047004202bc01783d907fe0084057802f008e010c00991628087008402380af005e0f642128021015e00bc02383d907fa0b34021840100ae31f42ac8c83235e3dac7d4803d02520aec1dc825b0f59011e7a08046808702bc010802f00863dac10a8dda808702bc010802f00ae010c159842507b1010e010807f00ae10b41fe8c82805f0e346db402b815e010c7d4802f00ae08a401089eb1a8e00ac02d857b0afa1e6a02dc9250b4100ae01080af00ae27ac6a3802a808f02bc03f80571fc63d9c2164043815e034c22d845d005e00845f08db71b8a458a017c057045202bc069859d00420e3406b83b90442316c02d8dbd08ba0302015c057015e011a010c0af00ae00ac251804300421d8c0179015008f04cc4234021805612fc06b8043004200ac25c80af008e1d6c3b8876b0ef213a42f44047805602bc02184b90946011c33986c718d639443cd4047808e0a8c39a4047808e3b243ae404789d20c42021c021005612e425f80af00ae1fbc021879f0ece1ddc3c188d505460684350866f1d91010e01584bf0ffa00be100802a803f007c60e4021805612e425f802f016e02bc03f8057085a44741af8f9b0a92153c1dc80670142008412d821d02260a8422e80d30faa1fd43dd85350282038a010cb2d14fa24345988b3516060d04096804704fa179458b804313aa0eac67f8003165a29f44868b3116062c8c50c84810682008407a8082814300ac25c80b700fe10b488e80670a9e02bc71280a108ea087445a40a1805612fc03f80b70972028c1dc80af00ae032c05080d308ba3c2c08683ac819700ac25f807f016e12e405180af00ae0b1c050c7ef031a128c7e2879f0f4a235408a40678142019c0658113843642c2065c21d00cf00ac25c806701420ee406580d31e163374086c5670ade0e4427540cb805612fc25c8d4c814710b42a48ab90b96165c4aa4067805612e425f8d4d00ce015c4f54067805612e425f8067031202841dc80a304420eb410d84da8147028470084651b36032c47740a1805612e425f845d00cf034c6a6402b81460edc0518113021a02bc050802b00ce04c409e8117005e02dc08f82e111960ebc45f40a1814604340898067005602bc098813d022e044c03380af00ae043433f82a1014600ac017812905c20b7416580a10e5a1c8438d80e305e60ebc46c40a1814602f4017807f0142234a09ec117058a044c03380af00ae043433f82a1014600ac01780b700fe04a408f83b702621b7431082cb05be1cb4390871b01c60bcc1d78a3882632f8407490e50b2608c2094c0af0251045e0898067014602bc086811702530c3c2c883b7192e36dc0428be1045e121208bc0a3021a02bc65b811f076e045c5f080a1005e028c015807f082e372c53e890d01d2020407b801d184e286208fc0a30226088436b4117814632dc05089d4822704c4051410d8146033e098845e814702bc05180d3005e015c114802b01ae3e0406089251951030603f821b0442244c540898f13b203dc71d40a381ae00ac05b80af00ae14dc06080a304b609d44af8947163903067e281ff0f061d9c7f387768057033c2b2846104360ef406781130b2e0ee4057856508be15a46db8ddb00ae209462e802b205635e46e280c11a460432015c11300060ef40678569015e0ee46db8ddb0aca118422f806705760a341428dc50af2015c29b8553005620b43f7822902a62ce45788b4509ee1332089c3b9015e0ef402b89eb06ea16c2067c0cf015e0ee46db8112819f033c017811f00fe045c60f8111077202bc63d411f819e0ee405782212119045e1dc80af019e15b469e843712b6015c108843d087636dc1de8017106627ac3f787770f3e1e0c3b382cb05e60a8c5af40cf90520ef401e813680cf41a4230402f815e019c067802f08c2119c2b6856500620ee469e402f819e332c017855906f2012a086ce3d04521e7c3c1876705e6262c57681bd1609033e05b807f019e332421640cf80ce033c2a48baf04de00b42b681d11326088a067c0b700fe10b2033c057019e12fc25c8d5501ae019a067c0b700fe335c2338bab085902de05b84bf019e44dc20a84250ab1033e05b84bf00ae033c05088c6819f105408b81810aa502de06b8057015e043405b80cf09720e5a067c0af082a04341f780570aa6045c2ac818106be3ea415080ce822f)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c4e540e384b203f40828261041d013602680e301d5011e02386ea80ef3e8437b80dc809b013406b88c700821d0c1b386eb01c603fc25181570232036c06b80e300ee231c25d81170f51046650e8661218d045e020874309da013437580d7118e0d9c0ab84a303ea151a044c11901ad01de04480e301fe045c2b6812102c61bac469821900ee1192090ce6f18b6119208bc0d7118e01042c783c10b8a045c1118a5d19ee0eac1bd890e822f035c2c78187031211645f940e381ae163c12b820501c6044c1878db5022e092c127827119f9038e1e080d70b1e0104211820504ae038c06b820504ae231c2c7804108460fcc5fd82711f0a047c6158245113233ec43080e51896243a08fcc5b19ee36d208cc273118d045e06b858f0b4630141d3860e8227035c12b830f118e08142c7818708b2168c89f40e39b6a2aa41c783e28113035c463804109850136044804d0f4d022604487db00821d0c06b8257040a231c25183f302c60e245fd8265050219342ed81f910f62e1a044c0d708d201343d3825700f2138c1e0404d8dd6099c1c48940808b163c561404181ae0adc06b80410112011462d83bb08a6038c1358116808b035c044858f004a044c0218c47118e01041af84bf0cf238a402683bb08a6041c111856f0412155c28c8119023e011415c83db0335047e623835f0666045a08cc99f07aa3c7a08bc73506c21cea026c04106be035c2c788c70112009408980430cf238a405b8cf7009a013c111800b001e055433b856f09223db48b186408087081412781010085044e06b85a3035201840068db5020e013207fc83101ad027e15c86eb0b822d82044c0d7118e12fc2c7809f01fe044c04440ff8182033a044c0d7118e027c33c808908aa0eac07f408980820d7c71480d7118e12fc04f82a10112128c3f587c30d621f1a04fc04106be243c06b80251b15022606b80250b1e17141cc80d7118e12fc012858f013e033c33c81a90112044e2298cd91be2336c08640e381ae231c25f88c8819f08142ef8e03041d022606b8399118e12fc04f804106be009471485570a3208ac0678089011a083a044c3990fd6033c06b86450572038c04491d11cae3c7a044c0d70782044408184d71af6282c316832f037a02240da8976819f0e6406b858f019d03fe41886a50dd5038e06b858f0f5209dc3d5409f80820d7c487404181ae03fc1dd87370082035c46380e30a923e145fd814d097e32341bb8761013e1cd2020c0d701fe231c071854917f612fc020811301f247440e284e48083035c46384bf01c615245fd80ff07763e140a68c4b004a10943f584a30082434417c81170e7a0a9c39b411785de19543c8868f21661dbc6498770822703fc06b88c701c615247c28bfb029a312c6698111019a12fc1dd8113004a34142a786bb04420e144828115838618ba089cb970572191418091d11b9a044207fc0e301ae231c2a48f8517f6053425f802518aa43ec03c88d101fe2d2c086c8d30dd503fe06b80e321f6231c2a48f8517f6053462a8425004a341407ac389119d03ce07a802681c7038c06b8025004e03cc07ac08b121d03ce6c580d681c7035c46384bf0b1e009c1d580cf842e177a022c2b91aca01140cb8301057d027e071839901ae231c25f83170572033c06b8f85118e128c7f086710cce0fb417582cb004a0e6425f831705722c9c212887d09e6027c2608321085e430444040e38732035c46384bf062e0ae41f684a3004a3f846c586710c7a195c34382ef083e01041f78c9f1f09033e2a48b268197313c2ec40af85e20fdc05740c1877608e403cc25701f500ae3a184bf21ce1d0c01587470e8612fc03c402f837600ba015c4bf01963ea47b58591086e00f4060908f074a410401540cb897e439c2d984bf01820eec62c81ab03ca058c1c485650232322c1af88690dc60e8a060c4bf0fd616dc31e873717c60a8406740b98206059205bc1011a55008e148839a803b007401140af87ca34e2051c443164902860a59102813315bc0f1408d807a36a2044c03d116d021634c86e1089a42ca041cd2d044501e62c781e4805712ec03c8fa900560abc042407f89722b8a03cc4bd1ed6140417f40758b3e1afc36286330bb62dfc05c854280cf0c14290405d8dba08d44ed405b88561982023ca11120e03cc4e6400593ce26745518a3f000a35d2021cc5b19ee083a015c2ff1d3d00a606b80291a1e14a41ff85dd0a72100c2ca83b7077a010c03a802b126e024c4918abf008e351c224805b1ac6095c487405b80521654687840307fe17741db8529008601d429c802b126e248c0238d4708922afc0498257041e380c487404780520ffc687802b0b2a14e449b877e805700a42018d0f0a52010c1ff85dd21320db40158a2c808700a41ff85391caa297c07f8103091e0ef487d802907fe14e42ee8d0f09f20edc1de8a5f028a0f74081848f02423954178915b00d2118c0218eab06be052413285290442183c10e81b31166122430488ce80873aac0a4810304be128c2d588d30dea1bc416186f880530ffc014909900ba011c06b858f1e3e42a402d854d06f227fc0a2804280b70ffc06b8f1f0052163c84c805d0b5e016c033807900fe147c1168571072a046a03fc0d7076e00a41ff90a921323c7c02e85af00ce0db44eb83bd0b1e147c1d885ab040a) (ReplayFast.packedGroup 6 0xd6256893100421d0a002c005004e0c2c1664005859a01c404f825704aa3bd41e28005132233f475a4005813e095412b83c5059a0cd4038806d179e3b3c1688fc1174a3bd4102822504a6121c24a819d01e22e2c1d381d920c6155411e872500b200d40af813500821b74002843303b628d44e64059971600fc195805881431b4c223409f974a027c084807c813f0b444ae8ef5040a009c5ea8479090e40847c6814902f209e204dc5930906131a042c26d040615d42c3838707ea319c04283d2812b009c13a405392ee18640e08aac809f026c6784019803202540358c471612263c0e18e3d17be2aea00cc04f00322d0c02980b91665014e0258d65001e0034623809f05990066025800f017600641668b328033012c6b28b290032002c0278c47131e0a1c0858a8100f6014c52c814702463a6c1e58b39067e0c741d982f480a7311c4c7804f009600346b28b29005a27640508b3f02162a0403d8287187a2aec00c80ef014a04048688a21062e35d402982250bd627942e78b1f1bd6000a05dc359069e2ccc0508b3e817304041d78a2081433594553409f866a01cc594898f06a60d6c1a68b39167e37cc1448cf50bd6194c17b84cb03663bf2046c7ab0fe21f6c06d8aef07ea158433640898a2204aa03ecc3d05d90106020807d12d9020e0de88fe8103166480d829b002d01de01380fb01820ef43cd877105061e22032c127025a295a022c045009b009c3a3404589ea106439d4043804e1f82020c081010e241a01cce5f0df900c622e8e0280531524299402781ae009c229802904ae03aa014c02708a600a406b858f118e0edc01882050072083c6d0844507c62f148834039804e114c06b88c70062047c10283b70082163c0898423019e100c513890f084a3e141fc84df08f900c601880430072009c22980d719ee163c1db88c70082368464e80d508b21914261808308ee243c2128f848087035c013858f19b6114c0188cf719b20edc46380290082010c261809f008a15b421f84410bbe1dca022c0270082035c46384c308060edc19d84530e86163c0188cf7011200a46d08d3f1bae020c58c890f09f21512021c0d7004e00c42c783b70052010c10b901b135d010e06b80270b1e0c3c2e28453006233dc463804108ae10e4487838b084a42a2018c0d7004e114c2c78cd9118e010466d803101ba088c261856d02420432018c0d7004e163c66d845319b2316c086402781ae163c0268259004e041c02188c70082019406e8223008a130c1038d65006201ac03480bb0e5d019606b804d04b201042c78027020e010c6238117118e0eec61e8cc9011a01ac249814f16ba2a44079404387f6010a013c11701ae013412c858f07760104013820500ca033c0fc81f500ed020e23f8cfb1f0901de48291a30551019601380d7009a09642c7830f00ca00442d1820c80cb01340138c7101ae0964020858f061e171410288c7077601dc04681870b46092c03285c3121e0dec1a883030b5d019601380d7009a0964187858f040a061c2d1824b1e32231c22c85710776023463880410b8a3e142458065121d01de06b804d04b20104013858f061e081408b83bb041e03e444e824f061209940f585a31c4a119414a8825059e07e43f5855d03ea229c3244027804e054406b804d04b2231c2c7808300ee02e410480c70222088c0508cf88173035c02682590e66020c0448117008202e42ea8863177a03b40aa81f5141502e606b804d04b201dc463830f022e128c1dd87eb008207e405c83670f8205ac3ed40b983ea2c1a03bc04d00ee033406b825901f2010446384c30106022408b858f07761ccc05c86db0bbe0ae46e6856d09420c0439d85c309620d9c11340b981ae013412c804100ee231c2618083011202e423f8bcf06b22fec5b9814d1dca103203bc04101ae013412c88c70986020c013815100ee037205cc0d7009a096408b8041121e218c0fa89048107013404180c7019a035c12c88c71f0a053c78f8089022e163c1dd80410a3e05542ea81450172088448786d90bbe34f400b830f10963bfc7e740b9817a1fac2b78207121e41741f0873b06ce1cdc39c8d6d0739020e06b8f1f004e054402682590b1e278408840778222091472b404581ae09644638041044603742b684650985009e08b80d7009a0964463858f077601040418077008a040c07e810516a602e4542802706ce0d8c07f81190a3e038c25d80ce8233035c0268259118e163c1dd80410b8622743da808d01ba088c5ff84c281ff035c0268259020a231c2c783bb1f0a124c0cb820501c6083c06784490db2358203bc8c70a123c547c240458106045c06b804d04b2231c2c783bb008203fc26180cf057201dc04482930942149c18084b1008a3a8c0348d6481ff096422e8a6301fe3a8c6b381f514e103fe1bd8863065229c40e1896a8107035c0268259118e01042c780ff0986171408c8a7b119e29f408382d714fe0dec66480828233042c5a9890e81ff035c0268259118e010407f811902162d4c542890f08fe124a08cc0d7009a096446384bb01ae013412c80410232035c0268259113e29ec08b88c70946163c1dd87eb025103fe06b804d04b2231c25d81170946163c1dd87eb0082081407f8a7b113e0464094c4ed054e15043e0411983f216f4538411780821d0a07fc10b135a)) (q (ReplayFast.packedGroup 6 0x376c12b8406802b10dc2cc82051bb61b6405a80151746088a00ac3a91bad001e0088599000200141028007002a005c6da803b0152026c2ef40178002004400382570992005c23b803100e2418c2ab836f21fe039a018c0010022001c12b82050b321b6400b843f085e15ac25182a1004e00c46b78f0507de1e443a285a50d7e1a3c22884130f2900c600280010022001c00a8017087e10bc2b5859904ae132425182a1006235bc1ef81b7078e0dcc0fd82a50f2607fc570403180020044003801708ee15ac12b84c920d6009c2ab8d57078e0f7c69b8e08802f08140088599000a000411b86d9000e095c26485710942152400b83a51129005e003825709920014000823700221664250850b0a2a08142b886d9062a0e341e24015843600f410283f31b46062a003c0110b32001410280a3000e1b6400b4007802200140038047002a30b46398558802b004400a8027000239bc11b8005000e3b14841856b0b32401c24d85151ade0f141e384f9046a01141b9852d01563b9c1f784ef02721d1a003c0270022001400082050146005411e85990db2005c11b849b210610fc84b856b03f2401c5f78ed3000d005e37b8edb044500562cc8c148023005403c8011002a130c1968e6f00020a8400280271ab2005c3758743006200de11a80ab009e0172018c4f109de027436486510062343439f40318b7a31dc3f440179ab2004400a84c3065a39bc00282050f5a088c01e8ee9185a07e471e4015802239bc00a800121ce005c11a80050062009c22d843901a614ac27f84ef124100c600880151b82005e0008e6f002200540028205004e1eb400b822308b600c401b824702561cfa01bc205002e088c22d80010ae202d42754017802200548738d58802b131c22e84570b2602b410740118002005401b8011097e005a01bc0150002439c5a580178042323a00ace6f0002001400a90e7002e00840b18137030e00dc3d68c2d03ae317401c8a8111c60b8453e4039807243e405380891c7900de11d818708b608146318dde802f00548738001040a009c00b823b00ae191415c83c9016600dc63740578002005c11d801521ce081401383a5078e15c410d8037008b0a943a2403790be3e1c26a8c2e802f00548738e6f000a36d43d6900b06e60f1a00ac143002301e426240018022005c12b8015000213142638021078d000600b821d0b32005400b825700220814013800120ce454c23d84070ae1004e02280388003004c02b8599002a005c12b80111cde00140138037206a1b4c04f86eb118221cc70383070001027e01390350da6099425180d3054a132404f80451cb5027e7c58bc718d101160228786806f08148a98057173a004c0088e6f00b1004e10285990db2005400b82570022009c01b8ed3206a454c0ce847b0025026e1d48484808f067c28b4015802e095c236801101360eac7378027008e005404f4047a06a028200ac09b074a005c88a8015001a015c102809b0756005c12b80111cde094c2b28461078e0af42238d41008e19640df409f80ae026c008809f1a82280c2ff81b1000d027e1d58e6f088d026e00b825700220f1202bc21b002d00c6497852b0a660d44231886c802f004410280570b323e340ce801701ca027c04d803121c9005e36c822300762cf464e8017086e191204fc19d0b32081407283c5013731e41224057802239bc0028205013609340b682490b26389404f803d136630443d6806b00de01cc0f68cab00ae433c7e483c71ab2109433a409f9ab2088a04dc011040a026c04f84c5098e26cc0108e890445027e18482050b26093c8288c13001a088c1d58c9c813743940088e6f004e40d437586d31ab2234a02bcce500ae0df2008c027013640d403e8255002216642c98565000a419c769809f0f5a02e41108111203210ac54240b983a2118454e8645057e0ae418980ca813700442cc85930136027e26284c71366008454e83be8137095412480110b32164c2b2809b172e359c00c80610ab2134a04dc0110b3209541248e250b2615942b380050f5a010408880d10076031c11085f908c24174498862703990106082842b22de2a146084035814e00d43f74011913a0954102824f03d6009c00290350616406403e811101a200ec2ef80c70db20aec6cd8ba3002e33942b8809920ce2e747698011077a1b5c1c080530c590046263800f80420efa002c205004e00141468ef5025e003c008804104aa227412781eb06ca4212020c011001e0104002405980021baa020c041051a3bd41028ced19f62e946cb803d0076083c535842d078d01061468ef5040a009c0058ced202e0c2c129824d091a095c009cb67078900460078005051a3bd41028011002640dc0204013851a3bd410280128023003c002828d1dea0814008801381be365c01e81d0802300141468ced202e2f3c5d2804100da10dc42590fe801f0014146800d0022003c2218d9b1b8e0b545d68ce900da212a007c011001e004c020cced00e2039a009c28d1dea0814013825519da405c1858c9a801f0044006828d1dea081400780ef17260afc5d1844b04ae0f12007cced051a3bd4013830b113a1baa002c0050026081414b800f090a0b4c038804100da447468282990b260f141e3818f08590106002800f040a004c14b848505a601b403e911d053209544ae81ab0135) (ReplayFast.packedGroup 6 0x9c1118061187a332c2ac85ad00da2f6c05b859105a600740108018803b000401382752292369c00e880312ea0b741d78a24805f01bc323402b94f2242447e80f719a22742011c3bb0dd500863d5801d895a1d0a007c9e9079a287a005c00f0015005e1e58410802b0f7439c401387c21ce2006c35f0002005c8d980130a92153c66490fb175e003462385ab07760ef40d28007004e00543f887e30f8a36ac3ed401592c20b2c58181c31311004e00b8027003a13e4009835f21f60eec1de87eb0029004e00e84f9000e0d7c01390fb0776004c1de84a90fd61fa41e187d8803b000400b873f2366025c45e804b0706012200bc8bd004900563f883c30fb500160028744801f0e3439c400b87b21ce2002c001001e00740698187031200542ce80050016117400b807f0042220c0118549175e433c015825b02c603d2015c7810cb606c2011c189030e23bc10f80d119ee243a00bc01d002a003c00b400b801e007400a800b002f034c2bf81850055003e00a801d094612dc0058742800b003c002801d01a600542ce8023002e131a011c439004e37140c94017803a00540028499001e07e401780d30312009c22e8ddd00462ebc482842b04ea233c13e80168047007400a80d30312377422e8005005e009c487804b18321b8c00b400f800a00c40118005801e00742bf859f0d7e19f431e802f03f200cc0028371161100162ce801d002a00bc013857f0b3e1afc31e867d0066132c51984c7000637742cf86c90ca209d44038b171b2209fc043800503ea072c5ca88af016100ce2ce801501a607e421c80270066019c39c8ec90542117c6ee826b120a37240578004806710e413184c701b21ce2007c01d0b3a003a018c01d004221a487184f70e6900be163801c805701d43a14023804e08ca00fc6eb0dc623f200ec05f0e79005e58b840b162a0b5c16d8b1b1992242200ac00113d5002e0008ae30015004e08780188017004c00584390a1e107427c8001009a009c2e887ab095e1b8c6074013800e1d12005c02100160e643f580070002009c4f585b8801700044f5914d000e008400987cb000e000401389eb0fde0144010908f019207847e28fa704ea257c0058015174215ca00ac8ad114a11bc45540138002060a008c0270dc5002e23584dc800f008429b802b0e7500160fa87fa8003001c10e8007043600042b2859900150006000800704ae095400280150017001c12b8255002e0a9400880350dd6002c21580130002009c23284c509de0172002c00b000e095c12a80171e02004c0008005003a3a742a4854f1c0e0c1c00f856b094208dc02c401f8002001c12b825507d1007600080130016001c12b8255002e3c0401f8005014623bc1e240178022002c2158013000e095c000800506e63abc7a8823d005e0d7c12b8255004e111c375874309e200dc277827d1bf900562b583e88017001c12b8255002600440008005040a009c24e8e9d004213142cc8e07008a0ccc00a855720ce3504787808f04a610b402a800b1901005623b84310789004e003825704aa316c33b80448023001c12b8255078d001e0038221002600040028011121e001c013860b19de18bc00e8cb5119e007c6b78023002e43c400a806b00e6071c32d8381062e0f1c012914b0d5e164c2d680770a0615241648b34802b18bc4878bdf1ef2005445a890505b6020a00bc023121e105c2128065002e03dc485890d12220d1401881c717be3de447f81c9120900c6052807b0bea1abc30082a30185007e4878cb50219004e0038221002600040028011121e009c00f88cf0d6a2a1480c824911b6010200fc011000200143058007121e33bc00e862f002603bc0a881111ade038400f8ebb0bde181405f80a50047294c52882db11bd007e4878027062e196c7bc8bdf04f2241413e8ad6802703bc00080050022243c00384170856109446780130222182c6b7806519de18bc00e801792fe005c03d8602802f031405f82a3014a294200ac90f1ef22f7c48281bd15d1004e11080068023009c03e800718b6018481a81010491001e6da808b1b6a0004002890f000e004400a8013002e0dcc264823d0da1005e00a80448027058c00988ce802b00440038015004a01e200ac2050b2616b40088007000200141c2890f1b6a130c0fc805b120a233c1c483b707c611ec64e80330229004600380011b6a018c2324007800236d407c8011000e3d442328fa9061100460008005040a243c0e886bb0c5e36d407c80270b26227412790351a2a2e74029400780020014102890f03a21aec3178db5020a233c03d80f9153a03bc1c28027000e1314264854f11b63e342a48905206a067c0ce847b122a09e486a80810c22073c0928331003e0a94415890a800f0004002890f03a21aec3178db501f2009c0038931047a236c0d78473206a345402940079652310c59940018002001c00a800704aa0004008803d031623247748d6f02ee0eec011820b1a12131449881cc8023001c12a8017055a000410286d90b260a4c1488d09051e0abc00880df0c4e458c3c580311366372483085b1014e0732018c001000e081400b86d90b260abc15680df05220a3c8b1878b01a616c200bc001000e037c5d1801581f245ba008c25501be08140138599086e376c36c8ba322de02641b24007800e00440008015040a))) (q (q (ReplayFast.packedGroup 4 0x1e00283bb002601cc037806b001e00440138009121200bc003838116360b9416f8b1519da2c5a003c005001e0024484800704720b4c58b82db05be2c5458d82b90c8a0c8c08d8014802f0b9458d401380e601bc0078011004e005c04a800d163900460078005077a000401382750dd600440008221002634ac661901c8027184c70285ba802300141db8001004e1b8c00880090002009c13a80130446082407486130dd5004e00880090002009c13a8cbf003e17fc307802704ea350463281b112dd00461de8004801b0fc41fb8042801300140088009001a43ec1de881880230adc00240098002009c13a800918b633dc73782230cee25f42b681210dc60472004c005001230f4025802d04460eec1de87eb1aca15b42328001004e1cec39b87470e7a02143994009800a01ac00c80270b4e041c1de8bdb0012004c1118061000a009c1de8bdb000202dc1dd82750021004e00283bd000202dc1dd802704ea15bc7318011801e00446d389750e6e1cec3a383af225d0046000802704ea1d3c7228758801f00040084009800a009c5ed8001016e169c0498c4700da01a46108bcf157e33b4166814f0ade35a414280130e66000401382751b4e286c5bb83cd12ae000c530800f135600245204019800a041c00c85690b59006600283bd0002) (ReplayFast.packedGroup 3 0x25400780091212004401382db05ca0b9c58b8b1b163e35dc1a685d50412086479c80ed0222007a009c005004a003c00489090022005c58a82db05ca2c5c58d834d03fa0e040488012802f00140128743002200540fe837b0652004a00ac00f0012242458d82e905be2c7c58b814f19da32443444013801e261457f81c31565000e04a800f001224240018015162d000e04a800f00122424001801105b60b7c00280271b7e02340114003800e003c23481a70006002404a8909002a004c8614015a02e447400b8b148027003c004890908d2009c58b801b05be00a458d4007812a01bc0078011000e00240b3802b0dd5)) (q (ReplayFast.packedGroup 1 0x25400780070026005c58a8005004a003c00489090022009c3a180151a660dec2ea8b170646353c1708b1d163e003425d800b1191005e0028003004a) (ReplayFast.packedGroup 0 0x1415b80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28060 : (runProg 6 (evenMask 217) (s28060,get4 s28060 0) p28060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h84 h90 h94 h100 h107 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u22 := (R (R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84) u86 86)
  have u29 := (R (R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u32 := (R (R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84) u96 96)
  have u36 := (R (R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84) u100 100)
  have u43 := (R (R (R (R (R Z4912 u14 14) u20 20) u78 78) u84 84) u107 107)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s28060 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,(R Z7217 u28 28),Z1235,Z1235⟩,Z2431,Z3412⟩,⟨⟨(R u7 Z339 7),Z5843,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z7451 u28 28),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2646,Z3738⟩,⟨⟨(R u108 Z581 108),Z6822,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1902,(R Z7689 u28 28),Z1902,Z1902⟩,Z2836,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6990,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2081 u100 100),(R u57 Z3022 57),(R (R Z5033 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z7255 u28 28),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R (R Z2477 u44 44) u64 64),Z3471⟩,⟨⟨Z387,Z6313,Z387,Z387⟩,⟨Z1712,Z7482,Z1712,Z1712⟩,Z2665,Z3805⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z6855,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z1945,(R Z7740 u28 28),Z1945,Z1945⟩,Z2864,Z4878⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7043 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2161,(R (R Z3093 u28 28) u64 64),(R (R Z5054 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5741,Z141,Z141⟩,⟨Z1381,(R Z7297 u28 28),Z1381,Z1381⟩,(R u121 Z2547 121),Z3594⟩,⟨⟨(R Z462 u14 14),Z6737,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1763,(R Z7568 u28 28),Z1763,Z1763⟩,(R Z2714 u84 84),Z3860⟩,⟨⟨(R u71 Z740 71),Z6889,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),(R Z7762 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2899 u64 64),(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u22 Z1082 22),Z7107,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u108 (R (R Z2290 u100 100) u107 107) 108),Z3256,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z7389,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R Z2608 u118 118) u122 122),Z3666⟩,⟨⟨Z525,Z6782,Z525,Z525⟩,⟨(R u36 Z1828 36),Z7635,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2770 u118 118) u125 125),Z3882⟩,⟨⟨(R Z806 u78 78),Z6909,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u36 Z2041 36),Z7798,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z2947 57),(R (R Z5006 u14 14) u78 78)⟩,⟨⟨(R u71 Z1163 71),Z7160,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2347 u125 125),Z3351,(R (R Z5177 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5482,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7237,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2443,Z3422⟩,⟨⟨(R u7 Z343 7),Z5852,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1666 1),Z7456,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,Z3760⟩,⟨⟨Z589,(R Z6839 u28 28),Z589,Z589⟩,⟨Z1911,(R Z7695 u28 28),Z1911,Z1911⟩,Z2851,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z6994 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u57 Z2089 57),(R u57 (R u43 Z3032 43) 57),(R (R Z5037 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5714,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),Z7265,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2489,Z3501⟩,⟨⟨(R u65 Z415 65),(R Z6549 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z7503,Z1729,Z1729⟩,(R u36 Z2669 36),Z3824⟩,⟨⟨(R u7 Z710 7),Z6864,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1963,(R Z7746 u28 28),Z1963,Z1963⟩,Z2869,Z4891⟩,⟨⟨(R Z969 u67 67),Z7051,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2171,(R u108 Z3107 108),(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5750,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1388,(R Z7322 u28 28),Z1388,Z1388⟩,Z2556,Z3615⟩,⟨⟨Z470,Z6743,Z470,Z470⟩,⟨(R u36 Z1771 36),(R Z7589 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z2718 u84 84) u100 100),Z3864⟩,⟨⟨(R u71 Z748 71),Z6893,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),Z7771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2910,(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R u7 Z1132 7),Z7121,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R Z2294 u100 100) 108),(R (R Z3260 u125 125) u128 128),(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5822,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z7413 u28 28),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,Z2613,Z3696⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z6788,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R u36 Z1837 36),(R Z7644 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u62 Z2780 62),Z3886⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6923,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u36 Z2048 36),Z7815,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u121 Z2957 121),(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R u71 Z1171 71),(R Z7178 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2360 62),Z3357,(R (R Z5182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1316 90),Z7246,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2451,Z3428⟩,⟨⟨(R u71 Z364 71),Z5860,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),Z7465,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2657,Z3778⟩,⟨⟨Z593,(R Z6845 u28 28),Z593,Z593⟩,⟨(R Z1921 u69 69),Z7716,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2855,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7017,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u121 Z2119 121),(R u121 Z3046 121),(R (R Z5043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1370,Z7271,Z1370,Z1370⟩,(R u57 Z2509 57),Z3527⟩,⟨⟨(R u65 Z424 65),Z6716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z7520,Z1755,Z1755⟩,Z2677,Z3832⟩,⟨⟨(R u7 Z719 7),Z6876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7751 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2875,Z4901⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R Z7072 u28 28),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R (R u43 Z2210 43) u44 44),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5101 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,Z5773,Z247,Z247⟩,⟨Z1392,(R Z7354 u28 28),Z1392,Z1392⟩,Z2581,Z3619⟩,⟨⟨(R u90 Z482 90),Z6753,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z7594 u28 28),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R Z2740 u61 61),Z3874⟩,⟨⟨Z758,Z6898,Z758,Z758⟩,⟨(R u71 Z2013 71),Z7780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4960 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z7128 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2318 u61 61),Z3319,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5832,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,(R Z7434 u28 28),Z1598,Z1598⟩,Z2632,Z3712⟩,⟨⟨Z547,(R Z6796 u28 28),Z547,Z547⟩,⟨Z1871,(R Z7650 u28 28),Z1871,Z1871⟩,(R u62 (R u22 Z2787 22) 62),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6957,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2064,Z7825,Z2064,Z2064⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨Z1182,Z7191,Z1182,Z1182⟩,(R u43 Z2402 43),Z3376,(R (R Z5186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5498,Z35,Z35⟩,⟨(R u90 Z1322 90),(R Z7250 u28 28),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2458,Z3446⟩,⟨⟨(R u71 Z368 71),Z5869,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1701 65),Z7472,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2661,Z3787⟩,⟨⟨Z638,Z6849,Z638,Z638⟩,⟨Z1925,(R Z7735 u28 28),Z1925,Z1925⟩,Z2859,Z4852⟩,⟨⟨(R Z943 u3 3),Z7028,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2136,(R u121 Z3059 121),(R (R Z5049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5736,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1376,Z7281,Z1376,Z1376⟩,(R u121 Z2538 121),Z3575⟩,⟨⟨(R u65 Z431 65),(R Z6721 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1759 u100 100),(R Z7526 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2693,Z3841⟩,⟨⟨(R u7 Z725 7),Z6885,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1984 7),(R Z7757 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2884,(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z7080,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u108 Z2281 108),(R (R Z3233 u61 61) u64 64),(R (R Z5145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z5781,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨(R u90 Z1436 90),(R Z7360 u28 28),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2590,Z3658⟩,⟨⟨(R u43 Z500 43),Z6758,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u36 Z1821 36),Z7603,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2761,Z3878⟩,⟨⟨(R Z780 u14 14),Z6902,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2021 71),Z7789,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z7135 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2342 u110 110) u125 125),Z3333,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5836,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z7444 u28 28),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2642,Z3719⟩,⟨⟨(R u108 Z576 108),Z6813,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1895 u5 5),Z7676,(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2825,(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6973,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2076,Z7842,Z2076,Z2076⟩,Z3018,(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z7197,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R u43 Z2414 43),Z3385,(R (R Z5190 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5468,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z7227,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2435,Z3413⟩,⟨⟨(R u7 Z340 7),Z5846,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z7452 u28 28),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,Z2647,Z3754⟩,⟨⟨(R u108 Z582 108),Z6827,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1903,(R Z7690 u28 28),Z1903,Z1903⟩,Z2842,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z859,Z6991,Z859,Z859⟩,(R Z2082 u100 100),(R u57 Z3029 57),(R (R Z5034 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5709,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z7258,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R Z2480 u44 44) u64 64),Z3472⟩,⟨⟨(R u1 Z389 1),(R Z6409 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u36 Z1723 36),Z7488,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2666,Z3806⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6856,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1951,(R Z7741 u28 28),Z1951,Z1951⟩,Z2865,Z4882⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7045,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2162 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5747,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1384,Z7299,Z1384,Z1384⟩,(R u121 Z2548 121),Z3596⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z6738 u28 28),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1764 u100 100),Z7572,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2715 u84 84) u100 100),Z3861⟩,⟨⟨(R u71 Z742 71),Z6890,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),(R Z7766 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2900 u64 64),(R (R (R (R Z4918 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u22 Z1088 22),Z7111,(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u108 (R Z2291 u107 107) 108),Z3257,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5819,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z7401 u28 28),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2610 u122 122),Z3668⟩,⟨⟨Z531,(R Z6783 u28 28),Z531,Z531⟩,⟨(R u36 Z1830 36),Z7638,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2771 u125 125),Z3883⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z6911,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u36 Z2042 36),Z7801,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5008 u14 14) u78 78)⟩,⟨⟨(R u71 Z1165 71),Z7164,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2351 62),Z3352,(R (R Z5178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),(R Z7238 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2448 u107 107),Z3424⟩,⟨⟨(R u71 Z361 71),Z5855,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),Z7458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,Z3762⟩,⟨⟨(R u108 Z590 108),(R Z6840 u28 28),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1914,Z7710,Z1914,Z1914⟩,Z2852,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z6995 u28 28),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u57 (R u43 Z2095 43) 57),(R u57 Z3033 57),(R (R Z5039 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),Z7266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2498 108),Z3503⟩,⟨⟨(R u65 Z418 65),Z6573,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1743,Z7510,Z1743,Z1743⟩,Z2671,Z3825⟩,⟨⟨(R u7 Z713 7),Z6866,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7747 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2872,Z4893⟩,⟨⟨Z1023,(R Z7058 u28 28),Z1023,Z1023⟩,(R u108 Z2177 108),(R u108 Z3117 108),(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5752,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1389,Z7332,Z1389,Z1389⟩,Z2560,Z3616⟩,⟨⟨(R u90 Z476 90),Z6745,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z7590 u28 28),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,Z2719,Z3866⟩,⟨⟨(R u71 Z749 71),Z6894,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2007 71),Z7774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2911,(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),Z7123,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,(R (R Z3261 u125 125) u128 128),(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1560 32),Z7423,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2619,Z3707⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z6791,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z7645 u28 28),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R u62 (R u22 Z2781 22) 62),(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z811,(R Z6936 u28 28),Z811,Z811⟩,⟨Z2054,Z7816,Z2054,Z2054⟩,(R u121 Z2961 121),(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R u71 Z1172 71),Z7179,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2362 62),Z3372,(R (R Z5183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1317 90),Z7247,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2452 u107 107),Z3441⟩,⟨⟨(R u71 Z365 71),Z5864,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1695 65),Z7466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,Z3780⟩,⟨⟨Z599,(R Z6846 u28 28),Z599,Z599⟩,⟨(R Z1922 u69 69),Z7726,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2856,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z7020,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u121 Z2126 121),(R u121 Z3048 121),(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1372,Z7273,Z1372,Z1372⟩,(R u57 Z2512 57),Z3528⟩,⟨⟨(R u65 Z427 65),Z6717,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1756,(R Z7522 u28 28),Z1756,Z1756⟩,(R u36 Z2678 36),Z3835⟩,⟨⟨(R u7 Z720 7),Z6881,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7752 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2876,(R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z7074,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R (R u43 Z2212 43) u44 44),Z3211,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5777,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1393,(R Z7355 u28 28),Z1393,Z1393⟩,Z2582,Z3620⟩,⟨⟨(R u90 Z486 90),(R Z6754 u28 28),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7595 u28 28),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R Z2741 u61 61),Z3875⟩,⟨⟨(R u32 Z764 32),Z6899,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u71 Z2016 71),Z7781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R u7 Z1143 7),(R Z7129 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2332,Z3321,(R (R Z5169 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z7435,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2634,Z3713⟩,⟨⟨Z548,Z6799,Z548,Z548⟩,⟨Z1879,Z7654,Z1879,Z1879⟩,(R u62 Z2789 62),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z6961 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2070,Z7830,Z2070,Z2070⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5017 u14 14) u78 78)⟩,⟨⟨(R u32 (R u22 Z1184 22) 32),(R Z7192 u28 28),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,Z2404,Z3380,(R (R Z5187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z7251 u28 28),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,Z2463,Z3449⟩,⟨⟨(R u71 Z369 71),Z5871,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),Z7473,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2662,Z3789⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z6851,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨Z1928,(R Z7736 u28 28),Z1928,Z1928⟩,Z2860,Z4854⟩,⟨⟨Z956,Z7029,Z956,Z956⟩,(R Z2157 u44 44),(R Z3069 u107 107),(R (R Z5050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1377,Z7285,Z1377,Z1377⟩,(R u121 Z2541 121),Z3578⟩,⟨⟨Z436,Z6723,Z436,Z436⟩,⟨(R Z1760 u100 100),(R Z7529 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2694,Z3854⟩,⟨⟨(R u71 Z733 71),Z6886,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1986 7),(R Z7758 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2885,(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u22 Z1077 22),Z7083,(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u108 Z2284 108),(R (R Z3234 u61 61) u64 64),(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z5784,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R (R Z1445 u84 84) u96 96),Z7367,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2596,Z3661⟩,⟨⟨(R u43 Z503 43),Z6759,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u36 Z1822 36),Z7613,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2766 u118 118) u125 125),Z3879⟩,⟨⟨Z791,Z6903,Z791,Z791⟩,⟨(R u71 Z2022 71),Z7795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57),(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R u7 Z1149 7),Z7143,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2344 u110 110) u125 125),Z3335,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5837,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1605 u93 93),(R Z7445 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2643,Z3722⟩,⟨⟨Z578,Z6816,Z578,Z578⟩,⟨(R Z1897 u5 5),Z7679,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2826,(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),Z6979,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2077 u100 100),Z7846,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3019 57),(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),Z7200,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2425,Z3386,(R (R Z5191 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7232,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2437,Z3415⟩,⟨⟨(R u7 Z341 7),Z5848,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1659,Z7453,Z1659,Z1659⟩,Z2648,Z3756⟩,⟨⟨(R u108 Z585 108),(R Z6829 u28 28),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1905,(R Z7691 u28 28),Z1905,Z1905⟩,Z2848,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6992 u28 28),Z864,Z864⟩,Z2083,(R u57 (R u43 Z3030 43) 57),(R (R Z5035 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,Z7260,Z1341,Z1341⟩,(R u108 Z2485 108),Z3498⟩,⟨⟨(R u1 Z392 1),Z6413,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u36 Z1724 36),(R Z7491 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2667,Z3822⟩,⟨⟨Z705,Z6858,Z705,Z705⟩,⟨Z1954,(R Z7742 u28 28),Z1954,Z1954⟩,Z2866,Z4886⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7046,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u108 Z2164 108),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5056 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,Z5748,Z178,Z178⟩,⟨Z1386,Z7300,Z1386,Z1386⟩,(R u121 Z2550 121),Z3613⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z6740,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1765,(R Z7578 u28 28),Z1765,Z1765⟩,(R (R Z2716 u84 84) u100 100),Z3862⟩,⟨⟨(R u71 Z745 71),(R Z6891 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),(R Z7768 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2902 u64 64),(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R u22 Z1098 22) u30 30),Z7113,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R (R Z3258 u125 125) u128 128),(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5820,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,Z7402,Z1553,Z1553⟩,(R (R Z2611 u118 118) u122 122),Z3670⟩,⟨⟨(R Z540 u67 67),Z6785,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u36 Z1831 36),Z7641,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 Z2774 62),Z3884⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z6912,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2044,Z7802,Z2044,Z2044⟩,(R u121 Z2955 121),(R (R Z5009 u14 14) u78 78)⟩,⟨⟨(R u71 Z1167 71),Z7165,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2354 62),Z3353,(R (R Z5180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),Z7240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2449 u107 107),Z3425⟩,⟨⟨(R u71 Z362 71),Z5857,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1689 65),Z7459,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,Z3763⟩,⟨⟨(R u108 Z591 108),(R Z6841 u28 28),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1919 u69 69),Z7711,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2853,(R (R Z4764 u20 20) u84 84)⟩,⟨⟨Z917,(R Z6996 u28 28),Z917,Z917⟩,(R u121 Z2115 121),(R u57 (R u43 Z3034 43) 57),(R (R Z5040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1368,Z7267,Z1368,Z1368⟩,(R (R Z2504 u110 110) u128 128),Z3505⟩,⟨⟨(R u65 Z421 65),Z6593,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1744,(R Z7512 u28 28),Z1744,Z1744⟩,(R u36 Z2672 36),Z3829⟩,⟨⟨(R u7 Z714 7),Z6867,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1973 u118 118),(R Z7748 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2873,Z4894⟩,⟨⟨(R u29 (R u22 Z1025 22) 29),Z7070,(R u29 (R u22 Z1025 22) 29),(R u29 (R u22 Z1025 22) 29)⟩,(R (R Z2187 u110 110) u122 122),(R (R Z3119 u122 122) u128 128),(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5761,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1390,Z7340,Z1390,Z1390⟩,Z2566,Z3617⟩,⟨⟨(R u90 Z480 90),Z6746,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z7591 u28 28),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z2723,Z3868⟩,⟨⟨(R u71 Z751 71),Z6895,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2010 71),Z7777,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2914,(R (R Z4958 u14 14) u78 78)⟩,⟨⟨(R u7 Z1137 7),Z7126,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,(R Z3263 u125 125),(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1566 29),Z7425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2620,Z3708⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6794,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z7646 u28 28),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,(R u62 Z2783 62),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z6944,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2058,Z7817,Z2058,Z2058⟩,(R u121 Z2962 121),(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R u71 Z1174 71),Z7185,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2365 62),Z3373,(R (R Z5184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5496,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z7248 u28 28),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R Z2453 u107 107),Z3443⟩,⟨⟨(R u71 Z366 71),Z5866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1698 65),Z7469,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z3782⟩,⟨⟨(R u29 Z615 29),(R Z6847 u28 28),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1923 u69 69),(R Z7733 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2857,Z4811⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z7021,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u121 Z2128 121),(R u121 Z3055 121),(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,Z7276,Z1373,Z1373⟩,(R u57 Z2518 57),Z3572⟩,⟨⟨(R u65 Z428 65),Z6719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1757,(R Z7523 u28 28),Z1757,Z1757⟩,(R u36 Z2680 36),Z3837⟩,⟨⟨(R u7 Z722 7),Z6882,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R Z7753 u28 28),Z1977,Z1977⟩,Z2877,(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z7075,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,(R (R u43 Z2213 43) u44 44),Z3231,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z5778,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨(R u90 Z1423 90),(R Z7357 u28 28),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2586,Z3653⟩,⟨⟨(R Z488 u78 78),Z6756,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7596 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2757,Z3876⟩,⟨⟨(R u32 Z775 32),Z6900,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u71 Z2018 71),Z7784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2927 u118 118),(R (R Z4963 u14 14) u78 78)⟩,⟨⟨(R u7 Z1145 7),(R Z7130 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2334,Z3326,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5834,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1601 u93 93) u96 96),Z7442,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2635,Z3716⟩,⟨⟨Z551,Z6804,Z551,Z551⟩,⟨(R Z1893 u5 5),Z7657,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u62 (R u22 Z2790 22) 62),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z6971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2071,Z7834,Z2071,Z2071⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5018 u14 14) u78 78)⟩,⟨⟨(R u32 (R u22 Z1197 22) 32),Z7194,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,(R u43 Z2407 43),Z3382,(R (R Z5188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5502,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z7252 u28 28),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2469,Z3469⟩,⟨⟨(R u71 Z370 71),Z5872,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),Z7480,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,Z3801⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z6853,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1931,(R Z7738 u28 28),Z1931,Z1931⟩,Z2862,Z4856⟩,⟨⟨Z958,Z7036,Z958,Z958⟩,(R Z2159 u44 44),Z3071,(R (R Z5051 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1378,Z7286,Z1378,Z1378⟩,(R u121 Z2542 121),Z3589⟩,⟨⟨Z440,Z6729,Z440,Z440⟩,⟨(R Z1761 u100 100),(R Z7530 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2697,Z3858⟩,⟨⟨(R u71 Z736 71),Z6887,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1987 7),(R Z7760 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2888,(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u22 Z1079 22),Z7084,(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u108 Z2287 108),Z3254,(R (R Z5147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5786,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u29 Z1461 29),Z7378,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2602,Z3663⟩,⟨⟨(R Z514 u3 3),Z6762,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u36 Z1824 36),(R Z7633 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2767 u118 118) u125 125),Z3880⟩,⟨⟨Z802,Z6905,Z802,Z802⟩,⟨(R u71 Z2023 71),Z7796,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57),(R (R Z5004 u14 14) u78 78)⟩,⟨⟨(R u71 Z1158 71),Z7153,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2345 u110 110) u125 125),Z3337,(R (R Z5175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5838,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1614 32),(R Z7446 u28 28),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2644,Z3735⟩,⟨⟨(R u108 Z579 108),Z6818,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1898,Z7681,Z1898,Z1898⟩,Z2827,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),Z6980,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u100 100),Z7847,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3020 57),(R (R Z5030 u14 14) u78 78)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),Z7203,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2429,Z3388,(R (R Z5192 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7233,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2441,Z3417⟩,⟨⟨(R u7 Z342 7),Z5849,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),Z7454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2649,Z3759⟩,⟨⟨(R u108 Z587 108),Z6837,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1909,(R Z7692 u28 28),Z1909,Z1909⟩,Z2850,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z6993 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u57 (R u43 Z2086 43) 57),(R u57 Z3031 57),(R (R Z5036 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,Z7262,Z1358,Z1358⟩,(R u108 Z2487 108),Z3500⟩,⟨⟨(R u1 Z398 1),(R Z6493 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u36 Z1726 36),(R Z7502 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2668,Z3823⟩,⟨⟨(R u7 Z707 7),Z6861,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1957,(R Z7743 u28 28),Z1957,Z1957⟩,Z2868,Z4888⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7048,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u108 Z2166 108),(R u108 Z3105 108),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5749,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1387,Z7302,Z1387,Z1387⟩,(R u121 Z2551 121),Z3614⟩,⟨⟨(R u90 Z469 90),Z6741,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u43 (R u36 Z1770 36) 43),(R Z7588 u28 28),(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,(R (R Z2717 u84 84) u100 100),Z3863⟩,⟨⟨(R u71 Z746 71),Z6892,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),Z7769,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2904 u64 64),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1129,Z7115,Z1129,Z1129⟩,(R u108 (R (R Z2293 u100 100) u107 107) 108),(R (R Z3259 u125 125) u128 128),(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5821,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z7406,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,(R (R Z2612 u118 118) u122 122),Z3675⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z6786,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u36 Z1834 36),(R Z7643 u28 28),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u62 Z2777 62),Z3885⟩,⟨⟨(R Z809 u96 96),Z6919,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z2047 36),Z7810,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z2956 121),(R (R Z5010 u14 14) u78 78)⟩,⟨⟨(R u71 Z1169 71),Z7172,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2356 62),Z3355,(R (R Z5181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z7243,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R Z2450 u107 107),Z3427⟩,⟨⟨(R u71 Z363 71),Z5858,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),Z7461,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,Z3776⟩,⟨⟨(R u108 Z592 108),(R Z6843 u28 28),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1920 u69 69),Z7713,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2854,(R (R Z4765 u20 20) u84 84)⟩,⟨⟨Z928,(R Z6999 u28 28),Z928,Z928⟩,(R u121 Z2117 121),(R u121 Z3045 121),(R (R Z5041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5728,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,Z7270,Z1369,Z1369⟩,Z2507,Z3506⟩,⟨⟨(R u65 Z422 65),Z6713,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1746,Z7513,Z1746,Z1746⟩,(R u36 Z2674 36),Z3830⟩,⟨⟨(R u7 Z716 7),Z6875,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7749 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2874,Z4899⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z7071,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,(R u43 Z2207 43),(R u62 Z3191 62),(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z5766,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1391,Z7351,Z1391,Z1391⟩,Z2576,Z3618⟩,⟨⟨Z481,Z6749,Z481,Z481⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7592 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2735,Z3873⟩,⟨⟨Z754,Z6896,Z754,Z754⟩,⟨(R u71 Z2012 71),Z7779,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2923,(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R u7 Z1139 7),Z7127,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2316 u61 61),Z3317,(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5831,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,Z7429,Z1597,Z1597⟩,Z2623,Z3710⟩,⟨⟨Z546,Z6795,Z546,Z546⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z7647 u28 28),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,(R u62 Z2786 62),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),Z6950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2059,Z7824,Z2059,Z2059⟩,(R u121 Z2963 121),(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R u71 Z1175 71),Z7188,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3375,(R (R Z5185 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5497,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z7249 u28 28),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,Z2454,Z3445⟩,⟨⟨(R u71 Z367 71),Z5868,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1700 65),Z7471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z3786⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z6848,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1924,(R Z7734 u28 28),Z1924,Z1924⟩,Z2858,Z4812⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7024,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R Z2131 u107 107),(R u121 Z3057 121),(R (R Z5048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,Z7278,Z1375,Z1375⟩,(R u121 Z2535 121),Z3574⟩,⟨⟨(R u65 Z430 65),Z6720,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1758,(R Z7524 u28 28),Z1758,Z1758⟩,(R u36 Z2683 36),Z3840⟩,⟨⟨(R u7 Z723 7),Z6884,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1981 7),(R Z7754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2878,(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z7077,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R u108 Z2280 108),(R (R Z3232 u61 61) u64 64),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z5779,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u90 Z1424 90),(R Z7359 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2589,Z3656⟩,⟨⟨Z493,Z6757,Z493,Z493⟩,⟨(R u36 Z1819 36),Z7598,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2758,Z3877⟩,⟨⟨(R u32 Z777 32),Z6901,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u71 Z2019 71),Z7788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4964 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z7132 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3328,(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,Z5835,Z334,Z334⟩,⟨(R (R Z1602 u93 93) u96 96),Z7443,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2640,Z3718⟩,⟨⟨Z557,(R Z6808 u28 28),Z557,Z557⟩,⟨(R Z1894 u5 5),Z7668,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u62 (R u22 Z2792 22) 62),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z6972 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2072,Z7836,Z2072,Z2072⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5019 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z7195,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R u43 Z2413 43),Z3384,(R (R Z5189 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1328 90),(R Z7254 u28 28),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2475 u44 44) u64 64),Z3470⟩,⟨⟨Z386,(R Z6309 u28 28),Z386,Z386⟩,⟨Z1706,Z7481,Z1706,Z1706⟩,Z2664,Z3803⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z6854,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1937,(R Z7739 u28 28),Z1937,Z1937⟩,Z2863,Z4876⟩,⟨⟨Z961,Z7042,Z961,Z961⟩,(R Z2160 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z5052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5740,Z87,Z87⟩,⟨Z1379,Z7292,Z1379,Z1379⟩,(R u121 Z2544 121),Z3591⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z6731,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1762 u100 100),Z7547,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2703,Z3859⟩,⟨⟨(R u71 Z739 71),Z6888,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),(R Z7761 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2897,(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u22 Z1080 22),(R Z7097 u28 28),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u108 (R (R Z2289 u100 100) u107 107) 108),Z3255,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5817,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z7385,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R (R Z2607 u118 118) u122 122),Z3665⟩,⟨⟨Z522,(R Z6769 u28 28),Z522,Z522⟩,⟨(R u36 Z1825 36),Z7634,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2769 u118 118) u125 125),Z3881⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6906,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2030,Z7797,Z2030,Z2030⟩,(R u57 Z2945 57),(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R u71 Z1161 71),Z7156,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2346 u110 110) u125 125),Z3341,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5842,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z7448 u28 28),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,Z2645,Z3737⟩,⟨⟨Z580,(R Z6819 u28 28),Z580,Z580⟩,⟨Z1899,(R Z7688 u28 28),Z1899,Z1899⟩,Z2830,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z6983,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2079 u100 100),(R u57 (R u43 Z3021 43) 57),(R (R Z5032 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z7204,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2430,Z3390,Z5459⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28060 ok28060)
