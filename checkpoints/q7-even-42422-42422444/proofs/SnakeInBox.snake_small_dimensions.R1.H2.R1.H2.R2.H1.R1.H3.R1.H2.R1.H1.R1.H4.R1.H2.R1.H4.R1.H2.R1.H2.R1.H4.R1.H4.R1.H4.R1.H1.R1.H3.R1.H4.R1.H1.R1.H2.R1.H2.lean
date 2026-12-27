import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s37853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 7453367401470543560740) (lf 90117)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 954863182198407222) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1103489671180615706) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3211615) (lf 8560262132181328658494) (lf 1155085)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058123378647646346) (lf 7822338327135587500096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549880550) (lf 1103509466550960216) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 99516339626131) (lf 15301640203) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996995733) (lf 14227865684) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 1117012562409111624) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 112156629106699) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 1116987273641721900) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865737) (lf 8634112174264247173210) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 7674584206371291693076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7969822193439333613606) (lf 1204363)) (node (lf 1026919682161262724) (lf 7822284264148849655836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 9150548930943806783542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727093284) (lf 1103483074781839396) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 12214403126) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7674566185375712411656) (lf 15906726061) (lf 15906726061))) (node (node (lf 1499295) (lf 1116987274916986924) (lf 1499295) (lf 1499295)) (node (lf 16577405111) (lf 136354072559706) (lf 16577405111) (lf 16577405111)) (node (lf 1531272257522516036) (lf 954875277631717452) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 6789122472035066576908) (lf 8121147479) (lf 8121147479))) (node (node (lf 6936696433977169445004) (lf 117654187327499) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691372703) (lf 8412580087702768582708) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350227) (lf 9150666049822886068324) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8560262121186212380714) (lf 4630683653)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 8412580091001303466042) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238713586335782) (lf 1103483075184492586) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 128655343566906) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 1053947873035288640) (lf 5436465227) (lf 5436465227)) (node (lf 1974447) (lf 7231952413996934955016) (lf 1974447) (lf 1974447))) (node (node (lf 1777849) (lf 102263910105146) (lf 1777849) (lf 1777849)) (node (lf 136901614297269) (lf 810742497369554988) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 981901273442500692) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 6789194529629104635916) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966595743) (lf 1053967664244621323) (lf 14966595743) (lf 14966595743)) (node (lf 35737953509409) (lf 9150503893848021368884) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853149) (lf 1103500665089097736) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 8560027928508030550048) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3473749) (lf 7969885253729721565240) (lf 1122313)) (node (lf 1417261) (lf 8634112140179386712092) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 9150548933142830039098) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 1103503966845255736) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1466515) (lf 1116978477548142603) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 14362001480) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1080976068271767624) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 7969930263337716285448) (lf 16175145169) (lf 16175145169))) (node (node (lf 85232590957989897410068490) (lf 1053947875249963072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 8855301941074556616748) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631495) (lf 9150566962934502342742) (lf 122609976631495) (lf 122609976631495)) (node (lf 134156258083004) (lf 6789095454835348815892) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 106113677910173) (lf 112160655638556) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 9150611980239078457396) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 1103503963892465676) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 7969930276531855818784) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 7969885242734605287460) (lf 155655)) (node (lf 10773132750418740527108) (lf 819740898920677404) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943860034904068) (lf 1080963973643829302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772475619) (lf 1103472079396962336) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 7674755369545411149892) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 8412634137495366893632) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018786078794) (lf 5903588682303826657288) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 12147990677) (lf 15704612970) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 131955623329876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 131948912312392) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635348) (lf 1080976068271767563) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 9150404814656219037748) (lf 12684992669) (lf 12684992669)) (node (lf 12691900407449987498056) (lf 1035953265466703968) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3383707) (lf 7674674278363839266836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7674728331454972461094) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8412580074508629049372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1035927976699232310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 1103492970386636836) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 1450159) (lf 119858981978166) (lf 1450159) (lf 1450159)) (node (lf 130306155323589) (lf 8486466149786613104704) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 7231862342004387381256) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429708435) (lf 954862082686615563) (lf 14429708435) (lf 14429708435)) (node (lf 16577454263) (lf 16107044960) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 981896875395989580) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7674566187574735667212) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414155484147122316) (lf 1117010364661170262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 9150449850652492824628) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733373595) (lf 1103458883646619656) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 7231862351899992031258) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 7674728336952530599984) (lf 11074084997)) (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745223) (lf 981886979388538938) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1103483075587145776) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989323) (lf 8634103152771341254720) (lf 6375989323) (lf 6375989323)) (node (lf 1925327) (lf 7231979435594699227144) (lf 1925327) (lf 1925327))) (node (node (lf 12416360585) (lf 102263910301754) (lf 12416360585) (lf 12416360585)) (node (lf 12953526453) (lf 819749696624312364) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470535) (lf 1035944469373648980) (lf 52232641470535) (lf 52232641470535)) (node (lf 136904835801273) (lf 7231952416195958210572) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1564831) (lf 1117018061242564708) (lf 1564831) (lf 1564831)) (node (lf 106115691421857) (lf 963869282746941492) (lf 106115691421857) (lf 106115691421857)) (node (lf 995415378645057692) (lf 1103466580496564236) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3178785) (lf 7231952427191074488352) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 8560199078488010473528) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 9150611983537613340730) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 1103500669115629636) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 12080021515) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 15435874376) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 116554675683400) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 5903624713299868942348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407060603027) (lf 116553870278663) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1116987273641525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577716439) (lf 1080981565830070358) (lf 16577716439) (lf 16577716439)) (node (lf 1827007) (lf 7674539170375017906196) (lf 1827007) (lf 1827007))) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 7084387493895012302902) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 1103473178103300116) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 6789167521225479897124) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 8560262117887677497380) (lf 286739)) (node (lf 125906229436579) (lf 8486322014807327686684) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 1103492970118201376) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 3457381) (lf 7969930297422576746566) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 12080382004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920104460) (lf 9150503900445091135552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630361895557480490) (lf 5903624711100845686792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295670933) (lf 16644137080) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1080989262411497544) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 963886877818667092) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 8855274923874838855732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885015) (lf 1053968763756265568) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 7969885233938512265236) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7969786166841337839658) (lf 872488965)) (node (lf 127005875298467) (lf 85768350007324) (lf 127005875298467) (lf 127005875298467)) (node (lf 117661570228418) (lf 9150611981338590085174) (lf 117661570228418) (lf 117661570228418)) (node (lf 9003074085041039229124) (lf 1103509463061299236) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 981890278326222912) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175161575) (lf 6789149491433807593480) (lf 16175161575) (lf 16175161575))) (node (node (lf 1220745) (lf 1026919677798285323) (lf 1220745) (lf 1220745)) (node (lf 35737953558581) (lf 136354743648356) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 1053954470105055308) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 7969732107153134878732) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 98962489540660) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 1103472077786349576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 7674674281662374150170) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 7969849224932702535736) (lf 13221601413)) (node (lf 129205167038635) (lf 981870487116922908) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1080966172667084858) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 1103500667773452336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 10469212171) (lf 5436219409) (lf 5436219409)) (node (lf 131954281685166) (lf 12885688384) (lf 131954281685166) (lf 131954281685166)) (node (lf 14966989007) (lf 8855473088855513284672) (lf 14966989007) (lf 14966989007)) (node (lf 1080992568866095278) (lf 7305793433487435923464) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 14563942537) (lf 1116994971498381370) (lf 14563942537) (lf 14563942537)) (node (lf 1116998273120780468) (lf 9150422824656682041388) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104419557713788998) (lf 8634103163766457532500) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9187586568371679461560) (lf 8191183108030599725068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 35736342749213) (lf 1117024657037197323) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 981883681256456244) (lf 106115557105825) (lf 106115557105825)) (node (lf 12913153249393756454942) (lf 1103475376589717516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 7305793446681575456800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106507) (lf 3227993) (lf 8560262128882793775160) (lf 106507)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 963875879145504832) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404901) (lf 1103496271203270726) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122309) (lf 12886040640) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 116561923440716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1080980466318344264) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 6443040779) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 8634031084182186917932) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348821) (lf 9150639020528540401750) (lf 53332287348821) (lf 53332287348821)) (node (lf 991297) (lf 6272613642368306118676) (lf 991297) (lf 991297))) (node (node (lf 11208532131) (lf 136349911810076) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1103489670777962516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 7969786163542802956324) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 7231952430489609371686) (lf 1138821)) (node (lf 125906229436549) (lf 8855274910680699322396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 9150539923744552026166) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731139018789) (lf 1103509462792863776) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891447050372) (lf 3408231) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301387) (lf 8412670166292385923136) (lf 121510062301387) (lf 121510062301387)) (node (lf 1062978719843958954) (lf 6789095448238279049224) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117110136283269) (lf 94567328907308) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639155) (lf 125358956118106) (lf 12416639155) (lf 12416639155)) (node (lf 8043744303020015894674) (lf 1117019159478976584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 7969687071156861091852) (lf 2007253) (lf 2007253))) (node (node (lf 88521223348365) (lf 1080980468130512980) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 7822284277342989189172) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 1117021358502264928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 8560118005998136262698) (lf 1409392645)) (node (lf 126456052433063) (lf 8633995046589074866204) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575865442498) (lf 864793387868880954) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9003074085041038983332) (lf 1103496269055787046) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695903) (lf 3539315) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 12482838586) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 8855419045659984740416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974503) (lf 7674611221371986198536) (lf 1974503) (lf 1974503))) (node (node (lf 1515681) (lf 981884783653765174) (lf 1515681) (lf 1515681)) (node (lf 1405158271937331252) (lf 131957099724906) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9003002018649834406036) (lf 963886874932985940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 128652189450336) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 1080962874132201524) (lf 35738356228145) (lf 35738356228145)) (node (lf 990912328639266970) (lf 1103489669972656136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 7674755346455666966554) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7674728341350577111096) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 1053928081825988636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 8855392020763685584954) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076843046387410583718) (lf 1103490772705525816) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 864776899690758172) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 131954281152576) (lf 3959857203) (lf 3959857203)) (node (lf 1695947) (lf 9150666030031676768320) (lf 1695947) (lf 1695947)) (node (lf 7583965233) (lf 8560172030501967134728) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269787) (lf 105559559241735) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 7896071249239915102252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967054551) (lf 9150639019429028773972) (lf 14967054551) (lf 14967054551)) (node (lf 2007229) (lf 5903651739295679725588) (lf 2007229) (lf 2007229))) (node (node (lf 10625756950164884652048) (lf 100066027552796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194305052832) (lf 1053941275965521972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14967070927) (lf 1103490769752735756) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 7674737335355692335136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155211) (lf 3473755) (lf 8560172060188781084734) (lf 1155211)) (node (lf 103915460059277) (lf 125355869110316) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 1035933474257174592) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 1103496271471706186) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645553156100) (lf 14228217940) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1387139475112869908) (lf 126457528238156) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 131955422773452) (lf 1117010363385823304) (lf 131955422773452) (lf 131955422773452)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 131948912115723) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 981879283209945132) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769431) (lf 1053962166686449754) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 7305631310497920057364) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 774704904257503260) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8412580088802280210486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 1103500665894404116) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7674674287159932289060) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 7674728330355460833316) (lf 155653)) (node (lf 8338730055520019054755) (lf 810733701276532764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 100062001168438) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 1103490770692259866) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217805837) (lf 3277151) (lf 7674737355146901635140) (lf 42334217805837)) (node (lf 130304007577741) (lf 100067638165556) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 7896125303430559924288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880548) (lf 1103509466953613406) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 125351037239368) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 8559955859918876213260) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 112159514951756) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 9150638997438796218412) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769417) (lf 9150621008329054142554) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 7969732111551181389844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8191183122324250886182) (lf 1335435)) (node (lf 8412526040113556504708) (lf 7896071240443822080028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 981884780768084022) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108474425541) (lf 1103486373316771876) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 112162400469046) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849485) (lf 8043744292016778559552) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 7969714090555602108424) (lf 16175177957) (lf 16175177957))) (node (node (lf 1761439) (lf 819754097556504628) (lf 1761439) (lf 1761439)) (node (lf 12819292339) (lf 15301640288) (lf 12819292339) (lf 12819292339)) (node (lf 1531272257522515988) (lf 8634031101774372962380) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 7010483400919983849484) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117288054694580748428) (lf 117657073090646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575607) (lf 8486367063997741006900) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350219) (lf 9150639029324633423974) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 7453205266386399789082) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 7674674293757002055728) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8486457122796149047324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 8633941019886220738618) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238713586106406) (lf 1103490771766001706) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 131953878499386) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 1080969471202164800) (lf 5436465223) (lf 5436465223)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351))) (node (node (lf 10805747849) (lf 954865381221548043) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 8633886968994110799916) (lf 12953526455) (lf 12953526455)) (node (lf 48934106587207) (lf 8634058127770183745620) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121032761) (lf 7674638245168773726220) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302683) (lf 1080989262411497483) (lf 1302683) (lf 1302683)) (node (lf 4362543137) (lf 7896161325630509187124) (lf 4362543137) (lf 4362543137)) (node (lf 14832804045) (lf 1103503963624030216) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 6789149504627947126816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 8191246182614638837816) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 8855491083462813499420) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 1053944574500405306) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 1103509464403476536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1728659) (lf 1116978478823964700) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 14630469704) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 1117004865827602504) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145137) (lf 8560226073697495678984) (lf 16175145137) (lf 16175145137))) (node (node (lf 102815008792731) (lf 1080969473014235200) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 9150449846254446313516) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038163) (lf 1026938369496318038) (lf 14967038163) (lf 14967038163)) (node (lf 2023647) (lf 7010456383720266088468) (lf 2023647) (lf 2023647))) (node (node (lf 12953329823) (lf 116558702215196) (lf 12953329823) (lf 12953329823)) (node (lf 5033730115) (lf 8634112153373526245428) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1103509461450686476) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 8560226086891635212320) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 8560181053094384680996) (lf 155659)) (node (lf 10773348923200854310916) (lf 7527091322972686172188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 1116992771199664182) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1103478676466827296) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136196747268) (lf 3375461) (lf 7969930296323065118788) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8486421113790339317824) (lf 42336231399437) (lf 42336231399437)) (node (lf 199018786078762) (lf 6789032397843495747592) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14295474325) (lf 16107044875) (lf 14295474325) (lf 14295474325)) (node (lf 9002839869819446395028) (lf 136353669906516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 136347495694408) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084401006900703232156) (lf 7084387492795500675124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12691900407449987481672) (lf 1053967664244621408) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7674737338654227218470) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8633941003393546321948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1053942375477149750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1103496268921569316) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647199) (lf 3408241) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 12214599734) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 8634040102376557953088) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 7305649318299359805448) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429905055) (lf 963869282075574283) (lf 14429905055) (lf 14429905055)) (node (lf 16577388711) (lf 16643981408) (lf 16577388711) (lf 16577388711)) (node (lf 119311307530389) (lf 9150566957436944203852) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040055) (lf 7969714092754625363980) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615890572) (lf 119853210615819) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 918833285130944564) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 1103463281693196296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 6789149501329412243482) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 7674737344151785357360) (lf 13221568645)) (node (lf 129204361732267) (lf 963856088607408156) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964745) (lf 102261024423994) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1103489672657010736) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 105564995961004) (lf 116561118134336) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 1925295) (lf 7305766411889671651336) (lf 1925295) (lf 1925295))) (node (node (lf 14563844233) (lf 1026922976333217803) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184565) (lf 8412535047308448284716) (lf 136902151184565) (lf 136902151184565)) (node (lf 65427317907527) (lf 1053958868151566420) (lf 65427317907527) (lf 65427317907527)) (node (lf 1121531563521933528) (lf 7305739392490930634764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1826975) (lf 1080992560946429963) (lf 1826975) (lf 1826975)) (node (lf 106115691389105) (lf 8412679166894570913844) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1103469879031496716) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7305739403486046912544) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989885118226438) (lf 3490135) (lf 7969930289725995352120) (lf 1188989885118226438)) (node (lf 1351106279510458404) (lf 102266124582956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 9150666026733141884986) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 1103503967650562116) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 29139004465171) (lf 12080734260) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 15704342600) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 1026937269984591944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 6051198665889813790732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073885339) (lf 116557561364552) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 918828888426643500) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577650887) (lf 1117010363385905238) (lf 16577650887) (lf 16577650887)) (node (lf 16510599358) (lf 7969687075554907602964) (lf 16510599358) (lf 16510599358))) (node (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 837769592691966006) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1103475377126588436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7969759141945038684196) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 6789167522324991524902) (lf 548883)) (node (lf 99517413499013) (lf 8633895967397272535068) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 8043735279319965663286) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 1103496268653133856) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 3506533) (lf 8560226107782356140102) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 125356405981236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495237412451287052) (lf 7896161332227578953792) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15772442827) (lf 6789068426640514777096) (lf 15772442827) (lf 15772442827))) (node (node (lf 99516339626117) (lf 94567328710700) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1117018059967332424) (lf 14430134419) (lf 14430134419)) (node (lf 1108019663920054450) (lf 7305604284502109274124) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 121506572230805) (lf 981901273039798283) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935505438) (lf 9150422829054728552500) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711885013) (lf 1080990361923141728) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 8560262109091584475156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8560081977201117233194) (lf 1409359877)) (node (lf 100067236438178) (lf 1035913683047874588) (lf 100067236438178) (lf 100067236438178)) (node (lf 126457663250626) (lf 9150620988537844842550) (lf 126457663250626) (lf 126457663250626)) (node (lf 9003074085041039229092) (lf 1103478676869480486) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433739) (lf 3424627) (lf 1433739) (lf 1433739)) (node (lf 1433767) (lf 131953610063926) (lf 1433767) (lf 1433767)) (node (lf 8707854109071898132676) (lf 8412697187890150195264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974507) (lf 7231871349203642138632) (lf 1974507) (lf 1974507))) (node (node (lf 1515669) (lf 1116991671687872523) (lf 1515669) (lf 1515669)) (node (lf 66524279136309) (lf 128658296356966) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 1080976068271931468) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 8560027917512914272268) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 125351037239307) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 1026919677798449204) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867210) (lf 1103473177297993736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 7969822186842263846938) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 8560145035292481929272) (lf 11074183301)) (node (lf 102816082649251) (lf 9150566931048665137180) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 1116994970222919738) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 1103503966308384816) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 10470121500) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 125357211287616) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712335) (lf 9150620994035402981440) (lf 1712335) (lf 1712335)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 14564139169) (lf 918839886428602432) (lf 14564139169) (lf 14564139169)) (node (lf 1531963) (lf 864785691287486508) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 9150611997831264501844) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121530463204868280) (lf 8560117989505461846028) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528777233) (lf 1117024658312331376) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115288670369) (lf 9150566944242804670516) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393488019486) (lf 1103478675124649996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 221195) (lf 3277145) (lf 8560289150480558047288) (lf 221195)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 981890277923422272) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 1103500669249847366) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182836931262867980292) (lf 1138760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 119860458373196) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 1117009263874179144) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 6789068428839538032652) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 9328918600) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 9150539918246993887276) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106603593) (lf 9150666042126304673878) (lf 48934106603593) (lf 48934106603593)) (node (lf 925793) (lf 6789122476433113088020) (lf 925793) (lf 925793))) (node (node (lf 11476967587) (lf 7084324429206577840156) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 7896071254737473241142) (lf 15235342531) (lf 15235342531)) (node (lf 6510288929) (lf 1103490770289606676) (lf 6510288929) (lf 6510288929)) (node (lf 3506477) (lf 8560081973902582349860) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 7305739406784581795878) (lf 1204357)) (node (lf 810742502000967812) (lf 9150422815860589019164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 963870382258569270) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648727339076) (lf 1103473179177041956) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828892453707914) (lf 3457383) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323595) (lf 8486457142587358347328) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 6789122469836043321352) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822230220957683957892) (lf 1053936877918584843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1080992560946430024) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 6051252709085342334988) (lf 2007221) (lf 2007221))) (node (node (lf 103914654638221) (lf 1117009263874179083) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 7896071253637961613364) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275530) (lf 1117024657037197408) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 6789122479731647971354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7674728333653995716650) (lf 2483134469)) (node (lf 1035927981531652258) (lf 7896161312436369653788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 7822284280641524072506) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1103500667102363686) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 117660227125306) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 9150566950839874437184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175128783) (lf 7231916385199915925512) (lf 16175128783) (lf 16175128783))) (node (node (lf 1777825) (lf 100064887046198) (lf 1777825) (lf 1777825)) (node (lf 1405189058732695606) (lf 136355146301546) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9002984002601856041108) (lf 8412679184486756958292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7453250294686092181516) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829787) (lf 131950724382816) (lf 10805829787) (lf 10805829787)) (node (lf 35738356228129) (lf 1116991671688036404) (lf 35738356228129) (lf 35738356228129)) (node (lf 999919527894007962) (lf 1103490769484300296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 7969903251635556663322) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3375445) (lf 8560172056890246201400) (lf 73735)) (node (lf 8633913991695816810634) (lf 1080949679992864796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57730333810761) (lf 9150539925943575281722) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1103492971728814136) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 85771235688476) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 136352327729216) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 954875276826345544) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792259289136) (lf 7674737322161552801800) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 50031738724379) (lf 105562445185088) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 864785692898099244) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804250415303) (lf 9150666041026793046100) (lf 135804250415303) (lf 135804250415303)) (node (lf 1941725) (lf 6051225691885624573972) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516225552) (lf 102265050841116) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869299194036617376) (lf 1080962874132398132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070879) (lf 1103492968776024076) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7969885240535582031904) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1269899) (lf 3490139) (lf 7674737351848366751806) (lf 1269899)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1053947873035092032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 1103500669920936016) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312403) (lf 14362435670) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 131955086458956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16107839694) (lf 119853210615880) (lf 16107839694) (lf 16107839694)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 131950724382792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 9150566939844758159404) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882121) (lf 1080983764853325914) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 8633850931400998748188) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1103509461987557396) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 8191183121224739258404) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 7969876235535350530084) (lf 286725)) (node (lf 1351717) (lf 9150395794262824747036) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1026920777310076982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1103496268250480666) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 7969885260326791331908) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 105565196386356) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 15435874315) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 126450683084872) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 5903651734897633214476) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 12691792317210438565960) (lf 9150639022727563657306) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3350935) (lf 6789149498030877360148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3178821) (lf 8560118003799113007142) (lf 1597579)) (node (lf 1026919682631049348) (lf 8043645193033766928412) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 1103489671851704356) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 963875879816708160) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 8560009900915381501960) (lf 16175177933) (lf 16175177933))) (node (node (lf 1761463) (lf 864790093830291508) (lf 1761463) (lf 1761463)) (node (lf 12282388647) (lf 15435874400) (lf 12282388647) (lf 12282388647)) (node (lf 1531270608053633044) (lf 9150539935839179931724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414157133615939732) (lf 1035945571368353878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575599) (lf 8633941016587685855284) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350171) (lf 9150666050922397696102) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 8560118009296671146032) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8634031075386093895708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 9150449853951027707962) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257891) (lf 1103496269324222506) (lf 15638257891) (lf 15638257891))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 1116998268757999680) (lf 6376005711) (lf 6376005711)) (node (lf 15772475599) (lf 7674674271766769500168) (lf 15772475599) (lf 15772475599))) (node (node (lf 12416458901) (lf 963872580610506763) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 9150395803058917769260) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775721031) (lf 9150566961834990714964) (lf 52232775721031) (lf 52232775721031)) (node (lf 8120901689) (lf 7969786150348663422988) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819095707) (lf 1080989264223535204) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 954862083492184116) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832803997) (lf 1103509461182251016) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 7305658338692754096160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 8560181064089500958776) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 9150666010240467468316) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 1080966172667281466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 1103490773510832196) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 11543085067) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 786504) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 963886874261880904) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174948529) (lf 8560262102494514708488) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194837147) (lf 1116998270033264704) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 94564443029548) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430134471) (lf 1035945568885276758) (lf 14430134471) (lf 14430134471)) (node (lf 2023615) (lf 7231817312605183361044) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 117658213859356) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 9150639001836842729524) (lf 5033746499) (lf 5033746499)) (node (lf 6510338137) (lf 1103469879568367636) (lf 6510338137) (lf 6510338137)) (node (lf 3162411) (lf 8560262115688654241824) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 7969930278730879074340) (lf 286731)) (node (lf 99517413499043) (lf 7822239228152575868956) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 918834385984782390) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1103483074513403936) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3391845) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 8633995066380284166208) (lf 44535388872717) (lf 44535388872717)) (node (lf 199018785882154) (lf 7674476113383164837896) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 12147925125) (lf 16107266160) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1035953265466703944) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 6789095450437302304780) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1117004867103031372) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 837768493180338228) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1080989262411497568) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 7674728321559367811092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 873787397950750852) (lf 3342661) (lf 8560262118987189125158) (lf 873787397950750852)) (node (lf 10847144912193109417990) (lf 9150449837458353291292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821732469624815622) (lf 1080963973644025910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1103500666968145956) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 8855401031261475225664) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 7674584199774221926408) (lf 15906480301) (lf 15906480301))) (node (node (lf 117659959279762) (lf 981883680853491723) (lf 117659959279762) (lf 117659959279762)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 1026932871938179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 119856096346202) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 954862082686779444) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1103466580228128776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 8560054946807259938842) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 8560262124484747264048) (lf 10000375941)) (node (lf 102815948431523) (lf 8634040082585348653084) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 1026922976333332538) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1103490772168654896) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 117660629778496) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027448523) (lf 9150611986836148224064) (lf 14027448523) (lf 14027448523)) (node (lf 1892559) (lf 7674701293364533772296) (lf 1892559) (lf 1892559))) (node (node (lf 14564139157) (lf 1053944576715079738) (lf 14564139157) (lf 14564139157)) (node (lf 16711622837) (lf 9150404810258172526636) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 1080980466318442580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 7453313345080875483148) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 1117021358502264843) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 8855401024664405458996) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 1103472078054785036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7674674284960909033504) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122436) (lf 3178841) (lf 8191291218610912624696) (lf 1122436)) (node (lf 1351104630041640972) (lf 105564659515436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385788735498) (lf 918839882200711232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 1103509465208782916) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465157) (lf 12483387450) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 16107044936) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1035944469373550664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 6124985642184786214924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008776339) (lf 119852807815179) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076798002144061571270) (lf 9150611998930776129622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991345) (lf 6051252713483388846100) (lf 991345) (lf 991345))) (node (node (lf 2885984291) (lf 128653330300956) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 1103483073708097556) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 8560054952304818077732) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 6789194543922755797030) (lf 548899)) (node (lf 125906229502117) (lf 7084387479601361141788) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 954863183003811894) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1103500666699710496) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3539301) (lf 8560262136579375169606) (lf 774704907278172292)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 1495239061920055308) (lf 8043735284817523802176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15772442795) (lf 7674512142180183867400) (lf 15772442795) (lf 15772442795))) (node (node (lf 117108525670533) (lf 918828887084204043) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544570728498) (lf 136353804124246) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14698569923) (lf 1053968763756265544) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7453178237092054122508) (lf 2040053) (lf 2040053))) (node (node (lf 103914386186381) (lf 116557561462868) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893667069982) (lf 864790089333997620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136354006221012) (lf 1117019159478976608) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326217) (lf 6051252716781923729434) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 7674674290458467172394) (lf 2483101701)) (node (lf 126455515504802) (lf 1080949679992668188) (lf 126455515504802) (lf 126455515504802)) (node (lf 126458200121538) (lf 9150639002936354357302) (lf 126458200121538) (lf 126458200121538)) (node (lf 9003056068993060733092) (lf 1103483074916057126) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695883) (lf 3473779) (lf 1695883) (lf 1695883)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 8117504253868195217548) (lf 8486484164185122619456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161551) (lf 7305658325498614562824) (lf 16175161551) (lf 16175161551))) (node (node (lf 1777813) (lf 1116991672963498036) (lf 1777813) (lf 1777813)) (node (lf 66524816023607) (lf 131956831289446) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330671253) (lf 1117004865827766348) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 6789149493632830849036) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 125353654517856) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1035926877187407924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 1103478674856214536) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277077) (lf 8560117997202043240474) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 129205167022243) (lf 1026906483659112476) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745221) (lf 9150503897146556252218) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1103509463866605616) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812111379) (lf 810733704162213916) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 8855491103254022799424) (lf 13893198023) (lf 13893198023)) (node (lf 7584161873) (lf 7674728314962298044424) (lf 7584161873) (lf 7584161873))) (node (node (lf 14564139145) (lf 954868683447631936) (lf 14564139145) (lf 14564139145)) (node (lf 34638576115755) (lf 7527136367765052981292) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384979) (lf 8634112170965712289876) (lf 14564384979) (lf 14564384979)) (node (lf 2007277) (lf 7674755338759085572108) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 1026919677798645812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122610245099727) (lf 1103483073171226636) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260709) (lf 7969876233336327274528) (lf 3260709) (lf 3260709)))) (node (node (node (lf 352267) (lf 3359067) (lf 7305793463174249873470) (lf 352267)) (node (lf 103915460059301) (lf 119858310889516) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 105559559307328) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 1103503967784779846) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339638464533) (lf 13690994764) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027440332) (lf 117654187327560) (lf 14027440332) (lf 14027440332)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 6862900449933387776138) (lf 128649974579211) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 963864884700430380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 1026940568519573594) (lf 66526426882133) (lf 66526426882133)) (node (lf 925761) (lf 7010483405318030360596) (lf 925761) (lf 925761))) (node (node (lf 12013838499) (lf 7527046286976412385308) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 1103492969312894996) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 7305739405685070168100) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 7453313359374526644262) (lf 1335429)) (node (lf 1026919682631049378) (lf 864776895194464284) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 8412679167994082541622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727339044) (lf 1103475378200330276) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046286980775231620) (lf 3539303) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 8634031095177303195712) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 7231844327605877866504) (lf 15906726117) (lf 15906726117))) (node (node (lf 1499283) (lf 1080958476085461003) (lf 1499283) (lf 1499283)) (node (lf 12819308727) (lf 128657491050586) (lf 12819308727) (lf 12819308727)) (node (lf 48933972369477) (lf 1117021358502264904) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 6125039685380314759180) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 1117009265149542484) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 8043645206227906461748) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275482) (lf 9150621013826612281444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 7674737340853250474026) (lf 4630618117)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7896071256936496496698) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 1103509463195516966) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113261375897738) (lf 3375481) (lf 113261375897738) (lf 113261375897738)) (node (lf 11215908654132681342992) (lf 12483035194) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898083468) (lf 1026926274868412480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175128751) (lf 7305703361494888349704) (lf 16175128751) (lf 16175128751))) (node (node (lf 1515657) (lf 1116992772475125814) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7969759128750899150860) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319071) (lf 136347495694347) (lf 1319071) (lf 1319071)) (node (lf 35738356162593) (lf 918833286473154612) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 1103492968507588616) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 8560262112390119358490) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3391829) (lf 7453376419664914595896) (lf 319495)) (node (lf 8633913990596238000266) (lf 1116978477548699676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933703852041) (lf 8043744288718243676218) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243941) (lf 1103496270263746616) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 981870486713761803) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 13690830920) (lf 3959873587) (lf 3959873587)) (node (lf 1695943) (lf 112156629106760) (lf 1695943) (lf 1695943)) (node (lf 16175177961) (lf 7969885227341442498568) (lf 16175177961) (lf 16175177961))) (node (node (lf 85231410240267290920763402) (lf 1026926277485690944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 8412580083304722071596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384967) (lf 981902372954128470) (lf 14564384967) (lf 14564384967)) (node (lf 1941693) (lf 6125012668180596998164) (lf 1941693) (lf 1941693))) (node (node (lf 10625756967207516209168) (lf 105563585773596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 869298094524989600) (lf 1116991671688233012) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14967038159) (lf 1103496267310956556) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 8560181050895361425440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1400971) (lf 3539291) (lf 8560181067388035842110) (lf 1400971)) (node (lf 97318390243469) (lf 128654404042796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 1080969471201968192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 1103509466014089296) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12147925139) (lf 786443) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112755220) (lf 136353133035596) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16107839692) (lf 1026940568519524424) (lf 16107839692) (lf 16107839692)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8043618172539877081226) (lf 136348770959432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 1053936877919010860) (lf 12685107357) (lf 12685107357)) (node (lf 53332287332425) (lf 1117012562409160794) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139))) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1103469879971020826) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 8560118002699601379364) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 7674737337554715590692) (lf 548869)) (node (lf 55528894341157) (lf 7084369465202851627036) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1035927976699035702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1103500666297057306) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 8560181070686570725444) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 12080185396) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 918839883542921280) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 5682227753418909384712) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10537312389) (lf 15436177510) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 128657088397396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 128649974775880) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 1053954470104891403) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 819754094670823476) (lf 12685058205) (lf 12685058205)) (node (lf 12691900403601495457864) (lf 9150666044325327929434) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3195205) (lf 7305793449980110340134) (lf 1335443)) (node (lf 1368103) (lf 864776896805077020) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1026920777310273590) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681093) (lf 1103490771363348516) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 385031) (lf 3539307) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 117659958689846) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301381) (lf 8412679173491640680512) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 6789140484234552836104) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282224787) (lf 98960878764043) (lf 12282224787) (lf 12282224787)) (node (lf 12819292327) (lf 15704342624) (lf 12819292327) (lf 12819292327)) (node (lf 1531272257522401300) (lf 963882476886474828) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414157133615939724) (lf 1117010363385823243) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 8855301945472603127860) (lf 12953575583) (lf 12953575583)) (node (lf 121510733439179) (lf 9150666053121420951658) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 7969714100451206758426) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 954865381221662778) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 1103500667370799146) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731785) (lf 3539321) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 12885491776) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 15772475567) (lf 8560117987306438590472) (lf 15772475567) (lf 15772475567))) (node (node (lf 14563942549) (lf 981886979388424203) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 7896026213243641315372) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 1026937269984690260) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543862660726840) (lf 8560081960708442816524) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966579355) (lf 1117018059967332363) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 9150539922645040398388) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832738461) (lf 1103463281961631756) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 7305703374689027883040) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 7674755362948341383224) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 98967589650476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1116994970223116346) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1103496271069052996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 11543863340) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 15301640264) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 981901273039798344) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 5682263784414951669772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102814874558611) (lf 112159514787912) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 1080958476085690412) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038151) (lf 1053959967663194198) (lf 14967038151) (lf 14967038151)) (node (lf 16577716415) (lf 7305604288900155785236) (lf 16577716415) (lf 16577716415))) (node (node (lf 105563922088092) (lf 10469769244) (lf 105563922088092) (lf 105563922088092)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1103472078591655956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 6789149506826970382372) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 8560226089090658467876) (lf 548875)) (node (lf 125905692565667) (lf 819740900531290140) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8412634131997808754742) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1103489671583268896) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 3424613) (lf 8560262135479863541828) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 119858847760436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495239061920104516) (lf 8855355995265201438784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 5682263782215928414216) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295408773) (lf 16643981323) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 14362083414) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 1053967664244621384) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 963886874261880843) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356244535) (lf 8486340042399976734772) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564384981) (lf 1117018059967332448) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 8560172037099036901396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3162439) (lf 6789194546121779052586) (lf 1089541)) (node (lf 100617059360931) (lf 954848888547246108) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 1116992771199860790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 1103503965503078436) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433771) (lf 126456051843126) (lf 1433771) (lf 1433771)) (node (lf 121509793800333) (lf 9150548936441364922432) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 7969732104954111623176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1319061) (lf 98965375418420) (lf 1319061) (lf 1319061)) (node (lf 1515577) (lf 131956697071716) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1035940071327137868) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 1026940568519524363) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 963869282075738164) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 1103469878763061256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7305739400187512029210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 7674701319752812838968) (lf 11074117765)) (node (lf 129204227498147) (lf 9150548916650155622428) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852101) (lf 1035930175722291258) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 1103496269726875696) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 119859653066816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027448519) (lf 8634112159970596012096) (lf 14027448519) (lf 14027448519)) (node (lf 1892527) (lf 8560145008904202862600) (lf 1892527) (lf 1892527))) (node (node (lf 12416458889) (lf 1116994970222805003) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 7084387488397454164012) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856315822162) (lf 1117009263874277460) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1121531563521802424) (lf 7674674273965792755724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1318945) (lf 1117021359777448042) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 9150548929844295155764) (lf 106115557171377) (lf 106115557171377)) (node (lf 105784551419033653416149022) (lf 1103473177566429196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 8560118000500578123808) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3211609) (lf 8560226100085774745656) (lf 1138699)) (node (lf 1351106279510409228) (lf 11543314476) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 954868679756546112) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1103492972668338246) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 12885426187) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 16643981384) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 1053958868151468104) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085497268139327664) (lf 6272559594774731063308) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120407194820755) (lf 119856096297032) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 954857685445673004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777753) (lf 9150621006130030886998) (lf 1777753) (lf 1777753)) (node (lf 991329) (lf 6125039689778361270292) (lf 991329) (lf 991329))) (node (node (lf 2886000675) (lf 131951865233436) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 7527136373262611120182) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 1103486372243030036) (lf 6510288977) (lf 6510288977)) (node (lf 3440941) (lf 6789194542823244169252) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 7010591501604692099110) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 837755299040804892) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 8634031089679745056822) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139264581) (lf 1103503965234642976) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 918820095354028164) (lf 3359079) (lf 8560262142076933308496) (lf 918820095354028164)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 954868680561950784) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 5903651732698609958920) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136348821) (lf 94564442800139) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512781245968695334) (lf 14630518874) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14698569875) (lf 1080990361923141704) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 7674539165976971395084) (lf 2007269) (lf 2007269))) (node (node (lf 121506572230797) (lf 1026937272601968724) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405495) (lf 7527136372163099492404) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 1080992560946430048) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 6125039693076896153626) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 7969822195638356869162) (lf 4630585349)) (node (lf 126456052375714) (lf 1116978477548503068) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200178887) (lf 9150666024534118629430) (lf 126458200178887) (lf 126458200178887)) (node (lf 9003074083391570215076) (lf 1103489671985922086) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 8634058116775067467840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175161519) (lf 7674593206973476683784) (lf 16175161519) (lf 16175161519))) (node (node (lf 1319049) (lf 864791193341919286) (lf 1319049) (lf 1319049)) (node (lf 66524816023605) (lf 136354877866086) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406084) (lf 9150666036628746534988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 6789167508031340363788) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 128649974775819) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1053941275965325364) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 1103483072902791176) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 8560172040397571784730) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 7453367412465659838520) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 1035913683048071196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 954865382027067450) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1103489673193881656) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220755) (lf 819740903416971292) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 128655746220096) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 9150639008433912496192) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 7969876220142187741192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972878685320413320) (lf 981890281211904064) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638576050203) (lf 7822284272944942678060) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881991) (lf 9150621005030519259220) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007261) (lf 8560262104693537964044) (lf 2007261) (lf 2007261))) (node (node (lf 10625612834976808796176) (lf 98966515908636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305118368) (lf 1035926877187604532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14967070935) (lf 1103489670241091596) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 8560172043696106668064) (lf 3309861) (lf 3309861)))) (node (node (node (lf 614411) (lf 3440987) (lf 7674728344649111994430) (lf 614411)) (node (lf 95119232770189) (lf 11543511084) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 1026926274868215872) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905372803301) (lf 1103509465343000646) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981059645083369476) (lf 14227767307) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387139475112869924) (lf 125358016593996) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 131955422773452) (lf 1080981565829988424) (lf 131955422773452) (lf 131955422773452)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 128652189450312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 9150548925446248644652) (lf 12953559227) (lf 12953559227)) (node (lf 53332287348809) (lf 1035947767908532314) (lf 53332287348809) (lf 53332287348809)) (node (lf 794689) (lf 7231844334202947633172) (lf 794689) (lf 794689))) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 864791190456238134) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1103496267847827476) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 7453313358275015016484) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 7674674288259443916838) (lf 1597573)) (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 8486466144289054965814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603336999258325028) (lf 1103478676735262756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 8855392024062220468288) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 7305631303900850290696) (lf 15906726093) (lf 15906726093))) (node (node (lf 1761427) (lf 1116987273641295883) (lf 1761427) (lf 1761427)) (node (lf 12416639143) (lf 131956025983066) (lf 12416639143) (lf 12416639143)) (node (lf 48933972254741) (lf 1117024657037197384) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 6272613637970259607564) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572181645) (lf 981902372551442443) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372719) (lf 864790090944610356) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 9150639028225121796196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 7231844337501482516506) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 7969903260431649685546) (lf 2483200005)) (node (lf 58827831877675) (lf 954848889352650780) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 864793389479493690) (lf 57729259987013) (lf 57729259987013)) (node (lf 13208400238713586335814) (lf 1103478677137915946) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 125356808634426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 1035933474257371200) (lf 1695823) (lf 1695823)) (node (lf 1974479) (lf 7674638242969750470664) (lf 1974479) (lf 1974479))) (node (node (lf 1777801) (lf 102259413696523) (lf 1777801) (lf 1777801)) (node (lf 12416639157) (lf 7084360466799689891884) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 9150548947436481200212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 8560054939110678544396) (lf 2039929) (lf 2039929))) (node (node (lf 12819112095) (lf 136348770959456) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 8633995059783214399540) (lf 4362592289) (lf 4362592289)) (node (lf 14832853197) (lf 1103496267042521096) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 6789140497428692369440) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3424597) (lf 7674737348549831868472) (lf 581639)) (node (lf 8633913991695749628042) (lf 8634103132980131954716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874249) (lf 963872581281824826) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 1103500668310323256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269907) (lf 85771235885084) (lf 1269907) (lf 1269907)) (node (lf 12282405043) (lf 14227767368) (lf 12282405043) (lf 12282405043)) (node (lf 1827023) (lf 1035940071326974024) (lf 1827023) (lf 1827023)) (node (lf 16175177905) (lf 8560181037701221892104) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590831888008332066826) (lf 1035933476740448320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 8633941012189639344172) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577667287) (lf 8634058128869695373398) (lf 16577667287) (lf 16577667287)) (node (lf 1810621) (lf 6272586620770541846548) (lf 1810621) (lf 1810621))) (node (node (lf 10805829789) (lf 10469572636) (lf 10805829789) (lf 10805829789)) (node (lf 1597507) (lf 8634103146174271488052) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 1103500665357533196) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 7674755349754201849888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1663115) (lf 3162463) (lf 7969903271426765963326) (lf 1663115)) (node (lf 130304007577765) (lf 131952938975276) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226456714) (lf 1116998268757803072) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355080093924) (lf 1103503968992739416) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295408787) (lf 1138784) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 1080983764853276744) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7969660049559096819724) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 981896874993221643) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1080958476085887020) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769429) (lf 9150612001129799385178) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7231862348601457147924) (lf 3227907) (lf 3227907))) (node (node (lf 12013887651) (lf 7084360458003596869660) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 1103472078994309146) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 7305793448880598712356) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p37853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc22187c71b061d0c1e38d83068e9b1c543a647518e2a1d423a7c7150e9d429e03d90a682ef01ec0bb417580f605d20bdc07b02f544a63969128a1c71c6c87150db87de436a8fdc2850ec147e615a9166a34318141fc4063a342018a8fbc07301aa06040ae51f58d3e1d828f9c8050fe322b43f8481d919220741c9516f819245ba8f8c3810515068e35487608343068c3af81a0a3df1ab414551ed853603341de82bca3531ab42595153808a01b23eec37b06e10e46150805d036a0e443ee91528fc346a43f051eb8ebe0f523eec7dd1176207a423c821108d1ede46487b6a1df454c11f90eea3d301c40618269007602128f3c1c723bd47963ba81daa3c706f405e47e783e2087a3d4c7e7048d096e03e825a815f1ea405751e1803a01b28efc4d10179477609f856c8f6b22a43da51db877a075a8ecc82f0f15475e02d8062a3ab18fc8e9c8b1113147462f484f0a39f016c8e7406b80b601aa8e7c78b00d5473602d8063000a08a28e5c29d22a5210e4658842a39301f415180bc88ff01fc23f48338bd217423d3c05b23911e8e05787a30f4e232445d878b1066472603280070851120e03f8482a38f0a9405e51c588a613aa8e1c031011147063c787e8a37b130402d83e5237946fe02d91bd888e10aa429c85309d91eb63d680aea18717ac86151bb8f1e21528dcc7a3015d0896112822a9163233445886fca36f016c01a806287230d5c1c851b58f1e1fea8d9d17300d546c602d803708b201928d7c3bd058146b62f584f08fd722143f54829917620a28d5c1f3051d20e64108838a35322143df5141a282461a8d3c04f04ee46960f9821a8f4b1e94057516986ae02bc8b4815ca18702bc27890c30f45468e019805b018e060403287b101e546868c181d6a33f016c05f808500ca46763c7879a84870d5c121519b8a0a17342ce519980ea090a8cbc85910421e823cfc7eb110a1e7a8cac27d0595460603c827d23011dee3bd8858a3270a941195191827615b28a7c0af229e01928c7c12f07ad4636152914a8f571eac057485d919a21728c5c2d905f1462616c835aa30f0b6417b47b18f62232c3c6516789a602f23f3c0af22ce1f9a3f2c8c90fc9461645d87dca3071f343c7c8bb0f1d45be02e916e9027233c409479991961e628a8d151057d455e37e9157111546060278094a2fb232c3f347d980ba45f23c2c0c304d20afa3c1c079008a02523bdc0af0f0a1eb2033c7d90fc21dec3c1878b106e019a8bbc7a7015d019e8bb8066a2ff22ec419517d83de08aa8bdc04900d91fe63cc88cb0ff145e603f84cd01791ff63c187fca2ef001c215517580c645ce057914fa29e1e2a3dec8a90f7945c60f283dca1df43bc15e515fa2be1f628b7c03300c545b646487d88f73232c3dc482f919220ba8b5c0af22d31ee48b3c8cb0f4945963e481d8a2c701741e0822903ae1f6446487c8a2c302bc8a787c882f301ec0bc515f91921e2a8aec1d701e6456e3e5915991961ec28abc8cf115d436603f90d884130bd401f8208a2ab1e0c3f042258fc202bc3c187aa843b087400e822482fb01ec0be515383de08a20bec0df02f9454605787f7229f23243d1514d8562452e0f88232a293007c015821aa28f012c036480f80f605f23c3c787101d44ce8998812a28b1c642c6874e83f707ec0fe8712a287056c0c45141917e20064668800a27f1c6c89f454d8e4a109c2a6513f85be0c2289ec7310e2a0d143a7513ba1ba00b289cc37d021244da405c8cf101544de38a82e1069a0c2289ac7190a0e163c2e2810b0a7144ce46787fea2631c641708111061122ce281852290eb22cc37e47c38f86217e460885e8f131e2443a859aa25f21ec4448818a25b216c895c8cf10e944a638a86750e95449e2ce91258dfa21dc46088b2a247153442d8867919e219a890c36f06e20bb412c511fa2221c4a88ec7c310072304401511b869e0f5a88cc3d9222f0b1c05e51158a0a1672889c6dd0ec1444601380290c25443e10082af04b144361c18760a2170ab412b510985560962883c5c30d52104425951058d3e16fc23a84b2a20715cc880c5010a4143fe00d8029083543f60fa81f306e543ee1b7837321f301f40f982ad04b143de0f9827504ad43d61ce836ea1830fbc86050f380fe13541f78482a1e343c477084451db943c68728ee308923b6a877c7d911921fda876c37b06e543ae26d81cb0ace1782874c8c91039439e1c08760a1cb116c2218ede8c9f10cc39c84308c8f10cc323864f0e25438e1bc82e1060d43860e585690e6e04b286fc0b5005943760fa81f70e25436e26a8430a1b3135c24150d78dde0aa486ac4df0179434e06e8518a1a31344867c1c10bc143363968750a1971304277487f919221fa864cb6306f631123a9c7150ea5431e38a872b0e9d431626884faa187232442950c180fe135423d50b780fe0fa485b50bf899e42f61f38432a177133c27d50b9899e10ca85bc497099a11ea85ac4cf086142ce10c8211005942c63568703215f171c1c48760a15b1c0c1c190ab8b8e1d8212dc2af04b52236466888ca15311a42cf50a781ce05da69ecd3d1a9a15d46b44d3d8af215fc69e50a58a16143401650a38b9a4286282859aa13315dc2719098a13f427c2bc857b18e9427e6388583194942766578cc50aee31fa84dc4e509d234d284cc42708c5) (ReplayFast.packedGroup 6 0xfa420d532590120bda991c70f0c6d4c8633b8630a63f21e44278492a63b16f42848538a6371be430d531985c20dca98bc85d111a186c37b8520a62b142429e531386920c3a988c5070a754c3e38686330c62015c1f5841aa61b141c29c530b86fe1d82984c2df06154c1e44387eca60b104431b5303a266462a980c5bf08ea16ca97fc5c125fb05ac2da52fb8c0e00b297cc1150a794bde303860500594bd628485b2a5e70b1405e52f186f61d82977c6c101794bb60858538a5d703bc0c552e98fea09b2973c3610ec14b9616483d8a5c705340d252e1909e21e296fc2d906b94b760f98258a5b301dc03892d8a5b701dc03a92d6a5b3139c24852d78bf61a3a41bc5030b3d003602e883722fe45548bb800d04554b5603c80bca5a7006c10d52d18eba1d7c25952cf8b7e16e28e9c3e7086119068e98640a493075c9248084a59b014404b4305860a014c1104f43819602fc0648f42a59707048ef52c9830e0212963c71b0e2e0882962c0370192116403252c3806e1104960c42b257f476403252bd808a025a95dc2a90dca134c36852b98baa4ade28785b2a56b070c06f8174a5671ab425d52b18b5a429a957c08524920762956c0e505c205d22aac12d2552055c2aa85b2a5570ef40d88062a55304b4953c55902ad4a9610e8387043a087c1718308a5470f9c917c567245d4a86062803d091a022291dc69d2475039e0ba817901ce16ca94fc0bb09ed4a762a085d28cab194c32a8712a53717143b0529985021d8294bc5c701310fce1f983f10e2545a603a829f22d11ea603a829f06ae1ea294ac44d0c7a01a48af822aa527483c1ac5291895a067404b528f87a21d82167c6e5059d4a3615382caa51707ac8db915f04514a2616f8306a50f47cc135524781aa491a942c4db08714a0e2628840a503072405e527f879e1d8293ec03108a61234032927ba33a021a93cc69f0d3149de00c806ca4eb180c3185273808e01b2938c2a90dc60b32937c2a9017949b60f180bca4d70c4c1c8526987ce192c21946eb8dd61d82912c0bf2449499e05d84f4a4cb165c0b052638dda13ea930c357036a05721cdc39b017907de13f827b0d321c3c0fb86030612088292fc1cd23bd49760e6923ca4b717c4275525987c210a292bc6b5017949563528760a4a71a84148525181ae04b2927c0570835493601991d6a3f307248fc524b83b2021c924c7990f95491e01f82f501e549162999243a2c6107a920c84f091d48fe19483230e2548f615a90d4a467136c919523b8c061a6291cc08501e648de3d9879aa46b1a6c34c52338ace10da918c3e70aae48be26d8430a39b47348e5522d8f6e057a915c2d906b148a62468086a44f170c29c52258062475a911c50123fd48862f881d8a43f133c27a521d8dce1d8290dc19f095a025a90cc3e70835485e015841ca42b11740355213a1ba087a908c7150ec14596420916490a72104429520f90361bf2906c51f01e9482e87e821a802f1ed400b520987ce10e2903c5c30ec1481686e8222a4071e3c032520189ba42f28ffc7810ffd47ee1f0842aa39b1f7c4088338851b137405e4289851a1d7414451c5856a02f28e1c2b5076921ae43588b4a37f021484ed09d0f3546e63c7806aa35f12ac04c51ad8c5e468e1f3841e857f0afc3ba82bca33f066c0ce8760a2c70fb41f58712850f0a1c8fd50f1836e2102877c80b0ffd43968aa879323ad42763c791d6919f017487748cd819a458a112c05d0449232e06391cc80cf017c033424380ea090a464c0cb2389230626291ac91770a6c8d748b981aa468a45bc071233d22b632d90f09153427c84e48a3898646fa44fc0712385223e22e90e480d3016c034406580b601920aec07302b908a602e8228811301c4044408b80e2022a122c0750489057e039815e82c301cc0b0442d80be10b2215c05f0855021603880848853017c214442f80be10ba115c05d045508b602e822c88d701dc235408780e2021a123c075048d11b603b846c90eb230443a4869918221a2444c8c1111d212e466884a8eff22ec3bf4871917621c23d9c8bb0f65210646491b88ef323243bc48239192210240dc8231035202641188088feb208c3fa47c790461f1a43dc88910f521ae444886a90c7222443148519112214241fc889107d1f1644487c4913722b44514897915a226a427c8ad109d20f6456883c912322b44484781919e1e02443c8cf113d2216467889690432084443485990422162416c82110591f5e44287d6910722a44414873915221ca408c8a910211f3e45487ce8efb232c3be48279196209a3e9c8cb0fa51bf645c86fc916b22dc37e48af916a1bf23c0c8af0df9005e3c080168eff1dfc00b477d8efa005a3bcc779002d018e063805b00c547f615686b3073a097a8e5c05d239547de0d791f6a28b1cbc8a2513786f244da898c3792261443e03e910ea21301f4884510b80fa442a866c715219943de03e90f688f701fc23d409d80f2027204cc079013118ce38b863286171c6c185430d8e360c3223ec07f08f9120603f848084bf01f412f425780fa095a12cc07d04b1097603e825c8e971c543a545398e3214e204bc079012d025603c8094813701e404d46318e2e18c231cc7170c7118d638b86348c6f1c5c31b453f8e3214fa29dc7190a7514de38c85368a7b1c6429e43098e36)) (q (ReplayFast.packedGroup 6 0x429429d541ba1be10ca9b3c4dd08651efe250879f87d211ea3cec39d26cd000e1ab82650f3a057400180110f3d1e763df87bd0fd61e74121800501090ee61dc82c0a8330df485554178b3205823cfc2970f3d5056288941387ee1c4a95cc5bf08de4ae2a08c41700a618daa07c713281b136434983f708f9502e44d8688a813226c43c5407910e1ffaa02c71f0e421c8c3b7876d0ee226ec6c98c2d1ad2330c9f785df0bba1b3c05e534f86ee4d3a30bc7ff10121e0446386170e8d500e11a80230179500616e815b224d4ffe39586dd0e954ff61bb8760a7f71cf438953f98e6219f43a553f788024fd62fd861aa7e71bcc37a8f58a7e30cfc9a853ef8e6e0e8c3b553ed837e4daa98bc401262d4fae4288892a64f18cc3188057264d4c6e401888926360be2996c5fb265a1a229f4c2e5020a0c329f3c5fb27cb222c9f1c8870d114f861c486ad01260a3a9efc05101394f763b988fea7b73ac480c844120354f66395867d0e994f5e486876d12214f562fd93d38c3a4c969928894a7a301e403e86ab042a0a429e7c5930e9d4f36354841ea79724d407788e2a7930dfc18346e78b7e1b9a9e3c6c30cf94f16396874ca7871b8427d46e7816a01fc03c802500324f0c20f84b509761b9c27d53c3816a01fc03c86a90cee40fa9e0c403277f22d49dec8630a414eee43188b4a7731a8c3b04f738b8e12e27b0cf731ec2060c77953b78c3a4ed64488804a7670e0403c807d05924e9a9d4c2d705f143be7b681831dd541461a78f71a7522442791c5fb0c393c7e11f807d1e463c7c0c181851ee13c7e791807900fa3bbc0c08f1e9f3317ec11f868a91af01fc03d85bd11ad3dd6234868e9eb3148c49cc2f9124b202443248d78a1216e2075d3a901d6235c1a7891091af4ea40588021025a4e9448843b58b3a03b62e5876a81d703ac9d48925004202c409680b3076a235c07688d2926f19dc3a549238c8a1c4a46bd3a5275d03b609c813301d903ae9d4892511da0084058812d0166008c03d838d1f3224e446b815b1eea1cd40f39051276616443b593ab0ace04f4099834d21de08cc9da805d276e24dc49181d51eb23a5c7d0844b01d54ede1c788f0a76b01e403d8f971eba061c78453b3927a0e3c4b24f75871a157e01080b1025a157c0588021025a4ea47ba8910a7630e0403c801900fa008c87393ada58e0a429d3c6a7051d3e8e11f835d0d163e7644d881691af235c471838f0b223dd446c4f99804202c4787812c9eeb0d3c9d54939936224e42c8838f27560d3c4ab4f5f9122186a791c07900fa01ec7858f99030e3d7a78ac0b305993c3e03f807b2745074e334890c81db01e403d81d301d9157e2af85590ed53c163b7876d1375074e9d38f75030a3c8a076cf0f1f3903ae03f807900de01f403d80ed01d63e8c7828f151e123a1c7858f1303a64eb27d1c07f00de01f403d81871f323e8c74b8f971f4202fc9d6c06503de0f949b150ef80f201ec8778f6aa7531dbc47f530b8e364c2a877cfa7030e3c6283fc1ef0ef140fe27d84b8a06f1dbc4ad4fbb80fe01ec4a9c50f0b7124ee0188065233a227a492c8ed004202c409693a927624eb44a98925275a02c447680b300f201ec1c683b503ca068407481091f761dbc49d4fbb9f761dbc4974fbb8e460b7419982f921de0c52492c92512c30e0c4aac1e507ad254e03c807b0eb61d740d3812f0351249603f913500fa01ec492871b070e042418487610e1e171c2e086990ee225544a9895712c211a481f907f06ae3eea492c925206e44d43b8895592aa15fc4ad4925924a24dc19b8922924b0cd41998924a0a3256c1c7893aa06f01f403d8fb3206e0d5c82853b180f201ec09c813303414eb601080b1275204b49d681e502724eac9d7c9650eee26fa9d6c02101624ea4096807900f60684099891127571cbc3a753a980f201ec09a813b03413c5e0c381811e2d3d8e4a8876f12913c3e7b181871e1d4e9e0c081831de93cae0c28f2aa74b1cbc2c8874ea747143c2eb85baa74302c40f3539f8e6a1daa9cec2ab03f208d29cdc4590c322b9a1e8c1f123260a94165821b07a20b7c0978308a7230a949c8539980a20262578cb0315e20ffc56f539790260d620ffc1ff04021c4a9cac71304020dca9c9c075052e1eaa9c8c1f104694e3e23e84830b7e4ce29c6c077099221029c5c2a1037245da9c4c1bf01794e1e0e080bca70b137421b5383854609c49c0c1f304ad4dfe33686691a2d4df628792fca6f717ec30f5379a6d602f403d8372a6ef12242438ef6a6eb217c45052bfa57e10a29b9c03126e31224043536f8b3211aa3cfc265010a1e7c8cc536d854e0ed2906c04124194dae03e82ad01794da606491d68f63115c28f87b100c94d9e2eb880e8f631ec407a536581ca203a9b1c77d0f194d8602b802ca6bf182c9aec73b0e254d6e14b81ed04c609129acc55d26af070c06f812ca6ab155c9a9c4db086d4cbe26a932ea6a30b7c1c38308a69f0e5c173836ca69b171c04981aaa6972a6454d866915254d261a68308a68f17e430e53458a0215c42915343910a222a9a0c34d267f0424184533d82220d24184533b8e6219dc3a653398a1e16d299bc0d902e94cd62848536a6671a6c3b05331869e1d3a997c3ef08654cb630d932b91122282211c6a30ddd106620c801f08454ca602884a1264f) (q (ReplayFast.packedGroup 6 0x385e73f85e30be2385aa4cc7170ec152462bf8571179d39fe70a85eb1cfd51f62be857f177551ee3b094798dfe1daa001c29b00054abe06092aea553072c9545169836a45a23d4c1b50f514afe02092bea8d31364a615417818252629d6c75527591e9e06587a68dcf235c37343b985360ee23cec1c70f394e2e02e938aa7e3031c0ec53d18e1e53aa9bfc4e128f148f603c923c807700eca48477d80ba1df29bec44d28d14d06a3d947ca67f06dca0b533d8cbe4dfa914c0c524514bf61539388a59300e4964527d818a49f2121c29f0485230606788c09177033445d48b7806222da4dbc5c1136d24562de8914a5d3015ca6852b18982531a87bc1c721ed486e1c3933ea21f00e4a4f4e8f8b8e3a3a87ac34f279d40f61bf933ca0770e1c9a04eb98b824df24e5c1c103cd227e05f889e93870ddc87a491d85c253ba1afc2ad06bd246e1c293d091eb04249f848e5869e4e923f9c1c725611fb6026921a8d2b1a54887469ba07a40ec2208eb884db239434d88f50d3a270c47487ed00e201dc03a86a1123a081c136891b0fe525e61578258922f11fc23e850907d214f2485c47f08fa00ac1fa92fd04b9239647488f51216245c4bc88e5122d27063c887cf0bda07624dbc16b0b6d26ce3ae875b131305ac2da871106e525e64bc87ec922f1fb403b807100ea245a4bac07300ea4b7a48bc9cb122e1a8c4e0820704da1fcc428849307fe25d24c3c4df12030abc05e48e58d4601c403a890111ca53cc480820711c925e603b80710d561a9c4e192db114a246e428849307fe25e248bc9cb0d4e246a47ac8e911ea1dcc48b49858e160db24b8c20704d9245e3f6807700e201d44db86a10d3a245c4d9820704da1fcc428849307fe25c248ac16b299923d603b80750d1a1fb4452885125b223f23f6c7ed0d5223d23f6c7ed130a1a944e1877313651fb603880750fda53c448a86a50d3e272c48e92db040e4ba44534915a9e201c403a8989122a1a6c103898729e709b498392daa9e31a9c35689888fdb1fb447286ad11e92606173832c8fdb01c403a820704da1fb444392db0ee6260434f89b6a9df0de41b654ed854a08e295fc51f01ed1e8e013801b044100063d18001001e4afaa75c36f06ea0dec887423783e208daa74c47b2475539e301869d0c6553960648066a1cb439411640a18142475a955c0332555538e170837906dd53861f0842ca9bf49440ab51ed84c647b2960c4d9055e1a5c3684067a582019aa6ec7350a1e175c2b654db8bae4ce27d3c05302353cae201937a9e333c647958fa6a9af19aca6b5479888e529aa36caef0cc62ba2456d46d1159223ea368ee3111e3b92a36d47928d9536657394d78cde2cc2a6ac40308022b728dfc031237d534e0f582a104515346138862f299f07cc10f54cd8a1216d2a65c71322c61836306802ca9930f9c85a54c787c6121c23554c58c964d9aa61c697271d44260fc9108a37f02fc8df54c1818e475a991c385264552fe1a6874ca97b27544f4820713ad52ee16586a705a14da60199368a97352e464b8575198952e62b88579194152de0288094a96b171c0d554b38b8614f2a58c5030a41526601c9498a95f07aca1550f78b5e05da1afc35f21ed4e4e10d8636a33346643f59392a493030492454ad8a321c4a78cc18703023c62a55c497216e52a698e841aa94f529c22984592125529e841845f210d529622c8e64a94716fc25c54a18a0221aaa4fc187293d1df603a81ef0ef9527e0608086a93b1714986549b8f661eeaa4cc18724953c4e01c80c11e25525e31894958e1a14f2a49ce9d1d4210ec74f5469888a51a2a48c2690111523e30086308ef7054c0d544ef8ef613baa46c1eb0451522e1be8176a913219440482fc9f0f3a4c7c384471f11521ea028746a90b129c27a4f27818e3c9aa41c44908aa3b42a40c6e509f551fe22e905ea8fb51f48428461210d51f622b8459212951ee220844d0896423aa3cc44b088e113484b547783de0892a3ad3b50c411f6614e87d8a8e73b7c21e8ed8a8e31cac3a54fcb9f9a111c7e5546f9fa2111c7e9546da8da117422f9094a8db424423090929e4f060c793546b8e8e1e0445e5469887e3b52a33c6010c6542ae38d90aaa5331a0c34086010c6d48de2e1930ca13b1ab48734fa188824162793c031213a021a789c187246d3a5e74b8fa1030a3c9a74bc18703023c4a748c4af25313a3e356809309793a261f2846a9d0f3a1c7488e8503063a3a743ce871d12061474b4e87830e06047435465840e188291bc087246e03d2a31d4511d854b0600a8005258151862fe886aa8bf1cac3a6545d890a1082a2dc6a30c61516601b8065080e209c3c654578bf2186aa2ac5010a99514e1c082c907b95146223845320a9513e2df930aa89b1cc41a2874ca8971aac3b05449869e431aa23c731288b0d1c3a752c387c24b0aa21d1ff05ed51069929346a87f1c9c8ab543d904e1012a1dc7310e9d4d361c4934ca8730de43b050ab870e42aaa1bc39d06ee0f62a1ac5c10ec150ce492918aa6471aac10a9323060d50c63558638a85f180432c486b8e4a21ac2a653ad8eb24eb2a16c01d04651e9e3c88835088e1e9aa15c2990449019e033822aa8531c343888202a84f097c12c82e7284b0dec1b754238b8206aaa10c3e1087a10a2a0fd20310a9507600f80250056) (ReplayFast.packedGroup 6 0xfa49c9532183e64c6e20d8636a38b013c04b45a786f601fc13a91c50b4e55c498d92110b520dcc38782ed26421afc05e5321817211f400f83e9012e0a449908220a6370decab5837b26360dec8e284672abe558ca9c95792ade55ee3b78771144d55e635c957515b655de07787771b2a30bc2fe83312ae64ea2abac0ef0ede1dc45fb8cbf2a1e17f4ab9d40b100955c605d82c508fa0a3c00f8096aadb218c29350df9e564fac24945a784ea0dec86f85a706f655aeab19544aa7b2f1c3b78bc4a1bf09d41bd85a706f6437c98dd56329fd437e98d8275049a437c8e2837b08ce558c11e95392abe54f4ab780ef15b61ddc6ca8c2f0bfa0b5c198956d0d1d54f63b78771197e289c5fb85fd01de543ca03868ea63708f413a91c506f6119c35c955f2ac64c6ca7fd53d0ede53fa98dd539263634d4ab580ef2adf29743bb8a2caad755ac6628c2f1b1e0b5c19892d72adb501c17c556b8eee333496b84031142229442f88510a4e17bc2474d3599221ddc69a531b8ee21dbca9c8cbd144e2fdc65f8c8725ae100c07783330cbe4c6c45050dfa1be00a4ab4c4d908f9437e30086710c6618c410b83e921be11f2ab3c6010ce218caab2c51702e616d2ab1c39d28f61dac2d495618e16270aa86c4cd08f9503e077950c8b4f1c5439594d124220d942d3940eaabf0eacaaec7370ed5556e2019100aab30b9c9af551587de135423e51c58b8205aca8a427584ea55641d791c4aab30dec4c25557875a02f28e2c07f09b247124c2c9850ed555562ba8a4aaaa715d46b352e587024b92aa8c7c32689553e2e18497099a14dc28585090905553639a8712aa97199c5965549a14632baa9fc3331565549624184cd097935261f48d48a5f3170c20992f8a5830e049084d498b2614da13ac2751a9254941c485c70ec21bfca9f92c09a933524a92554795ca1ddc563553baa761dcc3b68d4eaa7735343b78d5aaa2f1db45954d49aa764b046a495172a8b53d4a81553baa764b06a8b92c12a8355043ba87710eee366aaa0d5410ede1db4661554199b21dcc662553b9a925504a9d512d81de44b2aa0c23d08ce545c35c953f0e3a1cd439b95410ede1dc45fb8ca5198232fc16b85012a8717f462f5541aa7a547c3bb8d7d1b2a30bc28185fd05ae317aa8fccbb19a633146578bff0a06547aa9fc37b04921afc3b58365075e4de2a9eccd70eee3662a9dd5172a7354e43b78771173d54e65ee8777175154de151825eaa6b007c110553383be02f2a98c3fb0cb64fd2a97c3f7090554b6397856caa57218c449552589b20abca9255298906549e1fb83e90c61549612f802b0905548e2bf85811a1154860e180df02ed547e85182d70bfa4492a8ec8bf1002217417c86fb0a4544b6851912d26894b061ce92c0a6eb4dd4291548f8ce6523aa8dcad906622aca88dc1e32235545e38a84d909060fd41fb9516915b15e42c18ce48a27144c389488f915a223aa8cc503106e44b429055178e561c4c1b2876aaa030ebca3d549f8bf236428fec6ff0ec13526126837b0592136424180291a9247f4a12870b0ed535261b48177114f06ec1ec427584ea024c6a488a70712527ca808292a93f01fc238846f0b7e024ca4f8165239154060f9825f055a4b02a4fc3890352069c2da8517293e0a4c0f980530059527e0ef91c8914f527c2df88a6a93f01fc2378d4901260e240b2949f29dd4b7e96f9133230d527e0f992f3052535262df816b114f42c42da4275a93e09d42df85b50e061c24a8b85bf08ce439c11e876b071a22a44538f9098af1ddc6a448a78d1a229c40d922b18ae1ddc61d4f9197321ddc5e248a99a961ddc64e4275a93e09d44544c5f90ea22843474a1783e618da13ad51704ea119c2df93390b6a13fc381870921ce08f43b5838d0d1a2284453885f103648ac62f8f910eee285c07785230ae6312a7c8cc3f142a03bc9a24c5f987a1ddc62f427588ce11bc2df93390b6a13fc38187090e1a545c13a90e7171d2e9e2009102971f2e3c3ba877717b52e3e5cf8773174d1a465e48777173509d6873823d0d721d843b58275071a3e4431b863307f619dc3488521171e4a4ea3e8bc8971f440c2b88bb08d23218442d889b10261a4437c85fd06b22e3a7c8c23d0d1a2284444885f1f221ddc5ea950117613e46453881b071a08f45c5835905ba2e141d9936a9153527ca8b85bf0b6a4ce4a8c85170e1a1c2438184ff0b7e439c2378471047a1d843b58275071a0ab412f801d023622a4621cc430eee1dd46cb4c4399821dcc66a48a98d7210e462186330cee16547c888a90eee1dc46cc4f9199561ddc6b348a99456333c4548c7b01de109c7c84c4398861ddc6b38c631b224a4c6c54c43988632ac6648ccf25270b6439285f92525546638185bf21ce2e965d2877717b1545e2df95158b6a1c0c978551385ae21d2a88c3312751543e19993a8aa1b20249d4550b882a542610b8636aa0f21d44505505837602f2a81cd4f0ee2325aa80c40127ee440c3308d64a9ff1dc466054fd8eda365aa7dc57d0afe28daa7cc57d0afe344aa44d4890a4d53de0ea8188a9eb1ddc3b78ca0a9e715f42b88c70a9e307fca77c2af04bd53ae0fc82ab04bd4b063b587332581527ea4f92b4a9a31cac3b554c78afa15fc2b88cf8a98706ec0f3549f8b7e0dec1b4947a9cff386474185eb1cf9)))) (q (q (ReplayFast.packedGroup 6 0x55de62b8275225a4f8cabf54cb86662ab29f1c7190d4a170c9fe53938b8a4bee085853ca5cf081c53a512d8ee23e463b78ad09957116c22a84492105326e387836c98af09d428485bd0b6a05c47c849898d4626225d1c77714b92e163bb8b2a96af4b9c3b54a2b8d461804338863091531ceca6546918b7a142402b80530a7909d6348827527c622a22d3c6a3272509d69f182750d22169c35c84d9090643cc233872b170a28ac62b8c9a945717f434488a510f62c043bb8c952146324a13ad3e304e9285e50b82589367081c58142758d22169c51589b319422e8c348955f0d72169cabf827516ad26ce3488caa84df26cc1374cab8ee21ddc6a74ba585ce0dd2515d2fb0d231a449f185a721e6119cabb87150e561afc241847f170a1a94a0c8ba52b1a330465b8cab225a28aaac6c777164d55ee16b9442aaef1a44a7f93e38b4e4f8c13a957ea77b4ef49fa55758a02558e20093f7277b4ef444953758a023582348c5a70d222e8e5af82752b192d7e351937494a71afc23f4691aabe1ae42d390f308ce5634352827527c6294c38a872b0d7e506424183f507ee1c4c16a8b850d222e8c2fd86891142200c4448b5f2a020bdc30e951f865e196ca2f5501840e29b25afc7772a0252f45af550181de54445554ba39746334e3bb8ad29747309c6c48d751ac61ca42fe850316951a4635c8690970b0fd4ab1469188ce290c3488b9f17422e8c5c28b9d0a02428c2fd87272249294e03f8a530e6a33363b586bf075a2dc61d780bc9687363c3bb8ccc94a756442d3958d04ea4f8caaf86b908ce1364241802b0d820964a80951f0bf61a24452887b2aea2d0c5278a5d2146294a5a1c0ef2aee2d0c5b88cd2aaeb55d4abd551faae6547c6ce872718615406352837d2832171c4c287052a024de2ac8d58d0b4e09d4a9c93e386ee0e744c284d90d824f8c24142758d4a09d2ac7c6bf25e556362d3957f89b211faabcc76f0ee215d4652551faae6363c3bb951eaae71dbc3b88cbcaadb065c1484849909e226c79588490925558e2c8856c942f181c50b550f8afa1004290540b81d20bea9f2c057083d4f8e0158258a6eb4e4c26c8482a657009c12c5307866e2b4a5abc77116ae326464d8bf1040e197c16b833328814bee5e38771173126ce9da8a1292171d6c4d984d912154b5e3b8876f16b5169e2d3875b17e63e4603f84d925dd355639594d10d7e11f4a0683f50b6a0d9c3894d51847a4b5a49cc9390a4d348eab68892999f0cbc17c4c8d803a464a5fdc6750e5a0d3c3a645a78b4e16fc5f986c108de2fea60bc72716952fee03f80bc97e705c41d785b517bf1c243b54bb78bf6081c344932b04dd2dc616b80ef0bfa1c9c34488a1100621d4a878501195d2d0e5ff8bfb17e617f4280857516852d7e5098a0e96ab15bca384b4baa0e1a225a1d3750d11295616b87270f0129165428a438eee2a42520c6390c66105497d4a3985ae0bda514c2a90ddd288638790fa943f1644397874a941b0d1c99d49378e5e24da500cc2f13f62e024ffc37d02d655fa137c5fb26f618741fd865b097a1bbc04082b70d124c1c13749f78e8618724fac6750e9927ce33a884d868e1d32424c26725ad169e2d384670d72557c5db884d131221244f989f7148a290c5068a211482280410385fd13fd27ce2d38bb713122124aaf86b908ce27cc4fa8b711a46355460b8d51193a081c04185f91426201444887f1109e187413784910cb655e24facbb71596557c23389f50eee2dbc1038c0f100a3054509c2d706620bda4fdc2d70662081c17b49f58eee351a4f9c5a7176e26244248f9093134e4cab448498b4e21345db955f0d7221244c489f3147227ec5308a1314be28ac20182070bf20b5c19893250c3d27ce4268bb708ce27d451489f3143e17ec5a149f588ce557c426877714aa17ec4fa89f91687081c9f28f2a94ab213452a49f58bf627d4505820713ff0b5c198957305ed26264268bb713fe1ddc501484d8b82262435f890a90932edc35c85a708ce21245a1884d191a2d7c6648ccf0806081c04185f9168f124c9f5861e909b119caaf80ef0eee362c698840316fa020c249884d1856200ca884b438b4e21240778bb72abe54542338b4316962d1c5aa8403181e201443085270a4a15bc37d850129ba0bec1038b5896ab17ec5f78b5505ae081cab982fa968f557ca8a846717be100c607880510c2149c292856f0df61404a6e82f905f60cc41038b46981f17eca054bdf8eee17ec5db846716d6081c69a871509b21cac23e83f507ee1c4c34482d51142200c17d4b4b88ce169caaf8bb710921ae45df8cc70bfa1a2445088a5100621445a54bbf8eee2c8a5a5c0ef177e2d2c041849307fa2f7c63b4be3865e517a5efd51118092d2e5a5951116b92efe607951119112d0e35c957490932edc35c846710922d0a5dbc3772ac52d0e5df8b4317be2f8c20180830bf2124c42688890c3619845db484988ce56342fd958f08065644041849327c62122ac8cb3f0eee2d02ac7cb970eee2ef2ac6cba10eee2f52ac5c04f0139562616b833305ed26262e0837d1311561e2808522a8270fd4a0950df840e100c86f55858e9a19d468655838aea15fc6b153938056007c9c955818106124aabfc5b52afb1c0c3b05579856e1384377557190120beaab5c37705ce0e5c1b7539387ee) (q (ReplayFast.packedGroup 6 0x18b40c9930aac7b44ac2ce41138226086418655b38e2e56cc3518193261e0c343898605216558ee43b885f296142a62b8857d11ca33da37bc46921521bdc3445635ac0a563487d801d0056106c31a431b86360db2971c15325c555de1d59576918b0df4462816b2c665504aecc39d2bb158ce2e0837d277158c626b847cac330dcc1b782ad2c3158be1fe9102ac5b11f42dc4017802e03cab12c37d2c492886510863102b217dc89290a8ac4f0b5c1be8a1305ee335c197839d12a9573e0f995ceac2b180431a55ed86fa5852ab3c6a32acd572e3518638918b568497d88c5178e54f4a9c95ed0ede2f04ae58bbaabdb2ef45d88bd117b20ff428184692c65572e5e98be50a06589a6c1c5cb1aaf1cd4ade4d2b8b3657b42cf48c5ac2256841be8d57118a1dbc3b995cb1a0230946c295491a5626c46c3857d07fa0b5c1ce93b90d72360c39385fd277e1404b188d60ac4b058cb1755cb8ee61ddc3b792fb06fa58b4b1a9625115a15f439a897d18fe347cae595bd073a44660f281632231589616b85030ee61ddc3b78b3b08d2589463f8d1f0d72346439385fd2be158e617b9637865e2582b1ac503186a302cb059626ac5b1dbc57e48c59aae5684b0888c51655124e24982670d1d231658b876d0ee24bec1be85032c5a58d416b87230666231445685812a461cd44b98c752b7a0e740f285df2233177488c48c58a061db43b8963708d223141fd83fd18ea3424af88a2b0bfa3412462c37d29625464430886510c605644278809118a581424982f905ee1d1c04080e9040a196c0d4875b0c6558de3b68d071b2e0ff435c94b11b22218c33388c50e8d58d628195ff1856300c5fb846907fa58ce290951910b6056489595d50b96166ab16cd331a623374606858105ae1c8c19986b91a5e199c2fe946a9aaf5684b0892fb06fa54ec9dc962d0ede53d44ce8c191a8a3564692839d05ae1ae46ab87270bfa57c42828d3f2c631cd4ade95cb09be177cb17c18f223157c6234887510ee57c2b16d2fb160158ae28184692c5315f4b12c3fd09c65892af8d5f12151589e1fe84e308d25896290848f2c47213c4305615ac0a43ecac68637003a1d6cb0f561186fa1c5cace959902c65844b0a9540ac3b0d0cb0e56218a061672b0fc099035158761cb837d12a9586e28190a8ac33285c12c9617803a00ac20d5615a69e442439b95aeac27049445656118e6e0b9caaf86bf0d2a17842b18712ac1f31cc1fe8c84a6bb1c5c300935cabc7181c30295e29d73175c75c4a83881a18da19aca83066a2a12b06cb9f066a2e1ab05cc2f0afa302ab04c3331549581e1998aaaac0b1c3c303958cac03580464b56039afa140c6a7547d8a4a353a5e3d47d17762f742be8bc6a8fb580ca3e85831759580e5d88581178958062c18c6eabff30542c08c02abef2ad41988adaabeb0cdc1998a9eaba30cdc56555ab866e2caa81fc07900fe02d481f54c7ab565742456d5f7298e22b4afa55fdabbe0db2afdc20304a602f2afbd5fd2bf657daafecd391a9e15ec67455fb8aea160467a55f980f6008cac655f79a1615cc6b555f59a7e15dc67955f38af22ebaad1c72b2b7a137c2f080b12b4557c62cd95ed82b257b2af3c36d07b256c615182cca5f74bec20b840f06fa171438b95e70e561d8431594712b6214ccadb95dd2bc557be1b7837100fa577aaf6c5cb2ba957ae03d807d06e157a626f90ceabcf0df42e293b925f61044085954106fa07949cc81aaabcb141caa655e386fa577c01681672b1957865bd919b16ed577e17682ef0059577603d80790351576e3038202abb30dc403e95caabaf02ec16655d5aac256f2ae3c39d07ad5496a9284baa5f71714ae3850925f5574661783311989571e2e295c725f5573e1518258ab47071cad155c7aba20df42e293b92b8e0e74ae755d386622b42ae8c5c525f60df42e293b90e1256f4ae7d5952a815736616877517ed571e28395c6ab970e7489082af06e1572639087231835571e388836f038e571626f85e0ab8702ec2f055c186da56fe34a8712ab7b0e743b553b98e2e4ee2addc4112b730fa423e55b78e2e0bb43038712ab2b1714aca55b58ce61d429e2c673278956ce3519210ab631c24294874aab5f0e5c1a18980ab5b05648544a218c62288431c55ab86660cdc5fb55a98462569e32c95a589ba10c2ad1c0b7039a4482ad0c7170d525062acfd0dd043555de39882e706fa0db48849576ab2b164caca559d85ce0eac1b7559b847a566617383ab06d912464288490ab2f0fa42404bb78a0e2eda6a4c86910ed315e62b8a5318ae09bc13a93e31a9253faacac10b0a7d2d5e35392f084df09bc13a8b571a92294a6aac2d710d535262e184d909060fd46a44b5784de09d438c85090b7a16d43958d550d4a2d5aabbc347130154b61038a76976f1634a96426f98ae09bcabf4a019402331243dcb8515b509be13a93e32a72315c13a826f0a161afc241426f98ae55dc13a93e30d4a1c642e1876125e22d7c233955f16860d4c43d826f0eee2edc864426f8d4a33145c08c2f040e09baaa4cd7d0eee32ea43dcc572aee09d49f186a50e32170c9788b5f08ce557c5a185fb216e553c29e80e90d12163c45088a5100621ecaca95970eee5522acbccc52a2230baacacc252a2232eaac9c04d01295646884836cab1b0dcc1b782ad04b1) (ReplayFast.packedGroup 6 0x258c357859327fd123e970848e973b1ca42829628972f13442f04b618b8a1424b0c49638f1217143bb877306fa584462189632aee17ec5fe9139226a2e3c65682d70e522d6465c8505115e22447694b598b8a05ac2848b710b724be4af14789a2722d64aab8b610eee064c3959577172e1644a38874f0cb60cbc56b8777173a140c6478c6d080611a446293f50bca1e244454b9d990a2fd45ce92e71e560b5c9924b97aafe1ddc56b87770bf6320c20c8b97043a5404564840308d24002641c777190a2fd46518b9d08060b5c2b8872926412d66aab8b610eee0df40b585c11d7244e40a28bef0102196c56b877729e6581427f85010b722e6c6418b5908ce437ab02c777191e231463655578eee2b2a5b0c7770ee60df42e3961116c2327c621872b2aee2ff489c8b8f040e0b5caab8cad0b221d3c197947105ee196cb0255578ee60df42e396110eee55dc5fe8b8f05ae555c65c8503188617ec2b88729277e100463e565d99822df45ec82072aee30ac509880710c634c475c8d671a96100c8818d06a7774eec29252fb88d24beab2dd37b07fe33a2b2ccbbd190e27ec606563bac762f12ac8c2e72b222602b2bcd2907fe33ea8ffcc2d1af62f6c6b4820705ae141439491ff1425330e2fd8bf7196232946618b9f18ea1414394820705ae19acb2ac78111163c8ab29d4d12a621782b28cd41178a34e460a963b2c9f1414b23c72905ae47fab1fccb1193a321a047c08f296958ee5b78c9713f630520a2c72b0352069c0a281470e9d58d65e88b8717922f145d885050e5215ccb19c401277d2d5632d8b54ac5b0b5c3948874907f20fc4495629a24a428ab12c5c72c2127ce39689f2ac3f1cc41a089f4a8170df41b981a905aa502ab0dc3fb0c3d586608585930a7158463529210ac1f17ec3455395a72a5632af1c4712bbd555e2e3837d02d635245b887112bc64b3c97f837100fe176caab5605a76a3c8aaf6c20727a9578e1768978ab2b1a2c2fd85fd198d54c626f94d0aa5704cc09c81a496e3171c6a4837d2bf20dcc1b782ad16e135262ec846f0b6d153e6a4854eaa33135c2f0531f89b2504c24152fb906e4906a048688a41700ac28c50898a4a54ac9fa4f59ac765882769c5932b2a54c4a384d55840e28e26a8cc8918ee58ac6644cd19912138c63b4c9d88d2100ca58951910c2056444d8d5106e5323e2be956299030fcc21c46f7a256221c37b4b99aa561882462c40327790be6170921a83270be446282e124360df417c88c505c2044cafc95a125f61c5caa093b92c8e17040c981672c220c3410895e3005a14449ab468d9a6a18ae3b88c8685f34bec3468b0106fa2e6434695a125f60be489c862b0cee51c42b78c8f02b22bd458b8ae507fa54642348b2692170b5c2818f588c570be434695a11886242c6408bf107fa11a431581592c36327443c462b8d1a44e417c890b2b4232045f88c4308d20ff428184fd2afe1cac97d837d2c0a323c3398cd12206149429080e90ade1d3c66a8d550e220bb4177862b0eb63b4c844801f29894226905941b07ce18da769c56d0272172c0d0859b01024c7a315c7170ec2587c0d4862b008a422422e8ed29aab0df4b0c862b2bd9335665287751ad133464308c9d909e123c2728b28991f0df4b02947128be58d45f78153029a0bb43ad81a10c66013c10d4c819a661dd4643490b99621dd46bd42f98e2e55dc395868d2b420df40b585c129b61d849dc890b2b9a176489c8b8f05ae2fbc3158bf119022bd4647874f028e574c17c4c8f865e051417c4c818b8205ac1be961f2bda007c388962c85f30ff40d281a701d2020417c8805100e213c4318495220613946b44bf198ea1dd46844befa8e24b8ca2f4a218bfa4efa346c68d118a0df45108b99abb205ac66a4a2197de1a3446295770eee1dccad092fb06fa2e6464f8c81193a2fc4b1986a30cee0b5c64a947118de138c51085911925288623485050e52428c510887907f649025f7c68d118a1cac1be8cd1191e4ee45f795d9073a568cade807b0bba58925f7c68d118a323c33b94710d463344abb872b0eee568497d8ad70b224c3cadb856f17de1c3c3198c8b8c62015c10d4bef8eee1c5c38985f70c02583c2818b972c52320c6368bef191617346aa56298eee58ac5634b97972a58ac5cb560f97ea32d45ce8ca32c1e0b5cad9c725264314049df4c8f99a21a3446295a106fa323c66ac8e52b45323e3bb877319aa323cb278cb899a31a3446295770eee1dccad092fb06fa05ac2e096332bb2536c66a8c8f17fa32b45c782d70ae214043948c7d07fa58a49df84670bfa16e466887110ce658d2346c37d05c2044cafc87770ee61dbcad092fb0d1a56cc6508d5b073a592435195e3123a00ac99055b3ac7e1cacad98c9e8d1b0df497d95a105c25934b2881590ee61dbc89c9653073a592448e81f3047a0c340c993b91b0e1a346d35653ac9a1ddc3b795a129fe552469a962b18fd59463bb87732c8e576466a8c8f1972327cb27d62b18f959361be82e102d643ec084830c921717040b5890b0b6d592e05c84f4ac930e744bc891cab6719dc1be82e12c8e059cafc95b2ac8f1a8cb0c564582c65712346cd3708d21a346ad94092c3558feb1f96438696517a288c5112a99486e1a4921aac83135c23f4831a2b220c2b1fc37d05c20d2c183830921f6))) (q (ReplayFast.packedGroup 6 0x21222f2c2e12c0636641b990fb047a0c3434780e91142217ca3e448f8ede05145408bef0a9e2e7c24787770bc9123e5cf854f17de2fc42818145091e1cd41be95d92b7a049403d815902c6172c2ee859d10ee200c3b98bf9040e258419782f705ae4bbc61b4bf9a5de2f9a2f2cbf10a06051475c873503260df44b28cd72a821dcc3b586b90d82172c89081590b3a179443c870511360db411e959497e3051475c95491d7226c439a837d2bb256f40b185dd25de1dcc6c34bef828a1ddc1ce8ada891f1cd40a2819306fa1c6c17095f9091e57641ce95bd02c624742ee95c1055e1a54884856125de196636886830cb12f668959620891f1dbc24745ef90461e5a2f2c5fb1976336424992fb1921123e170871b1d7205141be94ff2a821ddcaa484930a06324464e8469080617942f7848f0b352e7e3b78b9e97af0a5c8cc4b9f8a9e1cd40a2837d133a53d45ced5d92b7a058c2ee92ef2a752d1e170871b2bb20e74ade8159123a172cae0823d09fe583ca04859c8a9f0df45a395d902d62d8c2a78b9f17de57245ce8bd71ace2dd45e48c1b1aba17ec10382d70666140ca214bd7973a2d1c5b1854f17de57243b68b9f0aea14045eb8bd91856365c30b86b9293d2f665a3854f173e2fbc3b68b9d17ae14042ba8b632b9217ec30b8c2d0d7230a432f93bd0802300a30bc2d706661e049df8617117a0bdc30c874697af14042ba8bd917b61ae45eb865f277a10045d84bef86fa2d1caec816b0a9e2d8c1ce81451b322e046b59603185e17ec39482f917ba081c16b87810ffe58e25cfc37d168e57640b5854f16c605146a58d4f16de34e46a08c150bf657242828b9d178a081c5c4c2d70666510a2a7cb4716c60df4aec816b02b20e740a2876f0ee62e245ce854f173e35846b88b77184235cc28185fb040e0b5c35c8d6f12c21c9c1979442973f0df4aec816b02b22e7c5c18d85186a081c8cd88771006589a5cfc5010ae217ec59085cd23363d6443b84012c5a302a5c4c76f1a7e35646a28c190bf614148cd887712c258b41a4953c8a9f2f3c5e98b89292214042e687290a9d2e7617c8b4696c70e741be8737068656425a5d62d10ed2d1e0a28b47169653fcaa095032a7217ec5b194c7173a1dc4ae48b5b194a2fdc10385012af52e766b5850116c12d8e1be959d02d62d625b0cc2f2c8e28025a5cb47028a2d84a7f95410ede1ddca9c85fb195e2d8ca5c8501040e2d2c5ac8bff05ae1ca437e88092bee0bda5a5c50106fa05ac5a5959d19222ffc2018b8f85ae2dc639493be96c30514a7a4b5986fa5674aaf81630d7e17825a5c4930e0a05ac5b84b47828a0df438d82e12c9a2d1caa084932a062d2c3b88b2a9697330465294b92c7d2d1eb2682e10e3605141be954129ea1dbc3bb8493197632bc66b8c9129723272249c6a5283105160a288e5092527d639689f492b724942924851ac7a1ffa3c4c72905ae22d237bc4691739124e0a2837d2bb205acad14145892605140c98b22828b064c249837d0ee61ddc6659625028a3ae489a86f6828b064c24995770eee2fe489c8ba105ae0df43b98ccb2c4a32246648ca7028a32cc2348b9d0bfa1ae466341458eee124c0c98ca716c2064c3bb849306fa1dcc6659625193205146a88cb2828b064c249877719320df43b98ccb2c4a32240b585c1028a334463b808107fa440cb1184948def32cc6a88c988d5f14142a7449389263ae489c895b0f12064cabb957f226a1bdc5be8cc10d5e352a37bca77226a2d1c37b8851040e10645ac8b8f112a20245a5963a971f3cacb2d4b5997de308a428d135168e2f445e2841910a22d2e2018469043a40025a3cb6b2cb234845de8207100a258c448937a8def17ec5ad8c87173e325c5fb8cb1040e100c16b8f2b1906224c2b788632961124e4ad849322721e24abb86f716fa33046988bd91856341c10383ff1426201444894650cb626ee2c994708def256cabb91390f1217ec4dd8b590dee2d045bc8b7516920b5c23487290a0a2d2a37bc78912b644e4abb85fb13762d6424985c5171e308c5c38c0308d2081c1ff937b168e222c44a8081110e1bdc404868f02b208f4a054b8f8f1244e45c7849297df2f44b2b820714264ed49bd4b8f8bf6214454882d70b26320a5accb6b2cb2349c6068d292c9e2ef24ddcb61092521461038a90892744e44ad87892aee124c5be8cc11a965974357cd3117b230ac6bc8403040e284c40288071122218ca328b552961124e1be86af2272064c3c4895b2aee55fc2fd96510e56087420c8af514ee258c2fd89bb0ade1d2c32d93f51116224c443885116b211a4249900096b335742b98cfa9377258c2fd8b17193a11a416a9001040e58d2357c71512b6064c1be816b0b821d845f786dd0d5d258e20189628a9f153c2ce4963880233724adc78906fa171cb088c432aee573489c8b8f12b61dd45bf820714262014448937b12c644d46a6840117e1258e1be85c72c2244e45c7878912b61dd45bf8207137655dcae68c430bf633548ff896316b235324adc37d0b8e58443c495772b9a44e45c782d7188617ec5ad8207190616441be85c72c2244e45c7878916b6081c4ad95772b9a310c6528963192e2d646614c838e5651c43a7865b065e4f4a4b1c2d70bf6140439486fd115e202444882f72a3e3c8a3c4c71506fa1e242e287610326) (q (ReplayFast.packedGroup 6 0x13d2608c33715192ffe9f4830d05c600b25b5cb6b1521148645f885d0a4252c42808d5c97f31714852802d020614e25fbc14b03412fc60498f7297df04241874beb8e220cb25f0d60b18312f565ea8c7f194215f46624bd5ac0216042bf8c7497a70bc4389400180be000206ec0db01ba1c4a5cfc6a10ec11dee2e2877b0a712e76a368aec97071cc44264b7b8b8216ca5bcc34706592dde16c82d717d52dd60e092d496d756ac5684b638a2e16d25adc2a905a10cd619a8b5a96c32c5c3b98b1e96b757dc54d4b598fca1f221cdc73f2a810cd6afa833487330e641cd4b4d8eda34f25a4d47505ed09beb20826e968705ac2dc4a0184d246fa4e4c207150126e61fc95de922f0f9c21a49158bf61a2243cc66d0cd22bb23b3c7670ec1200e2fd86168fdf0b5caf64767873a1b7c1ec47418e521a3237bc34b07ad1a362fd820705ae5952306c4010cd64ef2129c37d075e058c1b741a98a06141469f4193875a0abc1b641458b8a14e208bc1170326094c4da81451b1e1db4ab981a91b19094e3b782528ac315e469d4253822e05140c989c916861dcc0d48da0822f05142b081171b3226e43b694ff1b2e06a61be95d902c6153a08bc253022e1c2c0d486f70c1a1dc434681a904a617ec2b081450e811a360d4860d0ac2045c170870b028a0df4497876d2a722f6c1ce95d92b7a4464346460d84a6045c38581a90c1a1bde89a868c8c1b15840a281a9022e0b845ee860d04a506a60d482528ac31dbc2b08145022e273c385837d0dee53fcaec95bd0d1a058c2ee92ef0ee6369a37bc561028a0df40b595d929fd196688b83dc8ac31dbc1299135022e158432c870b0d1b0df4aec96452b7919661be816b2bb1158612985fb022e0b9c38282d5028a1ddcaa08caf17fe124c69a81a90dee55220d4c1170e2217141be891502d616e42ec810b0b8a14f40d484a1122d045e1be82530e321a3450081170ac219645be820704a61a343b38d79028a36646b385050e421db46cb8b630d7230ac6c885f917111966129913510061db42fd856104a61a343b3811716c6572432c8b7516f22d245bf850505ae4f8caf88b6a8cb31a341ce963710061584ae48117040e1db42fd82530d1a17141be95f9073a270c1b68163047a21e432c87ef04d60adc5a5c1e507b121e627f8b890a9e30b2346c14529fe094c3b381170ac205142fd868d0ee21d065ad8207226a1dc46588b59194a14143a0468d84a61d9c08b8561028a183689a8d7d0bf635ac5ac850516c1182e39c87130c16183230bc7230c2d045e12988030ac22a442b0837d022e0c343b8868d15a12126015821e900715840a28b2a8ac31dbc12991350ac11966444880305fa0bdc07486f92c3614f22b0cb7b16c62dec424859704a6051432c89c302b22e743b9856117062d345bb95e10bf614145a5456182b20df4103887918420e7416b856106d921e61be919b10ee21e4401889b173e589c61a4b9f8a0a17ecb168c37073a4f8c1b68c11047a3dd25cec37d17ca2f3c2fd919b073a21e41b6889b03ca08f434784692bce4f8c5e04b7b9092165c0a28b7b16b32d64aa04b7b828a196442494ff16f6094c38c81450bf655043bb8493195e2ffc69a82d70ded2dee0a295389403141c1ce87352b8121264248659028a094c3b38b7b06fa280410389c3073a2d8c1b68c2505ae15860f28560968f0eac39b95909403094c0a2876717a5212612981452a921d9e0b5837d06de1c6428489150ece4e5232cc2530ede0df408b830906921962346d649073a07cc1b64659828a17963bb8ada8ac308f41b483d707b20cbc15b928705ed123e35284bc84a7064c1be8253091e15846c58d470bca2f5432c95d902b205ac6ba868d16c6309a346c503073a0df439182d70eda363435c8d890bfa21d4af888771a5a16742e386a50b9651ea32cc253032655cc24745e585c2486c0c995728ac31dbc247454f8d7e4bba247c253028a064c1be8d8f1aa6367c2a78be1091e57641ce815902d635fc281856110ee1dcc6d089610d720d0c6ce8c310bfa1c9ca894561a33658846c18d6c8a9f0b8490d848f832605145a1425386fa153c39a8eb9091e17942b086592bb256f403d815902c6172c2ee8253024a1a3497794fc8d1b17ec977876d1af650145ed8c2d0a060b5c893425386fa576403d82528cb31794247868d091e19642b085e50a9e3ae40a294ff0ee254e42fd8cb1040e140c092874197ee531c391957a8d1b1dc45ad46598ac217942a78eb9091e0b8438d814506fa53fcaa087710bf6124c658868d2c7e140c20187412112186c074888b061a44acad690fa8ac3153c2478735028a0df44ca8b9d1091094e1be839d2bb2058c39a95bd0bba4bbc0a281930e360b84b24891d2b82080412991090ac21962424c48f028a540a2f2c54f1d72123c39a814506fa36646a78b811afa580c2f288492bb256f45a381590b962f74092859d040e30bc43b82d7100658e2424c1451b3217ec4df837d10922f74aa0876b0d82172c89081590b3a21dc43c880311362804acd868a90931c6ca7181592a82124c97d868c8bcb123c0a28d990bf6153c75c9603073a0eac61785e517ba280416b87ff0f021c9caa086b91b2917961ce848f028a36642fd8d4f0a9e3ae46be8b8106fa1c6caa084930d1a11a420185e502b220dc43b88791112) (ReplayFast.packedGroup 6 0x54c4a68837728110dae1b587f32b815026a0493faa5371c641c4929aad430b5c9ea569f8aae436ab4ec3f50b56120ab4dc39d07a95a66756844b200d485e00e9216ad2f1aac31956958b86104429b540789be501a4dbc475136d5a4e39a85df0ed53d160e38f449153321445456918b7e16cab47c0c9019a0344750568d8eb61d740d3568b8742153ab44c7190b7a1d82b43c75b0ebe0a3ab42c04501315a0e099930cacf7015429b5123a20214048914f9b8d4209441b8836d0e1e039487b86989e1b59ec78681851f350afe13480c3230a1fec15f56818b8a14f2b3fc07d055e459ab3ec7590eae0692b3dc1871e193c260c381811e1159e638d8712acef0a841164beb8e122faab3ac0bf00c959ce368967189be1daab37c4cf086d59b69ff876a9f3f170c29f4f2587fe186a6fecf251bfa061c6e44f25830a06046e54f119e2206140c08f249e233c440c38f9e9ebb3d7477c4f219e423bb2b35c3a307ad3df685a8f6f803e01b27b5ceff1ed6060c7be4f679eca060c7bb4f5d9ef2060c7b34f219eba060c7b74f0d9e4206047864a2f887a147c51746638cc62cc459e865d166d4cf659889c91535198e99e8b2f0cc62cb2024c0492b3d59a601a8064accf00c40425665874603aab31c383034d598626b85af0f3d039e0e2836901cd597e26b879eacbb07e43268234acb7165c0bb565984ca0a5c15e565783fe442ab2ad1b50579594639f8682ac9f0f94263842aac9b038c0965649899a56e2b1ec01b2c79591e16e835aac8b071c0ba560b80ae00b4207960aac7f0c9c18f83daac7b00a420e563b805600a41789162905b20b43d056398d5618c2910c0cf244158de30086730c650aae0fc82ab046558d626a83ef087158b610e87e705be0cf41bf805306110056006842b001f003c00a8224a4b7110c92d562987d258c28f8c6a723e1589e3ae86eeac470acc11c561b81de4ea2b0cc5bd29b5583626084ecac17015c11156058b1a1d2ab00c2310435463e64e802d01fa0c2219fc33f06fe57c41d1918eabff170490855f989ae11eaafbc69f2421491602a92448743078c1d083daabcf0dfcaf355f586ee0dc41ec81bb22cd57c619e913eabcf0cf494455e380ae3b4aaf0c5d7191144be897859caba316647d554e585325392965d2cb099e15b2ae6c1bb02e9453e02d914eab8f01f403c828911cd56b601980d50302031cad5c15f25e20192a10c4cb2841568e26383e50851566e06a81af02bd4fc62f381b327e1565606f90f68f6300cc3d843c987921d82ac8c3e1087a147c202557f899a127404b801f08f553362de94ccaaf7164c863483b90ba20eaabbd549231555ce9d49549924a4d12076c38d01d9547e0648064aa2705ac1be836ea5db1714976550b82b6466aa81c441211953fe2e2910ca9fb0b643c05363a6c60192a13c2af03fe509aa71c65718614cd61c282df067e0c223d3c4c30f4d2fbe1c38bee968717045a14d498b7e3522089c38702254c16356950aa5c31aa4982523d839a48f201dc0c300754b2606092c882d317040b44fcb8d564b82467c3791f9523362de933483ef09c40fb42418482233a25bc299119912d625b875b0969534e18994d287730a6c3d587fd077152e6229803700c9528616180bca93f0ad4a68549181de462aa3ec3850ec151ee02a841aa8eb04b41728308a8db0abc0c9837101ca05daa21c46f0b65502e9ff876b07ae50261ea940785524e1a9ffc3a7074a02f29fdc3772b8d4fa614982910586097a9e9c2a905994ef603c807f09754e5603d807f0b7135469a08ed71aa23b929bac605081e18c2992ced30b71000e0618002a643531cb0652fb8c7218cc302841aa5f34d5c0d052f18f721e326a0c4cd09e92f866a08be0a5c3181c1078632a5bf1ac435e825ea5a70e2435185c729314a1e175880ea45306fc0d04ebf8c0e3afa8ffc02d02ce57ba5e8cbc529622f421fcc62f07f109ae11f826aa35f3ff47a9826720714666029821aa063501c345502f881e142c29e45138e72144a7f8c07b00fa0dca75fc6a31d7d3fae08380589e6f40bc7f482691e6d3b4e03f8ed29e8b07341b74f3d9e7a40c47a282671fe13cf67f5826304d23cf27f5cf3104ca3faa5b1c0b3059505a60b48b62a273143c9fd51278b4e11f288cc2a304ad43ee11f8358a1bf015c3185089816e0b2a825c03d245140060f9825c99171c3c0fa8c8a9f970b841844f75838a203a7b9c23f25bd3d6601392d29da70fa40164ebf803a00ac98d4eb985920a4a6d3c2c905160f645f2c2ad04bd2d165f28b449b3b0fd423d4d41abfe160c6a049b98e221c3c4dc4d97a1da065c9784d8b82820cb26c2c5fd2941360e15882349aff06340c881569ae3136c2194d6d88e212ca6b0cebf209211048254d599f963a6a6a8c43f1db93516b1885b8835306a49ba8d449a9b05942da4d419802300c2bf8c0a9a772bbc5858d298afa2caa693caef1656138c57e4cd98e7632143894cd78066019266acac7066e2a1a668c3e7193930466088acc998f57445454be5972608fc5f24cc3888a117c7614cb98c661c3c18341018c661c3c3028607061a04040164ca785b24efa652c1950ec1327617182e5005932161748c84993301448d74c9196d22e042be8b729913143c5bd4c8585d600b2621c4d109e930d661286ee98630acc11a4c2589a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9e5cd92939b8a538473e526d83be0cbc0749579254e0cbc3ac87150e3649b41eb9292a4db0734153806d003243528c8c5eb0366076a70fcdaf078236d25e5d19d113d077e5e581df27964d2c19787591c3e0f540f182b524ba02f426e91909c3f382c5e54bfd8d7e1b049364bcb83be1c5470f4a2388b2117c2268e672dae39c2503c44708a653e20efc1df1796236638d87152a71077e19b8bcb0e322b2c3b68337179603a407788d9140e049451181df1959281e19b8333140e2ff40efc1df0a9d23663ab87592bba23625e5c75926960cbc1ea83a31795464637f870323212f2e5e5875926960cbc1ea83a502761bfc38187690ada5ac4b5dc4dd23c52f2e3ac934b065e0f540df8bcb19b6153c1ce9664979759549a580f10eaa1bbc5e58e80acab1c545e6c7190b292f2eb2a87170e362f2c3348bccad5b1dbc5c354f9adb239daa70c4471ced4d2e9a580f1173653e409d82f51d0239ec716917b1b82117ca70567d8e2a2bbaa70d4e12d594d2e0788b9b29f21c5c38a871b02763a040de934b2d760494b5854f98e3659545464e1fa9f2387ab2ac7152b22582407781e513c953e60f294f8ac132c5419b8accaaf31c6c5464e0b8e2a1c6c9494b9b8e2e1c540eec6e30d0503c607881dd1c162e6aa7ac7150e322c2c38c96090e321c6c5454e0ba9c2049438a87190e362f1c70596e4a9c31c5438d81e52527049419a4bc38e2a1c6438d929317852e6e078959129c207945cd857f29f15386ac887152af2387eb758d6a9607032c0648e4e913b160c58045f39c561bb470f41dd81e22c0c09c81371cc65ba40788139026e36dc0198b031cc6227472e80cb00ca1e2c3c8882f10e6077428f85850bc6398438b87150e3222b433f85670c76538472c41dd81e204e409b8db70066227472e80cb00ca1e5442c878b105e17cc0f281bd160615bc38c8e572cfa5b9c09296b103ba159c7308e0b0bc633a20eec6d31cba1bfc3818e590ada130cb6095a309da396c242963109ae077244ec0f10be6079470580f10be6079409c81371b6e00cc2b787170e321c6ca7a81252d624b2cb2a821d1c4222745455655852a0edc13082c31c920324b2a8064a9eb2e6c3b794f88be71c5438c96130e2a1c6445696b101e204e409b8db71606398c2f996e92dda397406594f4addb03c409c81371606398c6db96e90be615bc96580bb29ea03249318e48a9eb03c409c81371b6e00cc38a871900ca1e4443994f50b095ba66db87170e2a112c33f864b1cb117ce38a85f315ca1604595567d9cc6336e38b87150d0517ce38a857d0afe2bba2eac1bd03cd077635b80bc81e31c5438d80f10e322f1a078c5f30a3e15bc0748cdb02ae1d5c38b87590e2a1c6438d80ef01e25ba41a896b1076e5bb40d5967d26ae17540ee934d011a5bbc2b396f107ce1082b78ce6b1c1e36e40d98062addf15bc37f87590e0615b43ce8e2504fa49741ec479d8e2e1c6420c41dd8e2e1c6438d821d1b62382471280c71932014471591a30be2389c0ee87cf0f4d17562b7967d26ae070c06f87590eae06acb58871502ae1c6c1a887170f3a0f64b7887570dfe1c143ac8703294209cc1b6880f0baa16cc26a856c8f3b08149ab81c30e2a1c6c1a8856f0dfe1c0c1e5879d0ada5bcc26e96eeade71c5cb78d52d0afe3242b77c7590eaa4dac145552daa5a2c8a3ced35701be1e72b76ce0b0be55ba6074856f19b6055c1a181250be61c54b74857f2dd71ddc65756e981d215bc66d8157068604942f987152af235aa70cc27d043926ce37c82f6913b227438c8a70913b1c5c38c89b28be72c0c2f996de8f0f1e1c44e45f38e2e1c542f98e190d061ae433f56e78e2a1c6445654fb818e019266dccdb29f61c5438c871b115a2f1c09296e597c20ccc5854cdb99b653ee07487570eb2454c0d58e0b8e2a1c6438d8bc701de53ec52e85812da1336e58187570e2e1c5438c87552dca5b9c70c91530d06372c70591470dda383c70984bd089e123466d4e0b9b9608143ac87190eaa382c149826914e15b9e581813d1cc65b94b6f85f1040a03a43ab87170eb21c543aa871b22a61a0c0d5813d1cba37540c386ed052652f2b72d17b027a3882b71c82f10d95b863768682adbf1c6458056dd80ae0884015841eadb74764ad15157a2ae186ab6cce6d2daf015cb5a56d583d65b4e14c822aada333a40778a30ad9f33c43b68cf2ad9b12ac20c56cba3b201a2b64c5850ede161ab63c82f10495b162508420ad8712ac96656c1ab460f7c1f48429098639e2b5fc0cb297153e638a871b29f15af60778a36a9f32f3c38a87191a7e03bc52752cb837a1bfc38192cb0179324638d87150e322f1c38b8c91040e354ca7c8d8e9f771d5c38b87010e321d5403e8019004a01e403f80b51f761a6420f952509e95aee3aa8a290dfe1c0c86b96b9817a13742b656b78096468ab5ac7170e32468ab59c7731a154f2e07487570eb21c5438c871b2bba4f2c4ce56b18e0a1d647f880ea9a5316045704b03960634a4b57c5810afe2b92b56cb030e365aae54380ef13bd34a638a8b031a522bbab54c6bd22cd2c0e38b87150e322c0c585866d15bd564638c8afe9a730104ac84c93a72a17825cdc7190e36292c5e480ef1a71288e38c871b19262e6c0778a22ad4f0b6411f835cad4b0d0499d56a3838206ecaea5409873a) (ReplayFast.packedGroup 6 0x5836243960ca40739bc130920303bf1b8c0ef5203806e5b7c9018e2aadbf00dc38c871b00ca22dc3c6817f030e1e647d392a11bed5aae01b8e091c2646542298dcb2407480c950567d8e2e1d6438d86a725e64724b34c0792dda0a42901d2030f354d8e38d8cd52cf939be73787150e32047c2ca4e6f9cde0b2408e87150e360d4419a8e5e9cdf047cb734e4381961174a0f84f09c2303c4701c7151c065b7c2ba8b2a9c071c5438c85710af22c2a6f9c8ad1b8136b638a871b06a20cd46db4a33a32e13b2511c489030e3842451c6a70e2e1c6438d8419228e288c20f802b00520fa49638bf102365ad43538bf1004a00ac24281df058a1b4c45192f3097e1aec11a8a332d56032c27688550f1e59a403280331bcd28ce38c871b1b8a36ec6d58db30c7a28ca451c6a70eae12e41398bf107be00a4015848503be1c143ac82c5059247cc705817b0396228c6de8dad1b86166457148a380b65aac06588a31cde37cc7018e431c4e01dc01980d503da4d8ab55c7190e3637dcaecd6ab15bd228e37f86d30ed60eccb7d80cb098613b442a917f0f1e228c31d863d046a59a470d4a238e321c5c20c87570e0a1d6438d82c50d4e007400c805701220a4425c84d90d2e02f4aec94ee83bf077cb7e8a230dca39f47338e71089a451c6df54e18e2e1d6438c82912df24f92511c6e529c2074cb7a96fd03be1d5c38b87590e320b143538dbf1cce288c20c96f305225bac25c54e183be5382b7ec1df2dfa1164a7056fd83be5bd43728dbeadf71c5438d8351066a398ab7cc02b003e4eb2b7ac1df00da012cb7a96f78dca399ab7ac1df29c21154372813f1cf553863728e7c83bf1384a7084510876113c2298e771d0237140aa806d008e398c00f8dfb03be54062a095a4a9c353848a995012de639b422f8db8ade70144b5a550189c24a4c222845f1b75538635384e10eae1c5c38287590e321c6c16295010832538425c82910d2e0fa426c91c9083e0074aec825eadd71a5c38287590e3613741f396b5017a4d9c00e92df2bb33d1462b55018eae1d6438d8e6d1bae117c22d8db91cd245ec036815502a238940238e571c1e06ac6f882f5030e275aa70c7570e2e1c6420c805709720fa420f4a3399da28cc0778bb4a3e743b40e2836ca0a3322c10e4fe9895a310a7b6c0e502e93d76542950115a53c2e223843b1db1257e22890908e87127c2d1965e83a73db4b79874303a61dc435c895e83a75bcc0e986a30cb64ecc78580eb067e5bcc9d981d30e860064011821b2ace241a785c01900464c647ae96e48e873db433388f283a73c2c47396eb2de63db44818f0b003201f401181d305e6081c11194e111e21ac4484905123e64d3c476823f0e863fa25c4c7231711074eb7588f103a623aa785d6eb1e165bca7b5c3772bb1074e00c802303a63daab79c8f31eda19bc4864991932215d42bf89a2932326442bc8994a79b01ec03f85bf0b6e235c03c802500324314a5193cd09695bc628085750a453c7e03f807d00f60dc41ba875f0e2216e2469c07900f6068446988e71e3e5bc2b77c6a92ddd40de3b890369ed7490410f95e69e174ecc478494d847e01fc03c807d00f6020c79d8f0b08d2056c4a64f199e323daab78c909195e240ab77c5c308224ef2b76c01900460882b75c7711ed95ba610d9566a4834c6407541d3a766246c48181d31ed9166e23492410b355b961bb8ff0a15f1ab485756d9810612529d3c07900fa4e9aa53c37701d543be2fe850514a93e5632d844d294d3db6b6c89109eb743bc7ad4f1b9e363e540c28f6cadb35b6447fc8f10eee23fab6cc65b289a47ce8f980eaad834c6403c801900fa008c14496c1044147ce1ce950884d747cc13556d78ed216da81fc6a9207d3c760c28f1c9ebb086c38786329d2f3a5c7ae56c180f201f4355837b051d577677586191ded564603e807b174b0eac5d2557983060762a84c07d00f653e23eec07d00f61f72a7cc37706e153d64099188a63301f403d83792631538648389030cc223caa4ac50f0b7529063548a40a7974cbc85c84b8a69700ac01482f0a54f1aa4318526d8d4e48428eec5c51cff0e0c9dc4e198b861044a4a92e09c1700a428a92cf2c8a16ca69fc1e502164d32657c07d00fe48ea5f3c6ab082e542246cc607041e4b820efc1df23ba56420efccaf11b22f9c19982f503be03c438a80ef1a7e5824197875903be0f5c07888d905ea2f9c1998caf01de34fc1d18aa69a7f03a43ab8759024a276470c8aaa985b1dbc3b68c2c995f23645f3833703be0cbc3ac83dd1c162b325f3c1df065e1d6438a8be71a7e0f747058cae9a7f1c5438c8e7f1a7e477609294f49cff236407782f503be03c40748715162a1d5c3ac871513e22cac70cc1ab1c3238247168e2b0bd615647174be78e2a2f9c0928b149c331c5c38d8e1897cf236419887150eee30ba46cc7150e3623645ee87770e2a1c6c46c81df27960cbc3ac8ba907ae1c6c38a8bdd0ee62f9c6fec3a70a9d23660ef8dfd0eb20cbc1ee88d89bfb1dc40ef871b24da39fc9538a85065e1d641eb80e90eae1c6c8ee81c5034a454c6fe89d6a3bb0cbc3ac83d7054e1bfc38181252d6202f426e91dca54f1c6c9534e7f83be49b419780e90e36055c73f92a78ede2f2273fc71b0aba39fc54387170e3619b45494e7f8e364a9c5d88b9b1cfd)) (q (ReplayFast.packedGroup 6 0x1da477a4dad82723ba26a6c13d1de532867b790b892474c0c8c446498c92248a5e1cbc31dae111c8454bc3887611047704ba99e1a3d82516c55b0aa61c4a511c37b23e524ee6508a2d01de2ea2451c56b0e251f562e08d4c8f3b0d5c12344818196507cb0642c589ba538c32b802b0871077e0ef82c9058a36b409296550592077c6d681250e2a1c646f942c58e2a1c6c1648131027e04f41628df91bda0cd409296e6858b0b2409f813d0e2a1c6c1628335024259f405a854e858b384472f4275898617c422184f08413150445641df84121c6c164871506a20c74104814104ea1c6c164871504120d440ef8273058a12041888133063e37946f58def1bd2031c14f928a890309d438d82c90e2a08241a8831103be09cc162831f1c2238547238e3b018e0a7494542758272082638d87191cde077c240879d04e60b1438a82c904c2228c19a813b037a04940f3817f031a09d47238df91c0e07b410492470f6a1f52451c71b0e3239bc0ef84810f3a37b4708813b1cbd1e760cc8e1c8903120470680c7058a077c1398e4103da00d413091d70f1a1e543e98859041624ec3ce88a31cad24ee36984851146395cb5584ab1cb6397426084ed088e5bcc72c48a38c321b8c731448185921c6c38a833509021c5438c81250b291206164871b0e2a2dac19a8121024a59f413a84810dca39ea240c4df1c2d09d638a8e032c122f0a0efc2c903be09d424081410266371c7088dde89034d8c6ea42758902032c0ef82c5006a01943c687990592098449d92a1090a09d49b188a284eb0b240ef8261116e120406582c5006a01943c68799254224ec3538759040a0a4473782750266077c1308481019624ec24282c5006a01943c6879925421c5c38c84191be109d60bf84850eae1c6438d8703030e06146e58a231c1e0fa413a4dcb8e2e1c64a6184191c01228e38b87190832395a240c1df0d4e1d641628205052239bc38c871b04c21204451811b003e01546e580bf127612143ab87190e361c0c3728dcd04eb1a5c13a4dcb8e2e37746eb86ed2736378a6e4c76f1645228e0bf88b71b95120624086e51bed12060ef82c904c21b946ee88b702fe061c0c28e1329863812162c1df0902032c6ff88a304e25be438b871b2dda372416286d31c12373c7118dd729721e5442c84ed097e13149c38de09c4737fc45187170e36015c353848109c21d5c38c82712df2108425c96ed1b920b146edc4d923c5373e38b8719090a373c6e8c0570841373e2428dd11bae00dc2438ddb0dc613646f1847d0d624e449b38dcf1bb207bc14e92949c1312046ff88a304e25be438d8e6f0e3209847118e25091a22dc0bf8fa71c1237c2712c0cb1275388e06587170e32015ca2e44819bfe228c13886a729c212026fac0bf127512060ef84809b9b399c2458e78890337fc6e58261017e24ec6ff84811b971b946ee4481890a37fc45182712df239bc13084811b96373424596f69b9b1c6438d88b702fe3e9c7048df49b971d5c38c871b0e0609d40bf88b6890300c413882610d0a1ac49c886e51c7239140f7829d048a4704b3a427588fa58c424080b904ea05d42da48a39b9637fc6e681df017e098449d848d1c4a138437188a29bff37fc6e482c500f25aea6ffd20304fa39bc38c871b1c4e111c6ff8e091bce3876026811a9c131c6438d95d89bff09f471386d31cde372470492031c5238941f08037088e130c1398e1d00f2016c0bf818d033237fc6f380d500ca45a43c68e230efa06fc70d86bf238d38a622384c304fa01e402896ab1c525b14966817f031a0664a038dff1bce38bc06a80330b3206dcad556c58e321c6c242809309da046c42a8de70f1e335ab55c0510e2e1c64b62520384fa372a704c27d0196372e3728e2a9b930b141648dc9018e02fc70491951b9537260ef92030dca1c5c38c82c5059209846e48e2b1cce465413880571bba5be4a2ed45d1275372690186e51cde1c6438d82612d565bac6e48e0f1bae22dc0bf81871f4e37c26e4c2712df21d5c38b87190d4e098402b8421090a12e46e4893b1b95372638b871b00ae08840f881e90e3209c4b7c8421090a39bc13086d32dfa3e9c49d8dd11b9e371c14e803300ca1e2c3ca87e510b2091446084ed2dea1a146f080ab1b9243642cb95acadfb1c5c38c96f9084212143ab875904c205fc0d388b72dea5bee8dc8854adeb1b4c46084ed1bc212fc0e3967cadd71c6438d8e091c4a373445b817f030e379cb6fc05502355aae90187170e3209f471280512d565b161f496c4ad57480c13e8e2500a239bc38b87190e361b4c71496ab00ca00cc6f3811b01261062b55c4c10e2e1c643ca885909da121420c52038dca0b1416482610da60fec01b96ab240609f4715845300ca1e3c3ca88552dbe583471456df84fa01943c587b71c5609cc70e8e6f0e321c6c16286d3107221644608e2f09ae5b7cb758e8f0122046c87b8de71bfe47dc3b483571c455baeb7586e31c615b7e2cb85af2dbe37fab75c47b218211fc01583df1c4e1ac411a84c3085618f470d56df835e1c6438d80652b5a1e446f387cf009a046c0bf9221026a38b2901c26105920b1437296ab006e0fec73787570eb21c6438d86a70da612f49018ddd1b9a114c13896f900ca1e5442c88c11bc2137cb068ddb08f6165c2d78dc9034e06bcad68fa71b8d) (q (ReplayFast.packedGroup 6 0xa5406980270d92096412f827106a60da47758ee703d6166499f87bb0f821dfc41080350ba23a142f5879c8653004426983288d271364349938e9c2f017470b51cf8552153c05e82d12383137c9f75191853e3bba18cc05d064a0c4c8e59185063206c4774813b22c3485477f515189ba0044154927701793d8615491669bef0edc19283cd1dd206cc8b08f608f53004431d87a91dda0a9426f94028f5318ec261832500be004426f82a90da21da43428ef5239202f4777807b03de1ea47734d4d802249dc7098efb09ae49ba1ddc07504c645421cac64b26a9090e7b7922e802b159c21840119bee004477e80151d0a04dc77485eb098a0c941218eed00ba06b40e481c31dea3b9c1508073015e1f3c0ed83bb1a9900561ca80111dfa005477c80b908a6117c77b92691e050e560088efd072a13146fb4395a382004477e8325232206f477482431dda01740d682a1015e1f3c0e58f010bd60e5436981db016e0edc1de82d11de146c63ba88c0864b032c06783248f3b04dc774401584863bb40e48ef50542004477e81bd1dd2033c00a8e85088e130c03380111dfa06f477480cf03863b9c03981ad04863bb402e81c91dea0a840e58f01002a3a1422383950da618ec31e8f0329a21a0200ac13f0029089621d9258802b004477e81bd1dd2072c78085eb1dfe110c2a2812319e9004600a8f0300223a148a3917b1dee577411295cb15ce11547034225817213ea00ac0111d0a04dc77482431dda08947788299019a0052112c0b924c500560e58f01002a464411240158996005477c422580223a148bd8eeb04863bb402e81ad0f5645541218eed03923bd409e8ef30626523200ac4c91df60fbca62401180223c0c05c93c28023004406381bd1dd1004600882431dda06b41128ef90c7a113400a82a1238108963ce8efb00ee090c77681cb1e0200440d680b90162371c8e78eff23a246c48db91d71dee3bac017800523a60f9c85f87390aa618ec3298713044a50acaef829d1de24e0c77751d184863bb402e81ad01721e2c9c6829929023bc28e7c2431dda072c780846100d61e3c9c591c183923bd28c8c07303863b9a3cec3ef04863bb40e580b9016e371c99790db0c9e18ec3ce8ef7006e1164032878b22da1f64777869721e64e3c28781710fcb07fc12f401183963c042648efb0022116477b879d892e592a008c0a303963c042658ef9239e45b43db80ad04863bb43ce863b0fb208ac77781e9002206b405c80b70386072c7738f0109923bec1f7869704be120c1a992648f3b1f940e48ef50f3a37de0e58f008f3b02b41218eed0172172c2648efb07de58d40e18ee7271e51a43428eef03de1e723fec0cd01920c9677481371d090aae06491b68487090c74281211bed090e19281bd1dd2031c02d81cb1e02070c77381c91dea06b405b91d70f161e4c3c787e50ffa048411982ab03d207c47778eeb23da0c641218ef1098a098416686e51df90c9605b80b11b8e00d401b8eeb1dee07c411a82330e760c940938e249bef02dc6fb515f838e1daa872c2710599430e0e4812ca173130c01a845f1c021e5442c80cb09be3c0436a91d09ec3032c8c84f0d87e610ca73cc2b5298a137401280bc9cdf0ef40ed4e45864e3bd271dc6571df138a60f6829d045537ae1f7922e9903150409648cb83663ba409b8dff1d09207e2b38f00872b13148614391889e2b72190c1b30bd6174a18ed1d900d50c6603a829f22ed08b618e8e85014602b425f812506220c6477e84c309823be477d91d32c6a3bdc31d865729723bb43c5916d04590c6618e8e85014602b425f812502420c8477c84c71df60c6403f8eed056602f2190c3111b8e474cb3784311dee18ec39d83f3006e0c948728eec863b04fc18e431980c202ac056812106220c8477a83911dd20c640a08ef307760e5440f878f230a232a1c8c13b1c523bfa194c299053a3bc48e48eee863b04946e38137063a3bf41c88ef506460ca47208ef906430ad46f5431d824a130c2608ef921b63bea18cc157063e3bb474281250622028c25f8eff1b8e055c1908319063a3bd41c88efd0986117477c806b19021e2c31d8e3a8723049409083111dfe371c1c88e8502ae0c7c19083191dda38a477c8e4187e642d271dd16d2ced38a605180ad097e112c2638efb00fe02f41578eef03de12de114915f00d50e467748125023a048418880ab097e04f477983bb1efa3be426384cb1df63c0403f80bd05660abc1548eed1dde3bc40f784b7072205fc87b8ee69c4b458c9b04e139b9a384a711c7691e01385e1938eec9c2713842339147096a4ddc56e4e0f852a0a5c14c8eef2cba3bb26e6c43b1b99382614c84c300be034426f84d91e023bec03b81371dd206cc2f5884122ee1f248bf8e0908863bfc0aa8ef30782076a704d5a30a8a381e09f8efe9bff37fc77880d1006a01943c5882f09be13647808efb2b4638162a2813b1dfd37ae2658deb1e01380e8bd8eea9c03032c03244f181a21b5c2784dff888e110c74281511dfd37dea16806c991b32340364df389ae5a726f8c07528ed37be24b96489bd7131c2618efb1dfa01fc92f4de9892e3bda6f2d17b1d0934f669e8b3c9bbb01ac7424dd7835a073c0d78ee701be16bcaca880f1b9f0df4a5a4dcda28e3bda6e5c13d02823a142258efe9b5b36b40d981b11e02) (ReplayFast.packedGroup 6 0x500a121cef104863c0c1dd829d1dda0a9418cc6510f590a7677883bb0022190418c8ef307223bf41928ef107760c741218f0301523a1402d80111dde01d414e87d922aa0aa43ce80bd097e36b43d543199de200443c983190a923bea18cc54b1dd612047778ef1063a1f648b6878b0f260e4477e83bb04863c0c0548e850022130418c8ef5054e02f43cec64b120d1e4e77884dd077512061c88efd1de20eec1218f0301523a1400891c908564ba426a86d31dee3bec01b84530901152e1c88efd1de20eec18e80110a961e2c8b68e291dde190626e91c88a9702a47428325236d0e461c88ef08777090c2a58f030dda0eec27d454b9df20c7477e854b1df602a474291bd10721e54223832500d515a66d68ef28a970eec008854980fe49ba215c2a321c90eee18e8ef901523a141c88efd064a111c115c4d904550e461218246863b090c781831d06ab1b8c5ad431d84863c0c37182431e0649c4121831d1dda0b0c1238efd04c218ec78180a91d0a016c340867d0c2a0d5477c844709861ea478083911dd609c47778075053a37dca68439183d600d4700820b0fae1e4a1aac63b0022137405e802508650c7631d8011054a500c05a91cf29d9090e0548e850022074c121863b06aa3bb43ce93911dd60e4477c8f6106390e4615287ac86ab090c0e980110c7a3be4146c2a905190ca60fd8234863b42e477e4067889a019a121c1d301523a140088f6105523bf412180bc84573bec8de88390f2a08aa121c4d91df6137477c91bd10721e5422f832504573774054c31d0c7608ac77c80a904863c0a18ec22b1df202a4781831d1dda18f4121431da3c230c2115d1511de213740548f0303a604dc7748011017a0a5415982af056a3bb47778ef503de0c7431d822b230a1fec8f68e02863b04dc77482b51dea06c41578eef00ea454477880a91e060acc776805d052a1ff46508efd0dae22ec3fb88410982131477d8f0107de35c2121d1471dee10fc8a380a91e0645ecaee8ae72c2a2ba2054c65b0152091c77e40a9815204dc77480a50022371c12181b3036206bc7808ef51dce159c2b48ef91c263bec26b8dd70b5e11ec40783672829090e00882431de249dc18e80a91df6384c77c855d06523bfa18ec4d924dd02a609f8eff06aa0e4477c8efd063a110c0548f010a8a33d2054c3911dfa04dc1aa8ef91c263bec05482431a9a3bc2054cee9002206cc0d78f0101523b9a1c8c65b048d0d5609f8eff21b60ca47be8efc86533bec27091471dee12d49bb839084870c7470782b7026e3ba419280a500220ca477c813d1de60f0412181db1e021f24262835521b604b477d938d1c2e0f6c4ac4355826e3ba409e8ef30782076c3e4887f04864a7478043299b9a2b9418ec1371dd217c47034227898610ec8fd40059df23bb400282271dd5001614c805f064a12fc052801109b2137c77d8f0100ee0f94194831d0f5621048bb91550f1645fc2148c81062200146f2431d83663ba409b8e051d0a0c74ad1422785320adc26c8efb09be3c041948077064a12fc7048e85006a37fc8a781b31dd107e615b84d91df6137c780832907ca01dc0f4805f064a12fc0528011044e07c40fc8eeb1dde0a5c13188cb07761eac8bb8bd70dae1fac8bf935b085210ac3438c810a96152432083551c891ef60dc8e448f5b137400894028f3b00448e346938ffa46e232ac3e709e25314781446da17e3bda217c6030c6d0cae1f394c4848f3c0c119c6e102c3134c27d40e38bce39ba057c0a500460064012807f03a63bec78184c71df2192ca0d40a989ae16bc2f0400f856608ca006c00d001e10ba002c065000a08a2052c0a501a600a46e380df01c2038c7738073015202bc15482b5055e0acc7788ef51dde3bb43fe835700ba11b40b08ef91ae23c043498efb267e13248b5416181520aa477882b31dda037c77382b51dea0abc77783570ffa02bc052816123960c4c779813d1d0a372c09c806b1dd21e2c1de881c82c302a41598eed00ba037c77382b51dea0abc777835703de0aa477887fd015e02ec03980a501a600a43ed918522fa1ee48bb824702c2131c342832a88db02a41598eed055e3bbc0f782a91de21ff415a8ef50176037c77380e301c202946e3863b0caa3be445187e104550cae2cb84831df502be06f8ee7004206dc0da8f0124ba3bd2054c021002202a405e40ad89ba3be2054c0a91dfa02b4776879d097e017406f8ee700e6029426f84d91e023bec0db8599015e220c41940a981523bd401091f8815302b4776805d01be3b9c03980e1014a034c013838d036a1e743e087bd015212fc26e84df09b21eb477c8f011df6211c2cc933f07ca0d5c195846c914706d405280d3005207bc1ab8df10fb2058426387db0b2e3bec8be84830d0a091a410c48308fa16fc2da4693886a1a4c45147c181be3b9c0da8073014a02b4776805d0f3a02bc0108011097e02f23ddc7630e251e760108011064a02f42698efc86571a14777825f284a0962056c11d0655029605686c3014a0a5401382348657009c11940ad804e029414a80ad0476371c06f80e306560c9c77a942723210ca62238dcd1d0902b636682950153008400880bc814f50948848374814b00440108295017a3bb426c8efb09ba3be41f284df1e020ca477e829d1dde0a6477882a11dea02b405480a7014a)))) (q (q (ReplayFast.packedGroup 6 0x16bc2b4513b80a644ea8a7c0c12af1452e0f183daa28b0994b33508380a20fa4250841c878f0f1c3b04bc38b5e4362236c46d1786112c221843d1da911b6236908308ae113c76d5083a1061174768446d88da4212886d46320bd4396383870f108d0ac615882389df717e432f85751df543162eb85bd29ba545497a483f907e426285cc58d2d064512819c72f2c093fce353929a9fbf3f7c08b4fed803e35327efc6ad28313ee638887092b7a16b44e14f9d846a4e4430386329efb1b8cb454f5f87460f527aac72d285e519c7a3c2b322953bee77d91009e7f0e249364ca187063282799c23104053c0e77d8ba69e03593492885389dff1cb49984efd89a608b277dcf5f10c13be62fc86610c7d11b6236909089030e042404ef78ce65132293c0ef0a4d3bd638882e705d205d4992418981de0622779c61d276a3912778c4d329013bbe36480bc9ddb03841784eeb85260a241bd94ee9dd3170c29b4ee79eb23e9a76ed34b07e53a16a6e832b119939be33b8e3a9c8b0b6417d4e3b8d4618ca714c37f06960c1c385874e9c471dcc5b24b5396a61ddc5b24e178e5643d21e8c3a307a1384e6e3876a9c1f1a7ca0c4e09873a371cade442f8d3a10ba703c3772d3538162eb8e038a1e4c02276c4c309d920b601e8405105a021a4d9c207111a20044d9861c9c030d1c9d24dff8ae2556a6fbca1f06a137c62018b489bd31b7c3b04b4985b22d226f2d3ff2d26153a37bc37f0ded377632f94409b8f0f5ca0383d48f27135c3c94af782ea05ec0e385b295e3371c5788af69baf02041328f369b9b009c01596171482107a5d5cbb31756100c5d64af195e2371c1fe8ae69b9701549214dc7a9aa2bc26d6c0ef2911353625e85bf090612d2650c34312a902ae1a493c8814716144368871105e1f3421480ab01460762640c4cb0bce151421496e30b092ffe8e1876a97e3147c07c45cf8992179c2e74bdd88ae4fc48c194fa97af48848ad920c96b703543d8495989924dba483c68b1f3a0d62480c3810d4e5a22465c385042a2ffa45dc0d902ed228e7ef8fb903063d52026c04d012d220e1a0913e908f0fcc21a48398e363274389481fa642207a419c8330cba1994573483395d219ac596481fa98e2f7240ec2af04ad1ff6256921c8fef009c00d821e8fd74bdc31a47e38b8658423f0c6a705921bba35bc6b724ad1f5e1c28c9d06191f06201861a8f7b104ca5947ad86fe4c4a3d5c37f2bce014caf847a9871206921e8c37f05be579c19e95f107aa0f5c196805307a11e7625e84b90f270fa42414693a9160db232ac4cd093a11fa328c07f09ae4e1a071c0e31e8e3ccc1318f3e8c871d741ea46418ebe0f5a2b4c1c72a31152e17392868a931c5ca2544b7884e190a240c2c907a911b65e184531db910b61c1837702e90eee16c82072d4e08fc4b8818505f50ee628396948723163c986432781de50cc29343258b7e0c7e38d947c863b1aac31b43198f6603d2167c6a104a21a6214ec47524f1091e04a84ba84871ab45f8423b8e1e1c1c196422d856a4e22115c04f013246042e3910d232907e61c183d881c7038c81982671fe5038e13482651fd902b60e2922881530aa416740a5819e4a0a033c2a5231a07c49c882cb059a58b45158057043600461bf95f0801b07c47124005800a3be426e800d03f23bb40528011025a0c44033878b22da472c11d4067801a019c77e80051df202a474296bf23a63bda006c0671dfa001477c80a91d0a090c0fc8eed0ffa00440568ef526d63bbc006863b0fb245b43c5855d22c100360338efd001a001477c82430ffa02a4742855d0ace3bfc780845d0bc64cbc3498efb10aa13ac32a9376815b02b40028ef90372207a056c0e31dde01f40088901000a02b2071c0671dfa00340028ef9048607e4776829901523a143fe805b00ea37c48bb863b0f1e5afc9008ef680cf00340028ef9048607e4776829901523a143fe805b0022133c12381d3017a0abc777807500ce45dc6f8878f0c764b142364067800a3be42678011048e074c05e82b500cd02be242921e80cf3bd40dc8f0124661ae4862400d8156001477c80a91d0a090c0fc8eed0ffa0294008822d025a15742b38eff1e0213142648efd1df6091c057917908c201ac8fc82af0d261e2c77a8eef0f9a45b48e583131de604e40718ee8800b02940088005015600342a0822d025900160fc8eed000a3bf414e80a91d0a090c14c87fd00ce091a006c00d098e132c77d822b1e0100360028efd048607e477682990ffa003414ec63d048d08ae0028efd09a202a4742801122f208ac2208de909e908ae0028efd048607e477680a91d0a091c157863d1dde1f643f1916d10721e2c21680072a3d0016212824303f20044002822b04773bbc03e8900845707e41218425000a08ac77a82b504764a0403d8ee7036e388a11dc1f91dda01d426180a91d0a111c12182990ffa016c8d9422b83f23bb40f78075098602a4742844704860a643fe805b236602a47428447048607e477682990ffa12dc0fc8eed062615a20fcc2b303f23bf4123801103a6459a0fcc2430ffa02a4742805b00220a7478181d30dae02f425f822b09ba3be40fc84df09b208ec7808efb0f7a01dc18f83271de60ee477a422b9e0638ec31d80a91d0a117c12187fd04550a7632683191df2090c008823503f2) (q (ReplayFast.packedGroup 6 0x48e22e9c30901f2413c3858711061e3e2400088cf256a3ec406a82f31cba090cb2b8f4f206a00e40c280c304ca48e207cc30f1f12000446792b51f6203e41218f4f030a000c1dec4cb206903e6184830f227e00044678f8901f2084c95a8fb1036a0e3415b80eb01aa0bcc2e98ec5026e3f341ed8181019a0ef450a915d06ae00e481a82771e9d174e0da829b01aa01cc179805b0066032445c80651f9a1e2c3c6884122b203cc09d818520d63d3c95f9059238a3344250905f098e419a2aad4070ed5132e157938088ef233c7fc830b23d2099c1719043223240d2121c00102cb013c04a400180020e1c2e988cf22a6019e12181a080030e1c18482e5061e07d42e98fcd26a2233c762873d209e06c403380eb02fa17040d5804f193a01e40cb817d255241b40ab93570aba417c26585411f9a3b1406381650aaa578c23b9059017a110414a80008e7b174c1c3830905ca0c3c46787c70ff21cf23e3c1a1035617047ba473d919e4d441c3830f229a407c7c48ec5006605fc1798e5d0f8e410c8b7878d22b203cc06a8fb10386470a2e9c73d0ba51fe672e87c7070e45c23e3c04f04fa0a9c95280990d5208aa0bdc17b0b7e11c464e473d870e17b68bd830e8ba73b147c48033070e0c24172830f03ea4d440bf88cf05e603ac0339357031a04ec2a08f4f20d6174c8db878b0f1a20bc8ac8bf120b2578c02b8cd10bda419a033d351119e03ac7c48fb101aa01cc019805b070e0c24172830f03ea05fc17980f30f5e1cf405f80c91e9e410c027827d00ce4e0c016901f206a0f7c83f473d9f120bcc019817f1f62035407987b50f224d4446780eb070e0c24187806501f2174c835873d20b2110482f855d02764be40d2804f252d1cf60fa805719a2087c82f862f089a41ba2e9c4570ba6015c82c45edab46417a121d42302f903e61c2830f01f245ec76240f9870a0c241878213227e233c0758c9d07be0b94179820d01f2146c10a8f8900c200cc2e9906b0bda417c22090591da61064833848504864ad47d8873d02763f3239ecf8901aa073c0c092a901e641b43d7882312b117b62e9906b006632741ef82e505e61574668935907de04b409d90591f62419c0e58fcd07fa0354836818112b203cc3da88448ba7112c22b905f19a2416207ccf8922f63b1401985d301f203dc0bf80d5256a3ec22e9c26122f63b1401987b30f6a1e6c3c885d31f9a17b47a780bf010a05fc0c295cd1f6117b68bd8ec504fa4da482145d38f6a1e448bd8ec50b3b00cca60433da7de0e8c19e8dc68a4b12e4a5b84b288c703bc280840327750efe2b991031076118a1dac6610bf23c921c8c5770a0a173443541d1884e1c9444588851df102261c083892add00f61c487f90bda00f40448ba283131a04a7340898ff22e4401e85ed148a0e141bd83810112319c5b5875f03120744074839083a335f40ad918b0ffe201c40987c523120efc8a141899afa056c28d80ef292244cc3ff8807185e44ac40987c50e7a0ed2044c7770bd900f62f6877717220e241bd85ed148a098458b875f21722af44f38b0102b6150428180ef23fe0624a4881d10ffe201c89587c510c620dc2ce92eb0a4a1324245803d0112174c43f87968bdb29143fc8b9107120dec1c0875f0eba17b461f8cb1144e33140ad90b9192e1f1c8ff94908f8f03bc28187ff100e44ac3e28863106e4bac292846701020fec25d8c588bdb2e441c08acf0ff217b41c08ada8bdb17b41c0875f21722b2a2f6ca450ff20e241c2837b0702098450e89dd0ebe03bc459885b10ca44ac3e385ed17d243222f6c15b228617b4b104a1d948a0e241bd83810ade15f45ea93ab065e287461c815b031252442f38bd90ffd2f5628d838117a92fa6700859123f6285461d8be9124b24944594a45870a0e04522479d8ebe1d743ce5203838e05e2899d5112266480a1dad18929ee0e346be960307690e461c88d4e993f1dcc64f525f8eee2c0292cc77719f535d63bb8d748ff31dbc3b8838115a11e1601d87f90f09495e0df9692987703a450a8b8b01de0e4461d524789b211ea775d6c31dd54476700867e823700a400f811a8313056ca48911d031144be0ad8503225e591a5f4cbe92c362e2a8d6c057235948a687f96dea43b50cc459521590b60e34a7a4b9186f60e245c8408981820222901c38f2c8d47fe19793a498b3321c1fe8c74943b28742be8a2695130cdc5444b918ebe0a8250ccc59143203bc5c851fb865e4eaa150d2b529b50a7e150829f202547ce49282faa3e34ad4b0c51ed8e161c1438887e49ad31dbc3b68d6881c3038486151d98e161c44a7851d195ee16e20bdc0e502f5471e2c795a4a29f03fc087802c915304744545121abd644827efc1af229d383e7078fde9e1706bcad64bdd806e2f7213ac0cf04e9382e2228f0a88e311c470551bd818659627cdc37b1f35000e0da80029d13131c74450e58e024392112c4c304490c963568324a3730b248f851b7806259d28d9c545284146560c0959a87430d0c1d04eb98d4e3ae28c8c5bd25e906660cc804ca30b1a7493a417d838605f28c1c3ad28d904061c381009b4f1a9c6d3517d83e653ba8bbc2ed2bf545ae1be91fea2c30e049f4515b8d464c6a3bdc10b0ef535b62df8d6c9d730e0475c4bf38bb62fca4ffc5c113fd4556336954aa2a3436ca6484b88ad3) (ReplayFast.packedGroup 6 0x24542e588a127de302c16e872710e9303e32f8ce10ede341a5d9ccf30ede33a232fc65f15d11f063e08c7f0ede31d23e0c7770ee2342a334d26524c647fc33487c1175a33c25d7c8750b960b749f78c00975b11a42018ce10cb651c42b794b1181e21823e0c7c11a361dcc683466997665b3c3e08bad0cd233fc68d887919c119a65d787c1175a481c33496b2a40f100c90384692659481e3b68d1c99c311a4201932c989f1dd463a4c49804e482a3e0c6c31f6e1f04670867d28be1dd41a78c6c8f832b7c7db91ff080631246278cff1a2e140c3e04c4fa4c23edc8ff8403247131262018c4918a2313c903865c9de70d3ca2f4833840e03bc77947c18f8215bca588861112220cca2b527599f61dbc680526f9a2649a63b78d02a4cb33843b98cdca4c733fc930c77319f533c6678877319d11f0668b85f928e24fe432d8c090f820b74a1f5239a2de15bca588861112219743b98d04a40f224c43194b10ade45ba8ffcd1123f71dcc68151e9869e4f628e1c34b27b12ed6629876f18952ece671876d19c12ebe3b68d00975b344c3b68d1097572eec5d68bb517562ecc77d8bae9937094464d82cea31b105ca08853c936f4c044db870d01cf16fc23a829d01ce16da8b8d6bd19e520ce4198aec82cf1cac3ea8bfe81e7059c079516f8cfa51c22b5c40b1dd110e62b5873b087140a62209028a2bb0f842024cb9842a1aac65c4ffb8d4a090a3b3c3770ecd3efe7df8ffb0bd63fe28a6d333022d450e2208fd89e0710042fc8f02a2830b840f751338d3a1d82898c5bd262944662618428a207165c0af50f18d564a6a869c389012643263568292a12b06cc0ec507f8d4e0c7a32ec5f90cba186a3fac88b112a204c3fa8809077541b695a95af26ad38261bb839d2bd63822827c76f1a1140f65778b310cc22cda7dbd04315dd382e7058ee32a06424a7c7c71f0e462aba76fc76f162d0d6e1bf8111069244fc81e835b1dbe163c070870b1c253b7e1bf8111069244fc89880ea86b70dfc0888349227e44c407581110f5a40f4388853b00ae14e42e1834922624bb4172931d1f6e1c2c87a837f1f1e00b4207835b1dbe410e3b7876d165140d615691ec9dbf015c10f945309023bf476f435b8f5a1c2c16a837f0692015c102821f06b62bba76fd2cd20690d6e59883fb1dbe27c41ad8b209dbf196c43c86610fc22cdcb2596a886b7056c310888b10260d6c1c68e129c174dfc7058ede9f6f0d24898903d0e1643d47db8ac4a06b0b2435387e1051e4b7c33f4fb78ede0d248988abc9f1f0b8c81e4b8785ba0b645c34f89a73a26027b6c6a90822170ca4b4f5b8b8a14fa794c151228e14fa792c60703e218ca78dc3b32d253c1e35981169b8f1dbc5724d9daa5a2a4264bcc971eb534a6694818503063dea694c00503023ca2668cfd71f6e06047c74cc580f6541264bcf1b030e06047834c1398260cc464a40038306000a62cc719115a3a0261fcf53030e3f3a61dc75907b921e661d887929b22cba61dcb3d29ae2bba61cc1a1022e203a131c2631e592fc65f8930d246e1d6ca33841c97e3107c20d86a928cd2fa63b696b292bf10fc4af4bd9a11e425421d909697ab16ac26b8d9c8bab17544074ba38ede36325c8c37b06d92916852853c944f453c29d45178e26145628b8515005928762ba8d28942b0d241ed42bb967a2a0415d8ada930f00e40c2937092b314bc86948859f4e5b7c31b4845868e1cc49e7483b895e4b323fcc4d9059d1cf62138e968d274654978859c8bdb01948db80330009175634983748ba701f44c3447980e643c223bc1c506ce3db21dec44729c90d7e6018c29084e306a1abc75f23d608b41ee42ffa2821d1a121c719240d07be1ce837706d9057662b919081f327c432f89ea81e703ec0d0403f8096108200bc017007e06fc1d281e680bb29dc3b78a80807f053c0df81e7079a381c01f9665017900fe05a8eee802f05642e08017007e01fc116403f8b825b5a00bc0b508f249742db40019f120bcc4678001256a3ec406a8017070a0dfc01f930904863d3c01c818501e61ebc3db805d06be40d407c928d208503e601c80c304ca1cf202ec18501aa413c93083bc807f005c1bf8001119e4ad47d88f89007e06042ea8fcc807f005c1bf83851f12000446792b51f620354179803f0616090c7a780390ba603cc39e87af0f6e017405b81ad03924e040ae904f06ae40d202ec05d208609941de405da70640d4930936d209d00fe00b837f070a3e2400088cf256a3ec406a82f305fe0b8c7fc803f01e61ebc3da87b70f2201747a787831d8a0aac8219119206a4984827808583924db202ecf8905e6000446792b51f6203547fc803f01e61ecc3cd8017070a174c23b873c802f3e2400088cf256a3ec406a807305e644fc187830901d607d417280f9208646049c1918d1e9e40d480f8039030a07bc02e80850ba617b4762801707be00b402b905907c2417c3be812d0aba1ec4835477d839206f41eb9088802f035403980168ba703042e94085807209841098c9d07be1dfc3cd80852592174e05f87f881f30c2418788cf227e03ac00092b51f623e2407c904f0ba6084c8a68c9d203e0f7c41d877d019203343fcc7f91d8920ee7c4803300da3b123bec26101aa0bcc39e8f4f04ee40d43be878d22de454c76247f9826e3f3239ec0d5030a))) (q (ReplayFast.packedGroup 6 0x175caf094d102ce503491f461796a61ddc6368c7118f653cc2808dff118a218432d889128be3cac103834d1729118e5d9835d08c616fc30b82a106ba0d6423186170d6616fc35287c126162ae4937874119f2342c68e8a37177614042fd82d901de55dc9a2832f10c2216c43287f110261e0440483bb0e522da460583a309011d063b78cf51a0e2ec428087210bf60b64b6888b50d1b218cb7846178f820d6423186a506ba16fc85693950d7e37941ae84630b7e0d643e086a507061d8435986af26162ae4456859524de1a343b78d1d1776185c5b4468d9a0e2d945d88617847e081c72390011c59118e5d9835906ba1f043a088330d1a1f041ac8ab9115a22cc93786170de61ae45d582d910ea118a459c6a7059249bc43a8ce319f2347428088c50cb630d243ac76f12c633d477d88b290671acc1ac468d8f820d641ae868d0e831cd42eb8f0f0d7e59b2346c3590f821acc55c88ad24de185c334c3a31941185e3348cf91a3a185c60585010bf6218c16e8729116919a63b7896319ea341c60195c90a0217ec16e93be8c2f338c67c8dff1a15118e6718cf91a3228dc39285f908c50d66678835d0c2e16fc7db8ab915d60f4433486f91a22342451a8b6721521a3468d85fb069e517c32d835910662ee21acc5bf07a22d9c68d823f12f61cac1bf86f31c2630241c682dd11ca0d643a08cf68d1b381434f86c90d8633dca27868d1a2e14045dc83fb0bf21c94653468d89f64412334c35d1f6e185c57585bf07a21cac55c8383188e1be44bd8d1116ce346c1a7945f1c26196c1d188e5181233dc16e85010e5219a43468bb88e831404394920e8df31dcc57246698bf61404394878117de222c1028f228cbb08fc483461799e23edc57588e523fe2bac7db872b26620d3c2b7945f0cb6499432e861719ed197620185012ab6231443088910cd219743b98d050d86341a334c8c528ae300230bc77319e90f4635692c086bb2b7c55c866907a20d74aa386f90c2e2b9a37cc6b3289a0d141d193ef2a621b0437086e307aa0f6c5ba879c8c2f2b8c37c8aa10a062b944ef86b915d217e439388e50c2e500237cc3832c49185e2e68ae086bb2ecc3e083d106ba22b435f86170afe25f46f24617915a1afc4b98de486bb49d430b83d10f821d045da835d10ea0f443e08741176a185c1ae8ae7180a1dbc5b286f917610d76379835d1a262da451b8c0b02b60b743598d1d0bf63e8a1aec6f324d230140ad850313ee0b743b78b650d66341c2fd823f181e20541ae49f78ede300a43acd1316d22eec8b8820710e9185e93a866907a21f043528741176a42ac30b897d1a262da45dd82070d4a171c1c187612156087471688030b29185e35285c707061d8437f90ab24d21dbc4b98b651762081c16c86171166300c6ee83a3065e384a30bc5030c2e17e4459c6b91a091be610380ef11662184432889110120bec17e86f913ed1d065d9866907a21f0462786af176a1d0493a4c4fa766313645688038d7e37923a0c803146e056c3a08bbb01de22cc90e885b065e204c240838d2311200e93785030d660e043a08c0502b61dbc6838bb1100603bc601921d0e6e0cbc627474186921d02602c76f14611d069d98dfd09011abe85781df21a64f840f986b329dd0f466788aeb1f6e1cac33483d119fe314468885030e822d9c99888e5069e31342b78cf728be342460485cd0e52196c6028bb90d1a346c6238a3502b61aba623c3830b8e57da602cc5112f633fc1bf8e13071a0e9c8978c7714691d064bd872b0e2a0e048578a351a1223941a78cf71c2617341c683a3225e30221e8caeb1f6e19a46238c0507a231343a09260989b23941d19653124b02dc16683a08e831cac998856f23f61d0463e82dd124a3134077877311662d9466e88648e83140c1a7945f0cb623941c185c712c257dc1d1892518fa388c3b98cf50e82341a66ec2072ae124963b98bb090eb249472243d18cd23edc5758c47180a1cac1a5837f07a203ac70983a723f631dc930872b11ca384c1c6850318fa21d436191e890eb0b743b98a3119ea21d46834c7786fe31da43ac72902b617ec43a88152c8d31f63b98c0298ef171c0f2921b02124d940d24c4795d63edc3348c05188e498438a90af07021cac998834f0ade31340ad8773189f2ec4b688973116648547094c4d8ee628c2623cfb715d60d2ca2f872b0cfa1dcc4b98381182f384c36693fe980b1dcc6254c019a361b0c68b4aeb922a31f44b5c7771a1124563b98c4e8de71cdc1e8466995ba25ac3348c770d662bac6738c4719d633bc2fd8c0127de172c2cd86f3122930066008c050a0a23946724c0588d2305c6704aeb92d619a463b86b3180a2b8c5d68aea980b1cac67e8c4d1a1e140c2348c050b963374676c5fd0b3533761a79584980b1ae49f78d0d180a305e2fe8c1698ef31dc636877719b931de63b8c6e99c31ae46764c1785ba305a637cc6f0eee33a263bc96b0cd231d43598c7718e749646394c77975a31ec3bb8d0696ab17e416e8727277e2d548ab4c7598ee1ddc681496b92d631d219ec37f067931d6671876f19b925ae3348bb50f821ae44b54c0f85ba1c8c43a496b92d649d25d7c76f19f525ae93786b3181e2eca48accef0bf611a44b586bf122a22845d785051bca33925d7cbaf0b35303e2818c0f1a3a34642fd84690b36) (q (ReplayFast.packedGroup 6 0x3cea337c76d0cde1ae48274ce18d52513a337c6b90ede19bc5944c8b85b22e52346d49101de1a344034c0187aa0f5c0f1911697f3051c0a683d68fd702dcae1453d881e2fe2115c22b1802074c670853d0fd60b7c1088219214a4d7433347eb8a7a08ac60081d30cb6199c30087eb0d563f2c46586308fd7196c600822b0a7a199c3008ce1024a1cdc39f81d32292569c11888cb0c621d744fb95408a7b33841158c010cb61a8c9ba853d03a6344229ec1d30456300432d86a326ea338439b853d1f96085c642811d19c914f66008737045633843518f590cb6322c29e86bf0d7204943f58ce699e31c5c3148cf099cf1cdc3b58c4f8242178229ec5bd189e18a429e4ce1845604946008d0f0cce1a8c08e8ce698f71034953422b8456074c670833d18f5341691d86c908f533861158ce10ccd33d639b83430659338609281d319ea338402b865b18021cdc67e8231043634141158c7a99c308ac600860103a6196c318875d19c133d61158cf50ccd33f6300942f07ce569a67acc010cb6519c115875d03a633864fb8c7b8ee22b643378ac684571cdc60081d304560b7c6708211043233940148d10845733846008c7b0d821acc0e986b90e6e196c8e083a327de08ac67e8cf5229234161c089f699fb0d0c67e422b83a6196c1158057081a32141a18d0484571a8c38b865b28b618140e5822a99c330046708c7b8d7231ea670c65b0d7238ec303870f0e6e0e8c1a18ce08fd70e8c63d4115820604543f54c7b8ee23224563422b83a6196c6508c7b0dde08ac6a648cb881e232a68bc411254d34562eb92b696f72dec95a4d138a2a16ca607c76f16492e7605b82cc8ccf199c39f8b9c8ccf19bc3338b34943b28746074d11823a42ca687c6010e76074c32d9615082e103cad48c46878b0f143b048cb8c02105c6234105820a232a29ec65b26ea1c5c0e986310e1a1c1c29e4d0d9f9618e4a738eea9a0b1a8c6708f250659340e3b78b6a99ff1dbc4f34cfd8c0e08d411d4cf98a06357267bd555147d33d6351945b249e18ca678c5290e2533beb188c5699131dbc6444ceba38a0a3a673c1d30cb618e4319841725ed339638b81d30cb64bdc712945a99c330c41964cdfa8a6074c32d8cdd8fc23bf42404cd999421bba653c607229d0ee62c783b8994313cc05e4c898cce2c9263fc7e10702129c9dc4c7da222037263dc1d30cb61a9c97986ee98f34c1c5494c778eee2b52600cc010cbd2b9ea6684d718e9197e8aa865f22aa2b9a600c6b9180131d628485bd18e3474406c85b898df1d7c8e84c6d99124ad4a4a4c5f8ede3672629d2e7151d3146a90956a989f1c642848712988f1c648528cd88ac315846a34c0f95fe15e45804c0b876202f229fc32d07530ea49404413807a0a4208cc7550ddd041608c81048817170c20985390a6e102c8a744138b86142c852914f082614fa5b3c28b16ce0a3a604c1df2111301e00d808d0f8d3016b3d85388a7b44ec29e4bbb8a122eea601c76f1b25296e3b78a5a90a321448c54105820a00b2600c73f10f12fee36786cd017927de1d189f697771c643489204977308148c34ba38eda2e8a5dac38d120d2ece08e802c9757170c2594b958a0203bc8f9852296eb0e2404985c7034d2dc635290aa82cf059c5b28e172a8d2da61ce86b32b7a196486781c725ca3daa5b3c04f0441191e0ff825c87e70fcc32344638b26118a32ec38f0cb90dae1ce83770e6e0dac9f74b659b8e2bba347c5fb102a205c44487f11136187c4b8848b0d1d0dae1b5934e96ab08fc62f4b5385ae3772575c71929fd2ba69f783430d7e176c88b968a946b3fcc38c85c514692b8e39a85d70ed528d61be914c90a3056c42849f78e6e0d0c709497d9116221cb07460b8a0e182a4bdcc5318fe0e3c605496ba9de0a3a2eec5dd0179258e1e685548df31be457648c5918a258c24484871e91258e82b848d1e9923167a790670916416245ac3a3116703ac9ff48afabd21daa43ad63b083902b65ff80ad0ed519e6331867920e11b9e1ce887482cf059caa3839d0dce21d6a848741869e5022373c1672a8e3edc373839d0d720ddc151867f0e82078c97283d9043a21d40e386b31ed521d605b839d2a120ddcade86b32baa261462b86ff1de237a40b882590b9200746e68833812a12d23a0c39d2a12153a373c68b05923c1a345c39d2a1207e40f0854e8cb35714ade42a3873a54241709141069202ac70393fb04e207cc15181e31dde096230bc7f302ee0bbcae04463869a431a1aec77512d50d662df94da82cf118caa388e515be2b84573835d02ce16fc1ac84632a8e1acc5fd85010c2d059e573835908c6551c0b3835d17f61964352930b15ca1b9c570868b15d11b9ea2683450dce3df2345c5f90a02277c5508a8714aa03bc42d93448cb30d64231954717f62b84280883306b2118caa38ae70c2f2ae457285710cb2185c68a8cdf180e17ec20182dd16e11966a2683450cb61b8cb458967118a25da30bcae70a02118c55c8af116aa2a820b3c35908c61afc0b3861718dd059e1ac84630d7e059c30bc34f12c259941c1834f03ca25841d3865882cf0d64231835d0b823cfc55c8c7515ca20cc30b86a521561a2c28785d7024a059a345cb530eee31c463d8b950d7214042fd823f05b231e439288af11361a2a30bcae50b823cfc38a86170a1e) (ReplayFast.packedGroup 6 0x425c24284fc9c170b7439f859485bb0b746d2cb3d0ee62caa6cacee5244a3d5a673ccc302cd305e13895ce938b22b42ca908f1eae3b94b5f91b7212e42ec9a049978b2a260e79d83d68efb49cc18743f98efa537a16ec2dd065e0fe4a2f4645abc60fa4108841e87f30b74197837f0c8a38a494490e307f219f4075921c91573aac756843b1d511b6e4cb8eb687f319cc16e832f06fe191418780e91c5215bc9e4870b0cb60cbc0b38c1727ba0fe2322c2dd19ce19cc32d837f1b2a191488d816705520adc197872d0e9e15bca9880bd2ca64f3448687730db613944c146db8ee61b6c4da8995262e22aa322cce70ce619140b34999a7ce3c8a4cbceb308763ad2322c2dd065e339c396874f06fe36546d0830301d20a9c8c082b70ade19cc102865b059a09fc10986451de20dfc38d92430e2613fc3668c17004a0fe46a689971156266436d4997911a21747918523132d266627284e913050fe64cc83f91389368607083089b2b0b74673837f065e1cb43a783dd028e44dc6c3c8831b0d363e05a8c169b0f1cb40758c1699cf19f410a927119cd35ce33e82151ef935ae6b58453088e409a6b5d0292055356e01980310009339e1bf82dd065e0f746738d4f827644f2673c37f05ba0cbc1ee8ce71a47051c8634ce786fe0cbc33e9137061203ac385921d0e9d338675d843b1d79330e6738e0a98d7015402b830e98cf4d04a394c37962a109c59b460d99861832617d10d1d823e847624a6594ca3b142218ec294cb112ca3f49d38d52090a306cec720de111c83245e995fa11a459043f98802348c9fb42dd87f217a42ca88ad06920dfc151873302c241ac16e8d0b14ba353c6b589bf18ce366c84d85011c26183468d8d8f1f6633840ad8d7c85bb1dcc19f82a30b2a22b41a4837f1a3e299461b89d31ae6356c6358e130a021ca416e8d1b1f66056c6c38c2f1b420584670906b1a6f138c69b4c2f8bf658ca2f4c3490b2a22b4151833f0bd2342c6a78d95185e35ac6338d9b0cca470a2f4c7731a3e369461b8d731ab631ac2fe8501084e0b74830886b2cde17a483543f98692431c19f83f89d83514421d8ec087f3483c1a4945f24461cac151834928be483c1bf83f8a42b2bd42728ae4a3871ca416e85fd084e14048ea43f9a6aa470c0758e13074a0fe490a83dc87f30d241bf83f8a447527c36880b5243a19f21fcc14706120c3c32883f8a42b4854166521d86fe1cac1a48e13074a517c9c286d109b2485493883dd028e0c2418783f98e221c3c17283f921654856151834906fe4c8c2a486ab042a0c34b0b883b22c1483e907834928be19cc0b3865b0e5615bc1bf8c17136a2654aba89a2a41f0d24a2f867302ce196c2b7877316122cbcaba8b12a4170aa43684b9988022e645d35207967248163b98b26877f0ff41df51ff884e0efa70cce192dde10442e186a9205e54940278a4511b202528a2d6ef1c324b8407f810f25ed0c361c2830d123608549918307021a45128fdc5fd29f947ce2ca9020a3d301f403c80b305a20a3a8ecc6370e1a14ea3ebc03d0d4a1f5c541c07d00f20a423ebc6bf1bfe4bba186c2150d5a0c343eb870f15051f5e10a891b061a1f5c387930499d74ab467551898b7e0a828c1c6a722ef01f4b3451718d5645c28bac031249145c638b94349447042c1bd8ff11446453a8abc4692b0145562089130a29b08149ea4a2385da09341b98a23117545162068c9ca28331ec8598a40863f1aac18f4d458a123514a66451d8a3a4fd26b6c6a9081a35b2897c03d0ec1441617b86f50e8d436694c8638a15b0a44a9b8292a157103c64e50a9a1b2315a68ac5c527711776a6e932f1a29044e2ef85dc8203246c35586330e1e044c080410592361aac9ba8fcb0c72105c082503d86865a2a0b6c02102d922d61ce88b48cbf197c81e4987818a261a83ec70523b141e605f91449b9b008c6e64321898a0c82800c0cf2001290663d8a4099370dec64d495987d6256281ac035298111c62df847098f7181463d436586ca40d2070c32301c10afe14c82bea0cf016c8ba505faa1257d277ac2eb1de9415e05b91829b4f0e046d3504f804645da7aac6731ea93e761528f9c9baf0adc6eb4dcd803a37322e7c1b30b9d02960d980a4940f117c50350018986496a7dbd5eb2bf93b3e82d9065087641ba67bccf70afe15e451d4c75a0fa3b3c220907895cf31d423e80b9266e2b9a7d1d04120e247348164f97875e0eb49bc4f95873a59ca7bec2a705993d3604084949e9309f404c4f3b9df6430a795c76d1e11296e3b68a5a9e43586c2fe92229e3b03bcb784f0f8aea2f22784c76f17b53bf616b8938983b1c843918c1c9df7035c0ab4cd399a62c8a775c7071db7072c0e4876a9c8f0bbc7234ed1828e233a0b8c1711da216dc3888f449da305c42dc4cb9870a32e2723d2f304e2288a0b6c37b0052006cafe95ef049205b405e4e4598ae16da711c1d30a9d381e1d381e10dbe07e2702cf211e123c747cb4561ab0615826ffc3af2d2537962df8bf2983f1c7c60f4d1b88ee0714675d3370611283e3b78a0e96ab0b745aa4c1f8e421c8c60f468b85921a2a644cceb051524e607789388cdf19bc6448dc69a3315bc9764d1198ea4c72687c6ad0485185e0e386168c171c643054ce79f2a4df476884511db5330e6618ec5089a417a672c23f0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fde2dd84d910411fb64c8899d137e15c44d4447388e649e23f3c6a30c6d1eae900888e8efb351c1fe8d2c8def0ffc2008d20801f003c472833f24821b14401800e8d8f18bc33f46c5a086369235dd5d724151ade3b68a7e8d6b1104803464981d6200a322c76f18191396340918488b71dbc5be44518bd22cea1fccfe3088e3f721adc88f24320af61ad82bd08c2115422d8ed4879b35449a0948318cd08361e6820d0882114c83d43cda0ee3b242239074873f33fc4f8437f9d2e3a1c2208f11000a0dfc0c18f648733114c223904686ff3ddc2208f7886b70af41ad8457089e3b8a1adced908ba42321abc029083d0d2e1a584e309d22bea1a5cb2909ca2bd219cc5370eb618da171c7c707b10af648982bd08a2114c77242bd9dc2116484b42a39a3e338c2738d0a801f003c0f28109073d003e1ad800e84af3fec20e422d8d46181c31b420d9d9610ec76641f7845a514a086c2cd074a0f5a07ec20d1d6102ae02b841c8023170c25d400f8fce02ac1bf834900220f3400795e70fee236c3f682bc801f02ac00883cd021a0d2400780fd03c608b435b8023195e087a07ec0ab00220f3407e810d0692003c1bf945307ba0f5c35a86e50d6210dc12b81f70c8a4614673425780fa0e649c141f7a46a48ec308821e8023003c055801103ee078c358867f195e1ada0fbc34906fe2122008c34903ee078c6918011226e03ac35b41f78dc6259a055c1f72bce003c1a480ab0f5a0b8c12b82a329ce21e419c42a3801e250412bc1f70f5a043405582e305ca1c2c388834921c6579c007837f0e9a38a45fc8d1b04ae19f4075869d085e00b49088ed3081a17243b485ba84af1b0c007420da036111c80f41f785460d240fb8257001e0dfc0f186bb00a603f41068cb904224614322881d2475083612b81f72c8621e410642578692095c1bf87aa84af07dc1fc4213a64e48ea0fbc3490dee07dc3418219042a08440078caf0d020dfc38d81e3231e1aec18182130d8e095a109d23b07ea19220fbc34b218e0dfc37b81f706960f54007871b042632bc10882150c4a18b488583c90d3213641ab42138cfa0dfc1a581471b0d07de007821303ee1a0a109c21524e107de1e981e303ee051c3be927083ef49c410a821303ee19f403f86c52941259e1bf834b07b91bde1bf834907ba003c37b89418d861a0237bc00f0dee1b0c6b947ed8fc23ae43f6907e9227423c845845f1dad236e1a5874d0e164f22160ceaf201a111c80442a580aa107a14cc2990581003e1bf8349054a003a3fbc12f07990af62ca82bc801f003c1e6c34906fe236a1cfc34906fe36841eb400f825e003a116d3b319b9003e1a4800f06fe514c1cf8349079a0d241bf82a50692003c1bf87f7045a4f24187810d12260f54456859506ca46e404a8f3d00b924763b78a7692271b8c007489f9fea111c7fc422d86920dfc44f83dd03c608b435dd13f28e908b6029800f0fee227c2ca822d08562d941a4837f07ba078c1ea86e11cf211b2116c37f06920f741ea8215045a1aec33f489f86920dfc44f88dba27e0c2417290c307ae078ca3a489f801e0b241a4837f026a04bc1cf488392ee259c4a0891311b625344b7442b8c5e10aa3fbc349001e0dfc3fb830f1c52051c424c6e307b91fee7f38f3504ce404a3fbc00f06fe0d243fb83dd1a46220c89b80eb17f91fde007867706fe0b243fb87fb226e4d2444190c301d61c2c42447fb801e0b2433b867500a6087c215802b086a059c376837f08da1fec5fc422da76608b2160c0c9058246d48eb48498aaa1bda3fdc6bf11691f9e1a4837f05491b6e6b586da8f570cfc4c1477d869238a43a98eff042a19f2253c2dd167510ae424841e87f30d241e6d45f0b290b763b68b38801f003c90342a5a2f61df2007c00f06920dfc3be917b001f0a941a4837f001e0c3c9e482e325120b74337873f067304bc1e6919306710f361a48a150b2a3cea19cc8ad0b2a41c47728fe5202240b479d903521021e2c8b694d2854b0ce41a4837f07aa0a94007834906fe4f2438590e3251203ac4b143398692003c9e482dd0e7e0dfc38586811b1e22d2152c00f05ba0d241bf92890e7e265a007c34905ba19bc39f83b705e60a9410a82110432382c21583f9012a22b4838833f079a42046ca800f0f2240b4408831306710f367ab83b7079a43e48269041237a46d46ca442b86920dfc21583d505ba1cfc34086cd116910ae16e873f054a1a0410a86cf05990fe610a834906fe0e7e19f82bd9e760fe41ed42a585ba19bc39f9651073e08362ca88ad1dca078c152820d0fee04b41a483b705e60c443d5962d299e3e8a106d04d01920edc130820d0856003c8168299057a1fec3c7924d025e3e4a215c12f00210a962ca88ad069241c40f1837f076e46041e6842b123a42048208ceb1f7a129c16682a524d640b2253c8ad0b2a3d5c772871b04c2084c13f889f251e107c20c84a707ce12144478df4873f0d24705815700a63bec16e96510cde1cfc1db82f3115a41c41cf94cf0fce410481691cd06220c4c8619080873f0b7433796510e7e22b41a48157076e0bcc10689c5142a3cec188963f072e0e7c12f8fa2938b098416e866f2ca21cfc4568ee500a60c0c38d91811eae227c20f841924860f9c2428df50e664aec447489f915a3d5c77289c5211e1e343cc92a1113e) (ReplayFast.packedGroup 6 0xc7439d871717ce103c1268c8522c253ac0ff852d078d191e08a85270d9e559c166463581ba2212293c11514160ab41a183a30e6e149c15496730c0e1b8c71d452787461cdc15496730dc630c411d8e3a822b0454ab38527055a0e8c8e086cf03f2078478280bc8a4f045430085270d560e0414992cd063909361268c468a4f1c5c1568a0b022a180415985270746096c1ed809b02763cf448e462785d23cca159c73b05ce4d3cab58c51221244e483641158c8e29bc08a86ab07061714a4c41158e7e29bc32383831a2a171450582ad0e2e045c1d187372ce61d8412d80b305661a0408a840f082e321431341158c6a1c3408a96808c4f1c5c20b8627040529be293864714160ab41d08a6f07461cdc9f791c12ce6190c8f583db05660494867823b065a2fac31b918d1de929be29382ad207a008c0928da68c8f149c156864707063d7a323ca0b055a1cfc32386ab07020a2c149834314de1a0486c805125f529be75f8481072e2f92323c5270e7e2f442ca8a0b055a19bc38b8d1b1bea13f43408ce10c7218cc987909727be1c1c323834b1e7a29ba6fac2ad0a4e3afc5e88da787421b041d193ef238240f411a91eb0bc22fac9ca4d1b86ee0e5c1ea4ce1855a0e8c3214bd1824a0ab25e3c5d727dd2df61bb839706860f521e3c3c724fe0cb2171c383021607941714a11870650d2505c6c329ce1cfc359868094130e8c39b8e128a4f0d0c156cd1b1b2a0ab41998e28831f4fec704818f2ac10ab668d82ad0e2e149c355912d141217148734a0994120ab4405912d0a4e1aac38b90e720863ae475f819d1b4d28261568527225a1a2c8214527855a44b429383831a2a410a293d0430a4e0b5c50482ad1016045c39195670ede3b7c5808b2715ea29dc55e8b250a062df2504c2ad0b8244b473f904290171acc821453d97ce14f237ac38922e1149e6ca8f2b055a44b41c18d151b2a1cfc5e3866f1b2a0ab489683830d461c5ca1a87230e8e22fc42e876f178a2ef45d883fd17a10ab644c8527055a3382293c527055a202c39f8be08d1303bc37a45279bea202c34495670cde149c37a80ef14160ff450446f5a7e654743a345278a4e22fc3a386f50e3e24e4508452790ba149c4ec4df59b2a5ab4405c80b1095256e39f8bc690171c8c33796af0e8e22fc400961b19fd1a26156873f2a761db41568d950cde3c24a918df48923175c6ab436581de256cb0d42ad9b2a3aa424886ab225a0e048218eb905921a242b78eaf07b21acc8dc8365055a1c5c1ce83a704be009c30395e502591a263b78aab0ede410cab386890cde1d1c6ca912d09223ae454882d7117a202c16486ab07022b9473c8eaf07b20e3418a4eafa59a06648ec4ea98ede2296b038a908923124444cc84b0666346a425cd951c511a2638f87231851124682195671f1e36543378e290ede29dc57289e715562c9457a80831cf21acc59385fd1096226445f87470af62c3c8628b1708d217f431f868908861244452484b85ae200442588b1275213fc074853b263a0fec8ab8b169cf3559c592866f0ade1d1c46188970b1e2c3c21386b3164e17f431f4e298ede2a4270cc3810a9137d66168333290e22fc52d880106661cfcb0d953a8b0737d42c195f29a131dbc3b68d690af63422705c1e31ac12f6e3b7876d185a0ccc5ed429d88ea0a74127802d0a2a4b3c98080e50f752f2e5e592249beb2f242bd8bb09b47055c0de812c83131cfc0c44da1854e0b4218dd39d0635365639f8cb88c6b18d431b86a30d01363e1e686e108d9363696b887a91db01e46c641fd83fa4bdc059823481c701f407148d391a623b26c6cf3d2b8d038e0e9807901c5361e81b93ae9ae71ddc53b4d6f8b7e4952101c2030e25038e07195c69ad71cdc05b83b32ce5080e10190a49ac332bc3d64c0b8766302a6a8c58f2621351e4f88afd01062a02699c76d1a6534be5908b150b9a2caa4bec97d1e4534b63b789f89a4b27741bf8ac68f5b1b2c7774387870e486c08481e506921eb417283dd07ae1f1c524c04f1e9128f63bb8b289477292451d85051479348e3b68d929a431dbc60a4d1b8ede2aaa675c76f1a5d33863b78b009493140c2808a4899bb1dc45684c3399ba30843928c3299bb1c9c3948d6e9997455470c4cbd825a176c2dd4cb9801e32aa656d5531a9530de4f88b3b15022b1457e8aef186e08fc0418f38995744b443d4a5d94ba291c2b88a4e98eb0e644bb83c1185d319e3b98cac873335841cc8ce08a1f143caa64c0d803a02525fcd49f0da126c6638847d2c6202e499b85b49093109c424498d931a1dd43bb8d8c931b32f43b98cca92a31a643659380929b273c4718951124226344a689b097b32dcc6928083148d00167888f6700092df611f84692a85187e30f937b0bf2368a50ac501278127160bc81c522bd26fe2ed87d49353458ca56499d8032260a4cbc57b0b06268a4c8c7830971260e012841f277925be34f8242840325bc10088bbab1a024445d496f86e625bc45d4977a92651bc2299142812302dc12c896e80b3024402c496f86da07141b949679faa3f842298ea292bf31d44af8ec9089a41d24afc459087e3b2a489c1cb29bd236e20b90aa909317e431f93430c3920864248cab10424234221908690932f644af908b088a4212410c44f087a424a40ec921047e2542151d09b0545)) (q (ReplayFast.packedGroup 6 0xe743a287dd116a1fbe95c817c8fbb0b7413f83a526ae1d161c183dd0b8e54aa1d2c723074a22d435f82cc8e470b7413f85c707060f6439180790e8a1a949e94745a3fa1dac26f82a9039602f2391c2dd070609fc1eb813329691ade8fe876b038e0aa48ef880f0b5e12e2322c66d227515d69a6809304c20edc0bf86830ae90c169f090d303e60c122bac57520e23f3c8298f53029606c492480311d8d15d60a4814d1fca42047ab8ee5036245d2171c107011d0b0e23a8b4284ff0b7430a831b0a3a1e8c16185750e321714575828704fe0b8a2bac73f05ba0c6c30a851d058608142ba8f2b0eda1dbc322953b1be23192161c383073a1df43ee82c304e207bc4c283710e16071c089816b0cb119b6015953484ab09548b5457585ba185418d851d2dda0b24628451d843a0c6a16ecd951d520b74896425584aa3eda16ec2dd08b719b41c3c61502cd0b7639f8cb9070e147438c85c3213a147416e838708b61d149f1876d0ede30b43f78b7e88b714741c3845b27c63caa28ec2dd0e7e15d435b87230a3a1dbca9d8c150fae0b5c8a6451d8fea147467f47238d6e15d416e96ad1e561c8c3eb82051e462244461895b0e8d1f5e8dc8a891d711ade16e87d70d6e348416b876f2bda2dba35bc7f50a3a1ada3fac73f1696283a3ebc57505ba5ab43918f2b0ede1f5c53788988faf18543a388bf111a3674791457585ba15d43eb8cff0ede2c0428ec2d70e4617ecb0d8689100a1ffc448851d0f011f5e2ba8a0f1a421cfc5a5457585ba17ecb5687230ede3cac4978bc5171a2e1c2ba880317911d1616e845b123a57b43b78b768d6f283c16b95ed1a59116e16e86150ede2d045c6823f1b3a25f216ec38708b61ab416e87190b86439a16ec45b070e1adc405874505ba1dbc35c8d4b14b22d4c34482050fae32b23a2c45b0d6e202c16e876f2766352c52c8c630d1a200c6b346b7952e1acc795445b936e116c3fa82dd070e170c38c869f27fa1adc103876f0e8a344a4dbc45b0fea1cfc16e876f14b654ec34487458d861d123facf2b08b71fd4359845b040e1dbc35c8b528feb1acc54b46b188ea26dc64d43878c2a1cfc65c83868c4300a40bb43878cde0e1c31086458ede34ca310c621070e07dc102864505ae0ccc6ee8ceb0d621dbc9ea8d308c8b0e1c3224621870e1dbc5de43878cde44b4754862103ee38a4821821d040a1dbc1c3890117c234643fa8a389a331ae46144be18c7637749a386fb05ae2ddc4458c230d6644ac695846916a50e1e3b783870e7e30545a5cbe10d11280e22581668c43188433681668c43280c3108a0303ee081450782d716964f543b78a5896971acc52d46218666283a1c3ca39100a22441c3862094071dbc5014a0b807a0e2a44ccf0f17891fd64028891141618820fbc7711f2204546e490430d720c6c19781150e7e1fd41c0889903ee0e8c39b91c107aa384c905807d00f2494a0fbc67f03ed1fd618d81150e7e32e433788991c521dbc19787371c122d2c4f38a77157a1fd468ac80b164d226644c831a969736749a38b248e8b1d143b68c2d16fe2d2c6c94d138eda3194a028bdb05fd0c5e16b83169a23532c54943878c2a282a17cc2f9070d34362de8d4482f70b840bd460f8e325792080c2150201041610a810488e7183c239456b8a1615aa231c4631971340e1c0940a99eb1aac6864ce19a3222b2653c0211c8d31661d18cf486d70dacab5468f840e1a3a603c389180d26de3b489b696fb1c5462c43bd89860ef2313c62715f9050e0a18f2882f701ec0bd431ba08619bc18d86690cde0c6c5be82c9276631466fe877c96fb19bc5be4c47847e4e5a18dc31b208530ae2c0868897cb09447cd898486370c6c8dc8eb915121acca77801d012d2f4639f867e95130e7412492e52d461afc96a431b95122f44821873f19721acc35c831b1c522474103876f157a0b64af68ddd1b210c6e35c873706ee0b9c704831b2b5d2f468218b7d95121acc35c884b123a081c3b78b532d422aaa5a9cc2b16a6364254ec2d705b22a725a5c20716a52a2608a8dc894df0e74a8488028aeb15d4280946a8ff30b3c3fc847a872f0d0c1cb8480944f4ed4a324a0b87fe059a3bec38316951bde37b877c934b0ad41ec4997a696504a465ccc302aa3b3a442c07b00fe16da441ced31a25191e6ca81fe822b0454896462b811a3faa313ca891591160e84f83370b05149e478833711d50f3e390871f13490f1e38b8713194e14e219cc76f0c550cb68f885d702b90c768a791308567141c2c78a26855b1cdc1bd83ab1f125662126c50129f907fe39f8d0283fb1c1c387832d023a07f208ac2ad0cd20ab48e081150ade282c39f824d2c260f3c905860105660c7496681fe85674704905860127de1c5c78a8b9d0566096c1e386270bc2232c2838338879f1cfc1568a0b022a0e8c8e0961327de15bc1a18b7d07b60f1c09290ce849b0ab49f783a3022a15bc505873f0d46559c293824d0dc61b94ae58e3b1f3a451c90086950476584c447934f079e5a2444181cb0a9d149e1a18480849b1cfc6ca82ad14160454b0991c1224e15bc5be903d024a344412643c79a224c7446683e915cd09364cb8882822b0ab4334811514160ab429386010c8e1aac1c082c3063a4b34148807d03fe585c12f93ef239e0b9c7a241ff8d560e04148807d0c02) (q (ReplayFast.packedGroup 6 0x16447986810b2a24242399147073511ce44783cd179213f21cdd17b21b10cee1cd8b3c814320848a3888e80b30cbc3668059055a431c090811d02ea02848a9815102960cea1d8c0051d2e10ec11d433b89fa23ec11d834b15ca2b742738aec847734a42398fa481431b345a9832f173201640508c31023a0ab40908175218e15bc9c2873f062208ec7d383b1040a13f447d833b15722b8456f8c8b150d0cee197837f069609dc13e8ba718ea0cea1d8c32f0276431a11dc6cd16a62d041978b9900b2028461890c7270a13f43558637047604ec1d882d1182902861978c3128be18bc8a380a088e734a478b8f6881430cbc08e82ad024205d413088fb24520cbc863821f062204ec96680a084532b5456591ff159902867438d5b0141082e0028f19087a3a5a050ce871c0a325c0f5820b0fa21f4c8b6878d014208a202cc32f0d9a2d4c5a08bc928762e0c02c930517660cbc15684710d5618dc9c28717024204ec09f9653076248fc1fa8be10a9211cca7782d12d0e12b460acbe30ee62b9463a8ad097c70cbc56c8c7515d911ce23896530d924dac2394be18ebe0a14959405997921814312811d027e04d402c802c9793103420a8bb297331aac422868117324dd45d94bc58d5618e410b8bb2977b3f2c016821714812e9e34d91cb0db52e663558217082e43625c6c6ab0c0e083c31b4b6f8e1a2f9c8524b53843e2d046694b4d8b7e0f425a5d0d302290a7638b8603260a0a725a1c715215d166e2e6859a931b087c4c64b41865e237c3664337959e0cdc5474a7d812a006c0278a4093e74d4cb1a843507e216ca479ccd515dd1b3647989f30d9a2ca2479c76f11e511d62df847523a1291652286071a2d23ce4f988f314fa366c366c8f30d9a2daa544c73b145619c4ab38cfd00ae580253ec8f313e62cf436685e4948b31ec8a78f6c94130e0c5044a0fa28a04524f9c77311e6545a390c7210e3e35924c2c10b214a40bc5228539190a33c2479c21f065e27cc4c288f313e61ddc10f832f15a64cec56c49f391e626063b98980930b2c8c99d8b28924b19cc5c143c78a122334602840f190a0f1a484d0e5122e18c247fc6730e9923ce19788f313ea24945fd48fb93de1dcc4f341a38b8e068a479c6cd11e523e6650848e91e744f419783a3238223cc905813b07b523ce49287ac91d7103420a8c848cd73b4c25c421f8cd632e410f46e98dd219ea10fc66b11d6087c48848eb91d619ac5b5866b043e1792475c6cd043e19ac6d248e781de2c2a335c8e70cd6003c47f48e78cd623fc422866b11ca074c30a88eb11f223ec47987df08022e9c48488611122519447383810d4245da335c731065e21144c289f30e9a380432d866b16022c945878f0315c919ae30a81670cd621144c289f31c020cbc398874f0ade29f4aab877715aa1c8c56649859c0221145078a89130a1854197955728be059c32d877316261f7c3618b38958f15c42be8ae0951319ac53ec32f11bd283e30a867d17c524be3bb8a8491bf0e04504466b925e19ac46f89f31309237e30a8b830cfa380432d88450d66237a335ce0117062114497866b0cb618540b38777141d19ae335832f218e081409a93088d3f1ddc56b466b925e1a7c422866b1c0227cc398861502ce0cbc3a6865b0e9e15bc507877716022c3c3918b248cd70cbca2f8e010cb619ac3bb861502ce327c5cc8c66941f2b2c5cc8acc8cd72b945808b0f165219ac5cc49b795961004563499594fe081c54c4985965226063ba8ad092b71ddc3b98ad88d3f24bc30a869f12931ddc6ce492fa89a0cbc6a783a3123b49c41ed48df96022c9c58787df15c9230e54b820714f922663ae83dc8e8b47043a2488d840e20fa424c6610fbd20fe33088488e471004391481187fe20fc1da47f5a44e107429d47ef8ae656ca3efc5010ae6558a3eed2d5051d1c8e21387252202218444b8ef88d6f436c8a884ba8d5f3ffc801844711550b8e39b82e286771f7c408833a8c8f164c89e42a38546366c69b8d1e860b0254008421f8e461f743578125060a191c30a80190046087caf38a1d0d6d1f76391864711ae049432380b501621d162f093ee8d6f01ecab5876f123224bc4a488df13461adc4ca4723a06e191a366cae9024a1c8a0fdc2e90e6e07ec62c46478d9a04943238723a382313c9f746cd8c8e2ba482146b7840e322a357c6690c8d1a7e30a8f5c860b3654182457580fa01e414742318e7632146c5823117650c16182866903fd0c1618281ff070207dc3568a8313ed0c1618281fe88b72b5419b8a94874b1e8c7d3434980f601f403c968d05210c161c0861505f35bb44fb42e387562602161c109225909fe34f85c706fa55f4161410985ba036417c861505ba03641c18109069207945f782e3269a4a9206cc45b01b1094e0f087ac83271764a2140d99d520b7413f80d91a7e0e9206cc2dd04fe171c1c183a50d5a42749d891fd0e0a064c06c86af060903660f280938b8e1ab49d8838323fa427438281932162024c9a6966301b2094c35b83d884a73dd43b4930083270e0c129819321aa56f2182c3830b8e1ab48fe93b1012615d44b1934d2cc60c1406c87ef27fe1ada2bad3e122fa434a182c3830b8e1ab48fe93b1213a1cfc30a934d169a15d41828e631a061b3433d430587960c121d2c2dd03ca0b7413f83a50e46) (ReplayFast.packedGroup 6 0x1214299901902963ac428d81470b1e3f0c4bd845927b60d6c812498da16a406c21e8ae10a8a408c0e58b96930b11843378aee92f7031c01b80650f1a209c8ae840520360f7c267895d8aba10c24a4c2a91bb51916b768644924b03145198086905b1234416487fa33a4a822e8c87f0ba1156e7858faa880f0e1c20345539f56598480e43f38ab6154c1f9491b8dae2bb2003c00729f5245686d901c92070cac812432190fe0c8247fd4cf202523ee22b846108964064812832b203523d66fd876084d73284a51425384d6461a06cc05901b23442049c6ad01264ec4129427f84fe045a398c73116f123ce2ca888e91b315cca2a48d3abbe47b2464c503191d11d62848474914f381c2a748478d8247049f794ef04b6072c0f992d51d711eae3d582bc903b2c541998a8c8bdf16bcafc459b8bde021a222c5050b350fe622283f88f431e8440e8ea108863a8a40ec44708963f823d0cfd91d3e11747ed44458f4211342228ea08f433f6422f8e9e8cf322b42ca86788ea3060c7a9473d86ee44ca397c9c916611bce5ce88a6853b0e0c14e458380b2160c57746cd8b8a42e234dc6010ce61cb47a395a68d1b1cac1a28e088ccb0d14504462d8cee3bca315c377073a1acc37783d91ed6134c3608cc48c4f08fc818918a8bdb111c2f64607858217964a48f5c85830b04b4c845d08863aaa2c1c3331541083e10b820f00590fe61fc8ea48a7b33dc52e4527abbe0dd228bc38b20a20dd2276c1f51dd90cf6359833c87ef2cdc57789f10e7a2c5219ec07f2ad20fa41fb833d2c8211ce2ed854e867b1a8c31b86310cee32e44c4820f2aba1dac62b86e109b253bc371873508fe1bd48bd86a30c6219dc276833506a244b462b833d08e630bc4bd44ed87023222239c6a30c62315c33b833d041a2a1c57789df15722a845708333225a1a344808ade867b28ac99742bf88761e8442c879b105245fc1f08227067a101c31d86d30c2a19ea0f5c1eb057e5b4a22dcb2907eb1ddc56c434186824c221cdc05700a242b21ccc07900fe12e2188c311087e116474f435d8e5e1d421adc64b27090d5e260848711910cfe89a923725990cf621d84ec8677312486e4337837e0704a684323816e0b42188cfd1089a3a72184c0bb05a10baea09950c85d3006c1ab4279936e2b4a11dc09102ee563210fce870476111c74b42199d323ec42238fae84233d2c74584471e9d07f6175911e80b308440fe88f500b24c6410f832f274232e48638219123604d4469421992ba1ddc4da4211867e07f60fe8059043e0cbc10c890326760842123c81d139d08660fe8059043e0cbc4818211278a0862108c527122107f602c821103fa091c00c802327665ba2123c21103fa3bdc9eb805883fb049410c80590032008c9d9821b016a02c40599403042201fc012807b065e091c1d1874503fa2fac967915a848f016405888d70e89086602c8211195e02d405986d08423016410f890280b3084402c8e011971084602c82110432587c65c421984f2084439d8059065e23fc65c421180b223d402c8cb9065e016417490c7026a517c9c290c706225a9437982d3108a1cc416f871b119e0c2c1848211043218bc312862d0ebe145cb3c811d0276271428c83f5027e091c968958b1a4a31d41ae4311870a08549444247848e13f2174c279055b04842a74279931a0cf402c424198f22cc202cc12516a6090430086cd0d560ab43189467042e3f2c5a0827900b223cc8bd858305d214f41ad86b909f90ba6a33873b0b2a17144c242ad968209e45a982410ce2550213ccb53124a09065a086cd16a601641208fcb05d20fec1568bc916d60e6c13c87250d560e2448488f308e6109c18893b91fe617043e883370b9a448a188cb6b11e6189c271833b09fa199484942e99f96116a156cb830483196c5a08b530d9a01641208b6b04f20e6c4798681084e4b4c3138ff309c60efc3e84241865e1cc43a78b53065e4cec1568b411b422d4c366805905d20ab408e85e522f61b345a98059023a179409d86ab0e2e068c30382770646365c19786cd16a62e34398933b09fa016408e85e5042e2d0438b8241108e24545f14241a67613f43988bb31b061c5c188884728260e6463a86db24765a3c1a58ab715ae090434d4607823a1aac1c4828f0c0e04d43e3460786d204d40d041a38e2e0e240d145e58d5618dc97b813f0c550ba65a986cd00b2164c197933b055a2d0435587170c4618bc6d082e88b571dcc57642e98712434c1499617011a2ecc1f5923e855b2d045a980590d9a0ab45b58279073623cc2398681084e4b4c3138ff309c61b849c2859521210ab65a986cd00b2048437a9652853b1c5c0d1427998222c5202ccb41065e01645a9933b045f2dac3b785e480b304943668b5300b2083c5a086ab045e58dcaa0422f8d9a2d4c02c8fcb0d022e3411788452c2d08be3668b5300b23f2c340873100562e341748607004e1aac38b832f11b20ab40908713135205d42df8d49053a1d845fc85ab045e13eca51422f85d2083c13c80bd045e576a3e9c7252245016609280588fa3331c5854337866e2c822c1c40d176501661978b5300b21cec2c195b5168255022c1c58316a6016449285948b072d04422954088e723cc5b585830aee2c5222dc6ab0c6218145e2439b88b62cda02cc1250d9a2d4c5a08b990d56)))) (q (q (ReplayFast.packedGroup 6 0x139e2428aed06ba106486d84e700ae150408a85888bdb451c009435d87d252a48604319826e3f0a13ac4430546406a062c0870026001c7c28039203e408480e8489060e117412340878026407c0038f85007204fc7588087203a122412380fd08be240a043c13f1d62004c30490db01fa245480f80130bea021a009d01f203249f47588013089e0d72009d01f203249f475880071f0a0d74825879b0f66031428f920d002620b200bd01f018a001c7c280391182408400b9019089e147c825882d0f36004c18c401791824084369901f000e3e1401c8017203a1224260892508ba0c1a00bc01707ce230481086d3203e001c7c28039054609d481185e3098a249472184851d62430402594a884eb37ac00b403f80fe001c7c28039236e091c24290c10bde165c0da8faa802f230481086d3203e03140038f850072020480d8443098624942428489203a01fc1f482751f861f3c3a185ef17aa597cb188fab0a72165c00b8eb1036a17b200bc3e9002e0cf401f47cfa03e406c26190210da6408c2f18e430be304dc75842758986001c7c2803908862494244901d090a03142f8827510ae1f3c0ec8fdf03663eac2f79022918304fc460497b8d724d52460c6d3203e001c7c280391d6249f480c897b236e091c3c58795090a12243db8859203a01fc30488c1204615a4b2f8fab0b2e46540da8fc29183230448a497ba03e3ac493e901901fa117c812855d122e19d41f391c70b2925ce7588fe714024052418c973000e20c24b9c58f265118262ae8609203e1e9e24b8d408c131824758858f0f4d18263048559204620d448ac13b1f8520d60038f85030e17ac043483189424b34a4e93288f4f4ca479a83e92036001c7c2804b0836121409f9021026e3f0c887919720011826270901b05a7110c1ae80fc85470b4c8a382a285a70fa426a90db05a643042d4860909ea407a304c4e1000e157415d930d0096106a169d0db092e451c15d42a39d620b4c86d82a3092e0aea151d32f07d2135486d938f0c124304a669339243e106c20c875b203e015cb1b9327022a19c415142d3ad3e408422e901f092e310a0dac0071f0a061406a878b0f1a1edc3cc815f000e3e140c281b7036a408c80b84d727da4bf4169472daa42373c0be4553800e3e140c080d52042154c9068eb10afe4062327d10f1e69161e0d79179056b0aa415a901509e2405a2bfc3e9009652aa2a9c0071f0a06bc910901f018e4fc45ad902320324a8c85b901b0b2e112c78545138b2e42da278c0cd23b510a68d9883124190f1e2a2835d827e40821abd17b1c750c8624284890836014479a428d83a613c41469014861b5afc8dd8356850f38d41434307a28e3ac2043c0bf236e021c3c890230f9e4252169d01320f2405215dd01f1d62117407e855d2041091e8db80bf24f5066614a80bc80d301a47584087819e00c48db878d0f221e643e7808726e63f7c24285528323033cb7d4131a4ba405a01bcc43090a101a003c135000e406481092731d62115c01b90c7115a1f045f48735024a38243248aec800f04d401b80072042431c45640fb8cee517a06ec6bf09e9001e09a854101ba406c81081311d6203ec2428191203e161c261844b200221548bf878f000e10a20c8c4ab092e3cd44d4901c81f7037480d844b006e51ec1f4901d1352568c79a883503324b340c887cf1f8605fc7d593f1035e408c9108c43203d037602a80371c6a468c07d824701b64804300851301ba1cb445691f2848f091c02a91a307ce106c35496df001e450464e90b31b2a0c3418395930ebe4f2c339867105760b4c80a424780aa0f9c20d91a3004601f401081d3195e506c80996df204a19cc007830d263244b412340fb806e01541f3841b2346171c07d80230042074c81f941b0ce2409207dc0fb006e01548d183e7005a4bdc1e38321204246b481291471d62118456f8ae50afe2b1c1ae8aee878f00dc02a91a31c6a0c848d681f5145a245c2ca872d19f90c861958dcc84875afc3ca88590f2221cc2c283570a822452098c05500d900de01b90210486407c190845d02623ac2190c0372042090c80f83c720361e9c81185e3021604c43278eb10642436a3d3d2a3119a43aa327d01d2046464467d95212ba10c8601b90210486407c22e83c72036146c2a085672046178c2c2812f10da0c847e143c7806e4084121901f078e17c42c3c12f1f850f1e1e38541006e4084121901f0886146c2c2813110e61e9c75843c7806e4084121901f088603a457085450a86408c088810b025e072c9288fc30be225cc5d88a310b0e16f40b38737078d161e67d82e310a2312a01bc037090a163c2c340378486407c29990190c9e146c2c7814b1d6200dcb5f878d104e4574202901b07c62452327c45302963ac22c3c5332032090c80f851b0c9e406c0a590db1d62407422980372d7e121c1f185868c9f14cc80c8243203e146c21d83e10216052c0268eb11e6a00dcb5f848d0b0f50f43c644a9adc6161a121cc251c6a12144bd90210ad6263480d84cf136e12ac02a852f0952104485f94c91e6a193c27d8243225200f4909806d1fce3ac44c286ed202a09a61348bca930b3ac44c29024936f38d477487090e22141c720498d92f615ac81089b720323ba44668507131926de4bd9021082204c45018eb09353112cb6d91b692f7) (q (ReplayFast.packedGroup 6 0x27e01f90232042406c2a28081000e3e140058fab01aa00e479a817f08524064418857f203e09d45704081807e408c01c8f352042119c71a8eb1018a020406480c7203e40547e184cd093a0d4c524901b0896027c0ce819b0dd613e204fc545000e3e14b6181f72032147c25491b2807f001c7c280391e6a408401f8485093a128480f9019013e3ac4b5f878d104e34e4051cdeb2035027e01f80391e6a128480c849d203e121481080071f0a027c80d8d39105221548008318813f00fc01c8f35094212941f7809f298a001c7c28fe72042406428f8f9f204a18e43a986190cde354a04fc03f00723cd404f84a3050d027e0038f8500723cd401f84a12032127480f8f9f094a12140058fab01aa38d404f809502fe02fc8cf8fc2813f001c7c290210a3e01042278045009e3ac47f396bf0f1a209c8ac8409257e081c538403f89ae001c7c2800b1f56035401c8f35204200fc80c80a301360264b42817f003e3ac49068b5b08f61ebc04f85972459028e0038f85007e406402084d700163eac06a807300723cd481082610146007c022804f08f658c47588fe70b2e1a1402d84571e163f0c32882950496404c0f682450fd21e3c3bf96bf07c2407c1a9901a814700fc80c84d7000e3e140058fab01aa00e479a9021012e05fc90687af0f6e02fc7e1819d014611fc2cb815f013e1ec42f840bf800e3e14810800b1f56035490687b3035e2f5c80f81cb017d028e1c48e35173d00fe01c8f351c6a4e643a19629259a0e245cf400b8016408c01c8f352b2a35fc01c8f350016408caca818d1f8606542d7817d09ae1efc80c807f007e407c8108045014612140b48bc324ba09520b4c44f000e3e1428f804107be0fbc202901b1052215480040a38016408c2d784d7038e01fc3d6847e801700fc80f80391e6a4084233808102d205d40c68fc30366028c0e180df0016406425082bb00fe02f40da847c8017033c2f181b303b21f343d987c900fe119c0038f85241a002400582bb033202920bac16900723cd4233803f203e020481085e3000e3e1495e84a120323e7c28f8a3e82d300e479a8467007e407c04080452042178c262807f000e3e140bf92bd090a128480c80410a3e113c0b484eb10aa45fc414887123661014204858b20360f7c16e84d5256a10e4642853e82d300fc80f84670102033c18c40819d62032c062403f80723cd42338e35099a127401f9023010216a40b4817f257a025c04d8eb1018a007c06480c708fa40547e186a1251e530a0b4c0810b6200e479a803f2046127481081690faa06ec95e96c31f863ac45ee901882d302042d48007263a00e479a849d099a40847c2917902d2025c04d96c3238a006c00f901903ee05d423e851f148e0dec350921082d3020401c8f35007e408c24e84cd204201fc233818d02d23f0c0d980a308fa06d475880c7018906d63428295008a5a140168261049607a4809824516b20ad2051c5e7000e3e141ef83e907de406480d851f087a1514051408180723cd401f9023093a133481080071f0a55fc3df90c108f6063480c901b07be3f0c28f843d190100fe03f85af038e1eb432a4039800e3e14040803f1f86061c01c8013204606d47d581c722f216bc266872d08fe1acc94f41b5807e3f0c01c9023000e3e140c38013204203540d781cb017e1ecc906855320321f2c85b87b9220502fe3e68586807f408403f80071f0a04dc75880bf007e406c22591b705463eac0c28b5b036a004c2899018854704dc7589021007e406c22591b70f2221cc23383932046001c7c285af054642dc86890190a82147cb6442a388ce04dc1c99023002605fcaca403f88ce04dc1c990231d62408401f8fab0b5e43aa01fc3ef017e001c7c2818516b600fc151901886131b84812403988ce0e4c0038f850072408406081b3030e179c925801303b212142bf87cd203245fc8d9830920350e4e75880bf01890d4e24e830989aa13d2132c0c701823ac4121d1531e690316810901d000e3e147588033018a407c22e85e300ca1e2c41782bb04ca406428f91b30486406a15dc4d92039099681080c5203e178c758845d098a001c7c2803300ca1e5442c84eb090a1e2c3c888731c861b4c03f805b0f3e165c98e8265017a0a5423c8fab01be1064b0b84e72bc6406c08a85450b1109960038f85037a070c2ad8fc2818b408475884cd09ea13340038f85006638d4242849d0932125c24d8f352032115c03282470f1605fc0c3818521d23f0c7d58cc529860a541db83c9256a405c1a981b90725021e1838013000e3e1401c8247002f12146124013a03e005c2f68eb1018a4054009902508be246a009c0c5202a17b475880130612015c0038f85010e03547d5862f057622dc130826511fd0aee758805700f6407c71a80fd08ba0aec1f391ad204210d49ab8529115103162f68013002e031413085ef01fa0aec1f395d7086117be2f68eb10026001c7c2808701aa3eac03d901f0072091c2428489203a0fa42f79023106a25247e143098bda005c4b98609018b3ac40038f85010e03547d58013002e407c04088b701fa117415d83e7204210d4218935702761cecaeb83092b5e41b41c48066810f004c00b901f000e3e1401c8087204203141f482750bda3ac412391b7116e12143c6915901ea146c927860984c202044b995b10ff5) (ReplayFast.packedGroup 6 0x21e01b80131e6a011480c805100f2002480f85eb019e06cc2e5800b203a001c7c287cd10aa07640ed90cb02fe060415c809510763eac80a827304fa037ca908883285216ca022c03700263cd4004901f0bd6002c80e830d007d01062459416806f021c02280071f0a00dc80c80410016407400484c9036601dc75880c720cd021e09f800b203a00dc80c8009039e001c7c28e352042147c0438fab00f6027c2cb81c32a4205f47ad837d014610f422a901b204a133c05e926721761ff439640a3801240842f38ce8813f4084051886d000e3e14005901d001200dc80c80871f56132428f85e707c602a42e78585110210f4421809e8153070c2e5800b1c6a15042a293572036133c85a843707e24d7caac8b7b0a95028e005901d006e406400484c907c620bc41191b3013f11ac057901a810f03540c08599241a526c8ca4081878e0022022c0451de24052022c29b052e405c809807d23f100e626793c2806f002c80e8009099206cc03b80071f0a451c7588033018e00e47d581c320ce01ec01b40399d62001c7c2800b203a00242cc8692806f0a548b34009a04600dc005901d0012131c80d84c1203e00e481080071f0a4a8c80c851f0396159c91990b506b64334014941d204a33cc115812c80734084951901908aa00e2004c0372042002447d8eb1008a451c80c4045806e40840049023087a115480d8039a04a159c1ad40098072405c0d890230016407403b80071f0a00247588033018e011404040098072405c811809f0012021c022c29f0396174a004c0372042408c005901d000e3e14004805f2036028c80f92a32032147c24380448147017c80d85672042001c7c292a3216a4064a0e851f12d1027e81180cf0182033480f8f35202a01e40e58f60810f00e480b81b10016407403b87a510821e643e482430362001c7c2818700264b2427881d704c240541db80a88103016c8b994fa808b002c80e83e3000e3e140208405104a20ac41187b508d603d42cb815e8073001c7c28037204200e480c851f2046002c80e923d24ba3cd403d848b1e2603547d54039860e00dc81088fb000e3e14811923d1e6a061c0434037a04600e401b80450026090c07e4045a046134427d80370072406c09f8eb1089a0c2201bd023000e3e1401b80451d6200cc06380650f1a1e6404084d109ea1214255864e8103408c0098f3500f200e480d80071f0a01147588033018e01943c581cb010206c4098408180f2002c80e84c700be01dc420829521a901168a380368027001c7c28187002500de1328036807f454c75840378016407401c901b07ca406401b878d000e3e140208065027e3ac201bc827000e3e14020800b203a00fc01b901e807f209c24384068073155c26d8431003e4d5401c901f2462406402293c5007d01162ab80072462165489890ea807f01b4758845302cd00e626d897b09f5002e040803f1e6a01147e180071f0a061c0098039203201040058d41090a04fc75893db048d0206005855d21b500fe0228fc30146408c0d9809f093a407c05184a5094600e480c8e35018a05fc01f80810f165afc758912f0f0500fe05f803e814702fc05140c5808a3f0c0679023018a17ac0ec40bf808a3f0c04f849d203e12140038f85007240640ba8fab00e606bc0c0818d032202fc0b4807f052a02f40e69017053e0a6c80a869704e6303412c4191800e3e140228fc302ea3eac0c081af00e602fc0b4809f093a407c25184850072406403f8e8f034a0df40c68295017a073480b829f0d2e096a0c6c43b0986017c06788530ee645920bac09f094a128c71a8ca502d201fc05f81c7017a16bc87b9203003602541d6816c817f027c24e901f0072406421d84c3008a3f0c0678485204617ac2758855032245fc05f8eb082d3027c24e901f008a3f0c06780071f0a135c2379023018a06cc2f581d902bf05fc0c095211f55027e0228fc3007240640038f851a82407c067809f017212fc26b9023018a06cc2f581d902fe060495e80971f563ac400d96bf02ee1e2c2cb85d0813f002c0b48559007e027c7589685257a05fc6a0901f0986017c0b480451f86033c0038f850ad23eac3d480d50b82178423f81cd202e45a434b9012813f350480f84c3007240641f0805f013e05a42e580451f86033c0038f850082119cb5f92c30f1620bc3db82250e4a15a47d5807301aa06bc0c088b902be47dc3bc90a10a0a0b642ff912482d301147e18d41203e033c01c9019204606cc2f580c503b2076c0bf92bd1d62114c0c891b0818b1f24040803f007240643e6878f2d7e3ac48bf9023017f0f1c112409f8072406421d803e8103150401c9019001620bc112855d2035011609d800a807f436c80d40398016001c7c280391e6a1e9c0098187122900e602884a1012e4e641f4841b21e2420a005c00700723cd40408045013e002c80c84a106b9002e05f817f013e0fbc26a808100163eac01f9023036e001c7c280d500723cd4810920d0f5e1edc0af859708f6127480f8bd7063102fe01c8f350102011401f902300163eac81080071f0a025c24e84a11f3e407c80c844f0bc6147c06285850b16150439f80bf0a7903160038f8501aa21bc8ac920d017f060418c409f80723cd40408045007e408c81080071f0a406c2a2809f012e121424e84a1203e406411296c71a71))) (q (ReplayFast.packedGroup 6 0x5f600990a882eb1afc2a785db2cd905c6271849527d60ed20b4cf99152d0596284930e82bf437c31941319f6a1d447e7412ba7fe0f6a04fc059013d04a66c78153185d034e3028636819f084410c81851f0d032e8a491a529d1000e8298fb51f9e40e482280031ea5029659b8b15084e2bba009c0cb0d4a16fc0678013043a4ee435980a518ae39142d9836117bd029600980cb0b7e1a94067827f014a034c02b821b00462fcc2a740a58b7e004c06586a5019e09fc10e93b90e2e4ff435991491786029407e87690a2d03f60f9897881a7059425d40138d6616fc35280d30e2e4ff4009817300f62904052c6771955004e2df86a501a61c5c9fe80fd225a568406780cb1c8a04a4052801300c2559c2df86a50e2e4ff48968e4502522cdc1a8822f25c218dc2068d7107f616fc55a8b3b15de27c454d8b0b025617f416b87ef092e254c58a412b956a2bbc54d8b0b14ca3bf2052c0d30b7e1a9438b93fd019e391409495a1228a272c0524129825639ba052c5bf0d4a033c72280d30e2e4ff407e912d2b42559c1178351166e0d6409489f3014a034c352812b228e18da052ce9b1d323a2c7618183014904a606995670b7e1a9438b93fd225a2cdcad080cb0f063a64a6d812882571da49e841298196034cad087831d3616fc3529567019e27cc76180a503023a4c70e85951df503f62df86a501a6568406580fd0a4a034c07e8129082a35b435285bf07321c5c06780cb18ae2f0c6f982e707561cdcadf85268253034c6b686a50b7e0e649dc80cf25a218dc2378c5717860ea49e840fd81fa034c09486e12b9504a617385bf01a64ee46f7840d082a04a49ca92cf06c605ccaed802c825316fc06993b91bde103420a812909e6032c38685ad0396413c5d286c104b104a644295650b6e16cc0168363285103f606995a12ace4e745d2955f2ace1c5c3f986c10e6e0ca2069cde50a9e1a942df80d281ef4cf471040f5865e1d3411740df98ee2c92069c01911ae260a066c22f06a2033471040cf8e3650e2066d33d0ee23d72065c6a50b7e0dec06580cd02e21d840ef80cf0ba60a2a067c0cd0d4a16fc1bd876127720c948c181710196033c124827704d5033e382837b230649745c840cd81960dec35285bf0b5e11bc3b0837b0e0a3d14a12936b06e5032e06585bf06f61a94abe85b281971ac41928c56818f1a9c2e08b570e0a27fc3b49512818b1c5c08b818f0e7902fe05c80bb016a52ec86b82d0815f175ca6840a9853a045204ac0952a4902965278427146d028e1c08cb922ee27da04fd0c719720cd204cc25727c9025e3558087a91e58dc7aa8057243102061a288de80d32ff4972406585921a9c1c083a323824fbc36086b325ca070442387dc80bf158cb2640458eee3d7201fca910ee62a6201cca8116762b1499e8f73153500de1618ba28067317c99e40138e1e1a540f7887a80171d7408688988013071c86b4007807e3ac401b80092032001c22c8453204a00e480f4007800e3e1401f8eb1006601a4005901d0026002480c83e3000e3e1401f8eb100661e3441384068027004c005901d001240641f1803f1d62032c2298487070e5162004c03707ce540401b832b008a407c01b84cf204a074c0038f85007e3ac401980091f86002c80e8077037a4a8c8f19023052a132402f901703723d8480a80c920cd017e81281d323f1011681280071f0a00fc7588033006e00247e1800b203a1304065845f00ca2b843ca8859037a4a8c2ae828d2046178c810403f80120c6201bc0091f8604dc0048fc320363ac401b844b0276408201bc0071f0a00cc01b800b203a406cb6595a2806f00247e181bd2036002c0038541007e011481085452046079c01b901f09a2434498e90c70fda14f49ff805f023a0b8c4fb8beb18dd017e0048fc3037a002c0038f852c9a04b49ab801b1f564b3c0c280971e6900de80d8045204200247e1803f026e3ac422580071f0a00cc0de81e70a8a408c2a185470a82002c80e83e5098e017c03b80370196020480c80650af215c43c5878d105e1e648ac964f010e04b49ab801b01a63eac3bc80f7130e17fc16d8f3511624b3441d8095101a0f4418b8c192c9a489a043d01b008a40840048fc3007e04dc758844b000e3e1401980cb00ca1e2c3c68799104615148118541006e40640de81e71c6a04740438f35259a20ec02884b121ce0252043c0091f8606f480d800b203a001c7c2898709123eacb2d8e888103002c80e80071f0a00cc065830d00ca40643ca885909d6121424492cd1e6901160048914807f00247e1813b203640842a290230a8200247e181bd007e59343b48bea807f40848638ce0806f00247e181c100164074b5f878b10464ac42cb95c4802f134c27b4013802e407a004c009036600dc80f8013019e17ac79a8045203200fc24292cd02fe07643e68081006e407c0098f35008a406401f8485259a014404c8389001640741f38321083a17142a4403f806e004c79a808700b600fa043c009006e407c2f580cf0016407426481b300ee021c05284ef0f924792043c03700263cd4022901900a201e40038e35052a021c04f8081806e407c80d82d3001640741f2878f22fe00dc80f80cf000e3e1488c808119ae3ac204fc3e724020cac26e95a50e72194c05e855d0aca20e4389812b02522fc4aef81f505e1) (q (ReplayFast.packedGroup 6 0x2b5454f8ad7031f140488085fd10c61e22085c0970b2618b42a080970cee1a8c484819d2c4615bc395945f0d6652fc197815302aa0534085818f0e4a07b40ff89d713c627b416b85010bfa1fbc37e83fb101218e410281ce83ff1c940ea8a8515962b5c16b8f2083db2a7c0ea89d8839f275c50989dc831f2b540ea89ea8217039c1fc945f065e025c1fd96c30216109c54a89eb155e3bf4582410b9f8a3a7c6ad86e51f8e1ddc14c40e78622063a04bcb29051a2a6404b80e9021627bc22d80e7034a073c55982d7069e23945898729053e2c249a285710a022e5442d899510ce2cbc9e28b3515da109c2a841cf88b606943468ac300b2025c074828d15322ca447286470571039e22d80e7162623940d240e7821627bc59481ed039e116c1c0828d1532025c074890d0a8227dc55982d70e52410c59e834f2812385c1eb83dd15862c241c683a7268a140499b94a115da039c27e804d10b61e0426c834b10261b24451922b0d0e2ce20f6c45b051a2a640f6832f04ea2cf470b8b0908b623940858097051a431c0a38aed01ce0d2c57d84fd24520ff47e941ed88b60a3454c8b29012e03a4486876f167a020455993a9100e218c14d8b09268a0862085c45b034a042c561890d0e81042e59483f5051a2a6416c81ed15f605fc04b80e91652042c584876f167a23941a78b130ae24d14430886528be20f442788090cb60bec57683fd069642642328b350ce62cbc10391bf092907b61468a99056a2b0c16c85c7012e03a4594810b16121dbc59e829703fe0e0cafb81ed11ca2ce41c68b13268a216c5a1881321f629fa14bcb29051a2a6404b80e9056a042c584876f167a2b0cabb829716250ae6584957716250ad670795a10e2a2cbc59e87710586587456c42a386562eda04bc097053f410c59e829b96521ddc70b8ad8812f025c0d2d0431679025e584828d15322ca4576829b162628f456c81a513de03bc9a2886110ca20f44278809056a2b0ca48832f00b2517c073865b15f60d2c27e83fd2db23e3484c8a7f0832025c59a40e7851a2a644f78b0901de2c4c594934510ca202415a8ac310b644ac14f8b1f15da2d3453f82a301ce2ce215ac28d15322434a04868d065e4ea455942a396520a3454c80ef268a2194404885b1026218444b87f1077608fca488b2f24560cbc02c945f278a2acc32d8b350e520c4c25b429f851a2a64594890d2336542c0ac8ac31386502416a8cce81cf2c4c5848b29051a2a644f780ef268a216c433850115da15f43618b350e46153459785cb0b9a180ca6880e7163d069651e8ad9121a19941c1829b16262c2457681e5069e069457d834b07fa58bc430884f1e9a4be214dcb29052f23941fa41a58b8e0694a5a91531afe16449ab428d9652003c1fa428780b2304a0bec17d19dd09fe03e88d284ef1984408427580b254fa135c3391a6907fe02c951a81b303640ff41938b7e064a132c3890691095e60f8c3280bf072c02f42558c2e480a125c8cb1041092603e88ec84031c3c100424580ae10aa076c0ef0a06056c42880ed1245090e62387fe844b0d0c838421991ca2c4a0f6c34f12a906765728b65033a066c2d5419daa8e0d3c5b2419b81f6059a043c6730d4607b4515819d081e021a0b6c19b02da1aac0dd82191456559c9e28f551bee0f9c34d421982da066c10c8351143e4e141128ae5048626ec614819b143e3594394816d160215cc280872b17fe0914775945a848b2c046148a9116ee1aac38b83fb2c764efc1b285f714ae057c0d1841a8487066c0b68a9104320d4450f82431602091439287271835091655e8ae5143e2ddc35982450bfa2c9a122cb0f0a021fbca7e83fb0ffe2ee4a18424382da066c10c89bb06a10896572816d03362a4410c83510ed22ddc12289bb16022c942e58a1f28e215bc0aa895f04860fec393822484871acc2e5895f07f6090c587424582da066c10c8351048a516c38381410e95091e35585491fd20a3a122c3fb071a05b4548819b04320d4450f86ab13761acca3894d1160215bc2e582451852359465f82d70e5244042808865277e20242fb8a13040a39ba122cad1044a1c9c16b838f12722af41bd82431ace292c2fe95ff19f24efa121d123084e341c2fe95b2844b306c1af87d2843344b4a2f8b2a833705b433b8cdd165505b610c816d0cee2caa0b6d3b307021aac3f08fcb033631ec5de8c7f0a9209148c2801b09a60b241c092e502da4a444b542198d720b241128219048609163f084d327664ffa10cc225164a1c7c4f3821915c9090e3be89e6844b08945488b25114a196c9d9824306360814317917b1556196c38f8a391012231c3a3856f15ca363c401835a84871cfc9d9838113a62c046268688844b2a4445282250cde07d4572422585924ecc3558a451869086632d88a505920e0454893b90b8a2d2c3be8b01040a0e742c082ff157907d66158b0083db19d4ab38c7b0d35076e44f8ea683b3016445241d7914e2baa0e6c0590212207a0ddc0591556574c54841b98c061a7400f841717ce3414217938112a202ec23d41b79f2641347728f5721023f940c392aa836b31ec5de411185e2044446d853a83632114580419d8d36519a0cdc2c9186906666e281959cee1104736419199720d420c7cfdd1fae1104752418d81621d140754183a5c204520c0c48503ed) (ReplayFast.packedGroup 6 0x1414037807300ee003c2cf8a9110fa206c4ba8741157901d60398071000223f414d893302d6253c4ba881710321fc442787c501262384975818b04da266c074913100ea1c642de90e7123d01d61fd807700e201d44b889c72b0210444c54093800224cc0b5894f12ea205c44d884f0fe201c403a85c10546271c4b892db123e273404986b313164b644e842a38706000438b82a282d700041bb839d1f7212444d382b911c205ac97f89bf0ba60dc215cc93300e601c41369689133603bcaa892ea85370a6c00088e885370ae4468872b00e601c437390f505ba25d44a180ef25d61f0c14d42dd80e601c440c87c525d623da14dc72b11ca0d3c704893f12860a6c4a242b98e2a00041c182a384da50d20e6c73f00021dbc0e641118ede337408480010e7e0734548822b040e26cc45f8111037304941224111845601643a391050de24eda087c001152103fe16e80bc809b18f48304037809a00dc07f86b32a8103fe38c80370d42000401e90e705be0064185404d806e1a8401e804d253603fc3b48be481ff00f401b896f0d425a2412781250b1a512436186b323d203fc0dc811f022103fe2c6916e806f00f42838719006e1634a248d0f21721d6c07f85c5007a1cd4a78947106aa322207fc0370b1a51c4742803d0d9a415c07f95eb057102160878967089e021207fc0370ed201362c69471218e0a8c0999310806f03fc896803705da013201bc12501fe43c47f9803681ff44d402682ed275e01342c780ff081643142c78735007a141c091905702265ae2176c03d1aae0e742eb95eb20ae044a087c3071d3903fe2c787350a0e0074013802b2b6e0bb43fa8a230c1616f42ee404d8b1e1cd40008125007a141c38c8d0f29e20c94026841321ba0cd408780ff0c8a03ac08843358e321cd40008d5100ae21d431484ed0c1d01362c7803d1a1e013419f8d50864b1cd400081250a0e1c643ad86ab180a21d429b41118b1e141c38c802d02224bdc28843219f6e18841b84319a3560a4a18bc10917450c4e1178351118a2bf2127c02b049d0c2e0118caf0619093e3508611049e0c2a188c75b107642b2187c6af1156114c35a430d8eb60884541430ba48e1a62184c2f715210c1e4b3845d01090c0e56d89f103aa2caa180ca91230e2af217dc5d718d90b963b88b8485c356447b142df8d921cd4b3686cb02250b760f081f885b737b43b041c183824352169c7250e522aba168ca271aa90b0e20c841f00a2432215dd009200a10ec80642b98226534215ac88f122e0af2158cf7f1f06113c7c0429f87022e7214dc5732b0d0a5e15894ed07a909e697e8554812b170c2b58ccb08221aa408788cd01290916114857b1b8d08a63b78b0e82070decace95992abe071c2e940db804e040c06d88ba842330bc0ce420d95ae27b40ea8b2683db07b45554001801e2604000809682f71374786408592ce3a8422b8fd2800332e41a6808522f632e4863808513ea0544000819b21c616445f7814b270a0c2c172817b228e0c3c3af915309c2123c1d8809882f7591423b94d08133278427189e6810b118c042800f2aae2c02042ccb9218e27d404285912709021665c945f0dc632e428d872b28be19dc042809908321a94106817b000213844fa819b0d6608441149335048a0d02114c51b041a084465c90c705d204ec86192a929a1084628d84191972431c2b7872b0e36372c181830120fa076c3b091ef095e08a410882671e6d08369d28cb882f732e4a2f8677010a431c2c880590a360ba465c817b29a208342ed812c845329cc53d872314f1083665c94d1037f072cb29417b8a36016417490c2810b00042708cb928be19dc4fa90c70336003c61780592c461b6c0bd8591037e0c4c09a813b041a233c0428c74837f2ab4557810b154d05ee28d8cb913ea517c33b90c70ade003c2c880fb81f62b32000ccb928be1b8465c89f50336431c0bd81bf26aa000402c945f0cee1cac38d85910396017c09a812d004e008400d802905ca463c18583852425000613c8000837f05ec65c89f528be431c0cd86bf037e016416f8001045209e60a58c2e837f32e486381bf026a233a114c71b07e64e120dfc46319721cac0078bff066e431c2c88cb913ea4e14a2f86e30dba1acc35f817b0cee196c0cd800f045206fc63a8af122a63fb4036417b9972517c33b90c70e56003c0bd94d1013209e40e48bfe84f31c6c02c82df248a000204cc71b06f20b848718c6b22c602620bdccb928be19dc863872b0e3609e400085330296015420c8dcb1d8a12143528b71060205ec0a387611f623f342578f271e9d09e602c8cb928be19dc863859305d2451c09d8135255106fe82c80591972517c863872b001e5344371904907823f4c0df8ed117fd08a613c8228851b0e243ad956c81873d0c06880c31d1909d663d866c8437008c00c821a84331afc78d92ee83ff10045a441cf8fae025a085c5730e4503ee0ce8acb15a61c8c56a4087812e19dc5c180970b2618b433b86a30a82021c085819d121203ec318870f207624bc33b86a30c621c1c3a681550e1e40ec2fb8541010e15bc10c81cf05ae19dc66186a30c6217dc386877711e22b2c56a83fd07221b0456481ff159d08663bb8a9e83ff26fc65041cf8eee2a145658a9f0a022e3a07dc3fb0a82021c2b780fb069a1acc3bb8a851596))))) (q (q (q (ReplayFast.packedGroup 6 0x398c16f906f01aa41c40a88c430342171c0478e0f038e1d7440785af0975035621e819c81773e2c09b8c3e802b01b400f80bb01aa005483240d580da011c7c5914720b600bc00d8019003a454c7a983e105be41bc1858fcf018203547da81c702ee43dc2cb9069098e122c2cd846a81ab454c7a9806d003a00648a3905b008e3e2c16f906f06163f3c8bd80d5060e15bc28f843d0ea63c4c0c08a36861705446219071081628ba05dc4db09a2419416f906e811701b40239153011604dc0d0408b82fe02ec03680471f16451c82d917b1ffa00bc00c91531ea6137483282df20de479c266907320d2122c185879b221e022c01d8fcf04c241140f282ca861745fc8d98307827e41c216fd14720b610ec0ce42dd853627c204dc73502ee10b404d42c7962a27c458580ef2aee4d145f6940f10c906f639580011535043e5488b770611026e04d80970eda1cac6d2809b837a050416392e50dfe35bc1ec8de90b82026c37186df0e0e000416e82df021e08748a4924f0c61043e383863300021cac08742ed8bb2176c88b42df8dfe16f46f442dd8dfe35bc16392e50002027c18d821d1eb20cf439b870926ae32f2163c7370abe2ff214dc8e71535043e99e810e837b1cdc2af86ff0e120f5c1ea826d037a0b741638de90b7e0cf414d85bb0d7e331216ec72b0d890b363b68c02857303bc17641bd84da027c1eb872b0dfe00040f281bd0ec25a242df82cd09020ae2166c09b043a0c6c99e8d471e590ae63958733013e19e20dec7330e6e0f541eb872b0dfe027c3ad86e91bd2198c09d81bd20e23c04456429b8bb24e1a14bc1091b9109b639582971a5e09b4240904284db1cdc1ea82a90abe09b41664297813e1ccc39b829707ae0f543958001053608a415c82dd16422ad454d830705be2c2cb0d896113e10b7e39582dd013e000454d8737156a0f5c1ea8733052e0a6c540822905722c841838d551662274c16f8d4701361d8c7a8430780021cac54d8737156a14143ff8a550bfa2cec35993d285db552417e42df95d6477434e86ba85bb1cdc000876f15562a4439b809f0e5608a4084876f162e141459182b905ba2c0450e890b01de25844f342dd8e0e060c1028b890bfa345215cc72b0e660ad66078b36845308a458a429b89020a6c04f82b90ede120439587330d560b7415a8d2285bb120434042b989021cac399809f166e0a6c3558681056b001c39987070c620ad426e8763053d0ad68679209053f41cc31e90628537027c39587330cc619ec3b19072813f050c04f8da52086027e00081bf013d09b635f8c00813f050c000822f00b2157c5fe800100b2050c197822f0abe2cac35c8b371006095c0578961013e4fec5628b21156a27c428285cd280217f43598b3a838327c45408afd08a22cec6728ac482eb1b8c8a5854e82870164197945f29a2050c35c819b0cee1b8c35986c101f6157c0e083da81f70cbc863856f28be196c000957b0b2203ea0a1c2dd2a62534419790c7013e16442f0914b053e446a087c8ad1a8e3cc2057c81d00b22a9a04fc175015e0cbc571826d013e078c5fd810f28120ae2087c09f015e078c571826d17f605d40a1805905361be4340867d289253446b0856f0b96025c3b98b0f164a043c5938b0116ee361214dc09f015e078c571826d0a9d027e57181750cb6050c1978001045e027c2b782de84db016401080b1025905d602c832f0002517c117855f065e517c0a18001045e2b8c2ca80af03c62fec0ba826d09a613742a7829a84db10dc88b84fb0df209b415a41758002050c057832f28be08bc0f28ae30b2a0f541c083070c8647ac45689f305da1c1c3b585d902e90c1e02c832f22f63d647738da285db18cc32f80d9267a40420bac001065e517c11780af03c602f4367814315c616540ba84fb05371be43d5826da28e20820a1c0af065e0004abd88d70b7a050c11781e304da0a6c3b581750bb22fec27d86f902761eaa14dcae30b7a142402c8763053509b60f188d704da1ccc15cc54f0d0109b60ba8bfb0d0102be1978001057209b4117809f28be02bc2b7865b05bf0b740cd86b30cee1ae407dc2df01f62a5c5468a8b0fbe2a4a07dc33101f50b7e1978001045e517c32d8059154e2a9455687df15610b76000895b037509b615c8059065e0f6c3208ae307ae529c16e82a905be517c2ca891304d90b7e19783d70702247216ec32f00da006c02c83d7294e2b8c320812d016e176c136cbdf04d90ae602c832f000255ec11783db07ae0e041518001065e55ec11785d911ae176c88b93d285472b8c2de8509053509b6136829ba6ae16d2136c5d90bb602f20dfc76f03b1062e1d581bf2abd05f692f8c9482f356f432c83771e8905ae0bc817700360c82049cce31a0234742228d0a80df01bc3b788fc80ef0e5c03240758b46315a039c5a702f901c6ace85a52abd01be03788ef0eee23f2037c0750126243c007944900de01cc03888e5069e164c03b892d133e25b44c985012812251c4ba88151032217c3e2950f2c5e4bac4d7897f053a237203bd4490b260d3c472806f00ee21f440d816b12ea50240c5416b80ee21dc434885f1256249c49485050b9a543c46c816b1261062e03b887710d2217c4a18945127e140c2e6950f11b2252c0b5d3c5120901de0398077106e428c4c7409380ea26f44d588e51342) (ReplayFast.packedGroup 6 0x55a47ac8af680bf1a8c070800d0e0e18cc575812b08221acc38580fd03de081439a872b0e3a105c04e800115d6565c0e0866f037d0036070812b08221a8c57584170d66003402f86bf02d640ccadd825b23e2027438b833f0671017e359812b08221a8c575840f0e2e017c2de8d0d27fa4ad202fc6b300be37f41a9405f80f6235c7b5818c801b104435187170e1a1c4428381650a1a14b44ac85290c6605e40c6800d18b20d5c6d183c500be1daa070c12b0822105c3518aeb0d661c5c33886770c461b1c0c180e10e121c44283850902f21b0412d894d040608e43a286e30741038609586230ce219dc363818308221a8c57586b300020384537832d129a200a070c1470ce219dc09586230d8e060c20886a315d6105c04e840f0d661c5c0c986c104ba1c4c13f8341138a480457580e1115e0fda1a4c8af06950d061bb839d1f6d0976359873704ba4d5c7b5425d8256064c20886b32b2e188c33886770d8e060c3518aeb082e027412d81c0832704ac31186710cee1b1c0c1920108221a8c5758417013a103c35987170b7a4ff4ab485bd23a2009c12e8c36828f1acc3518aeb0256104433b86230ce21b1c0c187170a6a4ff42078417013a14d429789b104b6565c0e0412b8d462bac35980010e2e0d0446b85bd119a142489893fd18e2169c5738193069205340a3812b2b2612f2095c6ed02550d263518aeb0d661c5c1a085bd27fa44c4000850918e2169c5738d170c721c1c02943418d461acc3608a170d7e0d041a48355024a03ac1ae85070d461c5c0298637045a1814159405380a60cfa1aecd5106ab1afc45a835486b3142c8d0435586920d4e3b586bf039617821a5c6e307b10d2635180010d661b0450b86bf068228ac383871d0eca1cac39a87e70c624e14102865b037e2bbc8bd86a30c621b8404f8d8f068b0504617434182d607bc3858b68837f09140df433f8002567a19cc115038106fe0df83079c520bfc18342fda2923d6428c42f38672212c02c8325117e20048c382f305fa1db435c8a188673212c3008183064a22fc400820500b2461c1834325845601641929487024a342219ac0590a390c963b7822b00b21ae409282450e421d1a190c919022226d2185d1670fc10c1e3b78abc85bf2b1455f811114d505ae1bb8d571ed60e74248811720ae177c0bb932b02d50abe2489188850f1c5c31a406f80de52ba0e4cb6301c5062eb76826481f70da403340d5873a027a002c001151e0b7c2fc80fb000a0004629818b01aa164464182d718461ddc5fa40d5831600040028c5305be03543308307268e225440481c9065e355455441c981aa0abc9c28001000a314c30a821d05be03ec586957b084e3fd408582868317511c00286150002072410e805918a6035415782df0cc24d1c44a880905ee0b540bd91870e923fd421393a503163172183c00514e90726000800518a6517c19780d505be19841578b610d66072444a88090c2a087417b82d502f6402c2138a1f161905ee395871502f50b7e58d82af8d722d820e8c725111904de10393b7142503ee39580fb016202e40e5966c81f72d8407d86bf026d07267918b1c82fb51241ed83d90e92589a09bc8b50abe153a07dc8e50e8900165b0800527661afc36080bd066e0e9c972400596c21acc0e48b4303a207240028b61168604dc15783370d4e1ae406a86150e2a05f490096c31d221bbc07d914703360b7c58b419b9ab21d243d0417d81aa2d8435c817d006e4e1400291530b26363a0bec00516c207245a186b90e56000430a871502fa31f470e417d96c204dc15781c5066e1ae406a861501f605f41838b1701aa10042be819a860f198458d419b99a2066c16fc1d5159d066e7e487491fa900165b081c9168604dc15781c5066e02e435380d50c2a066c16f81d1060e0014200817c860f00043538b4305be046ca928d4d0ebe1b941d2829285bf1f8c008879d0b26553a0cdcb6103922d0c09b82af038a0cdc05c86b901aa000430a9201033649b47fd948505d25b7c8a3821f03a107160e281c729a1066e5b081c9168604dc157872b06f6271401e83370d72066c0e8ca510eee28920cdc0d505be0744330819a85bf03549008cb71b0235e46af810b084e07542bb8d431d2e14cc7ed41d187f603549fa82df196a074465142df87f64fd406a87771aee07446ae42af8a9e2d8213bc749185d072606a8b6103921ae45868b1715e609dc58d41c996c2000430a803d2306153c0e4969284bf1f94624825e84cf109c82a41eb8d4a33620cdcd770eee32d20c3c773162d03569308aed175e03520c0d6a3286d035606a8c72826f255c3bb89ac821f3f2ca7740d59a020d3c0cd40c18ede22fc400810e81771c2c0f782af0e661b42047c7a302ed022e3bb8abc808f3cdc6eb82671fdd01060608187036627042ce401580da451c023905b1f160054839804120ca0c1c1f0851f087a320409b8fce80830054839806d008e00bc8a3917b22a604fc020817f0115010609b905b1f1641c428f8f531f9e30fc0d985e7282e4abc02084850302098483490c10ea644c45ec408b802a01b48bd802f003e00648a9808b086610c432b83071ffa3d4c31d800703d64114839808f1f9e06cc2f38123255e47248d7408f855254ca00ac06d003e00549179064802b454c8a3806d0036011c05d801520b6)) (q (ReplayFast.packedGroup 6 0x704355827b0dde001c31482850ebe4acc62140078382009438b96390f760704355827b0dde00f4a6483fb000601a41c484d1042e08140128fcb0e2e1c245b7851501ea38943f585e10d7208d4093912d000e039ca384003807a0704355827b0ed201a41c486ef13961344142805f021e1d7c0128fcb00f6008405880b303a6178435c809f11ae4e5411a80031f4e1c34b1c914701d6074c39881410fda06da012c1c10d561c443878633004a1d7c01e827b2c4e134402680b11925013601281c10d561c3c319827b2c4e58e402f804d11d6310a026c1c10e1e1aac2768632804b017c83e802503821afc0e592f3048e108a012c1c10e1e1aac35f805f2c72057c7e587170042009405882f1024a17846b788d70835001e11783510b2a22b459b8007009a41c203ac6d30eee021c566405f86f601d402f870f0e0e181435f811f1f2e1daa08fc37b1fe21c5c5ab86ab03821b047e58f450ed24bcc2f0842303d600dc7f485c90526085c8b5405f80d244b402f81c1020601a46fb945f1bfe24442a7405f80d244b403a805f075e1ae408f92bb2d82153a08fc1c10d5601a4081912d00ea18cc02f86bf075e1bbc653812c80bf0704b1c86ab0c661b0403486b9023e1dac35f920900bd047e1bd95eb0d5607040af8633001257bc1b8827504e230d2004d1e7001101d638b8b5700ea04ac0e1811e82571c5c5ab870f0e0e04aca1285a50ed504ae0e0837b0e1e3fc435f86050e1a1bd41d7876925e61fdc2118173041e33d208fc6b9038258e41fd86ab0c66081408186f506f65a24034804928e21cac07a80e78ade047c0738dad037e2792073c6d302562a42024d12d01ce01220e1cae30a1e0d9c9d141c18cee063e0348caa82d7176caae4069a7661afc9ff8068828b1aac3018251042501de03b807e81a719dc027c07f006244b4069801101ce063c359807f006244b402783fb0d720044369800100921caca3880f5023e0514043816b0a022a4408b8365037d063e01886b9161e063c3bb8ca8831f00c403f80010d6644b458a94710ade1cac07a804f07f600445538a8d15fe2c445398acd05ae17f449c865d13ca045c55d416b8da6021c169850115222ddc5938a21164905163698aa7010e2aaa073c56f28e222b2024cb37162a2ad45858b3b031e2a6a018c19d01ce0edc0278049028a1ae400886a312123bcc2ca816b111e32640f18595111e22b43698e231dca40b47ab803105321b94826416b8d721a8c0738909009e012403f80110d66000438b8595111e32640b58a11053a585c87f964b1872466408392fa82d716544478c992576000431586c104b603ac2ca88ad07f605ac79e82051eb2452402b81c1083607ac7d38595115a070c78c416b94d22a045338a6b13aa29c4199832681cf01fc359816b0c91013e35180010c72086c35f804f01ce153a0e0c9f113ae27644ed866f1f1e064e19982fe81cf02dc9409692809f067435186310e0e18e4000821b1eb24bdc02791490d7210d438b870d00a6012400883cd0b2a517c1a781530a9e039c0e281a106fe064c0dfc6d3010e279a0c9c9e5159a075458740498d46451c3188707009106365488d991702094c55e404980021c5c31c86310e1a01220b2c1550e9501fe506807e8257021c546407f825601fa094c46d033901fe0df81250d8200444568001151201fc2a780010046086c11a8c5916c60922070c9f90ede27f203fc70f032604940008a89270a04a403f862f1b1e067203fc125002222b40b287110e1e01fc09487e711d6038203fc011000201ec00c802500fe086c8ad92cf049206345b141bf8766072caae4193a2f6451c3f34129824204a42a741798f560672094c1450002086c0948e3a82cb1acc38b811706d632aa0a2c6a31e4a1ae4618412b824a00442ca41298e1e31640e4411f96021b4c0438afe81c3004433b86b90cb60454052c19d16162c5457e8d27014a0efa069c735000237dc3a6887a80230034008912d02524ebc35180e1023e103c069411f81fa004428380e102520004006811f226a453c11695b70a6a282c9dc41298b1a24da08fc0110d7e1ae42198001001a049428380fd06a204a4988856d028a047c4e59147255104a62c7801081c3004428380fd00021c5c86e8f592292582c159401182ca00443518c35025600340008671270a05e407086e10f8204a48bd846c825304fc0944183a25a0c4a094c22f068903863518671001a4e1400086b3002226240bc83590256045431b822d166e1c349c9818303261b8409480e08327235c18e4129845e04fc094830312ed060e3869393119a14dc29d875f040225348a74179801a004409586710d8e045443d41658dc61a8c00886bf09ea28a400682ca828f45ec8a38638825703f433b80738b261d2a008c4110b861a8c03984b3002204aca5993932b2504ae38686e11a2d01ce0008ffb08220034359807307164e4c2848b5e81fb003435986a300021c2438380fd0b8610447fd918d27260c14039838a81fb1cd435987370e1200044c480fd0b7a4d5c2dc40fd80021acc00689890e661cd439b872b270a0d44117912d08a2029482e40e195c234742fe809280bf1ccc3958b370e6e1cd4000822f06a208dc00387631a5e0a7a006c6b30d460004575812b0822103c070800d0e121c2c383863301fa07bc02f85bd1a1a) (q (ReplayFast.packedGroup 6 0x4050938509ba4cbc9b390bd0e6a46a43ab8edc81430084039873f01a6198c02681670002036400a8153029e1eaa010c0730e7e034c33180bf0702013407a80e701421b448e084dd0042343c08283dd07b21d9419781670002092c8a392932c76049e9f282c2820b0e04687873f0cc6059c00080d9002a0f2c1259673228e1cd44794021817e0e0407a807301a6028436891c109ba039c39f8663009a059c00081f722f60364447856f0041028605080bf00021b2409381f7020a5bb4a50410581a602fc1c0810507b1049e36480bf0d420284073838101ea000405e810f8702008c00c830d0731028607380bf070203d40698073009a059c016873f01720e9c3689693270a043c68785950141043e00081f7049e45ec093822081eb0aa44d240e789a6039a010c1f7040a0082073c4fb01a702fc1c0804d00021a9c3f0918305921b0435980d301ce4b941d381eb03ee45f464440e7817e013436080010702460c0f1830a81a70e7482f81812cfd02fe14b80bf01a6039c8e0903d09f5039e8e0822b00e60134000833501ea007c07383ef217a20ca073c05901ce059a07ac167009a01cc8e0822b00b210cc073c343002b005430640d3817e47049e98121222d02fe01680b1024a1d12039c0bf021201ca05fd3ef238200b40e581250bc101365e8873f0d721a0a024c001132e120a016c73f0002012407a85db021e00b402688d712020bb43b186c10d722eec0fb867f03d50136016810f01ea175c0268049000202fc0fb866f040a039c03280d281cf00b407a85db00921dbc190854e81a7042460e85610ede039c54840bf805a03d435285bf009201342ed80d3133a0bb4000866f0bae0914360876903d62ba40ba8109183a0cbc3a388bf0ede200405f40d380020e04051d1830a9d00b6024873f005a034c09586ad014504ae069802d0702043c024800105f207da016c049005a0c5a05fcabd170e3674184402d821e0134000804901b2147423880f50bae1cdc1d18f05017e1c6428481fb02561c64205914f0f7a00b411881fc8257047423a40bf800202fc192412780ae339a087c0f5009a01243348109021e03ac1768ba2823f062ca50410f81ea07943b481f8820b0e8c18b41018002036207ad3ef021201246e440e7984e064c55e40d3821201245d140738d722e8a026c04906ee0e7478f89f7052d012639f8049009a16545e3849105f601cc2df829d054101ce08a87170002034a026c717000201345e384910bae31b4039811501a75034276850e80e70a74157404d809a1c5c0398a11048a196c024800101831dbc5488b0103b21a244f340bf917e02fc52d40258002091401240bf90ba1cfc6b4953b1e3a3caa026c0490e7e22b4337804c815b382c1ec404d809a024e0349042809b013438b807314220124000804f010f30b43b7876d1e56296c19981f515d901d63378001280a0c1a039c6a32085013602c82248093283c2de8e190d22142438b833f0e6e1a442de8e190a121c5c19f87630eca0a8a012cbdb0043000406094868007034c33b871700d20094024800300421c1c3018101215e1d3400383472c962ffa001c0730092180c00180250042070402684f32a5e043c3558cf50c522f849dc84ad051d01ce01286e50041013603480490c061c1c02680030b920c7c01280070042592c05f404d809207043838072804b012430181c1009a041402f40218382012430186ab021e008431c8075004a00f4209883b277101d635586391f960e240d190f107364bea012c04903821c1c3a5802500d201d2010c021042a0704211827d0382012430180070e0e1d343a58069141a05340564021809218a430187170e1e1c1c001931f0382108c13e84b504f64ee43a585930b91000e0e080490d56180c38686f500064ee4b44804d010e0854003802100f6024c0b7854e810f3f2c35583110c71000e02481c10e0e180c387870d00d21c5c3af838506f6000c44285b50b66021c17581b502de02fe5068bfe810f070421184d9038a4bca024c06903821aac3198215004a2834a38945f1bee01d2012c1c10d56012402680870c660854012408780020704383874d0092013404340b38e4a0932049c6050c063f2c355820f005a0e6c31c4087868e05b2026c1c10e2e2d5c02687070c061d341a6805e809b070435586332c72085402f8145093e0b3a024c1c10d5604149ba804906f6017cb4487e30c061fe2024c1c1020a0096506816c80431fdca9385ba800f07040348007024a37dca2f8caa800f1ae402f81c1021e000c35581cb000e2a0cac7828a800f000c9dc86ab0382001c0e5805f0382043c00180690d560a3c01080250bc2134405f402580064ee401280690e2e1684389872b1955008602f81c1040a072c034870701ea1afc2a785e11c4601ec01088d70dea3e9c0f380eb17061fb4170804911c623541e782fe809304c40a08f18800f09f47f486ee8007017c0e086ab0712043c00195670c72001cb6192bb0511001e35581c100065a5c38380690ebe00f4ab3870d0d7e181494280f52c4e0a0400385db02421e740a38069225a0704b4b85f7009226ec1a88b150c1a024a024c6ab038218e41fd956700be01a4024947100ea05b2003c6bf1926153a001c0070c52000c0e086ab04f61da437784d1050a1d7c360804d067a54a42ed88f8809b) (ReplayFast.packedGroup 6 0x1d643828ff100f2006403e8023275a2d8c0758343003201f40118079275a1d643828ff116c603ac02c8f150e361c5cb7681d30eae1d5473180af0dda0e6418d40b5a67a38b2059c0590686398a058c7170e2a5b82057c7170e2a1c6c10e80f6815b30241914095812a1c5436240ab8e2e1c5433f4095824a0254b58880281531c5438d822e812b04940ef8094813701548d140958e2e1c5438d821d0199024e0a5815122a62ea2043c615010e2c1c0b3808f01260cbc593877311ca025c58889f502162cca049c087160e18540b3808f240a51242b784010126298c472834f149a27d40858a608127000454b83271b5a2b0410281cf1185023e03a8b3a810f1a7c59340778b022272023c04700eb003489640738bf217f46cf4047837a1cac5958773008d012600080d5045d011e023872b1615011e04b80490e561ccc59b80470e6e1cd438e870900e61acc0c7804f0cb62ad416b8b2b162a2a0459d80a516ca2b1428085fd16aa0e4443584671642172cb4840738e6e1cac55a804900a61acc027865b0e561ccc59b873505ae2cac58a8b3b014a2d942fe801307222c82029c72b031d0126024872b166101263958733166e011c39a871d000217e402482d700a602bc5858501277e10042c1405385ae1cac3998b370bf2011c39b87350e3a1bfc5958b151616140402982c7158a02cc9df87ff08060bdc57e90af1391014e3958b0b0e6a2c5459582d7008e1bfc000805315fa383c16e957280a71cac3998b370bf21c7450a40498e561cdc55a40478e6a1cac4564031804a00341ce96a32a12153c6d2402d84ee330a012c13b2891008663482071725005e79b804704c63d02006c093001900562988594801b00940928015002e00343708030801b0054006829d004a0ee40294017800200540068021101619bc14e802d002e1c5c0398049220e1cfc03a832f16ca1dbc54881f513cd01d60008015001a0084075880b0cde0a7401680170e2e01cc024910700ea021c018876902e901d601080eb002e59b4039c015001a0a74000866f0d7e1364883808680a700043378086804b0054006829d004a4514000866f048a0302012c80b002a003414e80170e2e009466580530a560252012c205004219bc00a80170e2e00b403a802500e6189401840758042202c00a800d053a00b417980771ad61d12010c80b002a003414e80170e2e00b41bb839d2b7a09547b5400d802a045400b802d00421c5c000821b001a410c03b80310c4a200c039400d8042005408a8001040a005c38b800d011e026c5ed8074813700047ac821b0ade091428390dd00a6582c29d408f802a0454010820500b206e403a407380023d6419d82fd17a5008600b8015022a008408b86c30c061a7439f8f07073a59c4016800101961a040af4021802a045400b839d2b7a542438b8377005a1cfc000825513863dac87e82ef0d661a7436193fd0b92582c2724017802a005c6b08015002e382c00b8015005a01cc39986b30312132c5ce808f0002452468286670eca00841ed8141026604f43af87090a721cfc3598b9d195e1cd4456894114fa06da047c765015a0052039c021002a005c35987330e1600041bb839d138606247ac86f30135008600a8073018a0cbc0104073802a0a7408a8017005a000426591491a0900863b78015053a045410280170d3a2bac359800115221cdc39a873f0eda30b469e95891012231c3379486802f1ccc39a871d002a00b4000866f048a008407e876f1522005c55e808f05fe01cc10280a8811f00040ec40739602091433787470d1222f451d8a5723f6296200bc015004203f43b78b01005a1b043518735048a19bc38e870b002e07bc1978a170e8e0fec29040218e6e00045ed8001005a1cd43998737048a19bc38e8747117a1cfc3b7876d1e56129c61682cd1ad243bc6bd4015802a0e0c04783a703c202ac2e380bf0176005404781e10156171c1d380bf070602d40398109011e0e9cb4987190ac200540f080ab0b8e0e0c05880b92cda071c05f83d7005a19bc010834925c63a0205fcb75215e071ca3c40ab802a023c0f083a700e6042405592e5174502ee37f80b5a4aa0082047c015011e02d408b807301d6153c01040b580e600541c180b50b8e47d4b5887ac816b023c055c0010143036428e408f802a028405a81e50002023c05540b583ca0004269811f03f102ae26993fe814300540f280b5017600541c1802d0e7e0004080808f03f20f5c97294a109ba59c438486ff215e02ac18d80a1182e19b405f877b1ba102fe38587330baa19ec0d0814919cd02ee00a80010176023c0fc86c9294102ee0f28014816b0e7403988b300e6042405a854f174502ae13e831a81431e8c18d408f870601ec011801900f20c340d340738cd20052026cd9d060100863b7876d174604445bf4017873a0ddc1368e08802b00b439f8167009a01cc05f838101a600541ce8be5002e1c2c39a89c30042343c05d85950172134c26e817705d22082010c015005a01cc05f838101a60e745f280170e16270c0f7800103ee305c0c0808e802f415c7ca401580e6034c026801503ee005c000917b0cda4d9c0558ce6802b0084039873f01a6198c05f8381009a059c00086ad1a1e02841e980d91de219e4087801524ae1374a5040a181a6058405f83810d5a15d44fb80bf00e6)))) (q (q (ReplayFast.packedGroup 6 0x1c6c01496dd00c21c5c3ac87150eaa1c6c0508db0805318ec38b8719083201846da8029005e1c6c25580512d5604646df841f1b7a137c35e864d00ae13043368db31b6201bc0d692d4806b018438b8719007600d40208e511cd21064b7983e7090a377c9f282691c59010602a8028806b00a401d819d08a6010402a84590069015638a87190aae1652020c029005e018408c83951cf500ee01d8e730e3200a438a804080771c5438c819d088e113401d8029008315642ca403b9cf600d674086e1005d00a601786ff0e2a1c64381806b0052067401a803b0ada22b4739844d0dc22df201dc06b006a0674014802f00761b8406980cc8077015401a803b005201ac01786d300c21d5c38b87590e321d5420c84ab07ce5324242899d054a4f94093805b015a377c6fc878500820a549658e1480b738b47088de680ab00d40ce802900d6138401780610e2e1d6438c8e51089611840588e4d1caa0f9c8d685f3024e02b201ac141006900ee014806b005e00ec0308e53033a1c5c38c844d08b239d473596f307ce10646f093e5090a025201ac03500aa3834730802900d600bc04d819d0366018472480c900b61d5c38b87590e2a1c643aa8595026a15740918fbb05b639642208e570832125c24280e71942396c8878295271a1e5a04dc19d00aa00d401487170e32397c22b844b1cae396404d815680ab01ac014803500c2392438b87190276397c0ce84570896118472b8e5900aa10648d684850156039a01ac061015200d461d81e502761c5c38a87190e3603644f88d3b053637e2055c2691c4102561348e2e80771b84741402980521c5438c81410266370401d8daa8053370c03587150e3636dc04a8dc1005215040788dab006a04bc6d785e716d500a60358db700b2370c37f80291b56035c861876a805302546e08db700b203a40788da30a8a00a485a8dba812b36dc0308135027630ec38d87150e2e090438c87d100c2387c6d587570eb206740e68401127636e4b6681aa80f330ec117406b805e1ae4030802f0156046202bc061160603446da403b841203c201ac061026604bc61d402f812a01e403087170e2a02bc31d802f034a00d46da8e3f1c662c0c3ec916d0f1601aca6b8056806b1c540d2802f015e18ec04a807900c21c5c3ac87550e3600d410e8b6703d200ec58180b31c725b4c8b6878b00d6535c3418e7c8167067438b87150d06281a01dc7170e2a069403c803a80af1a0c72a402f8e3602cc8d3807903e64b1c02b802f0e2e087413080af012a018438a81a50172030c05d8dbf1b5236e436b92a1091a371415f864b1b7502ee3aa8757097a1c5c38c80bb017d030603a829a817718ec36b80bb1cda38dc1de864b1cc902ee31d96bf0f161e344178799044e4a846f1864b1bb102e60308e4f1b6a374c725887f2d7d02ce03087170e2a00d466d88791ca900d638a81a500f21c5c01a803b9b7e1b5c05c40358e2a02540d280790e2e00d471c86d70d0638f201ac0af0e2a069405d80350c7601e438b96d50fb645b43cc878b2a3e535c05986831cfa00ecb5f96f31cd902ee31d809500f236c470d8e2b077a1b5c713864b1c6102be03c80610e2e1c5433d86631caa39f436c81a4812b018438b87590e2a1d5438d80950cf6198c9ce80af1c620a2c01940af80c21c5c3ac87550e3607c405740b380f21c5c38a86832525025632b809500f21934949819c81430a4c0194095812a018405080790daa393a050c0790142025436b86571ce211340ce40a180f236fc36b8096812b1c540d24079812a01e201dce3100c2395438b87590e2a1d5438d82931bc6550499e80a1090a00ea03cc0790e2e1c5405d86831b8a38c47408055016502ee0ce807900c21c5c38a80bb0d06395471880c101aa032c155863b00c239543c5916d2daa195c71e40cb899e157421b40c180c2395438b8719083212ac24282691bc502ee38b871501731a0c6e240b3833a018438b871908ae112c7328e4d083212ac24282691bb102c60308db508ae392a056c19d0e3201dc6484055899e1d5c3ac8755033a034c8e996b50a82015407888f480f301e405640af96ce0872056c19d19b6032c66d819d0e2e1c6c26780951b8a034c066866d12b9025638b871510f101e602b80610e2e1d6438c87550e36087433692c7084212ac18c406180c202e438b871510f2077c3378a8080c31c5c38a81dd012a02c4162806100f2371473b917b191a454c05980af015a3d82058c061012a1c0437f80b11736569c7b78dc48163018404a87170e2a4e1433f8e771b8a454c8bd8ef1015d018605d809500c202c438a8719033a532406985950199018604a80bb21b61d5c3aa806101821ada030cb9b012a01840ce87170e2a1c6420c8595057902ee0ce80950e2a1c6407a80f71ce2117405d40f781ea067438b87150e36111c2268e7d0d06077c10e80331c5503d60ce80950e2a1c6405880f51cee112c2ca8e8081eb1c5c38a86e510f1039e72b84ab1ba9035603080c5032902e638b871b04c2087405c40d388c2115c73640cd9cd2116474040cb8332031606294a51b75031621f844d1b710306b7984b2817f2bc473340bb8b2a39ca05cc0b904c2025438b87150e321c6c45680331c5902e638a8095179902be0ce87570e2e1c643aa8e7d1b8a10ec736841905d23734025866a80f3) (q (ReplayFast.packedGroup 6 0x452004c01500f6006435386bf0dde4bcc6ff86b30002017c02d86b9004600ac0048531270a339a004c019002a01ec35386bf0dde4bcc6ff8023005615bc08183af14521acc000805f06f61f8435c804701d609e466682d50b9600241b8823d04e6038c3a680d5029a06749c28b43043e28ec4f2802f010e297a017d46113d5008e00a807b00321a9c35f86ef25e637fc08183af14521acc000805f06f61f8435c8023008e03ac66680e505aa00243a68371011e08f406c4023802a00641bd81030fc21acc0008a3513763fec047826f257a451c0c14015804604fc027804700221cd400c86b30d72000435f843719ce00543b1815c802b013c39580230e6a00541fd804700220674359808f0e16045c0178057017500be3ae86a5242e58f411d402b8d7205e2011c0010d721acc017804f0e161cac02380110046012401540238082008a024c04f008e1c243ad80b70a721a943ae804f008e0044395870b0d66045c00086bf0ec61d9436f95b902ba0db41b780db009205da015c01914521bbc35f80bd00560ddc844402b809e1d94359804700221cac03a808f0e161ae4000809106da00ac11e960f1142222406283fb006604c2027c6b9005e006402781250d4a01dc65580d580021d2c3a681231bee035203bc75b006201da092c0190d821bbc16586c10d660e747b595bd2a120022091c9bb083103ae6668f450a9d03960b2819081c7023c06cc2b500ea01cc12b81332a0e583a00cc01901b200643728181195502ee35c82b500ea19842fe80010c3654e46c6889503a200bc4048acd13f6048a05bc7090a6e011a024c08f030202dc00092dd024201240198191025e3fda00cc6c10032328406e407d82ee429c07280ea8033006403dc6b30002017c1bd9182803301f403d80bb05960062011c1d3056a023c03a80fd0256049409385fd026d006600c80230002038c11180031b0d04164f189ed13d223244f34099843a454c20c819d02960ec4a5e8af10132400a075d11100a90176360805d0d7e03ac05e405d81b20172014c72b000200a4ab440d5a70a0352073c19d00da050c016812881b31cac76d40d582aa339a060c02d1b1d02961039187100a226c7cc405d831e1acc00080d50d720ad404785fd00ba004432f8075028a4edc0b5405d8d720ad42fe80a50002011c08280e7153a017411f877701a602541cf80c101b21da404f862681b32ed43b540958b8e0e0c04a40d18bae0012052c0d90d72059c00086b3031e013c0ce865b0022023c08280d1014a58ac35f8005224e0bea0b3c00102ce063c019416780ea1ae415a8167100a224432f934682cf01d40b386b3011d059e000816702d6039c54e9187065e08bc04f8cdf071a017487d823f0d1d05ae35c82b50bf2000430e888b1026039c54e9187045e027c034838d21f601720b3c00101a9058688b8caa82bf109c0ce4115808e1daa05ac84903390226aa086b3020a55047f9954502fe0224002826b016a023a045c08b0229054e1d7815282af2664234826a82a70e249d3854e80eb01d459840b380ea02ca044c075011101ce03a8072804301d4010414780ea0632052c075014900e603a8038828b01d4397414180ea2d12099c075035104c603a861e825f01d42f4412b80ea24d2093c0751279049603a8964824701d4610411f80ea318208cc075179d045603a8c44822301d45b6410f80ea2f02084c0751725041603a8b2a820301d45b940fd80ea248207bc07518a903d603a8b5081e301d462d40e980ea286a073c0751589036603a8afc81af01d450240d580ea2a6a069c07515b5034603a8b0a8143020c0ce83ff02e101c639b83ab2aba072c35c82e700020deca12805f00b61fcc03880a102ed0336605816b0179032e701800481931ab48a9917b01923dbca9240c9a2a61d7c8f090ac818b06749b386e51041028e000803d0145030e6c480031b2502fe1fe819c81770e74a7c40b98a0a44543929124816b58ac0ce40b38d721dac59b85cb19d9022604486a700f102c615d80b1200610f480340b18886113c7ff40af908a2b2a014c029132d02b60148d6e815700a412f40a98052444a050c02903f9026e0148328812b00a492a4079805250d203bc0290ecd01be014909c80d700a491f4061805258ea02dc02916ad015e01493fc80ab00a4389405180521d8200ec01d003e184a025c5bf00090106b7280ea807700a4857400d8052124a002c00d16c200ec0018d75000a00ea006cb610076000c0068005196500ee006803b19621dbc65d403b8eee1dc46be4035808e3822006c00d1642061c01a8003163d00d60028b18805f0eacaae81cb2b22153a014c029027a1c5401a8029005e1c6c030815100f100d6017802900c21c5c3ac87150e321d5438d915322f603641498d3b016900be01487570e2e1c643aa819d006a398c1198e5d00763964195864b005e0d6c72b932f1cbe155c25981511cc21bdc2f58e0c807739740ce803b0876395a01dc0290eae1c5c38c87550096106420f83e922a612e201ac19d005200d472c8449007500d60ce8029006a395c22a803b827e397a01ac0290e2e1c64b5b402f8656395c227819c805300a40ce87190e2a01dc69d4029833a00bc01a8dc1008236ec0148db9018a10ec6e286e11b7d00a601a80290e2e1c5432f867f1b8900a638b8719006a) (ReplayFast.packedGroup 6 0x2400380691e0e017402c86c100fe0e8c8e086b300561b8c07f40158012000400180150712460c00b868b0102017200bc0150d4e00241c48079000a3fcc01d8007033a196c56580170d6600646438bad198100662818c8f15ad005e0018ad2802b001c00180110026005c00a80190d660e340008f5d00b2196c0109347112a20240268a850cb600047ae9347112a2024449886300b2067417b86fb2a1e02ba010cc4117422d7466482d90486461a00cc011002e000c56980110026005c00186b3002a001c0008f5d0cb64d1c445888700322e2c0b48b3e8033001c008801300020164001865b002e3d7400a9347112a2024478955d0d8206748c38b4f03a2044c61e40178cd2002200ac6b915a9004e783800880230024783805c80130024000801714850026010801500ba004400980190012008c0018ad314da277456880a11591008e00c80d2802f00bc010801500ba00440098009000e000c0ce802313b229a45568aab002e2a8a011c65b177e17e409b8d728043005402e80110026006400480070cb61ae400082b500062be453d8aaf165a2b5454a819d07fe0cc4168401180321ae406f8007005e067435c80150e5600441c680190cb61acc3708021084a0cac9c2817b05aa16443a7832f027204f4042820d03da17f439383150f0e18fa010c6b9005e1cac001801500ba00441d786b300fa00043b48c57000e1b8435f819d00120eb400280190cb600843a480230b264e9417496df228e041496a80cf037601143bb8acd15a61c9441f4023833a08742f2830f0b261e0c0a884b50131008635c802f0e56000c00a805d00220ebc359807d000e1b840ce8009000208743a78021016200dca5e4021a28e00bc00080070dc206740048003043a00643034011800a00240008019002a0174003865b00421acc3b594d118ae4e7c023808f0dc21b74008807500460fec5d5803302ad008e00480110032005402e80bb03390086004801500ba008c01386b300621b04890802f0ebe001c36e86e10d7e008400280090cb61ae40008749217208740ce8039007a02c4879843325a2007c08d8105013a2bc41588f2f030a3ea201ec19d217a10643c98991058100e601080090002367400c8044806f363c3c1814f0292082a018c02700420cbc01180190012001c35c800100624e14b298749066e08740ce86e1006e36747ae94bd03aa066c3c18149228e082a01bc0b1228e0b02018c019002a0642013c6b30046002400a805d00621c2c39a83750fd6096401390e080633b6cb3885e1274a00be00c8caa8047006435c81c70d661d8c03e80031955008600c80150006064200cc01500ba001c01886e3286d005600480070d7201fc37086e3002a0e8c33f9449027605f200ac007002a02a4004807f0d7200041c5867f2abe0b9c1d580070d66002403f86c10e6e1ae4010874905c6029c3f9809a802f0ffc0418170802b001c37080090ebe008c35c807f0cfe00549c2819d00b2211400b80ad0832006200bc0070d72002403f867f108a1b8c37086bf0e6e1acc3af80230e922d1c12d8001043a00549c2819d00b217244e28121023a178400b80c103b612bcb6f80cf2979005e10e878302a2024c00b89f9297a3efa011c6b9001201fc00380218e6e511433f40158d72002403f911d000d002635980530012017435f86c100f63b6c05e4009831e016400381c10d7206740049385108a0d1c863801508321b8400cc13f0059005600a8007108a1a9c0e0899d055900560388009068e431c42286b9000e4e140ce86c100b2070435380010ebe005437080ad01560064064802c80331d7c25796dd05210056000800703821d7c8c1802f0b91002600381c1006d001e004805d0e6e2134359800900ba0164047801900ea008400a8007011602946c640078012017402c86b300320084015800720790056004805d00b21acc00c80210056001c3608001002a54e41d191c101fd0056000802100121acc0a0810900ba1cdc12d8019002a001402c86b9138a035c0ad80391f590086004805d00ca32aa00cc00900460172003c6b3001201740008019000601fc00380690d7e55746c38c0a8033002402e8737109a00f4359800900ba016401580190d7e3c6c0b04019807a006401080750d66023c00086b9056a046405a953c8043002402e80590e6e1acc0158075011e0054002804100ea00040248abd01ea03c4074811f00420ae2024c0a5020203b40704041802a04cc004805d0d66023c00080050e6e016435f8c0b0166010404a80488083000408880f7014a043a01ec6b3002a002402e87370d72000403286bf006e01047b892f3181609e4aae85cb038e015c5ba8088806f000401e918304310066004805d0e6e0064359804f006e002402e87370d7e01947f980150d720004605955d0b96213402bc005056a01cc1cf808b2a720b640ad80b90451013e020800100120adc00a800500ba1cdc02c86b90056013c0eb89630dca087401981470072403c2fa8fc0807301d407c82df02b600e2027c041195501260458d8d014a54e2020c00917060172017c6bf0d820332015c001011e01d407e8f63014a04aa011c18f00fd0056004805d0e6e005400cc84d1ee10056004805d0d7e0054239955c802b0024605805c8013006400a86a700b601ec37786bf25e60ebc00485bd0bb6))) (q (ReplayFast.packedGroup 5 0x2c0400389e701de51242b7800f11ca2c3c280852310b6204c915823d00b22aacb2381590e5253f42fb82d9172a0814001872b278a10bc91d869d270a2c949948e0b050e057c74b4003964e00545808017000a03bc001800d002a016400b8035157a0b64580945f0cb651242b78aab11ca2c3c280852300121ca442d8b2529fa4f142fd8b2280131c9c2fe815f23a9001600389e6800700340048381002a00d455e801716021caca24856f01de03b4a488011100e009443183d70a460e341d184ff0a02248c0148159000a000c06889a32815002653b800d28be001c00a8035157a002459193c5164e005401a8abd002e001c580823f05b22c944f385fd01de241c313838d013d002600b865b002a021c53b823f040e25f2003c1e50002007c27e800d000e0e0c1ee801f1492002402c88e525f2003409a9448801300341c183dd003e001c524917b2892002c09a80090421002e1c183dd003e001c524801a8013019c0d0868d26b1001e00680190002007c00e84fd07060f7413283d7054e05fc00b8015076e2394011808d0016065c0cf9281004e13741088097000e008400482f500863dec7b48e95035e018a004cead0012401a013d0ff08360fb41f5806b2185008e006801d07060f5ca2481350356068407d828c803300341c1801d07ae51240a5915300da00640d58c0706d20a3200dc01f0046005400d841b006a0034007872b00c1008e1c1966a803b0e0c00e401b801a006c1c183d711ca041c3e3868d218500867c682f52005007e1c1803b003b0f74000810c8033454c5fb40178002003c01f40159c2e0032003c0072429004e06880ca8023012c037400d80021b12005c3dd00a20a0c005400988820672003c4e9033900162dd8004800717640024001800e0174004837d0022000400b800323061cac6668009000e017451a8017000600441be800d01ba00048c184190d8200540099533066e044c26d8019003604b200cc06d027604a200ac05d00120df400880c7001a005c3598a530002000c8c18f3f146a106436086b9032e023408993851372039c876827302a5004e004800700ba28d400b80030022031c00680dd0d661cac35c80f30026007c083801d0342058c05185192ca60d9c02a40138012001c02e837d0002005c0018011230628d400684190d821ae40ce8015022601b49c2812912ee0f0c0164007802e001c0d887770029001e00b8003002a002435c86d3000e00ec28d841900b206743bb86f70026030c1a38e01270a099c6b14013964a38040858b0e800f01640038017033a000c00a865b0002004c3bb8a91157a36740ff8b22802f0b9400ac01501a6) (q (ReplayFast.packedGroup 1 0x1c580872b289215bc4f380ef000a03b41939491100e218c2918501161e004c05f8af4800b0034001945f00024f1c0068017013e0e3400a8035157a) (ReplayFast.packedGroup 0 0x404b87730eea2b44006834f0002025c3b9800d0006005401a8abd002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37853 : (runProg 6 (evenMask 217) (s37853,get4 s37853 0) p37853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h72 h75 h76 h84 h100 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u55 := (R u119 Z2825 119)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7540,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5444 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6262,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3752,Z7792,Z247⟩,⟨Z1116,(R (R Z5071 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1922,Z5598,Z1922,Z1922⟩,⟨(R (R Z2717 u84 84) u100 100),Z6694,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z472,(R (R Z4167 u20 20) u84 84),Z472,Z472⟩,⟨Z1320,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1320,Z1320⟩,⟨(R u57 Z2086 57),(R Z5685 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,(R Z4527 u112 112),Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z5296 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2256,Z5828,Z2256,Z2256⟩,⟨Z3323,Z7090,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7593,(R u65 Z28 65)⟩,⟨(R Z914 u84 84),Z4981,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1763,Z5479,Z1763,Z1763⟩,⟨(R (R Z2586 u54 54) u58 58),Z6362,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3805,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z6788,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z4248,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u75 Z1377 75),(R (R Z5170 u20 20) u84 84),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5710 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6936,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z699,(R Z4595 u112 112),Z699,Z699⟩,⟨Z1585,Z5346,Z1585,Z1585⟩,⟨Z2322,Z5860,Z2322,Z2322⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7683,(R u1 Z44 1)⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1822,Z5515,Z1822,Z1822⟩,⟨(R Z2635 u55 55),Z6454,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R (R Z5111 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5634 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6840,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4376 u100 100),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1424,(R Z5201 u112 112),Z1424,Z1424⟩,⟨Z2189,(R Z5761 u112 112),Z2189,Z2189⟩,⟨(R u64 Z3088 64),Z6982,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4679,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1623,Z5371,Z1623,Z1623⟩,⟨(R u126 Z2384 126),Z6014,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,Z7409,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7750,Z141⟩,⟨Z1076,Z5047,Z1076,Z1076⟩,⟨Z1838,Z5557,Z1838,Z1838⟩,⟨Z2669,Z6558,Z2669,Z2669⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4115,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1268 121),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,(R Z5660 u100 100),Z2030,Z2030⟩,⟨(R u119 Z2910 119),Z6874,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z625,Z4456,Z625,Z625⟩,⟨Z1476,Z5244,Z1476,Z1476⟩,⟨Z2226,Z5794,Z2226,Z2226⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7058,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z787,(R (R Z4910 u20 20) u84 84),Z787,Z787⟩,⟨(R u1 Z1663 1),Z5406,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u112 112),Z6090,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3505,Z7479,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7548,(R u1 Z9 1)⟩,⟨(R Z885 u20 20),(R Z4954 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1738,(R Z5451 u100 100),Z1738,Z1738⟩,⟨(R u121 Z2544 121),Z6294,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3763,Z7803,Z270⟩,⟨Z1123,(R (R Z5077 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1928,Z5602,Z1928,Z1928⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6716,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4176 u20 20) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1337,(R (R Z5154 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R (R Z5690 u100 100) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4543,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5325,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2267 u12 12),(R Z5838 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3341,Z7132,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7607,(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4985,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R Z5489 u112 112),Z1787,Z1787⟩,⟨Z2596,Z6378,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5094 u20 20) u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨(R u126 Z2815 126),Z6798,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u75 Z532 75),Z4275,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u75 Z1386 75),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2164,(R Z5725 u112 112),Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6941,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z703,Z4616,Z703,Z703⟩,⟨Z1590,Z5350,Z1590,Z1590⟩,⟨Z2330,Z5954,Z2330,Z2330⟩,⟨Z3386,Z7312,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7707,(R u65 Z64 65)⟩,⟨Z1051,Z5021,Z1051,Z1051⟩,⟨Z1826,(R Z5524 u100 100),Z1826,Z1826⟩,⟨(R u119 Z2644 119),Z6494,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5116 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u7 Z1992 7),Z5639,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6848,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4396 u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1432 76),(R Z5215 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2200,(R Z5769 u112 112),Z2200,Z2200⟩,⟨Z3117,Z6993,Z3117,Z3117⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4688,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1635,(R Z5383 u112 112),Z1635,Z1635⟩,⟨(R Z2396 u112 112),Z6038,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3469,Z7445,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3719,Z7757,(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,(R (R Z5058 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1879,Z5575,Z1879,Z1879⟩,⟨Z2677,Z6614,Z2677,Z2677⟩⟩,⟨⟨Z440,(R (R Z4127 u20 20) u84 84),Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R (R Z5665 u100 100) u112 112),Z2047,Z2047⟩,⟨Z2917,Z6886,Z2917,Z2917⟩⟩,⟨⟨Z632,(R Z4473 u100 100),Z632,Z632⟩,⟨Z1487,(R Z5256 u100 100),Z1487,Z1487⟩,⟨(R u75 Z2234 75),(R Z5799 u112 112),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7063,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z811,(R (R Z4915 u20 20) u84 84),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),Z6118,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3521,Z7502,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z7562,(R u1 Z15 1)⟩,⟨Z899,Z4961,Z899,Z899⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z6326,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z3780,Z7823,Z292⟩,⟨Z1127,(R (R (R Z5081 u20 20) u84 84) u112 112),Z1127,Z1127⟩,⟨(R (R Z1948 u46 46) u54 54),Z5606,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6733,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4184 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1341,(R (R Z5161 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5695 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z6924,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,Z4556,Z683,Z683⟩,⟨Z1574,Z5337,Z1574,Z1574⟩,⟨(R u76 Z2278 76),(R Z5843 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,Z7154,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7639,(R u1 Z36 1)⟩,⟨Z958,(R (R Z4995 u100 100) u112 112),Z958,Z958⟩,⟨(R (R Z1813 u67 67) u100 100),Z5497,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2607,Z6394,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5098 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,(R Z5625 u112 112),Z1969,Z1969⟩,⟨(R u119 Z2852 119),Z6808,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4291,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1395,(R (R Z5181 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2173,(R Z5734 u112 112),Z2173,Z2173⟩,⟨(R u121 Z3048 121),Z6955,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R (R Z5356 u100 100) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,Z5974,Z2339,Z2339⟩,⟨Z3413,Z7357,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z7737,(R u65 Z68 65)⟩,⟨Z1058,(R Z5029 u112 112),Z1058,Z1058⟩,⟨Z1830,(R Z5529 u100 100),Z1830,Z1830⟩,⟨Z2649,Z6518,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4051 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u71 Z2012 71),Z5644,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2874 119),Z6856,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u76 Z590 76),Z4416,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1442 u84 84),Z5233,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2213 u11 11),Z5775,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3121,Z6998,Z3121,Z3121⟩⟩,⟨⟨Z761,Z4723,Z761,Z761⟩,⟨Z1646,(R Z5390 u112 112),Z1646,Z1646⟩,⟨(R Z2425 u63 63),Z6054,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3488,Z7461,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3727,Z7764,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5063 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1902,(R Z5589 u100 100),Z1902,Z1902⟩,⟨Z2693,Z6634,Z2693,Z2693⟩⟩,⟨⟨Z460,(R (R Z4140 u20 20) u84 84),Z460,Z460⟩,⟨Z1282,(R (R Z5138 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2055,(R Z5669 u100 100),Z2055,Z2055⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,(R (R Z4487 u100 100) u112 112),Z641,Z641⟩,⟨(R Z1497 u125 125),Z5273,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7070,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4919 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6138,Z2472,Z2472⟩,⟨Z3531,Z7518,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7589,(R u65 Z20 65)⟩,⟨Z910,Z4976,Z910,Z910⟩,⟨(R Z1759 u100 100),Z5471,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2576,Z6342,Z2576,Z2576⟩⟩,⟨⟨(R Z296 u72 72),Z3786,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u7 Z1135 7),(R (R Z5085 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1952,Z5611,Z1952,Z1952⟩,⟨(R Z2770 u125 125),Z6769,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z486,(R Z4228 u112 112),Z486,Z486⟩,⟨(R u75 Z1370 75),(R (R Z5166 u20 20) u84 84),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2131,(R Z5700 u100 100),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6928,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z689,Z4580,Z689,Z689⟩,⟨Z1581,Z5342,Z1581,Z1581⟩,⟨Z2310,(R Z5848 u112 112),Z2310,Z2310⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7650,(R u1 Z40 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5008,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1817 u67 67),(R Z5509 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2612,Z6430,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z331 71),Z3841,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1191,Z1191⟩,⟨Z1974,Z5629,Z1974,Z1974⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6824,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z4340,(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5187 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2185,(R Z5754 u112 112),Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z6975,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4660 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,(R Z5360 u100 100),Z1611,Z1611⟩,⟨(R Z2346 u125 125),Z5998,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z7743,Z87⟩,⟨Z1072,(R Z5038 u112 112),Z1072,Z1072⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨Z2663,Z6542,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z4072,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z5124 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5650,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u64 Z2898 64),Z6861,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z599,(R Z4441 u112 112),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5238,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u75 Z2222 75),Z5784,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u126 Z3206 126),Z7053,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4906 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1656 u128 128),(R Z5399 u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u127 Z2441 127),Z6074,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3498,Z7469,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,Z7774,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R Z5067 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1911,(R Z5593 u100 100),Z1911,Z1911⟩,⟨(R Z2713 u100 100),Z6654,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4152 u20 20) u84 84),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5143 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2080 u72 72) u112 112),(R Z5678 u100 100),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,(R Z4503 u100 100),Z649,Z649⟩,⟨(R u126 Z1533 126),(R Z5285 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2248,(R Z5819 u112 112),Z2248,Z2248⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),(R Z4930 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5437,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6154,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z7526,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7541,(R u1 Z5 1)⟩,⟨Z859,(R Z4945 u112 112),Z859,Z859⟩,⟨Z1729,(R (R Z5447 u100 100) u112 112),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6266,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z267,Z3754,Z7798,Z267⟩,⟨Z1118,(R (R Z5073 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1923,Z5599,Z1923,Z1923⟩,⟨(R (R Z2718 u84 84) u100 100),Z6702,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z473,(R (R Z4168 u20 20) u84 84),Z473,Z473⟩,⟨Z1322,(R (R Z5151 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u57 Z2089 57),(R (R Z5687 u100 100) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6899,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,(R Z4528 u112 112),Z654,Z654⟩,⟨(R u126 Z1542 126),Z5308,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2259,Z5830,Z2259,Z2259⟩,⟨Z3326,Z7091,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7594,(R u65 Z29 65)⟩,⟨Z915,Z4982,Z915,Z915⟩,⟨(R Z1764 u100 100),(R Z5481 u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2589,Z6366,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z306 7),Z3806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1959,Z5617,Z1959,Z1959⟩,⟨(R u126 Z2809 126),Z6789,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4256,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨(R u75 Z1379 75),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5713,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6937,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z700,(R Z4596 u112 112),Z700,Z700⟩,⟨(R u127 Z1586 127),Z5347,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2323,Z5864,Z2323,Z2323⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7692,(R u1 Z45 1)⟩,⟨Z1044,Z5016,Z1044,Z1044⟩,⟨Z1823,Z5517,Z1823,Z1823⟩,⟨(R Z2638 u55 55),Z6466,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5112 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u7 Z1984 7),(R Z5635 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6841,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4383,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5204,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2191,Z5764,Z2191,Z2191⟩,⟨(R u64 Z3089 64),Z6987,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4683,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u64 Z1625 64),Z5373,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2391 126),Z6018,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z7413,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3713,Z7751,(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z5051,Z1077,Z1077⟩,⟨Z1839,(R Z5568 u112 112),Z1839,Z1839⟩,⟨Z2671,Z6562,Z2671,Z2671⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4116,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1270 121),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,(R Z5661 u100 100),Z2041,Z2041⟩,⟨(R u119 Z2911 119),Z6876,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z628,Z4460,Z628,Z628⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨(R u75 Z2228 75),(R Z5796 u112 112),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7059,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4911 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1666 1),Z5408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6094,Z2459,Z2459⟩,⟨Z3506,Z7481,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7550,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4955,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,(R Z5452 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6306,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z272,Z3775,Z7808,Z272⟩,⟨Z1124,(R (R Z5078 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6721,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4179 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1338,(R (R Z5155 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u121 Z2117 121),(R (R Z5691 u100 100) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1547,Z5327,Z1547,Z1547⟩,⟨(R Z2268 u12 12),(R Z5839 u112 112),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3351,Z7135,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7613,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z4987,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z5490 u112 112),Z1788,Z1788⟩,⟨Z2598,Z6382,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z315 7),Z3827,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,Z5621,Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z6799,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u75 Z538 75),Z4279,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1387 75),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2166,Z5730,Z2166,Z2166⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6942,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z704,(R Z4623 u112 112),Z704,Z704⟩,⟨(R u127 Z1592 127),(R Z5352 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2332,Z5958,Z2332,Z2332⟩,⟨Z3388,Z7322,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7713,(R u65 Z65 65)⟩,⟨Z1053,(R Z5022 u112 112),Z1053,Z1053⟩,⟨Z1827,(R (R Z5525 u100 100) u112 112),Z1827,Z1827⟩,⟨(R u119 Z2645 119),Z6502,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5117 u20 20) u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6849,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4399,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1433,Z5216,Z1433,Z1433⟩,⟨Z2206,(R Z5770 u112 112),Z2206,Z2206⟩,⟨(R Z3118 u128 128),Z6994,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4711,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1637,Z5384,Z1637,Z1637⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨Z3470,Z7446,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3722,Z7759,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5059 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,Z5584,Z1893,Z1893⟩,⟨Z2678,Z6618,Z2678,Z2678⟩⟩,⟨⟨Z446,(R (R Z4128 u20 20) u84 84),Z446,Z446⟩,⟨(R u121 Z1277 121),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z5666 u100 100),Z2052,Z2052⟩,⟨Z2920,Z6887,Z2920,Z2920⟩⟩,⟨⟨Z635,(R Z4476 u100 100),Z635,Z635⟩,⟨Z1490,(R Z5261 u112 112),Z1490,Z1490⟩,⟨(R u75 Z2235 75),(R Z5800 u112 112),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7064,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4916 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5424 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6122,Z2463,Z2463⟩,⟨Z3524,Z7508,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7568,(R u1 Z16 1)⟩,⟨Z907,Z4962,Z907,Z907⟩,⟨Z1756,Z5465,Z1756,Z1756⟩,⟨Z2556,Z6330,Z2556,Z2556⟩⟩,⟨⟨Z293,Z3782,Z7825,Z293⟩,⟨Z1128,(R (R Z5082 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R Z1949 u46 46) u54 54),Z5608,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),Z6738,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z483,(R Z4208 u100 100),Z483,Z483⟩,⟨Z1346,(R (R Z5162 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u121 Z2125 121),(R Z5696 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6925,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z685,Z4559,Z685,Z685⟩,⟨(R Z1577 u63 63),Z5338,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u76 Z2284 76),(R Z5844 u112 112),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,Z7168,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7641,(R u1 Z37 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4997 u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5501,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2608,Z6406,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5099 u20 20) u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1971,Z5626,Z1971,Z1971⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6810,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z4307,(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1398,(R (R Z5183 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2177,(R Z5735 u112 112),Z2177,Z2177⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6957,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4651 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),(R Z5357 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2342 u125 125),Z5978,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,Z7358,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7739,(R u65 Z69 65)⟩,⟨Z1060,Z5034,Z1060,Z1060⟩,⟨Z1831,(R Z5530 u100 100),Z1831,Z1831⟩,⟨(R u119 Z2651 119),Z6522,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z387,(R (R Z4052 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5121 u20 20) u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5645,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z591 76),Z4428,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1447,(R Z5235 u100 100),Z1447,Z1447⟩,⟨Z2217,Z5777,Z2217,Z2217⟩,⟨(R Z3123 u128 128),Z6999,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z773,Z4724,Z773,Z773⟩,⟨Z1649,Z5395,Z1649,Z1649⟩,⟨(R Z2426 u63 63),Z6058,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,Z7766,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5064 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1903,(R Z5590 u100 100),Z1903,Z1903⟩,⟨Z2694,Z6638,Z2694,Z2694⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,(R (R Z5140 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2059,(R Z5670 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2940 57),Z6891,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,(R (R Z4488 u100 100) u112 112),Z644,Z644⟩,⟨(R Z1498 u125 125),Z5275,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2244,Z5814,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7072,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4924,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5434,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2473 64),Z6142,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3533,Z7520,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7590,(R u65 Z21 65)⟩,⟨(R Z911 u84 84),Z4977,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1760 u100 100),(R Z5474 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6350,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u72 72),Z3789,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u7 Z1137 7),(R (R Z5086 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1953,Z5612,Z1953,Z1953⟩,⟨(R u126 Z2800 126),Z6783,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z491,Z4239,Z491,Z491⟩,⟨Z1372,(R (R Z5167 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2136,(R Z5702 u100 100),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6932,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z692,Z4583,Z692,Z692⟩,⟨Z1582,Z5343,Z1582,Z1582⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5850 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7662,(R u1 Z41 1)⟩,⟨(R Z969 u67 67),Z5012,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨Z2613,Z6434,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5106 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1975,Z5630,Z1975,Z1975⟩,⟨(R u119 Z2857 119),Z6831,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4344 u112 112),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5188 u20 20) u84 84),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2186,Z5755,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z6976,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4664 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1612,(R Z5361 u100 100),Z1612,Z1612⟩,⟨(R Z2347 u125 125),Z6002,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z7384,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,Z7746,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R Z5039 u112 112),Z1073,Z1073⟩,⟨Z1835,Z5549,Z1835,Z1835⟩,⟨Z2666,Z6546,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),(R Z4076 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R (R Z5125 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R Z5653 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2901 u54 54) u55 55),Z6864,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨Z609,(R Z4444 u112 112),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5240 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2223,Z5786,Z2223,Z2223⟩,⟨(R u126 Z3207 126),Z7054,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4907 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1657 u128 128),(R Z5400 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u127 Z2443 127),Z6078,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3500,Z7470,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,Z7777,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R Z5068 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1919,(R Z5594 u100 100),Z1919,Z1919⟩,⟨(R Z2714 u84 84),Z6674,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4156 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5145 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5680 u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,(R Z4504 u100 100),Z650,Z650⟩,⟨(R u126 Z1535 126),Z5290,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2250,(R Z5820 u112 112),Z2250,Z2250⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z851 65),Z4933,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6162,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7528,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,Z7542,(R u1 Z6 1)⟩,⟨Z864,Z4950,Z864,Z864⟩,⟨Z1734,(R Z5448 u100 100),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6274,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3756,Z7799,Z268⟩,⟨Z1119,(R (R Z5075 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1924,Z5600,Z1924,Z1924⟩,⟨Z2719,Z6713,Z2719,Z2719⟩⟩,⟨⟨Z476,(R (R Z4171 u20 20) u84 84),Z476,Z476⟩,⟨Z1328,(R (R Z5152 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R (R Z5688 u100 100) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6917,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2264 u12 12),Z5833,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7595,(R u65 Z30 65)⟩,⟨(R Z916 u84 84),Z4983,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨Z2590,Z6370,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1960,(R Z5618 u112 112),Z1960,Z1960⟩,⟨(R u126 Z2812 126),Z6791,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z4264,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u75 Z1381 75),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5715,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6938,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z701,Z4604,Z701,Z701⟩,⟨(R u127 Z1588 127),Z5348,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2325,Z5866,Z2325,Z2325⟩,⟨Z3384,Z7302,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,Z7695,(R u65 Z62 65)⟩,⟨Z1046,Z5017,Z1046,Z1046⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨(R u119 Z2640 119),Z6474,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R (R Z5113 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u7 Z1986 7),(R Z5636 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2863 119),Z6843,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u76 Z584 76),Z4387,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,Z5206,Z1427,Z1427⟩,⟨Z2194,Z5766,Z2194,Z2194⟩,⟨(R u64 Z3090 64),Z6988,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4684,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,(R Z5375 u112 112),Z1633,Z1633⟩,⟨(R u126 Z2393 126),Z6022,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z7416,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3715,Z7752,(R Z163 u12 12)⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨Z1844,(R Z5569 u112 112),Z1844,Z1844⟩,⟨Z2672,Z6602,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4123 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R Z5663 u100 100),Z2042,Z2042⟩,⟨(R u119 Z2914 119),Z6879,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z629,Z4464,Z629,Z629⟩,⟨Z1484,(R (R Z5251 u100 100) u112 112),Z1484,Z1484⟩,⟨(R u75 Z2230 75),(R Z5797 u112 112),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7060,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4912 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1672 1),Z5413,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2460 64),Z6110,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3517,Z7484,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7557,(R u1 Z13 1)⟩,⟨Z895,Z4956,Z895,Z895⟩,⟨Z1744,(R Z5457 u112 112),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6310,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3776,Z7810,Z290⟩,⟨Z1125,(R (R Z5079 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1937,Z5604,Z1937,Z1937⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6726,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4180 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1339,(R (R Z5157 u20 20) u84 84),Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R Z5693 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6922,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨Z1553,(R Z5333 u112 112),Z1553,Z1553⟩,⟨Z2271,(R Z5840 u112 112),Z2271,Z2271⟩,⟨Z3352,Z7147,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3641,Z7628,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z942 u20 20),Z4989,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1789,(R Z5491 u112 112),Z1789,Z1789⟩,⟨Z2599,Z6386,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,Z5622,Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z6801,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4283,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1389,(R (R Z5178 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2167,(R Z5732 u112 112),Z2167,Z2167⟩,⟨(R u121 Z3046 121),Z6949,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R Z4624 u112 112),Z705,Z705⟩,⟨(R u127 Z1594 127),(R Z5353 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2334,Z5966,Z2334,Z2334⟩,⟨Z3390,Z7341,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,Z7728,(R u65 Z66 65)⟩,⟨Z1054,Z5025,Z1054,Z1054⟩,⟨Z1828,(R Z5526 u100 100),Z1828,Z1828⟩,⟨(R u119 Z2646 119),Z6506,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5118 u20 20) u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2007 71),Z5641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6851,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4408,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1436 76),Z5220,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2210,(R Z5771 u112 112),Z2210,Z2210⟩,⟨(R Z3119 u128 128),Z6995,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z5387,Z1640,Z1640⟩,⟨Z2402,Z6046,Z2402,Z2402⟩,⟨Z3471,Z7448,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z3725,Z7760,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5060 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1897,(R Z5587 u100 100),Z1897,Z1897⟩,⟨Z2680,Z6622,Z2680,Z2680⟩⟩,⟨⟨Z457,(R (R Z4136 u20 20) u84 84),Z457,Z457⟩,⟨(R u121 Z1279 121),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z5667 u100 100),Z2053,Z2053⟩,⟨Z2923,Z6888,Z2923,Z2923⟩⟩,⟨⟨Z637,(R Z4483 u100 100),Z637,Z637⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7068,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4917 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),Z6130,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3527,Z7510,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7578,(R u1 Z17 1)⟩,⟨Z908,Z4966,Z908,Z908⟩,⟨Z1757,(R Z5466 u112 112),Z1757,Z1757⟩,⟨Z2560,Z6334,Z2560,Z2560⟩⟩,⟨⟨(R Z294 u72 72),Z3783,Z7828,(R Z294 u72 72)⟩,⟨Z1129,(R (R Z5083 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z1950 u46 46) u54 54),Z5609,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2758 119),Z6743,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z484,Z4211,Z484,Z484⟩,⟨(R Z1364 u11 11),(R (R Z5163 u20 20) u84 84),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u121 Z2126 121),(R Z5698 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6926,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z686,(R Z4564 u112 112),Z686,Z686⟩,⟨(R Z1578 u63 63),(R Z5340 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5845 u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3359,Z7293,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7647,(R u1 Z38 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4999 u100 100),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5504,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2610,Z6410,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z326 71),Z3839,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5100 u20 20) u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1972,Z5627,Z1972,Z1972⟩,⟨(R u119 Z2854 119),Z6811,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),Z4308,(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1401,(R (R Z5184 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2180,(R Z5736 u112 112),Z2180,Z2180⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6961,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4652 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5358 u100 100),Z1600,Z1600⟩,⟨(R Z2344 u125 125),Z5986,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3417,Z7360,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7741,(R u65 Z70 65)⟩,⟨Z1067,(R Z5036 u112 112),Z1067,Z1067⟩,⟨Z1832,Z5540,Z1832,Z1832⟩,⟨(R u119 Z2656 119),Z6526,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5122 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5647,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2895 64),Z6858,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4432,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1458,Z5236,Z1458,Z1458⟩,⟨(R u75 Z2219 75),Z5779,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u126 Z3204 126),Z7022,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z774,(R (R Z4904 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1654 u128 128),(R Z5397 u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2438,Z6062,Z2438,Z2438⟩,⟨Z3493,Z7464,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5065 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1905,(R (R Z5591 u100 100) u112 112),Z1905,Z1905⟩,⟨Z2697,Z6642,Z2697,Z2697⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4147 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1302,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1302,Z1302⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R Z5673 u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z646,(R Z4499 u100 100),Z646,Z646⟩,⟨(R Z1499 u125 125),(R Z5278 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,(R Z5817 u112 112),Z2245,Z2245⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7073,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4926,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6146,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,Z7524,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,Z7591,(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R Z4979 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1761 u100 100),Z5475,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6354,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z3792,Z298,Z298⟩,⟨(R u7 Z1141 7),(R (R Z5088 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,Z5613,Z1954,Z1954⟩,⟨(R u126 Z2803 126),Z6785,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z4243,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R u75 Z1373 75),(R (R Z5168 u20 20) u84 84),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2138,(R Z5703 u100 100),Z2138,Z2138⟩,⟨Z3018,Z6933,Z3018,Z3018⟩⟩,⟨⟨Z693,Z4584,Z693,Z693⟩,⟨(R u127 Z1583 127),Z5344,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7668,(R u1 Z42 1)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨Z1820,Z5512,Z1820,Z1820⟩,⟨Z2623,Z6442,Z2623,Z2623⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z3858,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R Z1203 u20 20),(R (R (R Z5108 u20 20) u84 84) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1976,(R Z5632 u112 112),Z1976,Z1976⟩,⟨(R u119 Z2858 119),Z6832,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),Z4364,(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1421,(R (R Z5190 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2187,Z5758,Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z6978,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4667 u112 112),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1614,(R Z5366 u112 112),Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z6006,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7393,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,Z7748,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R Z5040 u112 112),Z1074,Z1074⟩,⟨Z1836,Z5551,Z1836,Z1836⟩,⟨Z2667,Z6550,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),Z4091,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5656 u100 100) u112 112),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2905 119),Z6865,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z620,Z4448,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5241,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u75 Z2224 75),(R Z5789 u112 112),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u126 Z3208 126),Z7055,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4908 u20 20) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1658 u128 128),(R Z5401 u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u127 Z2444 127),Z6082,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3501,Z7472,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,Z7780,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5069 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1920,(R Z5595 u100 100),Z1920,Z1920⟩,⟨(R (R Z2715 u84 84) u100 100),Z6682,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4163 u20 20) u84 84) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5146 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R Z5681 u100 100),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z651,(R Z4508 u100 100),Z651,Z651⟩,⟨(R u126 Z1536 126),(R Z5294 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2253,(R Z5821 u112 112),Z2253,Z2253⟩,⟨Z3319,Z7078,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5440,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6234,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7529,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,Z7547,(R u1 Z7 1)⟩,⟨Z882,Z4953,Z882,Z882⟩,⟨Z1735,(R Z5449 u100 100),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6278,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3757,Z7801,Z269⟩,⟨Z1121,(R (R (R Z5076 u20 20) u84 84) u100 100),Z1121,Z1121⟩,⟨Z1925,(R Z5601 u112 112),Z1925,Z1925⟩,⟨Z2738,Z6715,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4172 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1336,(R (R Z5153 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R (R Z5689 u100 100) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4539,Z663,Z663⟩,⟨(R u126 Z1545 126),(R Z5320 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2266 u12 12),Z5835,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7605,(R u65 Z31 65)⟩,⟨Z917,(R Z4984 u112 112),Z917,Z917⟩,⟨Z1773,(R Z5488 u112 112),Z1773,Z1773⟩,⟨Z2592,Z6374,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z312 7),Z3809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R (R Z5093 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨(R u126 Z2813 126),Z6796,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4267 u100 100),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u75 Z1384 75),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5718 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z702,Z4615,Z702,Z702⟩,⟨(R u127 Z1589 127),Z5349,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2326,Z5869,Z2326,Z2326⟩,⟨Z3385,Z7303,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7705,(R u65 Z63 65)⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨Z1825,(R Z5522 u100 100),Z1825,Z1825⟩,⟨Z2642,Z6478,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z339 7),Z3864,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1217,Z1217⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2864 119),Z6846,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u76 Z585 76),Z4391,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z5213,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2197,(R Z5768 u112 112),Z2197,Z2197⟩,⟨(R Z3095 u58 58),Z6990,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z746 71),Z4687,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z5380,Z1634,Z1634⟩,⟨(R u126 Z2394 126),Z6030,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,Z7437,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,Z7754,(R Z164 u20 20)⟩,⟨Z1082,(R (R Z5057 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1871,(R Z5570 u112 112),Z1871,Z1871⟩,⟨Z2674,Z6610,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4124 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z5664 u100 100),Z2044,Z2044⟩,⟨Z2916,Z6885,Z2916,Z2916⟩⟩,⟨⟨Z631,(R Z4472 u100 100),Z631,Z631⟩,⟨Z1485,(R Z5255 u100 100),Z1485,Z1485⟩,⟨(R u75 Z2233 75),(R Z5798 u112 112),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u127 Z3256 127),Z7061,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R (R Z4914 u20 20) u84 84) u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u65 Z1689 65),Z5415,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6114,Z2461,Z2461⟩,⟨Z3519,Z7491,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7559,(R u1 Z14 1)⟩,⟨Z897,(R Z4959 u112 112),Z897,Z897⟩,⟨Z1746,Z5458,Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6318,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z3778,Z7813,Z291⟩,⟨Z1126,(R (R Z5080 u20 20) u84 84),Z1126,Z1126⟩,⟨(R (R Z1945 u46 46) u54 54),Z5605,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6732,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4183 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1340,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1340,Z1340⟩,⟨(R u121 Z2121 121),(R Z5694 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z682,Z4555,Z682,Z682⟩,⟨Z1554,Z5335,Z1554,Z1554⟩,⟨(R u76 Z2272 76),(R Z5841 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3353,Z7150,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7633,Z35⟩,⟨Z954,(R Z4992 u100 100),Z954,Z954⟩,⟨Z1791,(R Z5492 u112 112),Z1791,Z1791⟩,⟨Z2602,Z6390,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5097 u20 20) u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨Z2821,Z6802,Z2821,Z2821⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4288 u112 112),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1394,(R (R Z5180 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2171,(R Z5733 u112 112),Z2171,Z2171⟩,⟨(R u121 Z3047 121),Z6951,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4627,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),(R Z5354 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2336,Z5970,Z2336,Z2336⟩,⟨Z3412,Z7355,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7736,(R u65 Z67 65)⟩,⟨Z1056,Z5027,Z1056,Z1056⟩,⟨Z1829,(R Z5527 u100 100),Z1829,Z1829⟩,⟨Z2647,Z6514,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u72 72),(R (R Z5119 u20 20) u84 84),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u71 Z2010 71),Z5643,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6854,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4415,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),Z5222,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2212 u11 11),(R Z5772 u112 112),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3120 u128 128),Z6996,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨Z1643,Z5388,Z1643,Z1643⟩,⟨Z2423,Z6050,Z2423,Z2423⟩,⟨Z3472,Z7451,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z194,Z3726,Z7761,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,(R Z5588 u100 100),Z1899,Z1899⟩,⟨Z2683,Z6630,Z2683,Z2683⟩⟩,⟨⟨Z459,(R (R Z4139 u20 20) u84 84),Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,(R Z5668 u100 100),Z2054,Z2054⟩,⟨(R Z2930 u128 128),Z6889,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z638,(R Z4484 u100 100),Z638,Z638⟩,⟨(R Z1496 u125 125),(R Z5270 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7069,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4918 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5432,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z6134,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3530,Z7512,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7588,(R u1 Z18 1)⟩,⟨Z909,(R Z4972 u112 112),Z909,Z909⟩,⟨Z1758,Z5469,Z1758,Z1758⟩,⟨Z2563,Z6338,Z2563,Z2563⟩⟩,⟨⟨(R Z295 u72 72),Z3784,Z7844,(R Z295 u72 72)⟩,⟨(R u7 Z1132 7),(R (R Z5084 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z5610 u112 112),Z1951,Z1951⟩,⟨(R u119 Z2761 119),Z6764,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z485,(R Z4227 u112 112),Z485,Z485⟩,⟨(R Z1365 u11 11),(R (R (R Z5165 u20 20) u84 84) u112 112),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R u121 Z2128 121),(R Z5699 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6927,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z687,Z4568,Z687,Z687⟩,⟨Z1580,Z5341,Z1580,Z1580⟩,⟨Z2295,(R Z5847 u112 112),Z2295,Z2295⟩,⟨Z3372,Z7294,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7648,(R u1 Z39 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5000 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5506,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5102 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1973,Z5628,Z1973,Z1973⟩,⟨(R u119 Z2855 119),Z6813,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z4320,(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1407,(R (R Z5185 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2183,Z5750,Z2183,Z2183⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6972,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4659 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5359 u100 100),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z5990,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,Z7375,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,Z7742,(R u65 Z71 65)⟩,⟨Z1070,(R Z5037 u112 112),Z1070,Z1070⟩,⟨Z1833,(R Z5544 u112 112),Z1833,Z1833⟩,⟨(R u119 Z2658 119),Z6538,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4064,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1239 57),(R (R Z5123 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5648,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6859,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z598 76),Z4440,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1461,Z5237,Z1461,Z1461⟩,⟨Z2220,Z5781,Z2220,Z2220⟩,⟨(R u126 Z3205 126),Z7032,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4905 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1655 u128 128),(R Z5398 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u127 Z2439 127),Z6070,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3495,Z7466,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,Z7771,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5066 u20 20) u84 84) u112 112),Z1108,Z1108⟩,⟨Z1908,(R Z5592 u100 100),Z1908,Z1908⟩,⟨Z2703,Z6646,Z2703,Z2703⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4151 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5142 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z5677 u100 100),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R Z4500 u100 100),Z647,Z647⟩,⟨(R u126 Z1530 126),Z5283,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2247,(R Z5818 u112 112),Z2247,Z2247⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7074,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4927,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5436 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6150,Z2507,Z2507⟩,⟨Z3545,Z7525,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,Z7592,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4980,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1762 u100 100),Z5476,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6358,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1955,Z5614,Z1955,Z1955⟩,⟨(R u126 Z2806 126),Z6786,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z4247,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R u75 Z1375 75),(R (R Z5169 u20 20) u84 84),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2151,(R Z5705 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6934,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z696,Z4591,Z696,Z696⟩,⟨Z1584,(R Z5345 u112 112),Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),Z5858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z7299,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,Z7674,(R u1 Z43 1)⟩,⟨Z1032,(R Z5014 u112 112),Z1032,Z1032⟩,⟨Z1821,(R Z5514 u112 112),Z1821,Z1821⟩,⟨(R Z2634 u55 55),Z6450,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R (R Z5109 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,(R Z5633 u112 112),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6834,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4375 u100 100),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u76 Z1423 76),Z5195,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2188,Z5759,Z2188,Z2188⟩,⟨Z3071,Z6980,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z739 71),(R Z4668 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),Z5369,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2382 126),Z6010,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7401,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,Z7749,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z5043,Z1075,Z1075⟩,⟨Z1837,(R Z5552 u112 112),Z1837,Z1837⟩,⟨Z2668,Z6554,Z2668,Z2668⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4096 u112 112),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1265 121),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5658 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2908 119),Z6867,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z621,Z4452,Z621,Z621⟩,⟨Z1475,Z5243,Z1475,Z1475⟩,⟨(R u75 Z2225 75),Z5792,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u126 Z3209 126),Z7056,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1659,Z5404,Z1659,Z1659⟩,⟨(R u127 Z2446 127),Z6086,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,Z7783,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R Z5070 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1921,(R Z5596 u100 100),Z1921,Z1921⟩,⟨(R (R Z2716 u84 84) u100 100),Z6690,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4164 u20 20) u84 84) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1319,(R (R Z5148 u20 20) u84 84),Z1319,Z1319⟩,⟨Z2083,(R Z5684 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6897,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,Z4523,Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5295 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,⟨Z3321,Z7087,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z854 65),Z4939,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨(R u57 Z2522 57),Z6238,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,Z7539,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37853 ok37853)
