import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s17731 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (node (lf 101166882259080) (lf 8191246156226359771144) (lf 101166882259080) (lf 101166882259080)) (lf 119311307530389) (lf 3195157)) (node (node (lf 6346382602072256233604) (lf 12080300084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 891797393312579610) (lf 101716973740181) (lf 101716973740181)) (lf 69825364451415) (lf 3457393)) (node (node (lf 6641530511650192507012) (lf 9150539929242110165056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115691372719) (lf 936857581124190278) (lf 106115691372719) (lf 106115691372719)) (lf 66527500755045) (lf 98965375107124)) (node (node (lf 2214846487) (lf 134704133898320) (lf 2214846487) (lf 2214846487)) (lf 14698537163) (lf 1859763) (lf 94568200896536))) (node (node (node (lf 1597587) (lf 9371756731943835041836) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 765688909446594572) (lf 130304007577741) (lf 130304007577741)) (lf 1777753) (lf 3359031)) (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 999903577189629984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690018337) (lf 3416479)) (node (node (lf 819742003801809030) (lf 125358553464916) (lf 819742003801809030) (lf 819742003801809030)) (lf 12953567408) (lf 1941709) (lf 1116992772475125814)) (node (node (lf 53330676293657) (lf 5682272789415183171592) (lf 53330676293657) (lf 53330676293657)) (lf 8117504253868195217548) (lf 7986667575) (lf 136349643374616))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 891794094777696276) (lf 11745452199) (lf 11745452199)) (lf 123159866671256) (lf 3391821)) (node (node (lf 1812111379) (lf 105558888153146) (lf 1812111379) (lf 1812111379)) (node (lf 106115288703129) (lf 8191327237512327004198) (lf 106115288703129) (lf 106115288703129)) (lf 15369789635) (lf 954846693215076376)) (node (node (lf 972878684850667668) (lf 125359358771296) (lf 972878684850667668) (lf 972878684850667668)) (lf 55530505150469) (lf 140203907735783) (lf 1035933476740448320)) (node (node (lf 99517413499043) (lf 7231817306008113594376) (lf 99517413499043) (lf 99517413499043)) (lf 16040714443) (lf 136905573990584) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 1008905279020417076) (lf 106507) (lf 106507)) (node (lf 16174817457) (lf 972859988789952534) (lf 16174817457) (lf 16174817457)) (lf 990912328639266970) (lf 3318163)) (node (node (lf 46732801187861) (lf 1026943867054456890) (lf 46732801187861) (lf 46732801187861)) (node (lf 532539) (lf 7969885257028256448574) (lf 532539) (lf 532539)) (lf 9003074083391570215076) (lf 1116978478555529244)) (node (node (lf 18143888236557) (lf 9150593983432754987092) (lf 18143888236557) (lf 18143888236557)) (lf 12027736546106338197510) (lf 132507124990128) (lf 17046757502)) (node (node (lf 15503646887) (lf 7010528434717234380808) (lf 15503646887) (lf 15503646887)) (lf 1080987069898670224) (lf 140203706269886) (lf 1008892084880883740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954881531346681884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 666609712812425228) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 119311307415701) (lf 3277083)) (node (node (lf 1187979) (lf 126455917625396) (lf 1187979) (lf 1187979)) (node (lf 1098979476296319124) (lf 8191210137324945391642) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 140202833862875) (lf 3424627)) (node (node (lf 7822230220957683957892) (lf 116561923440716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200686117023) (lf 972891875701358672) (lf 140200686117023) (lf 140200686117023)) (lf 16040960203) (lf 98965375336500)) (node (node (lf 4228112407) (lf 6124949611188743929864) (lf 4228112407) (lf 4228112407)) (lf 44535388921925) (lf 2007269) (lf 1116976278525132824))) (node (node (node (lf 872488965) (lf 954857684640153644) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 7969849200743446724620) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526963769431) (lf 3350935)) (node (node (lf 2214731789) (lf 119858981978166) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 999917870841004064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457315872) (lf 3441023)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 13356277955) (lf 16175177901) (lf 1138746)) (node (node (lf 11208532131) (lf 828744803935240200) (lf 11208532131) (lf 11208532131)) (lf 8707854109071898083468) (lf 17114783975) (lf 1116976278525362200))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 972878684514615316) (lf 16040452263) (lf 16040452263)) (lf 1117015867454554264) (lf 3424597)) (node (node (lf 12013707411) (lf 1080969471201902650) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 936842187961401386) (lf 136901614280857) (lf 136901614280857)) (lf 15504007331) (lf 1035911486507892760)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 125908377182403) (lf 140203907735727) (lf 13691347020)) (node (node (lf 15369347237) (lf 891787497707929608) (lf 15369347237) (lf 15369347237)) (lf 1712209) (lf 16376496348) (lf 9150359765465805717532))) (node (node (node (lf 1155211) (lf 105565196386356) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8191102048734865047574) (lf 1466419) (lf 1466419)) (lf 14832853197) (lf 3490145)) (node (node (lf 99516339626131) (lf 1117024657037197370) (lf 99516339626131) (lf 99516339626131)) (node (lf 532533) (lf 936853183077679166) (lf 532533) (lf 532533)) (lf 57731273252903) (lf 94567328596012)) (node (node (lf 18143888187405) (lf 1080989262411497558) (lf 18143888187405) (lf 18143888187405)) (lf 126457193447558) (lf 974947) (lf 123154362794070)) (node (node (lf 11208532105) (lf 7453277314084833198088) (lf 11208532105) (lf 11208532105)) (lf 6107603027) (lf 3482023) (lf 864776896133988380)))) (node (node (node (node (lf 1335429) (lf 9150666010240467468316) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7305604284502109274124) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834291348) (lf 3227941)) (node (node (lf 1695889) (lf 8486457135990288580660) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 8781559990880253329434) (lf 34638307581975) (lf 34638307581975)) (lf 140202699612367) (lf 3408249)) (node (node (lf 84023517438318590189256710) (lf 125358016593996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1144019871287591070) (lf 16040681643) (lf 1080962875944468532)) (node (node (lf 12819095707) (lf 7453115184498247565320) (lf 12819095707) (lf 12819095707)) (lf 1495239061920055308) (lf 8523817079) (lf 9371810764144247308312))) (node (node (node (lf 9463472261) (lf 1116987273641410604) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 828744804740546580) (lf 4228243499) (lf 4228243499)) (lf 53332287332377) (lf 3211591)) (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (node (lf 101717107974297) (lf 792723701350400036) (lf 101717107974297) (lf 101717107974297)) (lf 123709958095064) (lf 810731504870522904)) (node (node (lf 48929945346057) (lf 16643981398) (lf 48929945346057) (lf 48929945346057)) (lf 13624729795) (lf 1957999) (lf 131950724382778)) (node (node (lf 11476983971) (lf 7453160220494521352200) (lf 11476983971) (lf 11476983971)) (lf 6375989323) (lf 1693419988264484952) (lf 8855464059666025971736))) (node (node (node (lf 1368199) (lf 100067638165556) (lf 1368199) (lf 1368199)) (node (lf 12953460911) (lf 7010456384819777716246) (lf 12953460911) (lf 12953460911)) (lf 1558297154224275482) (lf 3408215)) (node (node (lf 14161207443) (lf 704570) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 972881985465417790) (lf 16711622809) (lf 16711622809)) (lf 55531981545509) (lf 1143997877564981272)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 125908377182341) (lf 17114718383) (lf 14630871130)) (node (node (lf 99517413499013) (lf 7010501413119470108680) (lf 99517413499013) (lf 99517413499013)) (lf 132506252353743) (lf 1720444884563509310) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 8043645206227906461748) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7969849206241004863510) (lf 12148170915) (lf 12148170915)) (lf 15101304989) (lf 3457381)) (node (node (lf 117108525703317) (lf 119859653066816) (lf 117108525703317) (lf 117108525703317)) (node (lf 434205) (lf 891820485338775620) (lf 434205) (lf 434205)) (lf 108203214782563847118798886) (lf 94567328825388)) (node (node (lf 121506572230797) (lf 8855464099248444571744) (lf 121506572230797) (lf 121506572230797)) (lf 50033081294923) (lf 1666396739890462770) (lf 139647037456470)) (node (node (lf 11879620745) (lf 7231979435594699227144) (lf 11879620745) (lf 11879620745)) (lf 14295916691) (lf 3178761) (lf 116558702215196)))) (node (node (node (node (lf 1204363) (lf 7822230229749414133804) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 909804095509102604) (lf 97318390292645) (lf 97318390292645)) (lf 103367511432038939215151174) (lf 3244331)) (node (node (lf 1302663) (lf 8855464075059188760628) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 118759604551712) (lf 101717107859607) (lf 101717107859607)) (lf 1144037465621381278) (lf 3506553)) (node (node (lf 100615985488019) (lf 139651667968076) (lf 100615985488019) (lf 100615985488019)) (lf 35738356162593) (lf 129757540335786) (lf 864791193341919286)) (node (node (lf 14966841503) (lf 828743704423596040) (lf 14966841503) (lf 14966841503)) (lf 114912724033677) (lf 8523800679) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 7305604288900155785236) (lf 11879702699) (lf 11879702699)) (lf 123709622493337) (lf 3195211)) (node (node (lf 11879456905) (lf 9150666024534118629430) (lf 11879456905) (lf 11879456905)) (node (lf 12416639129) (lf 999900283486847014) (lf 12416639129) (lf 12416639129)) (lf 1859683) (lf 83572212318232)) (node (node (lf 119307280507029) (lf 126458467762266) (lf 119307280507029) (lf 119307280507029)) (lf 15235375299) (lf 16175194343) (lf 12886040640)) (node (node (lf 1351717) (lf 6125012661583527231496) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 136905775325369) (lf 6641602571436743295004))) (node (node (node (lf 1188959098322862084) (lf 918833285130829876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686289) (lf 855766396733489174) (lf 11879686289) (lf 11879686289)) (lf 122610245001371) (lf 3391835)) (node (node (lf 1220629) (lf 15435874362) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 999917876880851032) (lf 34638576115739) (lf 34638576115739)) (lf 1603338648727093284) (lf 864776899690758172)) (node (node (lf 981870491076804746) (lf 139654083887216) (lf 981870491076804746) (lf 981870491076804746)) (lf 1026937276495052932) (lf 1657386792259289136) (lf 15436177510)) (node (node (lf 1368103) (lf 7010510420318724866056) (lf 1368103) (lf 1368103)) (lf 132506252353681) (lf 140203773386943) (lf 864776894657544220))) (node (node (node (lf 81000833945388945089052676) (lf 8855301945472603127860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 819754100241744018) (lf 7969930271034297679894) (lf 819754100241744018) (lf 819754100241744018)) (lf 1826911) (lf 3285391)) (node (node (lf 99516339626117) (lf 131954281152576) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956091) (lf 8191327254005001420868) (lf 69823350956091) (lf 69823350956091)) (lf 1108012517094375590) (lf 1035922481624170540)) (node (node (lf 120956816408716) (lf 134702925938750) (lf 120956816408716) (lf 120956816408716)) (lf 120410416455883) (lf 2023651) (lf 1144050654123114616)) (node (node (lf 101166882275492) (lf 7305793433487435923464) (lf 101166882275492) (lf 101166882275492)) (lf 1531272257522516036) (lf 3162383) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 9150539909450900865052) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 8191264170624869285896) (lf 1400875) (lf 1400875)) (lf 117112149942421) (lf 3277079)) (node (node (lf 7526974222789667537028) (lf 119858847760436) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 972862187813208090) (lf 99517816152213) (lf 99517816152213)) (lf 105785658228184424395685918) (lf 3482023)) (node (node (lf 7822122132367603810436) (lf 9371954901322555981888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115691372703) (lf 972886378143219782) (lf 106115691372703) (lf 106115691372703)) (lf 66528037642343) (lf 12080701492)) (node (node (lf 2080595991) (lf 134705073422430) (lf 2080595991) (lf 2080595991)) (lf 14698504387) (lf 1728691) (lf 98966247473176))) (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 7010555458514021908492) (lf 130303739076749) (lf 130303739076749)) (lf 53332287348821) (lf 3424567)) (node (node (lf 1695919) (lf 112162400469046) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 972885277557686304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3359103)) (node (node (lf 819742003734659206) (lf 126458065109076) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953518256) (lf 1941677) (lf 1144014370239397942)) (node (node (lf 87045020344130017658339344) (lf 675614713043927048) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8707800064226900869260) (lf 17114800375) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 909808493555613716) (lf 12819226795) (lf 12819226795)) (lf 1117015867454554264) (lf 3457357)) (node (node (lf 1812127763) (lf 981890277923356730) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184565) (lf 792726999885283370) (lf 136902151184565) (lf 136902151184565)) (lf 15369789603) (lf 83571944112152)) (node (node (lf 972878684850667656) (lf 126458870415456) (lf 972878684850667656) (lf 972878684850667656)) (lf 11953868503918561476612) (lf 132507192058063) (lf 1116998270033264704)) (node (node (lf 125905692565667) (lf 7453178234893030866952) (lf 125905692565667) (lf 125905692565667)) (lf 14966972615) (lf 2007277) (lf 774704903586414620))) (node (node (node (lf 221195) (lf 1026919677798334516) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 999881586956828694) (lf 16174686353) (lf 16174686353)) (lf 999919527894007962) (lf 3342687)) (node (node (lf 83417800140907063963435012) (lf 1080989262411497530) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483381) (lf 7969903271426765963326) (lf 483381) (lf 483381)) (lf 1099008066820014244) (lf 810742500255236140)) (node (node (lf 2214830107) (lf 8486529211176512684116) (lf 2214830107) (lf 2214830107)) (lf 98531217821735768159698950) (lf 1085498367919390896) (lf 17046790270)) (node (node (lf 8486322024707295297670) (lf 7231889363602151653384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1080987069898653840) (lf 3187075) (lf 1116978477548388380)))) (node (node (node (node (lf 1106053) (lf 8855464061865049227292) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 7305577262904345001996) (lf 11745468587) (lf 11745468587)) (lf 9003002018649834406084) (lf 3211553)) (node (node (lf 1187975) (lf 131953475846196) (lf 1187975) (lf 1187975)) (node (lf 9002839869819446395028) (lf 8781505947684724785178) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123710025195679) (lf 3506547)) (node (node (lf 7822230220957885309060) (lf 13690912844) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864796144030826654) (lf 1071971067906293840) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040960171) (lf 981883683873701940)) (node (node (lf 6375596055) (lf 6272523563778688778248) (lf 6375596055) (lf 6375596055)) (lf 44535388921869) (lf 2007253) (lf 105563317338136))) (node (node (node (lf 2483101701) (lf 94563771826220) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 936825695286984716) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348761) (lf 3547567)) (node (node (lf 3288473613) (lf 123157516910646) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 118754235842592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025179345) (lf 3506559)) (node (node (lf 48929945346069) (lf 14630469718) (lf 48929945346069) (lf 48929945346069)) (lf 13624713411) (lf 15906676941) (lf 119855827861562)) (node (node (lf 11476967587) (lf 7010438362724686807048) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 17114783927) (lf 9150593950447406153752))) (node (node (node (lf 581639) (lf 8265096202707324796972) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 936830093333495828) (lf 16040583343) (lf 16040583343)) (lf 52232909840411) (lf 3473749)) (node (node (lf 14161191059) (lf 1144019866924613690) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 8191327243009885143088) (lf 12953526425) (lf 12953526425)) (lf 1859779) (lf 1080947482781679640)) (node (node (lf 85231410240267290920763402) (lf 126459138850916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 125908377247941) (lf 17114718439) (lf 14228185172)) (node (node (lf 12148056197) (lf 972852292208558088) (lf 12148056197) (lf 12148056197)) (lf 62128917192781) (lf 2089087) (lf 9371720694350722990108))) (node (node (node (lf 1269899) (lf 7527136372163099492404) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 855785094336987158) (lf 3691421747) (lf 3691421747)) (lf 14832853149) (lf 3514795)) (node (node (lf 117108525670547) (lf 112163071557696) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 8191327250706466537534) (lf 532525) (lf 532525)) (lf 61029808365639) (lf 11543830572)) (node (node (lf 2214830101) (lf 1117024657037197398) (lf 2214830101) (lf 2214830101)) (lf 126457663250566) (lf 974931) (lf 123154631229526)) (node (node (lf 12416589991) (lf 855785093397463048) (lf 12416589991) (lf 12416589991)) (lf 6107619411) (lf 3514795) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 810742494819418156) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 7969687071156861091852) (lf 26941055131661) (lf 26941055131661)) (lf 52232775720983) (lf 3162407)) (node (node (lf 1302667) (lf 1035926877187522612) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 936833391868379162) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1144037465621479630) (lf 3424633)) (node (node (lf 84023517546408279781031942) (lf 126457528238156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9371810785588483047582) (lf 130857723248842) (lf 1116991672695062580)) (node (node (lf 14966579355) (lf 8190984947447971807240) (lf 14966579355) (lf 14966579355)) (lf 121510062301387) (lf 8121147495) (lf 112160387203096))) (node (node (node (lf 10000343173) (lf 1144008871808286764) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 7969669061156398088212) (lf 7449468971) (lf 7449468971)) (lf 66526426865689) (lf 3227975)) (node (node (lf 9731940489) (lf 136351656640566) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 7969849213937586257956) (lf 12953526455) (lf 12953526455)) (lf 123709958095056) (lf 810731505138958360)) (node (node (lf 18143619751945) (lf 17046683734) (lf 18143619751945) (lf 18143619751945)) (lf 14161600707) (lf 69826572574823) (lf 136348770959418)) (node (node (lf 12013887651) (lf 7969669054559328321544) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 206716307161192) (lf 9150611964845915668504))) (node (node (node (lf 1630343) (lf 8486322028001467220020) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 8191048005539336503318) (lf 16174686383) (lf 16174686383)) (lf 1558295504352788506) (lf 3424599)) (node (node (lf 12013756563) (lf 14630469690) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 999903583229689918) (lf 4228341787) (lf 4228341787)) (lf 57731139018789) (lf 774704907143184412)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 1026937276964839618) (lf 9372026984762097385646) (lf 15033491552)) (node (node (lf 125906229502117) (lf 7305649318299359805448) (lf 125906229502117) (lf 125906229502117)) (lf 132506252353741) (lf 140204310388959) (lf 8486313007608072929308))) (node (node (node (lf 24740957921293) (lf 8265006135112823734324) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 8191210135125922136086) (lf 12148170899) (lf 12148170899)) (lf 14832804045) (lf 3506533)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (node (lf 368669) (lf 909834883848290372) (lf 368669) (lf 368669)) (lf 1108016365720846534) (lf 981879286095626284)) (node (node (lf 121506572181645) (lf 9150666047623862812768) (lf 121506572181645) (lf 121506572181645)) (lf 50032947060803) (lf 2023669) (lf 139647305891926)) (node (node (lf 12416491657) (lf 7453340364479616499720) (lf 12416491657) (lf 12416491657)) (lf 14698569923) (lf 3211529) (lf 10469687324)))) (node (node (node (node (lf 1335435) (lf 810742496698466348) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 972854491231813644) (lf 97318390292621) (lf 97318390292621)) (lf 103367511432038939215151126) (lf 3309867)) (node (node (lf 1433735) (lf 9371981916323250487348) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 122058139484192) (lf 105015642841239) (lf 105015642841239)) (lf 1144036915530023070) (lf 3539321)) (node (node (lf 6715326495144419672198) (lf 14227783764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115624272048) (lf 130857051963562) (lf 12214919222)) (node (node (lf 35736342732825) (lf 7305577260705321746440) (lf 35736342732825) (lf 35736342732825)) (lf 130306155323533) (lf 8523800663) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 11543429164) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 7969687075554907602964) (lf 11879702695) (lf 11879702695)) (lf 136903762026649) (lf 3260747)) (node (node (lf 14026940553) (lf 12885426234) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 8191210143922015158310) (lf 16711622839) (lf 16711622839)) (lf 6913040483) (lf 864774700399067160)) (node (node (lf 119307280490633) (lf 131956025983066) (lf 119307280490633) (lf 119307280490633)) (lf 8338874188302428700867) (lf 17114734831) (lf 105562176667712)) (node (node (lf 10773132750418740527108) (lf 6272586614173472079880) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040730831) (lf 136905708437720) (lf 774704901707366428))) (node (node (node (lf 10268844169) (lf 954862082686664756) (lf 10268844169) (lf 10268844169)) (node (lf 16174686381) (lf 891795194289324054) (lf 16174686381) (lf 16174686381)) (lf 999920078253867210) (lf 3440987)) (node (node (lf 29139004497941) (lf 16107044922) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 118759604682840) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820260036) (lf 10470088732)) (node (node (lf 981871590588432522) (lf 139654620758136) (lf 981871590588432522) (lf 981871590588432522)) (lf 1026937276964839556) (lf 132507191877809) (lf 16107266160)) (node (node (lf 10847144907794593103878) (lf 7453232278088559411208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1080987069898670284) (lf 140204243271902) (lf 10469457948))) (node (node (node (lf 95118293082253) (lf 9371810779537410097204) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 936831192845123606) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3309935)) (node (node (lf 117108525670533) (lf 136352327729216) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 972885278631592004) (lf 69823350956087) (lf 69823350956087)) (lf 1108016365720617126) (lf 1116987274648551468)) (node (node (lf 990878240020267148) (lf 1103500669115629636) (lf 990878240020267148) (lf 990878240020267148)) (lf 13758980291) (lf 2023635) (lf 85772107743256)) (node (node (lf 96768164659336) (lf 7453367386077380771848) (lf 96768164659336) (lf 96768164659336)) (lf 1531272257522515988) (lf 3211535) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 1008892084881113116) (lf 286739) (lf 286739)) (node (lf 32438747488291) (lf 8191327221019652587528) (lf 32438747488291) (lf 32438747488291)) (lf 121510599237829) (lf 3326231)) (node (node (lf 7527046280383705464964) (lf 123157382692916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 8781415875692177211418) (lf 101716973625493) (lf 101716973625493)) (lf 105785658223678075989245982) (lf 3359091)) (node (node (lf 7822230220957885309074) (lf 9150611986836148224064) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 140200686117047) (lf 936859780147445834) (lf 140200686117047) (lf 140200686117047)) (lf 66528037642341) (lf 12080734260)) (node (node (lf 4228112411) (lf 5534653800828964536328) (lf 4228112411) (lf 4228112411)) (lf 8043708269824413548682) (lf 1108019663920054450) (lf 100065759117336))) (node (node (node (lf 7158066364012550996100) (lf 864785690750566444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 792710507210866700) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 3522871)) (node (node (lf 7600842271574581133446) (lf 116560447045686) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 999906875724562464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332287299617) (lf 3383707)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 4765294659) (lf 16175177957) (lf 105562444922938)) (node (node (lf 2885984291) (lf 6124994647185017716744) (lf 2885984291) (lf 2885984291)) (lf 8707854109071898132620) (lf 16712130791) (lf 9150503878454858579992))) (node (node (node (lf 73735) (lf 131952938975276) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 972858889278324756) (lf 16040452267) (lf 16040452267)) (lf 136354006204568) (lf 3375445)) (node (node (lf 10134659219) (lf 1008911876090232890) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 855785095679164458) (lf 12416622745) (lf 12416622745)) (lf 1892579) (lf 1008889888475185176)) (node (node (lf 972878684850651272) (lf 131956428636256) (lf 972878684850651272) (lf 972878684850651272)) (lf 117111747289283) (lf 132507192058031) (lf 1144019867797536832)) (node (node (lf 125906229436579) (lf 7674539163777948139528) (lf 125906229436579) (lf 125906229436579)) (lf 16040714439) (lf 2007261) (lf 8264916049926136627228))) (node (node (node (lf 352267) (lf 1080962874132086836) (lf 352267) (lf 352267)) (node (lf 132504104607889) (lf 82470351667222) (lf 132504104607889) (lf 132504104607889)) (lf 15101305051) (lf 3408225)) (node (node (lf 99516071190675) (lf 1117018059967332410) (lf 99516071190675) (lf 99516071190675)) (node (lf 483373) (lf 7969930293024530235454) (lf 483373) (lf 483373)) (lf 1892455) (lf 819749699509993516)) (node (node (lf 15944730714125) (lf 8855464092651374805076) (lf 15944730714125) (lf 15944730714125)) (lf 127007486173379) (lf 132507124760752) (lf 1035940073810214988)) (node (node (lf 11879637157) (lf 7453250292487068925960) (lf 11879637157) (lf 11879637157)) (lf 1728595) (lf 3195139) (lf 1144000075715264540)))) (node (node (node (node (lf 1138821) (lf 9150611967044938924060) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 7453151215494289850380) (lf 11611234467) (lf 11611234467)) (lf 9003002018649834406036) (lf 3244321)) (node (node (lf 1302673) (lf 136351522422836) (lf 1302673) (lf 1302673)) (node (lf 1098977826827436180) (lf 882790196339834906) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 140202833862863) (lf 3252619)) (node (node (lf 1237015) (lf 119860458373196) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656622) (lf 999917871512141912) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15906463915) (lf 981883684142137396)) (node (node (lf 6375858207) (lf 7010393326728413020168) (lf 6375858207) (lf 6375858207)) (lf 42336231399437) (lf 2007221) (lf 864774697110732824))) (node (node (node (lf 2483134469) (lf 1008900880973905964) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 972854492306014220) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426882073) (lf 3342661)) (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719541) (lf 765702103586127908) (lf 106115288719541) (lf 106115288719541)) (lf 123709890961617) (lf 702645114081869848)) (node (node (lf 18143619768329) (lf 15033172054) (lf 18143619768329) (lf 18143619768329)) (lf 14161584323) (lf 15906676909) (lf 123154631229498)) (node (node (lf 12013838499) (lf 7231799291609604079624) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 16577781943) (lf 9371954879332323426328))) (node (node (node (lf 1122439) (lf 819754092120686644) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 693636808134836246) (lf 1450033) (lf 1450033)) (lf 50033349713947) (lf 3490133)) (node (node (lf 10403111059) (lf 13690830906) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 891817192172601406) (lf 16711688377) (lf 16711688377)) (lf 1859747) (lf 1116976279800709144)) (node (node (lf 85232590957989897477251082) (lf 131956697071716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 117111747289221) (lf 16040911055) (lf 14228217940)) (node (node (lf 15369412773) (lf 999873890375434248) (lf 15369412773) (lf 15369412773)) (lf 123709085573325) (lf 1720444884563640414) (lf 810733698726395932))) (node (node (node (lf 1400971) (lf 7822284277342989189172) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 972878684648833046) (lf 3959873587) (lf 3959873587)) (lf 15101305045) (lf 3375461)) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (node (lf 532509) (lf 972881980096708670) (lf 532509) (lf 532509)) (lf 65428391780423) (lf 11543863340)) (node (node (lf 86322065875085) (lf 9150666044325327929434) (lf 86322065875085) (lf 86322065875085)) (lf 1035941177349128326) (lf 811091) (lf 126452897726550)) (node (node (lf 11879637129) (lf 972878683709308936) (lf 11879637129) (lf 11879637129)) (lf 14698586323) (lf 3547567) (lf 9371810766343270563868)))) (node (node (node (node (lf 1204359) (lf 7084360466799689891884) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8781343810401557757964) (lf 24741897609229) (lf 24741897609229)) (lf 48934106488855) (lf 3309863)) (node (node (lf 1433739) (lf 8412724202890844700724) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 972862188887408666) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1008928926708908190) (lf 3449251)) (node (node (lf 100615582834835) (lf 131955086458956) (lf 100615582834835) (lf 100615582834835)) (lf 1144019320927797406) (lf 130857723248810) (lf 1116991672963498036)) (node (node (lf 12819095703) (lf 5682263782215928414216) (lf 12819095703) (lf 12819095703)) (lf 114912724082829) (lf 8121147479) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 675621314945531924) (lf 4228243495) (lf 4228243495)) (lf 66526963769369) (lf 3260743)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (node (lf 106115288719513) (lf 972867686445547556) (lf 106115288719513) (lf 106115288719513)) (lf 123709958062288) (lf 819738704125280280)) (node (node (lf 48929945329673) (lf 123159932829786) (lf 48929945329673) (lf 48929945329673)) (lf 15235342531) (lf 69826572574767) (lf 139647305891898)) (node (node (lf 15235113123) (lf 8191029983444245594120) (lf 15235113123) (lf 15235113123)) (lf 14027448523) (lf 206716307161176) (lf 9150620972045170425880))) (node (node (node (lf 1122313) (lf 864790088797077556) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 747680004065984534) (lf 132504104607919) (lf 132504104607919)) (lf 122610245066955) (lf 3490135)) (node (node (lf 14161240211) (lf 15033172026) (lf 14161240211) (lf 14161240211)) (node (lf 3959840795) (lf 999907981276201030) (lf 3959840795) (lf 3959840795)) (lf 1603338648727339076) (lf 810733704162213916)) (node (node (lf 711654513434574986) (lf 136354877866086) (lf 711654513434574986) (lf 711654513434574986)) (lf 954875284410613892) (lf 1657386792662138960) (lf 15301959780)) (node (node (lf 125906229436549) (lf 7453223270889304653832) (lf 125906229436549) (lf 125906229436549)) (lf 123709085556881) (lf 140204310388927) (lf 100066027552796))) (node (node (node (lf 42334217707533) (lf 8412580087702768582708) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388643) (lf 7969876227838769135638) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 3359079)) (node (node (lf 117108257235077) (lf 125357211287616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 7969930296323065118788) (lf 1564735) (lf 1564735)) (lf 1108016365720846502) (lf 1008900883859898412)) (node (node (lf 86321998758028) (lf 134699570495500) (lf 86321998758028) (lf 86321998758028)) (lf 99739700883462732043010058) (lf 2007267) (lf 1144039659006836836)) (node (node (lf 12416589961) (lf 7969849198544423469064) (lf 12416589961) (lf 12416589961)) (lf 14698569875) (lf 3227913) (lf 119857237147676)))) (node (node (node (node (lf 1597579) (lf 8043591158634331406380) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 7010501415318493364236) (lf 130303739125901) (lf 130303739125901)) (lf 103367511405016791359471638) (lf 3391797)) (node (node (lf 1695879) (lf 864791188308705334) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 936853181466918944) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3187075)) (node (node (lf 711652314142883974) (lf 119860995244116) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115624272048) (lf 1974509) (lf 12214951990)) (node (node (lf 53328528777241) (lf 7969660047360073564168) (lf 53328528777241) (lf 53328528777241)) (lf 130305886822541) (lf 8523800631) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 119858310889516) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 747678904554356756) (lf 12819243183) (lf 12819243183)) (lf 136904298930329) (lf 3293515)) (node (node (lf 14027202705) (lf 918839882200645690) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297241) (lf 882796793409601574) (lf 136901614297241) (lf 136901614297241)) (lf 15504023779) (lf 10201653272)) (node (node (lf 119309428007049) (lf 136354072559706) (lf 119309428007049) (lf 119309428007049)) (lf 1613893) (lf 16175194319) (lf 105562445103168)) (node (node (lf 12148056227) (lf 6493947543058389352456) (lf 12148056227) (lf 12148056227)) (lf 13893198023) (lf 136905708437688) (lf 7084324429206577840156))) (node (node (node (lf 684626317392527492) (lf 98961818337332) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132504104607917) (lf 909809593067241494) (lf 132504104607917) (lf 132504104607917)) (lf 999920078253867162) (lf 3244383)) (node (node (lf 46731190542357) (lf 16643981370) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 122058139566174) (lf 32439015923739) (lf 32439015923739)) (lf 1099008066820260004) (lf 954848892238331932)) (node (node (lf 1286173) (lf 981896874993303628) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 132507057660081) (lf 16644104312)) (node (node (lf 15503515811) (lf 8191102041038283653128) (lf 15503515811) (lf 15503515811)) (lf 1008921229322190992) (lf 140204243271870) (lf 954848888547131420))) (node (node (node (lf 95118293049477) (lf 112162266251316) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 8191327228716233981974) (lf 3557072917) (lf 3557072917)) (lf 69825498701915) (lf 3375473)) (node (node (lf 117110136348821) (lf 139650862661696) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956063) (lf 999906876395864132) (lf 69823350956063) (lf 69823350956063)) (lf 9076870067985174806694) (lf 1116987274916986924)) (node (node (lf 120956816359564) (lf 134703328591940) (lf 120956816359564) (lf 120956816359564)) (lf 14698520779) (lf 2023603) (lf 702645110525100056)) (node (node (lf 101166211170440) (lf 7453376393276635529224) (lf 101166211170440) (lf 101166211170440)) (lf 1531270608053633044) (lf 3244303) (lf 131951865233436))))) (node (node (node (node (node (lf 548899) (lf 8265123215508996046876) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 972852293282758664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121510599237781) (lf 3195163)) (node (node (lf 81605370723245044590002182) (lf 125356405981236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098979476296319140) (lf 855785094605422618) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 3391859)) (node (node (lf 7822230218758660702340) (lf 9150620994035402981440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 140200686117039) (lf 972888577166475338) (lf 140200686117039) (lf 140200686117039)) (lf 16040960227) (lf 954862086377865268)) (node (node (lf 6375596059) (lf 5682227753418909384712) (lf 6375596059) (lf 6375596059)) (lf 1679437) (lf 2040053) (lf 10201022488))) (node (node (node (lf 1089541) (lf 11543199788) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 855785093665898508) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 48934106603545) (lf 3391803)) (node (node (lf 1140957193) (lf 12214517814) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 114356189265952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457315920) (lf 3408255)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 5033746499) (lf 16175177933) (lf 1105978)) (node (node (lf 2886000675) (lf 6272568599774962565128) (lf 2886000675) (lf 2886000675)) (lf 8707854107422429315212) (lf 16712130743) (lf 9150539907251877609496))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 81370840039444) (lf 12819226791) (lf 12819226791)) (lf 136354476007576) (lf 3391829)) (node (node (lf 10403094675) (lf 1026926274868150330) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 882798992432857130) (lf 16711622837) (lf 16711622837)) (lf 15504007363) (lf 1026904287253135384)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 125907840311491) (lf 140203907735759) (lf 13691314252)) (node (node (lf 12148121765) (lf 101164196823048) (lf 12148121765) (lf 12148121765)) (lf 16040845519) (lf 1941725) (lf 8486276978811053899804))) (node (node (node (lf 614411) (lf 1144013269854797876) (lf 614411) (lf 614411)) (node (lf 8855301943827497320592) (lf 1071939182068498454) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832853205) (lf 3440993)) (node (node (lf 117108257235091) (lf 1117019159478976570) (lf 117108257235091) (lf 117108257235091)) (node (lf 483357) (lf 8191291221909447508030) (lf 483357) (lf 483357)) (lf 61029942616135) (lf 94567060160556)) (node (node (lf 1946378261) (lf 1035953265466703958) (lf 1946378261) (lf 1946378261)) (lf 113263053914246) (lf 132506990543024) (lf 119856096297046)) (node (node (lf 12416508069) (lf 8191120055436793167880) (lf 12416508069) (lf 12416508069)) (lf 5839167571) (lf 3318163) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 9371972895929856196636) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 7969660049559096819724) (lf 783720904639398026) (lf 783720904639398026)) (lf 9003002017000365523092) (lf 3195173)) (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (node (lf 1098979476296204436) (lf 8781541976481743814682) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 140202833862815) (lf 3375481)) (node (node (lf 47832447000599) (lf 123158993305676) (lf 47832447000599) (lf 47832447000599)) (lf 1144019871287656606) (lf 16040878251) (lf 1035926879670681652)) (node (node (lf 10671579287) (lf 7305541231908302716936) (lf 10671579287) (lf 10671579287)) (lf 1495239061920104516) (lf 2023543) (lf 9150449835259330035736))) (node (node (node (lf 4630618117) (lf 1080958476085575724) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 5682272796012252938260) (lf 3154468903) (lf 3154468903)) (lf 66526963769429) (lf 3162439)) (node (node (lf 2214731785) (lf 126456051843126) (lf 2214731785) (lf 2214731785)) (node (lf 12416639157) (lf 7010555471708161441828) (lf 12416639157) (lf 12416639157)) (lf 1013431976714764496) (lf 774702708119928856)) (node (node (lf 48930482233367) (lf 15301640278) (lf 48930482233367) (lf 48930482233367)) (lf 15235326147) (lf 15906480301) (lf 126453166161978)) (node (node (lf 15235063971) (lf 7305586267904576503816) (lf 15235063971) (lf 15235063971)) (lf 5302214727) (lf 2039929) (lf 8486529178191163850776))) (node (node (node (lf 1237127) (lf 7084369478396991160372) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 828747003898052630) (lf 62126769446957) (lf 62126769446957)) (lf 1558297154224275530) (lf 3359063)) (node (node (lf 12013723795) (lf 14227767354) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184537) (lf 909831590682116158) (lf 136902151184537) (lf 136902151184537)) (lf 1876069) (lf 1143997877296545816)) (node (node (lf 85232590957989897410068490) (lf 136354743648356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 125907840311429) (lf 17114718415) (lf 1106006)) (node (node (lf 15369281669) (lf 74773770272776) (lf 15369281669) (lf 15369281669)) (lf 132505178595533) (lf 1720444884563640382) (lf 7084360458003596869660))) (node (node (node (lf 1663115) (lf 864790090273521716) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 999900282413105174) (lf 12282405043) (lf 12282405043)) (lf 15101305037) (lf 3391845)) (node (node (lf 99516339658901) (lf 12885606464) (lf 99516339658901) (lf 99516339658901)) (node (lf 434221) (lf 7969885260326791331908) (lf 434221) (lf 434221)) (lf 61029808136231) (lf 954857688331354156)) (node (node (lf 121506572230805) (lf 8486529217773582450784) (lf 121506572230805) (lf 121506572230805)) (lf 1663051) (lf 811059) (lf 136348770959446)) (node (node (lf 12416589989) (lf 999900281473581064) (lf 12416589989) (lf 12416589989)) (lf 14295916739) (lf 3383707) (lf 112160655638556)))) (node (node (node (node (lf 1335431) (lf 98967589650476) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 891789696731185164) (lf 26941055082509) (lf 26941055082509)) (lf 52232641372183) (lf 3195179)) (node (node (lf 1695883) (lf 8486511179185817124916) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 104465953177632) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621479582) (lf 3473785)) (node (node (lf 100615985504407) (lf 136353133035596) (lf 100615985504407) (lf 100615985504407)) (lf 1581121) (lf 130857723052202) (lf 100064886734902)) (node (node (lf 14966579351) (lf 6124985639985762959368) (lf 14966579351) (lf 14966579351)) (lf 112713566560397) (lf 8121147447) (lf 10201251864))) (node (node (node (lf 13221568645) (lf 112161729380396) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 693635708623208468) (lf 7449468967) (lf 7449468967)) (lf 136904298930389) (lf 3293511)) (node (node (lf 14026940557) (lf 1144014369366655030) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 855785095410728998) (lf 136902151184567) (lf 136902151184567)) (lf 123709823844560) (lf 83571943882776)) (node (node (lf 48930482233353) (lf 125358956118106) (lf 48930482233353) (lf 48930482233353)) (lf 14161633475) (lf 13503584176538181550126) (lf 12886007872)) (node (node (lf 8338730055520019054755) (lf 675614717875765256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448519) (lf 206716307046488) (lf 9150666008041444212760))) (node (node (node (lf 9739988966106397196292) (lf 12080070708) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953460909) (lf 101165136347158) (lf 12953460909) (lf 12953460909)) (lf 122610245066907) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 15301640250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959775259) (lf 999913478834339920) (lf 3959775259) (lf 3959775259)) (lf 1603338648727339044) (lf 85771235573788)) (node (node (lf 981871590655615114) (lf 136355548954736) (lf 981871590655615114) (lf 981871590655615114)) (lf 1026932878448541828) (lf 1657386792662138928) (lf 15436144742)) (node (node (lf 8412526040113556504708) (lf 6272640657369000624136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 132505178579089) (lf 140204310257855) (lf 9371765730346996776988))) (node (node (node (lf 42334217805837) (lf 8486367063997741006900) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 882787997316579350) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 3244399)) (node (node (lf 117110136316053) (lf 126456722931776) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244535) (lf 936856481612562500) (lf 35738356244535) (lf 35738356244535)) (lf 1071983720075411622) (lf 1026915282100977708)) (node (node (lf 120956816408724) (lf 134700510019610) (lf 120956816408724) (lf 120956816408724)) (lf 12175256455500754599946) (lf 2007251) (lf 1117019160754192486)) (node (node (lf 828759099600830600) (lf 8191210127429340741640) (lf 828759099600830600) (lf 828759099600830600)) (lf 1744981) (lf 3326221) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 8264952087519248678956) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 738667311682322444) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215052822) (lf 3522869)) (node (node (lf 1433759) (lf 12214288438) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 972881979022753824) (lf 135802505322663) (lf 135802505322663)) (lf 53332690018385) (lf 3219847)) (node (node (lf 819738705199775878) (lf 123159530176596) (lf 819738705199775878) (lf 819738705199775878)) (lf 12953567416) (lf 1941733) (lf 100064618528822)) (node (node (lf 53330676293661) (lf 666607518621007880) (lf 53330676293661) (lf 53330676293661)) (lf 8707854109071898132676) (lf 7986798647) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 101165002129428) (lf 16040468655) (lf 16040468655)) (lf 136354476007636) (lf 3342667)) (node (node (lf 1543675923) (lf 954868679756480570) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 936839988938145830) (lf 12953526453) (lf 12953526453)) (lf 1876195) (lf 10201686040)) (node (node (lf 828746454143238280) (lf 139652607492186) (lf 828746454143238280) (lf 828746454143238280)) (lf 55531042086981) (lf 16175194287) (lf 981890281211904064)) (node (node (lf 15369281699) (lf 7010456377123196321800) (lf 15369281699) (lf 15369281699)) (lf 14966972619) (lf 1121531563521802424) (lf 94568469331996))) (node (node (node (lf 1138699) (lf 981883680853540916) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 936831191234117654) (lf 12953460881) (lf 12953460881)) (lf 999920078253801626) (lf 3277151)) (node (node (lf 46732801155093) (lf 17046683706) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834533905444192282) (lf 882809987549134910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1099004218327990436) (lf 1080949681536499740)) (node (node (lf 18143888236565) (lf 1117009263874195540) (lf 18143888236565) (lf 18143888236565)) (lf 12027664488512300269574) (lf 132507124990160) (lf 16644137080)) (node (node (lf 12282355879) (lf 8781397851398063046664) (lf 12282355879) (lf 12282355879)) (lf 1080978823360118928) (lf 140204243140798) (lf 85767678803996))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 972859989864153110) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825498701911) (lf 3408241)) (node (node (lf 117110136283269) (lf 9150503900445091135552) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 1071964470836527172) (lf 69823216705591) (lf 69823216705591)) (lf 62129454243941) (lf 1144008872681259052)) (node (node (lf 2214846491) (lf 134703731245130) (lf 2214846491) (lf 2214846491)) (lf 13893198019) (lf 1859795) (lf 9371648634557661675544)) (node (node (lf 101166882275464) (lf 7969885227341442498568) (lf 101166882275464) (lf 101166882275464)) (lf 1531272257522401300) (lf 3326223) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p17731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f25e3c2c1051d2f161308560978707341474bc18b1a17225adc42516b52efe25f8512977b11a41be845a9777130c0124bb98b1a2ede29185c8976b09841914bb38d2216d25d8c4c3098200925d7c42f07f603640be4bad87da116a2a4c3d30965151e2a48547014a0f642594bab81fa0a325d4c1cd050d2e9e15f828e974b095c18e46938d2616d2544c3e908a5294e034817894a300f4041418d831a060c5d2418d831a29440c58a88831b06240c2818d14a52e960c3818514e52e8e19385f186be17c402c4ba1898a144a5cfc47102f92e7601880829737063c0668154973314bc1d34b9781a605525b2c51f16c90ec601e83b0972b065408e44ad895a17225c9c55b07c1290e2668a42866711d42e4414b866a0ccc2c2406580ca08c40a54b918cea0d525c7c5470bb52e3613782869717148428c4b898a9e176a5c3c4bf09b52e1628e8b838a76145a5c0c19906152dfe29385c892bb08f40cc895c849706641254b7d817201725bdc103021603241434b798aa6131428c4b3387860db2125c24b16652dde1e1836a96cb12fc28c4b3f898a13e2352c3c306cd1a8601183568d3f161c2e446958496154a346c0e9037a0092341c68306151a2e0ca81208d1311cc2e44685806a0172341c24b0bb519ee29085c88cf302dc1cc80848ceb0cbc1968584876f00ec11183b1873a02121bac669094d041e08382a988ea05e2150c2a10afa0aa21b1c03300b9000e0258002840f0194103436187622d92104c053076d01660228058829f0194104406380c6053a1afc04b06c10536025835e8227012c1b1411180c60532023c047022501e6023811080cf019c1ba406180c201e2335c3cb071d0dde03383768ca71a5434446418d2a194a311c6950c4518ae35086408c231a34308461f8c56187a334c66b0cd11936335864c8c871a0c32146718d0619c22f2c6a50bc9198e35286748c5318a4331462d8c5218b2330c6610cf5197e33c865e80131a7c004460f8d3e183a2b8c68b0ae117963428570801317940044057815e011402b4b1180da2cfa1c2c06f07090216034808489bb162426e428b8b1a0a2a146c58d0519078e02881e2841f01b410741b180da06c2206c58b0819046e027811a8247013c091408380d2020a040c06901010476027811c89b7162426d44e38b12138a26fc58909bd13862c484e08823162c208440b8b16102a207c58b081d0a262c68288851f163414742878b1a0a1a2dfc5870b7d0556035815482b301ac0ac436980a60da21b5c05306d50ef619883bc8347014458840578346015a521c4cb00492866062811f809e047a090c04f0241283650c816102be283250cca1902ca290a5afc031009a2d7a1b6c05306d918fe29d85e083b718a431f40498092076a02ec04d00b90ede05e83b70149257605e83b90149180620b895c84a7094c05245f18c0217c234ec6070c6118e615c82a28bff18c434f8638853b0a740ff40878bfe021a2fcc045010e17e434e85f100b12d4e13083208d0f1a8434385708c3708f45a945fb8cc2186a2fac04f032e04720a5c2db010e17ec0a541a38bea068a103c2db040d2dd61f5847b08a12dce11e831096e3019410346278d42189a2f3c069016a087c2f34b6f8a6213f22f5c5eb0c992db61f184a896d716442d946598d421962349c6950d25195632a866b0d55191e350864696d307941514b678b3611fc2e84b5383220c52590c50116411a8e35286a316a52d8e1dd80a48c1b066405245f58c1a1a342fa461781420c5230acb190cd9184e2b88b630cd9179e01d80808bc71a7c30b41a78092069a001c6130c2a178c2f385f10c6e000a2fec5fd010d000e00180588c671a3431941a7834e076a5b2c327082e0d8a317c0a500320472305c06f076a0292001c00306c1182633c86088c0f1a7c30346018d3a18ba2fdc6070d3e17ea0abc06b02ad038e0d180e30c161a7c3004b638d4a1a125b0c5e70c29056e03580cd02b51a0620481068bd317a43404b5f8166017258dc5910b9e2c6c2d84b37839a2cda187c06b02b50c36187809f061918962a085dc8bdb17b43124b5d8b4616f62c382cd0b792d6e1fd8b598c9a16d42f5c5eb0d312d5e5a585ef8bde1a8a5aac05b02852d4e2c885d08c3b1a8430e4b518b1a2d422f7c5ef0d1e16d215bc5a70b0e0adc2de4b5184de0a225a7c5870b7916ee2c385ba969b16442da41ad835a0092333c4a907ce199c32483fa969716742e846218d4a18825a4c587059a16fa344c6890ae1192634a8648968f168c2ee4b458c8a195e35286568c9f1a94327425584ca09540524b438b4210ac5a0c10f08352cfe121820e967b1484234837d073d19f62e685550d461a9433e43e38d261a5433343db87b602441f14b3b87ce0fe259cc00f00420d52594c33116512cde2c682bf050d0d9e02983668c0719e430141af812e027401241ad835a06bc2c243bd80a60ef41b34b358b46124a599c3c701492cc60628102965f14bc2e445c18b0e1702596c5870b4616fa595c23f0aa52ca603783bd0709125e2c681cd09c5124e24b80a109252c9e0ea81c500492c962cb84350b692c8e23b85c8836306c41074b218b66135c58fc6910cdf1a843374b1d8b9e2c6e3478b198d4a1a8a58bc595085a16d258ac5970b692c4e1f783f100492c460d8824103c52c3e23d83eb089d) (ReplayFast.packedGroup 6 0x2a8a2e7c5990b9d206e1e2836a843308e410c88198356083a409c50512a51f96281850112991a8e351868e8fc30fa422847dd91f60bac42347d785d621023e9c50509b22c7c2d947c78d22191c1fd47c58a3614841c245f381a60c3a004c0090be51f0e0d2821516e11f0626385ad0b091b9e0c780cd0245194e1108649816a021230dc2ff16ad13ae23b8bc8887b15f42d185a70c920b2427582e305ca186c329843d17da207a329c2e505c60b9c170857d059215cc3e7881510e611c45db461b8b46169c324857d059213ac17082e705c60b9430d85a50b1e15cc373887710de1f3c427881508fe0bfc5b386a70d56191c32c86690f821724294852f0a5a21e4435865310e91f0623a847708d621b443587c110e11b9e17282e305ce0b3c5f687c30f71186e43d8bed104113ae2d184eb0f8a0bbc373861b17da20ca3e2c5a30b4e1924275843d0afa0b24433861b10c110f6167843d02820c7c19181950f7708f418a46e789d615f432482c917da0bbc17882cf0dce1ba43f087bb087a11c45f9867d863e206c191461b89d60b3c32485a70b46186c17882ef0cfa1eec3e1c31f064608f418a808d032206540bb8175027e11dc01880848cfb2fb42754663878e2caa30dc4eb059e19242be82c910ba186c33187cd05e62fac409466388fe0c7c17a8b670d4e1aac32386590cd21f0a30dc57d0c920b2442e847f09d60b3c2d288d90b4e168c2c785730b9219f440982f30f9a0c7c191861b02ed13ae2d2864911b215f416485a70b46163c2b987dd09d60bac17682e910261f3442e884d05f6198c430847f16ce1a9c35586470cb219a433e85c90f8711d423b846b10b621643e0885e8cfb14a4297852d10ca216432988628cc715f432482c909d60ba417687cd05d6204c2d187dd0b4a23642c78573087a11c45f985c9096e11e4294852d079221943e1886289d7168c2be864905921f7442a84eb0cc62312275c2ef104a0bc43ec85a7113a09ac46085a511b2163c2b9847f09d6173435386ab0c8e196433487c50b9214a4297852d119222f4463865389fe19f2275c8c108fe163c2bc85730a6214cc46485290a2617241b7847508d622fc46183e708462c3c32d864109d6194a3e2c47508ee11ac45f88bd11861f061f3842307f22c3c1c484a68cc715f432482c910aa0bbc41282f10fb2168c3ee85a511b215cc23885c90a521f02164c2c9051119262d1858f01b21f1c33187d70fa61f7432487e505e20ba43ec88c1119203c429988bf0f8a206446247c58f8a11fc3228b190b9920663e385a30cc61f5c3e987dd0c921f9417487c1919214cc177882505e21f642c78573087a11c45f985c9096e11e429683c90f82231a3f2c6490b46198c3eb87d30fba1f1c06c85a70b1e15cc42e884d10ca215417d853305d60bb42e788130f9a1a9c078864710b61f141f3886107fa11c42e4852f0a5a216419f88628c93168c33187d70fa61f7406c85a70ae61f9442e884d10aa0bec17582ed10261f3429480f10b92216c238864910c11f962d186630fae1f4c3ee87c701b2169c2c7857305e20bbc17487d9104a227446080f10a5209ac45f85c907ce11ac23888c3118a11ec3e284230c8a2c6432785e50b9a13ae27584188fbb232c17488668fa71f5c06c85a70b460b3c3e980f1063e0c8c11e831503322fcc3ee47e190c20bbc41647dd91be2354467880f11a11f4e16787d701b2168c40c82f10fbe1f943e987e1101e20a43ee47d3859e1f4a40cc2cf0fae198c06c85a310ce217440c885b101e1f4c4304819859e20a233ec5330cf91f5e33187c70fae0b3c40c88298876170233ec3cb0cf9206e4ae84b690331f1c33187d7059e0b9417182e710322fac3dc48198f8e198c3eb82cf05ca0b8c06c85a70b460c7c19182f5047a0c540cc8bf304ae207c40d88190c9220823ebc2e505c60b9c17080d90b4e168c2c78573102a213c3e7887b10de0bfc078886d0c9221cc21e84710b9212c425b85290a5a11e41e4887910ea1f0e29987c189fe19f2331c57d05922fa414386630f820b8417382e5038e1ef23e0c7c10fb20bac0e387ba8f830bb417981c71049199e21186668cc715f4164828701ee03642d1866305e60b9c3e087c30fae20cc415880f97b619223ebc2c90afa2f923e5c4bb09ad1f161f3842307f51f0e0e388288f83198c17382f30afa0b2414381c70fa620b2331c57d05920a1c07b8be90f8e03642d385a30b1e0c7c17a87d310a60b9433187c1038e1f123e0c2e505ea1f2c0e387c08cc7071c3e144f189e2198c33647cb85ca0f9c32484230f961f5c1fd81d304da191440784bb0bc9214e3ef87e50fba19243f047d3887a1702324c3e70c911f1e2d385a30b4a15f45f782e705ca1f4c1648be9050e071c3e347d385c60b9c17080d910ee226c44987d310a60b3c07882ff063e0c8c448823d07ce0c540cc8bf3112e19262118b6707f619243544bf3887a2fc623884b097df169446c4bed859e2fae12b832297d30b245f3c0ef05112f960e3828697c703bc162828897c303dc160828897bf11b4205410b818e0552082c10b001e04125eec57f09b52f6e17a831e97b314742e4435b8a4a159a1a9c35300260d6a5ebc0b701092f56195835497a716042704bd188ce0fb42064bcf8c8e19bc26a856d07f12f361f6840e9797074c1464bc980fe)) (q (ReplayFast.packedGroup 6 0x5a40af8a1289ef11bc5bf441589b615fc2074109802a002c0848439020108be2ca85b4834f08bc0d343ab8d462daa1d4c5290b910af62a585dc85231c2c171872a846f17943474165897a1372092c58d164502c627d857909ed026e04d8a8102ca285a04dc16902be284204cc5910b99014e297807f075101262d48b1e800f119c2e44001813600043a7810f0e36000e15d85a680030af42dc809b024a0a445ab80b1013a02640298051009e298c5328a5b14aa12641d584e90006000411b80488003001c00085f0846f08dc11a8a670bb2296215ec5b901360494027804d057a2d5c4d142bd8136105402686ab139a0af43628b4e8d5716e404d812516ad026e2dc809d0136026435586f50b4e0c4c3b0871b0e6e0bec24c8ad28d570b442dc86bb058e1ac22dcc2cd169e169415e87570d5601442dc8ab88ed3149426d473b8976135235bc46917811ad617187268b7313a456e4415821e1d3a148c291057a2b521bac2f505550af604e809913510a4652f82cd06ea014435b8ac1009e29f415e841514be026c04c85b9155204b415d86b505222bac18986c38b4616ea35bca5f0d861cec16886b68e770b3452f46c3857a0dd420a81310d7a16e61688a5e882b014c027804d140a26d420a8a00857b0dd452f809b013201343b48ad714d21dc45028a730e762aec36182bd062616e438f4abb809a06844e64a73809e01344da82cf0d8604bc4e6477194be0b340278ad70ee21da452f809b01321cec55d8b2f0d860af4189871f05f629ca597c04f0342298a55dc3750e76297c3b482d10d8606840988aa894d3013c3b8809b013201440268ac113ba29a409886c3059e0af439d83130e3e0bec55d4ad78b462b561ba85ba94bf0dd452f804f00a62b6456a8a6f082a1d3a52fc09d013216fc4d4c5a309311a264f6812f13510dd652f868906e928c609389a88d9f1b3c096813314611b3e51f812914ad1a2604e809909310dd61ba8689024a1b3c16686b68d9f1d3c08786c585761c6a344c6c50b0e02740458ad707ba1b3c3444a9b825a2a6a367c09d01160f8429383dc8d8b0dd409284408d6f013c5ab8a628b73013c02689b5052227da1bac5b905a2169c38d8a5f0b4e026404e849901360dd41898ad30ec20bec39b437594be10845a7831f05ea1d841ba87528d57014c56a43758b1e0dd42e845b994be108404e80990d8a1b3c2dc85a70d6a126435b82f50d551ade56982ff0d6d1aae5a5837586ea1aaa2d3c5a7169d16e62dc82c70b7a2cba5b8c00b002e14ac29781d696af1d4c35e81a10e6d297e5518a5f08812cbe35d86b185d21ac252fcaa30116168c37a85bd0576161c04e8a5f07c20f742938688963f014c028854109f5297e02787530d7a1cdc38d874f0342043c52f4aaf88d61722552c52d03a62f4c1434aa38b460b445a74a4f80a2013c18282a0836f15fc2c181b6944716ac2ee445788ae0c3a031c44b00c5011e0c180c3008d042e0b6810a943b16345974a1b87aa12ca465c179173e031c18748c9860a0acc18f462f809e18ba463c6910cde1352462c541118716a42ed48bf8b2616c245ec5a7057616fa13fc56f04fd227623884b291370ac45a848978b560c142ef48938b2216c2448c5c702f205dc01c808490f70df41d3487989ba136c0218bd490eb09cc076828c845314bc03f822890d70c74430c24d0aad1ae635c8174909f08940ba483380d201b429681d304550896034806d04ae071c1124773838e0a3a0bac1750e511dae130828506451bce04b809500de01b42bc85a50b461aba0bac1750de61bf2312c5a90c491d9e06c83fa8e5b1d9c3b5847d0ee51c4637a83148de70a1437986f58b462d3a379c285012a024c18a831e8de316945a74463812e024c037806b0af6168c24c846282eb0b940ba46d780de01b45b28069003a003429086d68ddf147443045718ae21b9632683f88dc714942e446d388ee0e92357c5190a3614742a941758dca1abc37781750e21117e232845e82eb165c42c86f5085e16d4348864702e91abe3728285109a1cb441986c10de601ac35786e30da60524527810f0de11b8e034806b02f603f437148338e5a01a403582e70da603c40bd472d88ea1c4617386d2850b21d414286b9057e1b8e17186e28daf0d641d3417580d201ac0bc817508d6036436e86f28d73095c034806d0a4608a234dc2e30e21187e2828754850b21d437482cd109e1c5c14286d7057e20ca142c85910d61cb40dc887901b20a14380826b04fe187c34d8b2505961ae243cc06900d605d243bc5c7045121d617282bf05de1c02439c2150422288a436ca1d04262aba22fc06f00d6122422f47078b020a3236ec3e907f51b06037806b08ce21b206dc6dd01b61acc07086c081b7037406d87068dbb1ab436a80df0db921be1f3842707f5213e42787328dfb0b9437e410780d20064006806b020e05d2427c2bf109d21b61f6846090d701a4036806b0456219e2e3817890cb14a41144863875e2e8a430c06f00da2e0a42fc1c7045517b614a85ed0d3521760f8832290b70f841d2485980d201ac238817890a70b843a1484f85c61c52426c0190126048a419c2f10e0120b60b28a1a905700f404245ff836606d42c24377875e0c9c08985ff06ed20a6160882581e60a3a410c49f0905207e40f849f094a2a9240fcaf90946) (ReplayFast.packedGroup 6 0x12fc43c81aa98c716b427c43dd86a20f72630c3ed07e20c3a0e1c4c30386137262dc1d518b51f0613787c0946323b421288ee93331b3c4e38a31133113861a483ef081d06ae0d584e0987b0c3c0bc4a3380de28ca615c57b17dd054e0a98c3c847308e41074c05811a30125cac18f023929860c8830e94670cac012453f91aa10bc46744e19136149425f853f0022008c27049cb8146083a4cec9b3148a26740968a3280f302fc03c49b3939626cc0998a609397049c09489ca95d70bfc4674337866e0e12565c2a7172a0a8a554c08d185506ae25f8525113614640d5853e86332aa457583191595317e0a8845c91572294455842f1165317620b892c8bdb16442f68b4c98b72c9c62880e90511129617c889e894312942504c59811e02341884c5789ba1604143453f8a3214fc1074c5589ba160426084c3051a314e074802498a309c4139802487bb0d24628427584ea0f7233cc03d0cf10f7613b802487730ee41ee4b1d8b222c7227dc59109f5314607e887590ea0a341388024989f03f41474c0992b6302449446d380fe1b4a626c0ef051d312e24088d0989323ec476842f11e530262178948886310c460440cb88e21a7a064c0c901961612623c47502f931160c98178988711dc5cc4c4186220a8261fc07b02f130f61fa845c987711c42e448bd884222f261cc9270f42109c4984c3791de2284087878a986b14144224c3383fe1a140fc43758b360dd25a0c481168130c615f8bb4985f30841434b4187d62d02320c33f122d01c606c807088370f9c2d0810f0c82106c0a3865102ee1d9e3238766985b0b0c18f4c2b8122126a614c33f1219151e23885470bb50f561ea83cd0149309e23a840c80e301c40be425584aa0c8a395c4c70e552fb65f6802486eb193c58c83eb0902106c2e8810d06e930961a2840e9847195420d4a698b2229a2349cb670d261aa2610c1bd0396009260fc47906de113a60ec2cb1769306e15f828898331504462856112ba157a60bc6570fc119062d0810f0c82114260ac4231745304e0dc828c982303c421d840c96eb043c2d083eb08f62dd4320c6410835303e1778838981b221c17488f498170b1c37a4c09923610ac3ca4c07925a109c3cc4b1d963a16d2602c0a107b9300e1608be69803073426f4bff81f207541464bfd888217022abc57d169d093e127855697f7024424c44bd897a137a5fcc52509c52d66165814495cf165c5ac85b89543004401183549507073c271495f885e10cc3cc486d910a21b443f485b80d201bc044809710b5232e55088cb1506249a251cb091556128c58646bb9542232c25287a70d76257a550c91f128e10944964a9d877e0f043e744a5886a10a43cb44a18f3210b4496449f893e2b9c2528aa0893f128424f8a9c95cb2a7c57284a315d52fde035806902f5205623a881508151b8e2c486e297eb03c40be4bf3890202625f7c4f909ea196e1e2836688a7051c22946418c82196a5f6c5ad099313242c24815881e03c422347bd898606fc26e46e58dca19ca3dcc7b905d20bc43de47b9902a1ee21fcc33f07f11986330863697b70ba44754871867e2f3a40ec87105d620725e4cbc90ce5173623f85cc964312ec2c98b209777138c26e834f17752f562d682a684a7098c12947cf8b46176a3dec2ef0f791ee63dc82eb0f9d2efe2c98bbe8c2318440dd481585da0bcc40a44e186aa13825e9c501117d2f2632683fe9787231c1164a7d876a29f25dfc5010b652ebe19f86b097470cfc59d4b9d8b4a13f25c1c2e70fa12dfe0378b130816103419580eb004922de2ca8597116d2d6e282888a96af14143fe43e389520f8c2d84821968a2082349c5910d252d1617482e311752cbe0c883108b6f10bc56b85b6963f051c0bc4b17885e16c43488ad70cde15b426b81b914bd2b760a3817a95af11dc3488647175d2b56326867295a7140c45f4ac18a66140c58d4abb8a0a155a55cc6910b6d21ce2d284f2886310c44394a838852246a1fcc3e915122d141fc4a8189022b4a070c3e701c129f61e0856294e72d641ff4a698d4616d2533c36709f9297e12b822c81c303842ca8b5a8b9f14cc2e747d98d2216c23e6c7d90f99296e2d185de919710bc211893090e7108c3cb47d985d20bc417187d890ab0bc436d47cd90aa0bb417087cc90db10bc44648558f9e0b9c42a482190d20b8442b468d88e2232a30dc59d0c3506160e5868c80cb061403244f189fe13c2358c5010d610eb6439886c86c70eb4410418781760d8a031c18700c521ee234887a9027140440942078462081a1b0c04b06c1014e23b80528daf11bc36b4a5989fe1f2a52ac2bf1785226e28f8bbe88af064c22b424181de226a0d8c2410361037e06f85eb162d288e2e384b281bf037c43745598ab209341914a178b4a16f2509c305144528462c084f8940b12fc28f84dc8f8b1f1428a4a018b060a9a416c2e105ce1fa20afc15f105a2a0a4d4c46d0819268e3d085030f39258627f850512a91f964a787e51295115e06a8456918f02cc5ce477187da1172395c4c900491c6e29084cb06f6144a385c471075106a60d481e289e312ec3e5853309e11b1601e80808d77109c215842d12c11ac62c984bb118e16ca11bc501046e16ca355c47702f917c6239840e8bdf11bc2e445b987d20fe227dc5ef0b9905a64be85c882bf))) (q (q (ReplayFast.packedGroup 6 0x176403689d700d626e44ec82db0e51019e03589b9030601bc4ed8327075e105c22584850cba18cc0a64063812a006c0f180930032018c2d1877702461dbc27484e7134a277c20b85d313b9018e2bc8047812e0254037806d0d5d001604a80930d02001402385ad0629011e26284f9000a1a0404a809314f90016340812f009601bc034805f003a0034036806b034e06ec42683ad0156063402389a1130a269c4da89b108960ecc193800500ce0e1c1c6835713590016118844b05b618f431d81db0bf618240438063022201cc0028206815706ec42683ad012e024c26986c10e5202ac24c806d00de2794034898b0b4a007400685bb06b212ac0d689e28157134c36085a500de01a400e800d00d60b6c4c389c306ee16ec1ac84ab035a2702023c1bb0de221341d6818909ca012c037806900be01b40238a031326279c1d78231015618cc2fe80a9139902ae03787e91405011e0c485a509ca01bc00e800d00da01ac1d98417008e270c4f282db046202ac089832513f60d643608a0b0e5902ae037806d13ca01a44c883b30096017c31886330bc617f43e180ab13aa07bc4f4404789ca01a403583610c62181c02381e7130e0b6c0618062808f0d8431a865f0c06105c1d9818900da01ac4dd80c30896011c34e82ff0909079e27283610c660ecc0c4804b012e025402f806b0462079c2fe80ab015a26f44e281eb0162156c50743ad89ca01bc03589f3137e0eb44d581e713ed0eb603789f300d226342d2801d001a0ddc50585bb06b212ac4f881ad835a0e343a44377812e21e20f3c41708960dda0ddc5a50576266a0d3c097012a024c04489c9034e16b40f082b918c6160431782aa834f2724340877909ca04bc390898f0e860bec0d382e90e29069e03789f3064e0ebc03689e100d22634390827b058a213436689ab021e044c31886370c1e2d840d389d903ce07ac4e883ad005a06940dd49c98d021de44e485ad1335272639089c9135e1d0a4e4c2fb13d526be5d281749337078427c85810545263e159828490ef18cc1af469d80da01ac4dd89a713ce0d8434e80628d0316a42628b9489a7025c049849a825f024c00c875f1962134c16882c70576046c4d786bf139200640068127025e266c34089fe89a701a44c7806f13fa0034036801b13f20e343a4875509a6274c16381ef03ae21dc5cc4cb18de62d3a5ddc52b177509e6011802104f132be29584da995b071c62644c98b521322655c379090e116a654c06d00de2d92041c22b016a020a528c1c7044d184e30984d487330e645284ca78b5a0aaa2e8c523098a14522b0c51d0a76157c2e885608667162c1994ca581920092651c25f064531f61828ba498472f3c3ec4b958a9613ca350c0110d412e360e4852d09b92cfe239834b08152b962a587ce956f16a42a584f4948b00a42fc40078b16001a2e8c7cf12ba2d1a059c59b18461742018c03101650e5629584e280730e5401c8bd6948311d42074a3b855e2e3229cc539174128e62e28176946b2b342748ab6945f31c42ef4a0b886e16ea344c6891415283e59f855282c3283c51d816114891a265208161147104de3448137025a29b24cac01d06ad17fe2ff820e920706040968056905f04b451a47ed8bfe2c423f4c327075e0d7a1ecc3d107b231f23d6c5970b2a229a3c8c08d01420f7a007c021001e148428f8356832f0b8c4174121832e04823c6ca2f025a26523bec02106ad18b601180210c5919d605c83228c5b09e433a45f78c5a17da24fc8010fee11f43fa41a1893e2b92066c0cd1729067e23f878d0342067c3be478d8f1a06743f4477f8efe240c3c8819d0fd91dfe3bf880903361eb23bfc1a1033e1dfa650c5251789327e5af81f6993b1194244845c993703dc1474c998086075a64bc2c7039a32562ab828699230b14648469388521a4a072cc51004a03941444c9385620c1418f4c918a4a07343de849709ba0a2c197804101ca0092647c0fd16a132361df83848f8316343e04c8b8a421a7a30ac5330c2929f60f083148a7b29f429e85128c1b0f5c306431b86060c6a644c1cd190521ae1c1845a8c2b29642e7866f05ea19fc43545cf8b9e185452c4c87856a0c6a642c2ad16a1320e1568b8c9903010c519427d8cde191c26c827d07f901e60c5841300f106d610781b50a25293e15a8a4e988714ec2b04c118a7614523b8c4670ee12a6e027804d182129be2d7844694c704a40998a6293df29bc54d89ee8d6b1ad43814c1181e204fa4e7c2cb028521862f4886080b304a409389ce8013002402c47c78f8e16c212ec52904ba15822cccc630b020aaa278c59909e12a0e03f8c4290f711d460843a38a4a2a0a1d0c52110f5054e2358152838714b40e141ad8746171c1d04035806a06b25f4cc5117d12d2e2328b4a972301045c84c7f816213d4263836698fb31c4190435580820d5263dc273051131e60dc84d898ef149426e4c75887226a2639c31f18e30c2418380a498df0c1c2ee823f06412d2e24484b28d471a8c44946e388fa2d2a0d5c6e303550a9615281e7055531b608a82a694a701ac5294c6b8a4a0d3c54146e388ee1b8a0d5c5250356072425f84dc97df16b40f08bee816702cc0424c6989820d2426d4c6789c613742608354835716242928333035531962c0857905492fd623a8bf490f3024c24c41ab8a4a) (ReplayFast.packedGroup 6 0xb146564603856631f2300c4c5156d01e609580788bfb1474608431b856a0c6a2fdc46f143517e62338bac8a73147c5c3418f8a3a14e20adc18f02b50e6605b83988837109c20d4035809a00d22d2c5a514cd17de1f98c2a8bdb166c5a04049809230622f1c47516fd12962528c388ba724ac49f847f126916fe0d881fe820304040ff4397807a0cac1cb83568b7715ec50044e98976140421284e88ac3304c26c455b867e10bc61145578976305427f8ad5040d155629483328a93043c53c453385fe2b02287cb6d045d12462488b8e89d313a459d44f388e219f2274cad509a9092612481fe89cf11bc2a444d389121f3a014c02913d512ae1dd8b928953152c5d0851b0a4606c2158c2c705611296252842d0866246a252c795084a1e5a218c431180e247a242c2b9055e0412231c2e3102d091e12381e2886f0b9c3df4423886e17021fdc031027d0f0632c866502d612a20edc30503b50ece28f84e280c3018441c434384da1a1a030c423107500be01783430bee01820b2c16509e90ebe214822e875b14144ad4377942e000c1bb80b082b30bcc173883082ab05540ac819308b50e1e0a583668023004400f810286ef091c5c04361910e21f419f887e86bf14ec509434d85820a1a193c5a90bbd0c4e34185de86230bdc17f88fc85fb148c34f42fb858e2f92168c26f0f822fb2164c529000d0aee0e988748563155c14442a990020b9c46f42858efe2a62061c48b018509fe011820f048a1c6a118c2c5189908961e58554842f19bc30e827f09ad085629d85dc84270fbc5f742118e0e137a103c33f09a908161a685f083df09bc15880f3051507ae0e38a3a83cf14bc11641db84de320c1568b690639053617088f0826f05345128a1f0422288206dc13701b506ee1ab81ad807a05f20d4c2ff04da043c21685ec834f10945d1419b8afa15ec07e8a41051a0cf463c418d85ea2c720c4c57d1835060e29786d282cb16042bc82a282c314b40e4816482bf112c300414d829a2b0c10a8ab0829b085c1098aac827b1f94409896112ad04d62a983c10a3104c62908ba0825f148c1164113817a044a094c5d50a1e1612091c5db0af2144a08dc4ef06bd044e11f8b628223065409141078a52096c52841018352080206dca99138e04c452b40c388d6317a060c2fb094902ae17682e10fb5029e17582ed0f7d015647b82e111b1000628e86c30dde14ec2b087cf0abe11e42558000800b015437682ef014e001439c8c310e09029e02a82e105d61ba2049c0fd0125015602a80059952001204dc1e103fd024e23a8bf6800b001430f875a810f0fa406e83fa80ef0abc5a8407380d201b442f404582be058200dc06900d60aa2002c005012e00741b340098a5e2c8a002c00500060022002c073000a0254049801b03c6213c18580770e661c9439782c70dea1cd40228a3480ef001442782e10e860b1c6584073800a0024031c2c70de1017e2be858109e5002600287330012089442940098dfa1cca002c00500121c54171873280ab096c025c06900da2192014ca97025a29aa004c009000600a416881070126006408d800d00d6040435f8055009604a40998a4c80971e3451b4029800600240258095012601ac37a831300521c943a2871905fe2a1a014c6f1012a000c02a800d0036078c0ff81fd0052096c65481d6808b0be417d87168053000c37a804b00aa025400d81e303fa021c04983130012025c2a980290d361cc2014c4ff00521cd43ba81c905ca1bfa014c06f00d2017c036806b0a662a145458a8f142a2a4411882fd075e029c5224009809601cc55182d10012000c3a28725012a024c18880970e322d3c17f806309361cf4540873e8013025404980731546012c1688311012e0024174870105f22d3c031849b0e122a04386400980e60b44551804b012a024c18880030e6a0114037806900be01b4426872305ee2b3c5668a6b158a289c1d783270306030c0538029001208142fc4073820e01ca025c09501260adc2de804b0b460c52039c097012a024c044807301b618bc360809b00ee1afc03781290266298c52e844b0ea1026e02a86bf026a26ca039c00d00320404037806900d602ac0398a0d01360bc4359409b81361ce404a80690036066c5048a3f014e00a415d886309ca13a40f18a3c8157003400c81010d5a1b5404d82e90db1026e0498019056e0b3408d86ce80ef025c04986c1086e125203ac52b10b50016654800480e7026c344404b931e26ba002c00500961d7a033c57d142101962e0813b169e15f4164406380de01ac2bd846308ca1182025c6f3169e012c044800d027a0172025c089001a16fc168805c800b0014001875e800b0014097806300ce012c274877709d22d3c142874105c21cba025c0950036078c04b809300da01ac4eb89b90096154c18a89d90ed60b6c392871705f61cd2025c0950036078c03789db075e01a44c4806b137201b44eb804b0126277c27387770a2e148c29085bb0df21d9418a807300ee01d403289d880cf025400d81e300de01b42e580670156275c4ed89df075e0c9c27382330a6e21dc33b40ab89d21d62033c06709d21ddc27486f5059a0b1c3a0808785d21c3a039c06b1372024c00c80c10186265c4d281390235019e00c8093012a006c0f1806702462692033c0950036078c2e5806713ba)) (q (ReplayFast.packedGroup 6 0x1722094c1b311ad046e094811b0b0e2d1c28585c8823704a41c6811b06e7233415ec2e5106d046e094838d023608d646981b185ca20f208dc11b0b520af208dc353027a105c08d8169919e0b9441c411b8362172c19f8adf15e61ad455e837106e608d40b4850b15fe2ddc57884ef02361326330853685b3236c4ab895305b2164c25d8612882f1b6446b438d8a46196c09e8417071a233220bc5230cb604f41a984170a4613241c688ce899b0b8447644c98a46112e19f8168882f04f446b838d8b9225dc169897883670b8447a41298252161c2d182fd0fd904a620b82430d3e0e3410781b3089604a4341444b8992170c32d41298486083c26681b306a604f409485130b8617fc2eb86b50cd60b9c46741298bb204a44bb897f0896260a1c6c38d0d3f0b9c466438d8a460d4c5db85750a26152c2a7813d12fe25f41c6838912ea260405b83de8d070b9c469466b867e0b9c46b441784860d4c33585c30a4617fc107858f0b5616a42d185d7003e008c0888369027a105c34187f50fe21fe43f7833f0d691a0e0bb80d901de1a0c41b82ef10f91a0e34188d305c6220a341c13d06a61a0c35a8c0f07d20cfc34f46b595fa2bcc2258a8c8d3f24bc4a784250f8d1a0e446887f11120d8444384e91101105e2528445161a29fc5838a951606105c225892a8cd71a7c1a985c90aea144c2ec854b027a25fc4bb898312fa112c49b8c291239197e4938641129d185600583f510d600922f8c9530cd6244a27cc00b148512b624485da876f002c61742cb88d219ea148c4cb19190896341865e83ef147462141d788ca122421084b081bf234421288ce813b0024413408b8a96230a028c79909121e8a027c00b01f2314a00bc4c50a46146c0d88b9c801713e400586b5058607dc00b404d89fe1852005c6db0116002c2c584750b92013435a80fd0d720edc147404d8e0613e200bc6eb05ca1c9a005c00b0d7a1d7406f800b009e013422280da8017027439184f904ae1bec1658051009a07f400581cd05de1c4a005c09d0e4613e412b86fb0596014402681fd0016005c0eb86df0dc1027627c809d044a0b043804225844a1c8c27c8051009a002c00b82570596075c0fe42258d6a13e4028804d05821ba20e9c1d30a5a315a04ec4f9013a0b0436f86da82130b0418f409d884213e404e872d044a1c84084889d063e11e414882f50e3d0a46396872101b213e43838a4f091217c43a58bb30c8e1b7414842258e5a089421f409d8e4613e404e808b00a2013400580170e5a1cbc130825703fa0f7c0eb8b710b1212b2397c4f90e46027413086868e5b0b2c27c47238e461ad2392c52108de2f02391c4f900a2013415f81fe8dc30bcc37046db8db60b9c3934703857e1ad206fc4f90e960b2c15f86bd0e06037c3a74721809e013409f471f94d21d8238cc47917e11bde37b828c8e2f03f45d5858314811c5607e8bab0b061032387c02b12051c3623685c88e1311e420d46df809e013436f41f789f20144026825703ed1c1e21c8701809e01340a146ff8b0626a237ec46717991bde2c1840e866714b419946ed81fa06120f3c07f03cd07de0e381f68dd307340fe46df81de04fa35cc0fd14821a262c182888c1f119425944f98e6e0b8439344af8a522f0221dc46d095d0fee25d84ff09a90d9e03f847708f22c7c22842259536215438140358596162c5f08bc70d721ba43768b510ee6160c2be858104e606e4210843908760fec610803506ce2a6c3a9868900a213e411286df04c207fa112c5f10b62014430786f716de08922f8c5950b2e1c7a112c6910d2e19bc2f484d9044a0cf42f887468dbf0b9c36f46f78c1e1bdc45f85b10b2a1db237bc6910cde1f2c3ab460f85ca1bda27cc1ff09f2098409e43fb85961dcc5f085830c1e0fec21b86b88df30b2c65146ed81ee0b045a8884e8dd303dc16086e7178d10de17284368dcf0c8c0f881448db30b9442046d58a26146412285fe8d130b9c34446b981ee0b043b98be10b061ae452086d38fb61b1617988268d730b0407b877301ee2f1c02182c116a21ae45f082730d8a1b4c39380248da703dc5f085830c1e209c1fd86cf85e61f6a1fdc0f705822d4423a817702fa1b9c1fd46cd85821dca362c27117c11056295834b08e610520c2c47508210056010801500ee061451d4455900e20142408808877f11541df833682bf0e240af43f587ea0fcc01246c18a4613341068514876f0edc0be46bf83222e5a359c47d08f624ca030c84700c210bc41f46af809a00cc65246ad919618ea34ec4cb0706146a27ec3bd09f91a6e2e3851882b305643f1868985ca1f22343c0bd07c11a0e250894708561e82030c061109519f618282ad063d19de2c183ef07e230845d54665867e2f24103465f894224c21d2c57d0b0213d21cfc3a50d8a0e7a098c37d0261197606088de8cb7152c5d0463d801a26521ccc1c904b60d6e5fc835b073208b231dc13d15b518de5ad888c8c6b291c02c8a648c670be4534463196ae202a317c50511ae189617387f8819f033c088415582aa118230fc2ff16cd0d9e1de83670146196c2c0857d0b06162c28985230bfe146a073c0e701ea0092254c4c5095117361658b548b37166c2e6453d8a3a14f22fbc57f0bed01260248624895702f4255461d8a5e1ada307c473184918262328caa8c0f) (ReplayFast.packedGroup 6 0xd7c45183430d22242c2128bd281ab0b8446640d38006034c28e853b1789034e06984cd0362035419f811b11f623dc27488ee82370b8406940e38016147429d855f03ee1bbc091851312ba15e410a40d58366034e00188d7119e234c46e833f01a6233c1af80df15ce227a069c8cf067e234c46780df0b722084326858d0d322f4c58a88d9113e16a4262818f04de0cdc2c240bf85ca0b8c4228079111502a6423807984ae01ae15f8322802f194c190400380f202fc16d8079017e0b7405f800300f202a400b833f00d624ec49c83fb05c219cc478864d0cc210845d1892a80d7005c19f800300f2168c2c3814700d60fa40718661084216e4322865708a211e43e78a5b0a9e29840c880d301aa055c2c28507059e032c22040e380f2017e6058820802f02fc03c805f002d02fe001807901520b5446640a98b46161c57284c508ae064c2f9858480f3000c03c854b098a16a42ed85dd0332115c53085f30042161464685c30a2501e609e8079121a245c46689151212244448983e909760b5c3704079827a000c0ad835305f601e4492892105c20b8c173844b0fe211c40b7817107b6247c1e58af714f6292c5158aa7068202fc09380a90302038a03cc00305f604f40ad814706a6172c08d833f14ee062c0b9814d1272255403c82070ad2156c4a1847105ce1fea0c5c33f1276254c03c873a82e7056c19f8a77067e25f40a682e50b92148c421414d867e051c2e583fb0ce21a5c03c8bbf127901e6339864d0cda195c1f48a890b7211441fe83710826062c03c86050c52120c1b1849d07b62bda08dc2fb0672005e11a83768007000c2bb857b0afe160c08d8337029a2b942a5865b0952005c0a583c30b49053608d814d05b623320a6c11b05aa0b74001857f02360cdc17e85c70a3201b4289854f05aa15ec02f814d0b7a0b8447c414d82e60b540a682d505c209a427f88f685fb046c16a844b02360b5400183e5071a0cfc1df82fd071e19ac330893908421b941fd43bf871a046c49d82fd0cd50e3e17e866b02990e36001811b05aa15dc1c642d591ae0b54467411b8362046a1c6c2e5176e210216cc871157108de21288d083631a043008b290951046e00183e5027a046c48b88cd122a2424488891309760b5c2bb82e5176e20da08dc13d00060bec08d891d1242249c491844b066e08da08dc003027a0bec2bf83e506a606c42e38339067e2a3419b811b0a2624ec16c86b50bb22b7a19bc57b066e0efc5c441b180060bec2bb83e506a606c21bbcbb7082d06c609e82e506ee1724291841710860cfc0d88a8c86ef0b8447a88fb175e23da17dc8d70a6e233a16dc2e505c220dc16d88ea85bb0b94170883905b623b2001c0030b46302c2de882084d319ac16a82e107d20cfc13482db859a2faa134c8f7104212ec17d81eb04d222842cf861285ab0cfc46988db11b21ba41fd82690ce619342dc84210cc20e3417d882082e7002c16682dc80bf171c17282e105c60b9c42088f5110e1fe416181c714be05cc3b94003800617142e382d50b5213142a5865b0b0a2ca402f42d5800604f416a890d122e233448a89091222244c1f484bb05af164c17082e305ce23ac43e87ef08e2243c2178ad30f8e1a4406c8343190a228a16ac13d00060b6c467892112460b8447682d51652248c49282e70fe211c41ed891f07962a4c58082d705a62b245748511060a2c2c0d184ef157d0b56493891d046f12ec2c9892505ce1fc423883db123e0f2c5828a93089a0b5411b42db827a0d4c16d88d7067325344a7813d05ca0b8c1738841110e1fe423883db12820f2c2178b090c0e112216dc33f151a046c49d88db12ae254c0a485930ffa156c23889448237046c469893d1272164c2ad82e7126a11c43fa411b867e2a341f485370292046c0d887fb08e20f6c4a183cb15ed06c625d873b036219b208dc33f02360b8447b411b8e760b84338811b11f61a5c56941b185aa0b4c2f28adf0b26167c18288b28237312423887e68007046c59482db0b0e168c54e83850672161413481b10006233417e82bc83632b942a58377168d000e36d800311a60bf40d8400386de0fa437486eb067e0e3c4a986c3097610842b8859f000622c21c7c33f07d20bf4276866108420fe42dc81490c96191433886430cae0fec2f8838f089e1fec4a183c908f22272375c2fd0db11ba61f488d711b6236419f84ff09760fec30986730b3e193444f88bd0b710b6e16d88cd0dc30b9441b852305c617242c6887c85b7046c16d8b290d011b7e46b88dd113e23542cb855a85b7046c16d86db919e112e17286bd0a4620e216dc44b027a0d4c16d833f151a2b1c16b853685b7105c29182da8897143422588cf0d7b0b8c5e0887e889704f41a9844b05b50dce17088f285b7235c2e482358b1a08ce17188868237046c11982fd06e60bf411a82db082e05a4335c33f0cd61a7e46d82e5108919ae2768661084216e4325867107f6236417288428cc3168c5a444ed871a132617282e110690e3641382eb11750b3e00582cf0df231ca16ecca318e508ce08d838d06e60e3416d8353046608d216dc4c50a96146a119c13d082e05a42e583e9067e2b1c35a8a8d15e60dc429b82db05ba2b7c2ec851b15fe12e426582330c262ccc57884ed09921fa229bc33f11ba142e46c84e911a10e3629185190aea)))) (q (q (q (ReplayFast.packedGroup 6 0x2f04024822b000600e4234805f0a4e012c5e081db009100e602f8049000600e40da846b05ca1af42948838807300e4134805f009210dc29d825c8073000c02f8269001611ac29d851d0dde2f642b98575092208542ed851318e211641328a39187e05e401c85628187002c235848908be227406185c90aba0f62134c04904d20af617082e70fcd09a613484c90091069e4238837034e20ea134c0030092017c15e81b308d614a425785c906a6232c21f826912f50af602f80490006030c38584c88187002c22f84890aee15cc061854684d30cfc5ed8360849b16345ec40bf94ea2bd457c8aef103e317202fc05f16ba02fa0dac2e70fe105ae005889d02260c8a08dc7911139017e02f80bf809202fc08d81b482470b8447d411b817e0124001811b05ca0b8c422861d1115046e05f811b0092000c134816b057a11e446582e505c6048c16782d5060a284c298824d0b2a19f4440424d8a0a16c434b85e90642093455d42d58f5a14142d886910d322f3c334833d094e0f2459e42bd9196225c17282e302460af42cb88230c3a214215ec2e505c60b3c28285b105aa08ac0ed852f05790b562c682ca859f20fc30e8884857b01fc234869115ae19bc5e783e50ada0cf422d84d700a60de40dc8687045909a60058003017e122422f816b0bf62d2c1e68a2f0af62ef20b5c003017e0124264861d104102fe0248003017e0b9c3f8846b089502fe1a9826907b602fc48b89570cbe251c1e5843f11962bd205fc26902d6046c0248003017e232c17282e305ce08a441b887d0fde16342358bb684d305ac02480bf000605ac08d804905ca0b8c1738269108e01e44464269891209a4210842517e21fca134c5050912225c11488a30fde165c44e8bf10b620f2434b85e90ab21114160887c8453141416c416b8092133408d804904520b8447588fb1892049c0b588f28453000c024846509922ee4410411b809208cc02482e111ea01e436c404980922d7408d418185de209a08dc05f0093000c08d80490a4e1adc42b82ef104e012c17887da8093000c46b811b11ba233c39488cd0302235429f816b0a02236428e80488303233c19f88dd09122314285416b867e156c2b4856b0dca135208dc8dd11ae000c46d818b023606040b5889f060a225c50984890a6214fc46885950b621a5c430832082d711a446787290b2e05ac42b82ef104e14bc17885c90fb601fc1148b1711a908a600585730aee122430485fb145d05ae467816b07ce23420c0c11b11ba236c0c588cf11ae000c1a988cd067e060444b848907b6235429f843f03af0f2c57a418191ba235c36f889f0b2e075c0b7c8710fb1046e41088bb0006046c30e816e8237233c00188cd02360bac0f588268237235c19f88dd03161b7c24486b101162362001c0030b4616f408d40e383261f6a04ecc1d0d75000e0718003013a06041148436846b15f42c08271042a2c442fe42298006027407181810a4e04940ed4181904e1b3c29381250521058e60e878681c7000c0c08003013a012c071816284170b9c3ff417385c62232071c0e30455058e001809d11a623740b181730a7d058e10588d50096058c3ed420b80961f6c293846f1782064a025c00b0012096c02582290aea15cc293853b042a14f410585630c1a176a0bdc07f150605ec1b7845281c712bc29d852701c60e4c2af420785d2221a0b9c46f07a6108425b409d800602740c0416785ce1ff204ec167000605cc11a809d03b70b94231409d800605cc04e8167046a0b0c18f830903b610dc23b826883b70b0c2d181db02ea0c7c1838309165a0b9421b883d10461e04220800b08ee0f54103883a85230bbc42b4235904e08d43674269980603bc121c5f302ed08d623b8c8a840f1c2444e4167813a05cc2c380030012059c103822b85c62e0a103c173013a0b0c5f541678b0e00243ed816703270bc442b41678b0e14bc2f788d511a600243ed82c3165a10840b1c8d108f6059c36e86670c8a058c60b416782ce0f043f0409d82e6161c001809d05c2132417380090fcd02762c388bb01560bac04e4173800605cc0c0c8cf02470b9417182e7107221fc09187f082e7000c0c08173036a23720b9c18b02e60b9417182e70a0a211431b812316ad062e46b850511b5060608d80030302064c0c581b585ca0b8c1738847111a048c3ff418b8006046c0c0819305ca0b8c173818b107a220c09187f483170b9c17182e500060fa40da8705102e1f4403f80090ae6062c2db88848317002c0c541b58cfa16341f482e70a4204942f787d50fee165c21785b10d2219641a184bb0ff6196c60f808a8327236c46e800b11a60fa4394816b10ae0bbc17888270fb601fc00485b70ae623540c5c68d011a02842478a2e82d719f444f85970b1a148409285ef0fb614fc46a87c70b62036406e816b0d221e1c1f1866f178e11e40dc808b14b223620c0c00311ae05ce17282e305ce210444387f902471634004411b8006048c08d41718a5e01fc1154123899214bc091411b800622ec08d852f02df0bac413415785c2049a0a6c8b10a0a22ca093c8f90a0a23ea091c2e105ce208409287e6823722ec41081250155034e12181b5066e1fb2001c0d30002000a06acb85052217f2069c00301a62434466890901aa23ac08d854104ba0af208dc9171226164c48884bb07d2) (ReplayFast.packedGroup 6 0x2dc3fb80e3015a1fca085c00f000203ac01a80d301f70b9c3ea405f805603ec3ed81930056235407d87db01d6000401a8787086a067402f88d081f703ac00780010aaa209c1778857006a034a015c02b01f600042c5800f08da0ea421b40fb805600042c5800f08da0ea4369402b8002162c00780eb08da0ea401580c383b60a4205bc8d70466235c075800f000200d405b80d30c4902de46b800f000211b425786d8805711b4257858b09ee030c07e80b702ee15ec1f8802a81e30b9442340eb8002003c2768555002d038e007800101a61dea06ac42d11a1034e2c5847501fa17242938447016902fe459842d114d02f606980d4815b168423d83eb1686194432c8343161e10dc25d836f06ee1fea045c14916e9015e11580e2801f003c17382f110ae003c17382f300ae209a007c00f011602ae11587da8117003c3ed843700af01e402b403581ee00d2034c33d0fa5015e0078016807b103c37b83f107de07440e08024802f02ac15e88ba801f005c00786f4805f13e428d400f801e0b3400bc001002e11d42c5867a80572984187848f0bbd005e000800f002e01a401e80f107b605741fb8447044a00ac2bd858307da0fbc19b840300ae06c409e836916122c0c57d8b07145a0e2419280ad005d015e00080f1044a111c07d80eb0b160f6c0b68085011a024408e8387092a022c05f813d161229fc5818b07152a057c586402b802e00040078069007a03c4112844701f603f41ed8317102a1a8412e8c99021628641bc85a9027a2c2453f8b07156a02f40ae816d16be2a545558a0702fe04b4015805682172324007403d88ea162c2e480b5088e05f4085857b0af22904350803d072e20ac329808f0642083c2ea851a821711d40bb810b07da0fc408d410b88ea05f452086f9105502d623a840d08220fbc0dd4069802e0f6c007800108ea162c2e4831702ba042c07880fb00d215ec2d585a91432111c1128815027a2c2453f86a104ba2c1c05a80bd945a0e2c3c9890b021e228a05acb5f04462aac503870f156901a6000806907da042c07880b5002e003c223860306f101a6000810b01d603c400b8475017a089403481790237298422b85de80d3000420080fb01e2003c23a858b0b920c5c0ae806916be088c110821d014e0c840db83050d16077409e8a07156a29fc3878aaa817b000408580f1016a005c00780bd08ea111c1bc889714260f1c6228494817b000400b80bd1029042e007800108ea162c2e4810b0af629040bb817d00fa08841cb8357064200842eb85f914c1042e05a800f000211d42c585c902160fb4520817d00fa08841ab8321060a18b2085c00f000211d42c585c9021605dc0be822106420c245308c6100420c9a085c0170002042c22381848217000423a817d017b02d400780010b1601f41ab88c90c5902d600080fd08ea05f4000800f01fa11d42c585c904462e9a00bc00f000211d42c585c90736046c00b857b0b5202dc07580fb016a122464e8b4b02a217e408583b50a1a0f7c05e813d071e04dc1718180826f205c18981b9026d02d60c4889d091e175c187832102f202d444841898f222f5c61e40b7973e290433c882b169602341274017823611d42c585c9016e03ac07d83af0312123c00b830f080205e45eb84b6802f0624247885909f2172463785ff0b0a0e7413c85f3060a005a1d7c489095a14242fc439d90b213e40c4848d091e1f142f985d9002f005c0bc4189913a177c5eb8a6102f1046e07e8189016f216463780b709120e7205bc5db0236153c05b439d891e093a1cdc001072711d42c58bb6871f08cc46b438d911a1e0c216888086f311d42c5840d081603ec3168356801f208460580010036003c41043778a46196a148c291104d0dce1b988d4801f003c000847501fa0d0420684ed0c0e111a091c12311b90c9e0788475081e13ac5fa803d06ad09260fe8b7d03f100de0fe81f9006e2df20c5c18b11b9003e0078820847f08fc1244313911a2c8444442138afe084a127c4750b1617241278c6102ed0c2e0b988dc816f227405280b7173d090e0c8811b113a0e6c433400f8252000423a858b01fa024c2e4800f048612242478341049f11d42078b9f02ee0e7401e877d061d090e00083270bbe178409e857d0b1e14c40cd8bab0ce219bc34b867f038e16cc47d8957049e211a007c001001e03f4244848f00ee11d42c585c9012603f4185808f04860d0423a840f07622e7a121c0fd08ea071c121828c801f000407e8077000211d42c585c9012603f41a0840f0a4611d42c585c90a42003c3508b110626176c2be857917560bec28d43138baa046c189401180220a321b8c88705e21fe21b1c5eb075d0d863ff84250fe5002e0058c7286bf002c1fa4341801619da073c00b01cd0ce600584f284a7002c12942bb80160aea183c00b0e550b4600582d085fb002c30542fb80163202089c00b02250bae0058bb085bb002c64842db80162fa2072c00b01c90b660058c5485af002c51942d58016316a167c00b18a109d600583dc84d3002c13a425580160952132c00b1775097600585e28497002c12541d7801625720dac00b164d029600580a4804b002c01240a780162c4a02fc47b0a1d012e4ab89170cbe075c4a34049814e1f9c1798834807323ec001c2ed0ffd000602f80010006017c01c84690a4e)) (q (ReplayFast.packedGroup 6 0x24c07e827b0a0a224c58d86a30d2214d423c866f0c4e01a403d83ed0ee217e4520814706560cf416f84d90ac206940a782cf0c32009c308407b91e201cc41e4069890201a2039c2bf0ee501a623a8bb9107501860048051005a017c07e85970002236c0c580690842224c030869111a619bc1f6819b14820cf439d84d909aa23640dc84b90ade0a3c03982bf005501ce449868f0c42165c58d86a3052614c423c81d909fa17e2034c0fd08ea1c540c281b900d1018600088930d1e193c030802b006a1e1c2f688d080c3312c351405f91ae04a401a803d8f3606a4497402d8012024c07e847500a2165c00088df12a2256417082e511fa212401e833d005a1f4a028c009113e02dc17082e505c622844118851006a1e1405f871d08ea03f401e833d000222d4456814d11261a4433784d9005b06e45d3400980120c2c0048001018600b411582e3111e21fc443888b10a2164431b82ff00be05bc2998b1b00a221f444485310262220a02fc421021621b2028c3e90b2205bc35187c710fa11f406c807f173e2212016c0090186000446b88cf113e215c46f818b0b3a0bc41358b6b0fb61a44347802d11a608dc0b78bcf119a0cf403d402d8cb20fa42f2827d09a20cf419f821701422332004c02d00be00b40438001005a0aa405b800900a20b9c17287f10ff201cc2ce816f0fde11a4087405191ae233c46d87db01be08a417988cd0c3a209a016c02d11ba0b8417280a911f500b6028818b005a0b9403c8c35108101460048001017a0b8417280c10842014451880e305fe042c35d860700c1038e07182c101e10146210892911fa30242178433015a2fc4160805081830b9423580c111261a4431380fb02261d344528925107209b417f853316361a8c0758922822716440b782e508d6043e2c68bc10596148c41b40fb91261a44313846b0eaa2534456884104da0bfc2998b1b0d46252c075c53108f2174436081530406185416f807d01f22b72060c00112a2256449488490452187448c40bd8b1a235c4678237113e165c0b782cb119901ee03f83a0801301ec02f807b0012021e0c5862f02cd002603d800901be0b9c0394009800201ec15480b70b2e002417f843705ce1a8c3f887f9093e05bc3f7846f1439002603d80b70b2e16c434886470012233c3ed88d305e6021c36e88270f0e036436640b781f6227a03dc00900f604f40c580af016e0afc17f80eb0182249c49e83e905ca211c05e87730ece1a9a060c2ff04da0b942ce82bf0b6a2c7434785311632188406082930a0a076442283a517c903c645284330f0903ae21080ad0d7603bc3738c4c815b216405640e3884222ac38e80ad86722fc203dc009000201ec4ad8927129e22cc46e893d0b3a0bfc172826d07d2211c05e86a70d5219bc3238659015a188c14a810f06ce190426c83fd037203640958bc70f4102f637180bd128d02b649383e9129e191c32c8bcf0dba0cf432f80a181b203c203dc00900020284348868f1632030407582f500f6038c056843315d624a2056c2f5015a0bfc084878681c7229421981090f0901ee32c807b01c60bfc17282d3125224fc4248a89179e21c41b7833d15062462075c001001203ac0878479075624a421980ac821f10845f888ca815b10843d18c09058203bc056410b8e320eaa075c009000202843478b1901821a4407580e281e311dc0bd40eb85ca03ac48e883d179e095c0e381e7185103ae15f80eb17d620e2075c2bf0c8e21c436e80d90ee6034c41b40e3919e21c446680d38a42049203dc6590c8e229444f88a900f62f3c17283e90dba11dc19e882301b205ea060c00112a2235c456893705fe0b943718841128202f62918471178102de0a688ac815f00044a883ad12b102b6238817702b60502050c5b316d622da03dc8a5116208a445140098012005a039c3610fe100b60c58157025100ae05b802b114100260048001058a00b4465843f061a034c0158ad0805b2f8c11881bd0396181c16280ef08e221640be80e502ee056c2f9813f013e028401888190a420dec5bc871a80130024276402b816e0c4445d4009888a1294000858d0056124c094800907b60dcc18684a3034202dc093402b8002129422280c101a6148c03981c7061a01ec12c81f5005613ac0b8807f01d203e450c820d004a02f41bd813d03162a0c272831106522b8c4fa8ae114522acc54f80af005a218a015c471000212940698523088a02b401584b50f22044c1ef83b50d1a086c28b40bd861a2bb405e8a7e80f711c400084a5088a034c29181c703ce2944116807b16be07ec0d180ad005612d41ef83b50a9a2e82015c30d08f2048401540ad894a02b2069c8b51166228444f88a9114e120431940ad8f2a1e7c056879a81830c343b98a1915a229b405ecc37016f197417b80c1116902b63d082290f2500ae015831114e227d40968a9e8057233c468841b11a5000600085a30b7a03aa007c53b0a3a02f410a400180562374078802b11ba003c00085550415017e10588dc8057017c01580ad05ce1b12056c00f00020b24341402b801e017c000802b01860b242aa87f48057017c01580eb001e000401a80d30fb61fd4164843680bf03ac02f80ad0c0619f40ed40ad80be02b40ed80ad001e017c0008555045502b6015805f02160b9c00780eb000200ac01a80d300be) (ReplayFast.packedGroup 6 0xf5c2b28531050a2a6427d8061033e115201bc0150a4a06ac0288071017a028401b81cd020a02a44cc868503d2023c0468c4081531dec3c1879701c21e5204ec005015100de00a852518ae005429284dd18ca138c028803703be16042bf809d035601c405e80a1020a2cbc06b40bf93da29240998a98817b0d2c5ee8b3e8153009417583470ed1027600284e3068e0992038ca6f00a3005405d81c90b5e1494028843f00e20d3c1a38005035609a416e87b90a4a098465085670152027205dca05002901c62d780150a4a014421f8005072a136c2bc83a305720bac038811503d2050a05bc46917361172028c00518d20d2c20a84db0986039a00ac051002a23d405b81eb0fad02de0288c0c816b0ba447b40b383d60122057c241009101861af8bbd08d20df4030839e802b0054280805100a902a6180831b056a00141dd80a50b9a02ec14e409d84c2321a028c0a100a101ee21b88d70a021fec17388d880ef0fb42338155018e1182039c05b054d01a6181831e80c302345fd405f85da1f7a02dc26f052e0474062828880af03fc02b401580a216bc02f80a100b601840348869071a014402f80a100b601840348881045e1a3c4478077002a07842d68073074a13d405880a906ea15fc1de83d10abe171c294845b103901ce2988b1d05f2215a034c1e10b5a01ea030c05b00a2017c050801500c222040348421084a027443f406980a2017c050801500d2078405880a907a20f0c511855e80d3014402f805b00c2223c059806880b7014402f80a1002a0ba4477805b085a1084518809d0f15016e02880a105d223bc02f88fd002a07842d6805b169a1a3c03b80730a620e94054837507a2183c4784073969a1a3c3278b1911de16442d68b1d17e60bd4478807308ca116c22e83bd019a166203bc1e108f213ec29880b1078602a202dc05101420ba4477805f11fa00540f082b900ee23c423285f700b602c405483bd0786116a02dc5450a8601a415c81e1000a11942fb80af0916016c12540af965e117204ec2b903c216b40388005013902a60f085ad18fd017e0f085ad0a82231427a80b1098e1a9200ac1e10b5a16bc5a2805f088e128400a80a900f709bc157807a8153128444080a9110900564478015015d017e5a281e105720184447888100be2212059c531031902be157828481532d34347864f16321644349859b08fe0bd429883a501620d74653810d083d02861598bb480f70a8c1538c59032a2dcc6194069857207842d680050c72266c15083a5078a045c2a280a500b7094c02d809a80c30ae40f085ad00e2001403040518b5e04f402885af05ce062a030c58d04de0184183806880ef0fac2d680770902160403d409d842631d45ef80f5060e2fbc1948c6280a3014428285af013a18c400a8636813b16bc171818a81330ba447c407b8b2216b463184f506ba14c420c86550131015e076802480a301ec471805700a101ee02b862e80ef12041f582a3054e0bd408680b280e716b41f2857f0b06318c155835d021a1072038c27718d9015e2d7813d03c2015c2d7800500e60acc18f8323015a0bd4180830304be108405280af125e01c449b848114d101ce00a8c0c80e311c42fb84870702116a02bc05700e225c4281896f002a225417188e080af01cc02b807100ee03f44b280d904821ec404e8968802b16b4120826f000a005415781e11595015e0398057113101ce038807b0482140c0028077002a036407e807312c6259c28187af013b0d8c4374073855e09bc2d681e105460a9c03980878606047203dc5af0466062a02fc5ad0d26017c29882f502c901ce2d7807280e301c43fc40738366062a038c62f05ce238a034cc6302962fba030c1cb03dd017e23f842909f5015e17188e280a30b9c405403d8ff60bc444440078012001c46e8017186205ca00bc1230013002400b82e70079002600480170fb60b943df8079045500f6178885705e601e44134017802e0026003800908ea01c2004c05f000e002404e80070012017c02b806100a2307430d8001007a01a4235802680d32d343478b190d2201cc03d861f00d101ee3cc81a9125901ce32384af1782149c17281a710710146003800900be01845a982f500a1017e003805f08e201c62c58bd880d30b8c440405f8012001c02b806100be3074252861b08f211145f8405f91ae017c46780690866058a034c471169a29a434884790c56191c44e84e70792233419f839100e20ffa030c00111be30c4171888e80af00240038057113d017e17a8b5280af0b8c6188850804f174c23e848112590026000802b0012015c01382e111e61a4c4774027804e001a02bc007000200ac004802700a3235434988d0804f2084238824c8013000446f82e111f9001e00388dd0416002400388dd05c20b9417188fb108e009c446402d86821032013c0fd00e5001e01380570002009c154801700a2165c0048035000e10dc173826d05fe1fe45ab8b6b0d1e1884291829303b20afc0e38257193e297a003c009004e005c01a878701aa000401382a9031601440048017006a1e1c3ed82f3104e2dac347864f11a217b44698523000d009e01380c307260022013c00908ea01442cb80fd005a017c03082e105ca009c2108715030a02d462381b9067a01fc3e98844804f03f401388f900e62112013c2ff04da))) (q (q (ReplayFast.packedGroup 6 0x1b5428f8006807f00fc008404180de0dec00f403f83e201aa017c5210e36132c0918518802301ac15f802f04a200fc641801100820ecc02881e303f9014650b8006807f00bc0288445012e073415f803f01b6026601287a080a3285c0e5802f057e2d3c2be8289020600845fe87250af21bd404b81bd04a2095c12f8261185a08e4082831507be1a5402887c4812f07940e68261057e00bc15b8073088a129431d402f805e0afc10080b5005e320c1a6827104e6095c11c80450232001a022c3b305ae2d92017cc31022a0afc022810d0132273c128825f038e06f405a831f032a2c4405b8725005e12dc25a85c708ca046c090854d093500be1ef83bb05fa025c01740b7857e01140a2831f016e0364086812b1196045c00a8112808b073409581c7087e1c9408480c506a60a0c09c8045025102c61ef879104120eec058404584a2079412f81c7037a02d415f8c93008a0a9c2dd8bd5162215e4023801f014a0dfc19d812d9036146a095c2bf087a2d3a094c02502b1049e0138ad882470914107412182362cac09a84cb035d046e28a851700de13e208cc2c31929031616080c5063d01961608064821b324c0864117857e2b6a08ac2c10645043605b831e81eb0f6c08680f4807f039c137803e80e709bc2d682a3060609bc2d68072822724c4493895b101e251a013c0270ba61acc4a440c58512031409f411183fe091c18e40ff8d0a017407f828e821f102406fc34501bd0436044809707c1015e02b8288810f09bc2d680868217203417388e4820f204417388e8820b028c30b403f850e0a2401f8b308083010414740fb8586170206ec0dd09fe12ec33240f5815606d406840df81be0a22029c05305ae060a072c8330a5a13742c080e4800b001456d40f18476078a072cbff05b1029e0e680a680e320cc2968c690386138c1a8807081bf160c06f40d181560992053c0e5014d03262be80c8814f024c05340cf81260342055c4c10155031614d80ce81831634168403d85aa00f201ac2bf018200d2043c1e1054e2d440628087054501060208b7a801316bc267800881cf286463d811e80bf20b402f80e681d707ac00b401b803603f41a08c2681cf20b446040e5812609d2064c58301923272071c4a5088a2b6a070c1cb00820a3a016c0930059037e1388057040a0b3a00fc2c5059e007a06bc2bf0b060fc41f783b681ab095c100401f81ca007c1db40a781fa1c5c52081d5014d02fe15f80ac807700ec05dc21f0c9102de0a18099022102d60e5882881330514062814280f7096c294807b020d020646381fa80f7068c0e380b680ab066418f402d81fa00b201bc03d039606f401b403d850e0a3c07c82ce806f013c1678288802309c400840058b5e001402a803d006e04f406a859700f614b40e181d3171a125c162858109820cf405f8bcb01b2015c05d843314e501ee02a803700f6140c34f407b90860b9406b4037806e00f403d80550102073463b8581166e012203dc03d00aa01ec040c0150a52041c0e3825b034608b40fd81f9058a2d7a03ec2bf009100f600a85af00fa001c061833300aa00f406f82f1010101f602a80150b5e030c01e80070102072417880df00fa095c05a8503013102d602a80b480fb14b403e403d807a00de0d58036807b030c2948055007a140412d80e106e101f60f3807d045903860e4835a81bf1fec28187fc81af236c28188d881ab00544578503116102ee49185031249015602a8161006d015605d80150b5e001c02a80c3039a035202ac0550091029e0e280a681ab001413a84bc80ab02ec00a85af000e015406140d188ea03f42708715081a0fc40da40c989120322066caa90965032635f85de818f07341184055800a015452a8b37069209c402b40c1839a326a05dc03702c205a427680c3006e073406080c3006e16bc25e833d0176005415f8c4d051e257c06c83ff0c9a1a6406382e5162a208a063c8d5113e2c943c340c1886e1b4a05dc2bf189a11140564037802a00962d78008802b00dc2d580150b12001425f851f140a14e45c687bd004a09dc2c280d101760a92012c51f097e162401240bf93461e7a03ec07d18cd02f6048826681770c1427640b7978607ea055c347195d02a62a7838481430324081403b807600fc0be40819116140c4444055839a020201bc01500c200dc05080550156005201bc015006e02a4050c0a105c6140c13d801511b202ae0b080c28143005425f8b8d006e028202ac503002a222464480548153018444540a185de065a012c02505f60cb436a4025839e06fc012409d863e12c40eb84b68103001426f82110982130c02b405188ca0142038c0570575014624584b2806f00540d58525073200542928037035601c402880a10f7101c62c484f680c3073451d4045856a0c0c08b82a0806f00542928037008a01463de8005055e09bc0e6849709ba0a2c260805706a9011600a81ab006e1f342928005056609846508567180a0eec12a4037802a06ac292805100e2128405e87bd18d6028404e8037055e12140548061133a033408c80d1052e0a6405581fb0392159c1eb83cf0102126402280b70fce127c18c40ab84c6096c0408045015501860f98a04806f005429287bd18d602740d5805100e202f405084a1000a00dc06680c5017607340e480a9017e2d7c34281f1008a) (ReplayFast.packedGroup 6 0xa1a00fc6cb0da21b242e786c68033005c00680590b02011c01b80130032181c0778c4d003e2e7c00dc0bb010a00c4010401980b2005c2c08047006e00342388013003600cc0e3803b0506006434e8049043216fa00dc059002e16040238037002609c400d40338506071c00ec27302fa00ec0bb8085011a0c3a00dc067049201340084019802e001400c4017802e2ea4019401780c6001400d828f039a005a00dc0050506018c5028016803301cc0088074801b016400e803700da003400c801b14a6171c08d401d80361c6c025801d066a0ca46008033800a018c00b4021811e040200ec01300420074011801b00b2132c02985130066171c291820f011e027c0518085187a126430a40538036132c029887300970164034806b038e181c025406b800a13b2034c023000a019c0e384ec80a70cac034401b80b2006c029806b006e294c0368095078a171c5bc818f06d901ae00d806b078a018c1b5406b80360ca4034c02f00bb07341d9405380de0cc401b403580460084197805d038e014c25581e680370164069801b192e01ac02c803500d22f9c07785830b0221ec1a9833b05b601b434d8bf6806b006c64b805900ee00d41a940778d722ff2039c08f0122154a00dc05900e6006a024c03102f9006e0028059088e006c35d804880eb08fc2a980bd020101ae02c806b00ea03bc158407580b201ac039c0c7005d01ae02c806f006e01ac19586b9000a10c4024c30d009101ae02c806f006e0cac35c844080b3010c5f28581171a010c5f2857d169e00ba02ac8e705c2241a020c083044d00be0028016803f015403480410dae016400f81bd005d015621c80f700a901a60e5882480cf080407881fc80b30a3c14380f30b0615f42c0805880cb0e0c1f9833a80bb14845c581230a2501662c680410a421b5202bc78f05c21e2202ac6ff0511013604781e2809700445af80b9025d00ee167827f007501260158ad080870014024403f86d6272c050403d8f521eac3d387b30f6a1e942ab87b6804f009c4b9896b08561eda01dc581059e0dec5c540338996146a013c81112d61edc45c88e912e6022c4b640118d0a0174019828e800f18d4099882e800b001c15f800510ba0a3a003c2bf000a001c07780f919460172002c027056e001c6188005004e00ec00882c3007a110418f8323047a1bd418a80cb0332090a01ec093021e1ae201dc007004e0b0c01e803f064611c4147803b173d00fe01382b7000e03e4013803d05860c7c191823d08e200fc05d817903221c4201fc2c3063e0c8c42c82870196194c43381910be61eec269848902d500f6003802700220b0c0028441006b027435c4027800a001c2c682bf004e216423883230022111407e86b902fa038461d810f0ca5009e21f8035088d001607d8c31000e012c0028477057e02b4013834700ea00f2013c0070096001415f803f009a02b41128027008630c41ac801d00420cb402a80c10c75015602a8007009a026202ac007057e013407380da807f024c07e80de804f001c002847718620afc056828f01d201ac03a80d0800b012c0038027039a012c0038027019e2ce402684a51862320c08f82bf015a0014016c3db007d009e013802d06a5012e02580610096001c376804d094a30c415f80ad154a039c0ba803d004202ac07a8005007f00fc3d040518a56049201fc931116600fc2a4404d81de2d62025c00701a6001c05f80070dda00442528c310096009400a82ad15b5012e1ed804a807f255c48b83cb128d009e23a847706a5004607780c4800f0afc003400b80b226da003c00b006a001c65180fe800f30c40138011190628140034011801600440de804d007e0c8a026c0e100de0cac028403f839a009c003825103ca06f40e6801101c2009c0058035190a19f403980ed081204f410c80770242148431e84f90a36154c33183bb08760192008c0270a7201ac00581b9039606f4008803f022207fc0ec85390cfa025c64280ed04de163406b84f90b0a0a7c18e403f802214e401f8027013604a2008c539004e001c008800b037a072c037805106fe14e41bd825f07be000401a802703ca0944052804d0706008418182190542048403385f51445013604380068023097c12881e50bce06f40e5803f004e002c008804d109e035c02884cb0676015411c80a080ab132c19d803501620d9405280570b8e102c22380550965015e11c8518809b00d4642867d00e603b410c804d00d20472026c26f054e16ec2bc804701420cec02840118a42004201fc1c701a9009e00580350232108c5a786f1192e0adc37a809d00ae06e40e581bd0af615e437980e7007e0144076804d07062cd4013404d86762ddc30a8027804e27bc3cf879d0f3601343d140a1877a04b202bcb4f00ae170204ecb4f0b8215f42048288812f1d543ad876309e21d6203cc1cd000d01ae641800680cf002c01a8447044a19f4249812680cb0004112802709262c3202bc57d080e0a22028c2cf00ad00fe344840e802311cc1d3400b8b1a0afc008803f19060a1c147884f0b0615f42c0827304e200cc05086af183a19d4032813b00f2014403386d506fe002c191825104720482033c5c70a3e0c8c04e86ac80a3004415f803f050e01441de832303da019a028c01100f20afc01f828f0b1a0a1c2c080330afa02840328c830b06)) (q (ReplayFast.packedGroup 5 0x3c00480010186001c410400b8002030c005800c801f0004185400d801a23d4002838e801b0004103400b83922812003c2b317d5000e41080018006018c0008015000a007430387dc8003001c0018001002e09bc014400180220002003c003055e005c01881610001000e00182c70b4e000c16386f5002d000e00e80030b1a0084018847714a6071c00c400380060054002800d0036003c001858d002614743778aaf006e008c003823500160a1a009c0010036004c0078003002a325c0e68061018e1aec223828f143200b200dc003002a001400d800d801a07ac2d387dc8037003c2c68c3b0a3e0002009c00f0006313c0e581c708ea03f4647801b02f9003e0018005001e02cc006400f80061bd400e400b801e00cc01c400784b607da001c2af002e00d40e3800301ca0002001c2af002e000403e80030502071c2c6852d171a01c424b85791721000e03e81c7051a0abc00b8007000603241628273023e16045c682c7002a148c005802b03ea231c097400b8b1a1bf40128bd0800f0abc03d4003858e01f40e38015055e0b141468273023e16045c68017000a16342918013034600ec0fa8003004e007c0038056800716045c6870d020e00bc00580030f1d00ee040812e801707d4005899c807315e42fe401f803e13fc02a401d802a0072017c4210216000c0174031800a00c201ac005058e00c600a87dc805f1fac3c7890711fe0374480402b8d7600f4221899c803301fc0b8820d0d5603e4027871b06f600d454140138a46010428c8515002602a200ac005002a16bc00c80ea804b10142e44019802a071c5024015802a018400a801900a2010a00cc015039a017400b8043014e2a8459c801901f2009200cc05d039a029c550851f097e32a4146857d0032145458885dc80331634146857d0b061b5419585110a9e2abc00c4025808a0b5c10785511135005600a802b005d0056018802f002a00942d780e2806300c401740338a7614742af88191622023c1dc863e805f16bc017402b804a00aa018c005015d00ae6478042805316b40f08bd50546065402d400f8a76003c2ed4025855e0092010c5210bdd005e0088016803f23941708904803300641c2869a8017015c005842700bd002e0058802803b001401c400b85da2402003c0070016267a00cc1ad0039005e00682c7005d00460e68a04801b003402c84710b1a2f64002830d002e016400c828717ce0a240dc81cd01d2047c0158021006e022400f80110051008602c8019051203f40068021050e0734065852106a606f45f28017099600fc032805900320a24006801717ce11c40348011030e0332010c01900f2) (ReplayFast.packedGroup 0 0xc00082cd17d6001406140018016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17731 : (runProg 6 (evenMask 217) (s17731,get4 s17731 0) p17731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17731 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5001 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6866,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2166,Z3413⟩,⟨⟨Z294,(R (R (R Z5354 u36 36) u100 100) u107 107),Z294,Z294⟩,⟨Z1317,(R Z7300 u80 80),Z1317,Z1317⟩,Z2413,Z3829⟩,⟨⟨Z487,Z5615,Z487,Z487⟩,⟨Z1584,(R Z7825 u116 116),Z1584,Z1584⟩,Z2668,(R Z4260 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z6682 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u117 Z1911 117),(R u121 Z2962 121),(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5207,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z6980 u116 116),Z1118,Z1118⟩,Z2242,Z3572⟩,⟨⟨(R u71 Z331 71),(R (R Z5431 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R Z7458 u80 80),Z1388,Z1388⟩,Z2461,Z3875⟩,⟨⟨(R Z544 u107 107),(R (R Z5666 u36 36) u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u126 (R u117 Z2806 117) 126),Z4364⟩,⟨⟨Z777,Z6748,Z777,Z777⟩,Z1972,(R u57 Z3034 57),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5252 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z7075 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2290 u100 100) u107 107),Z3672⟩,⟨⟨(R u1 Z392 1),(R (R Z5512 u93 93) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1432,Z7627,Z1432,Z1432⟩,(R u121 Z2541 121),Z4012⟩,⟨⟨(R Z595 u80 80),(R (R Z5687 u36 36) u100 100),(R Z595 u80 80),(R Z595 u80 80)⟩,Z1731,Z2856,Z4452⟩,⟨⟨Z895,Z6771,Z895,Z895⟩,(R u71 Z2019 71),(R (R Z3123 u116 116) u128 128),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5333 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1226 84),(R Z7198 u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2346 u125 125),Z3756⟩,⟨⟨Z459,(R Z5566 u93 93),Z459,Z459⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7778,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2611,Z4114⟩,⟨⟨Z654,Z5772,Z654,Z654⟩,(R Z1788 u36 36),(R (R Z2926 u116 116) u128 128),(R (R Z4510 u36 36) u100 100)⟩,⟨⟨(R u84 Z952 84),Z6820,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2081 u100 100),(R (R Z3261 u125 125) u128 128),(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5041,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u53 53),(R Z6886 u80 80),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2177,Z3446⟩,⟨⟨(R u71 Z318 71),(R (R Z5358 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1337 u94 94),Z7367,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2430,Z3837⟩,⟨⟨Z491,(R (R Z5653 u36 36) u100 100),Z491,Z491⟩,⟨Z1589,(R Z7844 u116 116),Z1589,Z1589⟩,(R u117 Z2748 117),(R Z4280 u107 107)⟩,⟨⟨(R u7 Z722 7),Z6718,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1925,(R u126 (R u121 Z2996 121) 126),(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5225 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),Z7005,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2248,Z3613⟩,⟨⟨(R u7 Z336 7),(R (R Z5446 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z7483 u80 80),Z1392,Z1392⟩,(R (R Z2477 u46 46) u64 64),Z3883⟩,⟨⟨Z548,(R (R Z5671 u36 36) u100 100),Z548,Z548⟩,(R u65 Z1689 65),(R u126 Z2813 126),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z6754 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1976,(R u121 Z3055 121),(R Z4874 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5257 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z7133 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2294 u100 100),Z3710⟩,⟨⟨(R u65 Z421 65),(R Z5518 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,(R Z7680 u116 116),Z1436,Z1436⟩,(R u121 Z2548 121),Z4032⟩,⟨⟨Z609,(R (R Z5692 u36 36) u100 100),Z609,Z609⟩,Z1746,Z2860,(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u84 Z903 84),(R Z6786 u80 80),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2030,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5340 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z7224,Z1235,Z1235⟩,(R u126 Z2382 126),Z3762⟩,⟨⟨Z472,(R Z5584 u93 93),Z472,Z472⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7789 u116 116),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2623,(R Z4200 u93 93)⟩,⟨⟨Z663,(R Z5804 u107 107),Z663,Z663⟩,(R (R Z1815 u100 100) u107 107),(R u57 Z2939 57),(R Z4594 u107 107)⟩,⟨⟨(R u84 Z999 84),Z6833,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u57 Z2089 57),Z3335,(R Z4982 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z6925,Z1077,Z1077⟩,Z2188,Z3491⟩,⟨⟨(R u71 Z322 71),Z5377,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z7387,Z1358,Z1358⟩,Z2441,Z3859⟩,⟨⟨Z515,(R (R Z5657 u36 36) u100 100),Z515,Z515⟩,(R Z1603 u93 93),(R u117 Z2761 117),Z4304⟩,⟨⟨(R u71 Z745 71),Z6725,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z3019 57),Z4837⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5233 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z7043 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2255,Z3644⟩,⟨⟨(R u7 Z341 7),(R (R Z5451 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1423,(R Z7520 u116 116),Z1423,Z1423⟩,(R (R Z2503 u80 80) u128 128),Z3986⟩,⟨⟨Z555,(R (R (R Z5678 u36 36) u100 100) u107 107),Z555,Z555⟩,(R u65 Z1698 65),Z2825,(R Z4412 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6758,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1992 7),(R (R Z3092 u58 58) u64 64),Z4891⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5315 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1213 84),Z7179,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2318 u46 46) u61 61),Z3718⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1440 84),(R Z7737 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2570,Z4048⟩,⟨⟨Z629,(R (R Z5697 u36 36) u100 100),Z629,Z629⟩,Z1758,(R u117 Z2866 117),(R (R Z4484 u36 36) u100 100)⟩,⟨⟨Z907,Z6797,Z907,Z907⟩,Z2064,(R (R Z3234 u61 61) u64 64),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z5344,Z247,Z247⟩,⟨(R u121 Z1270 121),Z7261,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2390 126),Z3780⟩,⟨⟨Z479,(R (R Z5590 u36 36) u100 100),Z479,Z479⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7801 u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2635,(R Z4220 u107 107)⟩,⟨⟨Z687,Z5840,Z687,Z687⟩,Z1873,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4618 u107 107)⟩,⟨⟨(R u84 Z1008 84),Z6848,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2119 121),Z3351,(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z6940 u80 80),Z1103,Z1103⟩,Z2210,Z3521⟩,⟨⟨(R u71 Z327 71),Z5405,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R (R Z7449 u28 28) u80 80),Z1375,Z1375⟩,(R Z2452 u107 107),Z3863⟩,⟨⟨Z531,(R (R Z5662 u36 36) u100 100),Z531,Z531⟩,Z1614,(R (R u117 Z2770 117) u125 125),Z4320⟩,⟨⟨(R u71 Z751 71),(R Z6738 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1963,(R u57 Z3029 57),(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5248 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z7061,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2281,Z3663⟩,⟨⟨(R u71 Z366 71),Z5506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1428 84),(R Z7594 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2507,(R Z3996 u93 93)⟩,⟨⟨Z576,(R (R Z5682 u36 36) u100 100),Z576,Z576⟩,(R u65 Z1704 65),(R u117 Z2852 117),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨Z864,Z6766,Z864,Z864⟩,(R u71 Z2012 71),Z3107,Z4921⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5329 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1220 84),(R Z7193 u80 80),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2336,Z3735⟩,⟨⟨Z440,(R (R (R Z5527 u36 36) u93 93) u100 100),Z440,Z440⟩,⟨Z1459,(R Z7763 u28 28),Z1459,Z1459⟩,(R (R Z2586 u54 54) u58 58),Z4072⟩,⟨⟨(R Z650 u93 93),(R (R Z5706 u36 36) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z1762 u100 100),(R (R Z2904 u54 54) u64 64),(R (R Z4496 u36 36) u100 100)⟩,⟨⟨Z917,Z6809,Z917,Z917⟩,Z2076,Z3257,(R Z4966 u93 93)⟩⟩,⟨⟨⟨Z269,Z5349,Z269,Z269⟩,⟨(R Z1282 u93 93),Z7283,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2401,Z3823⟩,⟨⟨Z483,(R (R Z5595 u36 36) u100 100),Z483,Z483⟩,⟨Z1557,Z7812,Z1557,Z1557⟩,(R Z2663 u116 116),Z4236⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6594 u116 116),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1899,(R u121 Z2955 121),Z4732⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6856,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2157 u46 46) u58 58),Z3382,(R (R Z4996 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5019,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z6871,Z1023,Z1023⟩,Z2171,Z3427⟩,⟨⟨Z295,(R (R Z5355 u36 36) u100 100),Z295,Z295⟩,⟨Z1322,(R Z7303 u80 80),Z1322,Z1322⟩,Z2426,Z3830⟩,⟨⟨Z488,Z5637,Z488,Z488⟩,⟨Z1585,(R Z7828 u116 116),Z1585,Z1585⟩,Z2671,(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z6702 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u117 Z1914 117),(R u121 Z2963 121),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5210 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z6983,Z1121,Z1121⟩,Z2243,Z3575⟩,⟨⟨(R u71 Z332 71),(R (R Z5443 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z7464 u80 80),Z1389,Z1389⟩,Z2463,Z3880⟩,⟨⟨(R Z545 u107 107),(R (R Z5667 u36 36) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u126 (R u117 Z2807 117) 126),Z4368⟩,⟨⟨Z779,(R Z6749 u80 80),Z779,Z779⟩,Z1973,(R u121 Z3045 121),(R (R Z4848 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5253 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z7076 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2291 u107 107),Z3675⟩,⟨⟨(R u1 Z398 1),(R Z5513 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1433,(R Z7641 u116 116),Z1433,Z1433⟩,(R u121 Z2542 121),(R Z4014 u107 107)⟩,⟨⟨(R Z597 u80 80),(R (R Z5688 u36 36) u100 100),(R Z597 u80 80),(R Z597 u80 80)⟩,(R Z1734 u36 36),Z2857,Z4464⟩,⟨⟨Z897,Z6773,Z897,Z897⟩,(R u71 Z2021 71),(R u126 Z3204 126),(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5334 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1227 84),(R Z7199 u80 80),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2347 u125 125),Z3757⟩,⟨⟨Z461,(R Z5574 u93 93),Z461,Z461⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7783,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R Z2612 u116 116),Z4192⟩,⟨⟨(R u30 Z655 30),Z5774,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1791,(R Z2928 u128 128),(R (R Z4512 u36 36) u100 100)⟩,⟨⟨Z969,Z6821,Z969,Z969⟩,(R Z2082 u100 100),Z3318,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5044,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),Z6894,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2183,Z3470⟩,⟨⟨(R u71 Z319 71),(R (R Z5360 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1338,Z7369,Z1338,Z1338⟩,Z2431,Z3840⟩,⟨⟨Z492,(R (R (R Z5654 u36 36) u100 100) u107 107),Z492,Z492⟩,⟨(R Z1600 u93 93),(R Z7848 u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u117 Z2749 117),Z4282⟩,⟨⟨(R u7 Z723 7),Z6719,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1928,(R u126 (R u121 Z2997 121) 126),(R (R Z4826 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5226 u93 93) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R Z7029 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2249,Z3620⟩,⟨⟨(R u7 Z337 7),(R (R Z5447 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R (R Z7484 u80 80) u116 116),Z1393,Z1393⟩,Z2485,Z3885⟩,⟨⟨Z550,(R (R (R Z5672 u36 36) u100 100) u107 107),Z550,Z550⟩,(R u65 Z1692 65),(R u126 Z2815 126),(R Z4390 u93 93)⟩,⟨⟨(R u65 Z843 65),Z6755,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),(R u121 Z3057 121),Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5270,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7165 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2310,Z3712⟩,⟨⟨(R u65 Z422 65),(R Z5520 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1437 84),Z7727,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 (R u117 Z2550 117) 121),Z4040⟩,⟨⟨Z620,(R (R Z5693 u36 36) u100 100),Z620,Z620⟩,Z1755,(R u117 Z2862 117),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z6789 u80 80),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2044,Z3211,Z4936⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5341,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R Z7248 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2384 126),Z3763⟩,⟨⟨Z473,(R (R Z5587 u36 36) u100 100),Z473,Z473⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7791,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2625,(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R u30 Z664 30),(R Z5814 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1816 u100 100) u107 107),(R u57 Z2940 57),(R Z4596 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z6839 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u57 Z2095 57),Z3337,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5194 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z6928,Z1079,Z1079⟩,Z2196,Z3498⟩,⟨⟨(R u71 Z324 71),(R Z5385 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z7390 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2448 u107 107),Z3860⟩,⟨⟨Z519,(R (R Z5658 u36 36) u100 100),Z519,Z519⟩,Z1604,(R (R u117 Z2766 117) u125 125),Z4306⟩,⟨⟨(R u71 Z746 71),Z6728,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1952,(R u57 Z3020 57),(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5234 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),Z7049,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2258,Z3645⟩,⟨⟨(R u71 Z361 71),(R (R Z5452 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1425 84),Z7535,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2504 u80 80) u128 128),Z3988⟩,⟨⟨Z557,(R (R (R Z5679 u36 36) u100 100) u107 107),Z557,Z557⟩,(R u65 Z1700 65),Z2830,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z854 65),Z6760,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1215 84),Z7185,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2320 u46 46) u61 61),Z3719⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),(R Z7738 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2576,Z4056⟩,⟨⟨Z632,(R (R Z5699 u36 36) u100 100),Z632,Z632⟩,(R Z1759 u100 100),Z2876,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨Z908,Z6799,Z908,Z908⟩,Z2070,Z3254,Z4947⟩⟩,⟨⟨⟨Z261,Z5345,Z261,Z261⟩,⟨(R u121 Z1271 121),Z7262,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2391 126),Z3782⟩,⟨⟨Z480,(R (R Z5591 u36 36) u100 100),Z480,Z480⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7806 u116 116),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2660 u116 116),Z4224⟩,⟨⟨Z696,Z5850,Z696,Z696⟩,Z1876,(R u121 Z2949 121),(R Z4620 u107 107)⟩,⟨⟨(R u84 Z1010 84),Z6850,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2126 121),Z3352,(R (R (R Z4993 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5199 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z6942 u80 80),Z1105,Z1105⟩,Z2212,Z3524⟩,⟨⟨(R u71 Z328 71),Z5411,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R (R Z7450 u28 28) u80 80),Z1379,Z1379⟩,(R Z2453 u107 107),Z3864⟩,⟨⟨Z540,(R (R (R Z5663 u36 36) u100 100) u107 107),Z540,Z540⟩,(R (R Z1653 u80 80) u94 94),(R (R u117 Z2771 117) u125 125),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨Z770,Z6741,Z770,Z770⟩,Z1966,(R u57 Z3030 57),(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z7064,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2284,Z3666⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1429 84),Z7602,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u57 Z2509 57),Z3998⟩,⟨⟨Z587,(R (R Z5684 u36 36) u100 100),Z587,Z587⟩,Z1706,(R u117 Z2853 117),(R Z4434 u107 107)⟩,⟨⟨(R Z885 u20 20),Z6767,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2013 71),(R (R Z3118 u116 116) u128 128),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5330 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1221 84),(R Z7195 u80 80),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2342 u125 125),Z3737⟩,⟨⟨Z452,(R (R (R Z5529 u36 36) u93 93) u100 100),Z452,Z452⟩,⟨Z1461,(R (R Z7764 u28 28) u116 116),Z1461,Z1461⟩,(R Z2607 u116 116),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R Z651 u93 93),(R (R Z5707 u36 36) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1764 u100 100),Z2914,(R (R Z4504 u36 36) u100 100)⟩,⟨⟨(R Z940 u20 20),Z6812,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2077 u100 100),(R (R Z3258 u125 125) u128 128),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨Z287,Z5351,Z287,Z287⟩,⟨Z1288,(R Z7285 u116 116),Z1288,Z1288⟩,Z2402,Z3824⟩,⟨⟨Z484,(R (R Z5596 u36 36) u100 100),Z484,Z484⟩,⟨Z1560,(R Z7813 u116 116),Z1560,Z1560⟩,(R Z2664 u116 116),Z4246⟩,⟨⟨(R Z703 u94 94),Z6614,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u117 Z1903 117),(R u121 Z2956 121),(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6857,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2159 u46 46) u58 58),Z3384,(R (R Z4997 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5022 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z6878,Z1034,Z1034⟩,Z2173,Z3430⟩,⟨⟨Z296,(R (R Z5356 u36 36) u100 100),Z296,Z296⟩,⟨Z1328,Z7342,Z1328,Z1328⟩,Z2427,Z3833⟩,⟨⟨Z489,Z5641,Z489,Z489⟩,⟨Z1586,(R Z7835 u116 116),Z1586,Z1586⟩,Z2677,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R u7 Z719 7),Z6714,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1919,(R (R u121 Z2964 121) u125 125),(R (R Z4801 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5222 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),(R Z6990 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2245,Z3579⟩,⟨⟨(R u71 Z333 71),(R (R Z5444 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R Z7465 u80 80),Z1390,Z1390⟩,Z2472,Z3881⟩,⟨⟨Z546,(R (R Z5669 u36 36) u100 100),Z546,Z546⟩,(R u1 Z1663 1),(R u126 Z2809 126),(R Z4372 u93 93)⟩,⟨⟨(R u1 Z817 1),Z6751,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1974,(R u121 Z3046 121),Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5255 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7078 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2292 u100 100) u107 107),Z3707⟩,⟨⟨(R u65 Z415 65),(R Z5514 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1434 84),(R Z7643 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 (R u117 Z2544 117) 121),Z4022⟩,⟨⟨(R Z598 u80 80),(R (R Z5690 u36 36) u100 100),(R Z598 u80 80),(R Z598 u80 80)⟩,Z1743,Z2858,Z4468⟩,⟨⟨Z899,Z6774,Z899,Z899⟩,(R u71 Z2022 71),(R u126 Z3205 126),Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5337 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1228,(R (R Z7200 u80 80) u116 116),Z1228,Z1228⟩,(R u126 Z2377 126),Z3759⟩,⟨⟨Z469,(R Z5575 u93 93),Z469,Z469⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7787,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2613,Z4196⟩,⟨⟨Z657,Z5776,Z657,Z657⟩,Z1803,(R (R Z2929 u116 116) u128 128),Z4536⟩,⟨⟨(R u84 Z997 84),Z6823,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2083,Z3319,(R Z4978 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5045,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z6895,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2185,Z3471⟩,⟨⟨(R u71 Z320 71),(R (R Z5361 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1339 u94 94),(R Z7375 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2435,Z3854⟩,⟨⟨Z493,(R (R Z5655 u36 36) u100 100),Z493,Z493⟩,⟨(R Z1601 u93 93),(R Z7849 u116 116),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u117 Z2755 117),Z4284⟩,⟨⟨(R u7 Z725 7),Z6722,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1931,(R u126 (R u121 Z2998 121) 126),(R Z4829 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5228 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),(R Z7032 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2252,Z3641⟩,⟨⟨(R u7 Z338 7),(R (R Z5448 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1421,(R Z7510 u116 116),Z1421,Z1421⟩,Z2491,Z3976⟩,⟨⟨Z551,(R (R (R Z5673 u36 36) u100 100) u107 107),Z551,Z551⟩,(R u65 Z1694 65),(R u126 Z2816 126),(R Z4396 u93 93)⟩,⟨⟨(R u65 Z845 65),Z6756,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),(R u121 Z3059 121),Z4888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5313 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z7173 u80 80),Z1182,Z1182⟩,Z2313,Z3713⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1438 84),(R Z7734 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 (R u117 Z2551 117) 121),Z4044⟩,⟨⟨Z623,(R (R Z5695 u36 36) u100 100),Z623,Z623⟩,Z1756,(R u117 Z2863 117),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u84 Z905 84),(R Z6790 u80 80),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2058,(R (R Z3232 u61 61) u64 64),(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5342,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z7253 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨Z476,(R (R Z5588 u36 36) u100 100),Z476,Z476⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7792 u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2630,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨Z683,Z5835,Z683,Z683⟩,(R Z1817 u107 107),(R u57 Z2945 57),(R Z4602 u107 107)⟩,⟨⟨(R u84 Z1002 84),(R Z6844 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2115 121),Z3339,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z6931,Z1082,Z1082⟩,Z2198,Z3505⟩,⟨⟨(R u71 Z325 71),Z5397,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z7393 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2449 u107 107),Z3861⟩,⟨⟨Z522,(R (R Z5660 u36 36) u100 100),Z522,Z522⟩,(R Z1605 u93 93),(R (R u117 Z2767 117) u125 125),Z4308⟩,⟨⟨(R u71 Z748 71),Z6732,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1954,(R u57 Z3021 57),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5235 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z7051 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2261,Z3647⟩,⟨⟨(R u71 Z363 71),(R (R Z5453 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1426,(R Z7562 u116 116),Z1426,Z1426⟩,(R (R Z2505 u80 80) u128 128),Z3990⟩,⟨⟨Z561,(R (R Z5680 u36 36) u100 100),Z561,Z561⟩,(R u65 Z1701 65),Z2834,(R Z4420 u93 93)⟩,⟨⟨(R u65 Z856 65),Z6761,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2007 71),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4896⟩⟩,⟨⟨⟨Z141,(R Z5327 u93 93),Z141,Z141⟩,⟨Z1217,(R Z7189 u80 80),Z1217,Z1217⟩,Z2332,Z3722⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1453 30),(R Z7751 u28 28),(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R (R Z2581 u54 54) u58 58),Z4060⟩,⟨⟨(R Z646 u93 93),(R (R Z5700 u36 36) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,(R Z1760 u100 100),(R (R Z2899 u54 54) u64 64),(R (R Z4492 u36 36) u100 100)⟩,⟨⟨Z910,Z6800,Z910,Z910⟩,Z2071,Z3255,(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨Z263,Z5346,Z263,Z263⟩,⟨(R u121 Z1276 121),Z7268,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z3784⟩,⟨⟨Z481,(R (R Z5592 u36 36) u100 100),Z481,Z481⟩,⟨Z1553,Z7808,Z1553,Z1553⟩,(R Z2661 u116 116),Z4228⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z6094 u116 116),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1893,(R u121 Z2951 121),Z4692⟩,⟨⟨(R u84 Z1013 84),Z6852,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2128 121),Z3353,(R (R Z4994 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,Z6950,Z1112,Z1112⟩,Z2213,Z3564⟩,⟨⟨(R u71 Z329 71),(R Z5418 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z7456 u80 80),Z1384,Z1384⟩,Z2454,Z3866⟩,⟨⟨(R Z541 u107 107),(R (R Z5664 u36 36) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1654 u94 94) u128 128),(R u126 (R u117 Z2800 117) 126),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨Z771,Z6744,Z771,Z771⟩,Z1969,(R u57 Z3031 57),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5250 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z7069 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2287,Z3668⟩,⟨⟨(R u71 Z370 71),(R Z5510 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1430,(R Z7610 u116 116),Z1430,Z1430⟩,(R u121 Z2535 121),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z592,(R (R Z5685 u36 36) u100 100),Z592,Z592⟩,Z1712,(R u117 Z2854 117),(R Z4436 u107 107)⟩,⟨⟨(R u84 Z892 84),Z6768,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2016 71),(R (R Z3119 u116 116) u128 128),Z4924⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5331 u93 93) u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1223,(R Z7196 u80 80),Z1223,Z1223⟩,(R Z2344 u125 125),Z3753⟩,⟨⟨Z453,(R (R (R Z5530 u36 36) u93 93) u100 100),Z453,Z453⟩,⟨Z1464,(R (R Z7766 u28 28) u116 116),Z1464,Z1464⟩,(R Z2608 u116 116),Z4084⟩,⟨⟨Z652,(R Z5717 u107 107),Z652,Z652⟩,Z1765,Z2920,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u84 Z947 84),Z6815,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2078 u100 100),(R (R Z3259 u125 125) u128 128),(R Z4969 u93 93)⟩⟩,⟨⟨⟨Z290,(R (R Z5352 u36 36) u100 100),Z290,Z290⟩,⟨(R u30 Z1305 30),Z7287,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2404,Z3826⟩,⟨⟨Z485,(R (R Z5597 u36 36) u100 100),Z485,Z485⟩,⟨Z1563,(R Z7815 u116 116),Z1563,Z1563⟩,Z2665,Z4248⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6622 u116 116),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u117 Z1905 117),(R u121 Z2957 121),(R Z4742 u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6863,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2161 u46 46) u58 58),Z3385,(R (R Z4999 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5029,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z6879 u116 116),Z1044,Z1044⟩,Z2175,Z3443⟩,⟨⟨(R u7 Z317 7),(R (R Z5357 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1336 u94 94),(R Z7353 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z3835⟩,⟨⟨Z490,Z5645,Z490,Z490⟩,⟨Z1588,(R Z7838 u116 116),Z1588,Z1588⟩,(R u117 Z2746 117),Z4276⟩,⟨⟨(R u7 Z720 7),Z6715,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1924,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5223 u36 36) u93 93) u100 100),Z35,Z35⟩,⟨(R Z1124 u94 94),(R Z6992 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2246,Z3591⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R (R Z7481 u80 80) u116 116),Z1391,Z1391⟩,(R (R Z2475 u46 46) u64 64),Z3882⟩,⟨⟨Z547,(R (R Z5670 u36 36) u100 100),Z547,Z547⟩,(R u1 Z1672 1),(R u126 Z2812 126),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6752,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1975,(R u121 Z3048 121),Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5256 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z7080 u80 80) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2293 u100 100) u107 107),Z3708⟩,⟨⟨(R u65 Z418 65),(R Z5515 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),(R Z7665 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2547 121),Z4028⟩,⟨⟨Z599,(R (R Z5691 u36 36) u100 100),Z599,Z599⟩,Z1744,Z2859,(R (R Z4470 u36 36) u100 100)⟩,⟨⟨(R u84 Z901 84),(R (R Z6783 u28 28) u80 80),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2023 71),(R u126 Z3207 126),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5339 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1232,(R Z7201 u80 80),Z1232,Z1232⟩,(R u126 Z2380 126),Z3760⟩,⟨⟨Z470,(R Z5579 u93 93),Z470,Z470⟩,⟨(R u62 (R u30 Z1510 30) 62),Z7788,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2619,(R Z4198 u93 93)⟩,⟨⟨(R u30 Z658 30),(R Z5802 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,(R (R Z1813 u100 100) u107 107),(R (R Z2930 u116 116) u128 128),(R Z4592 u107 107)⟩,⟨⟨(R u84 Z998 84),Z6826,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u57 Z2086 57),Z3326,(R (R Z4979 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),Z6897,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2187,Z3489⟩,⟨⟨(R u71 Z321 71),(R (R Z5362 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1340 u94 94),Z7382,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2437,Z3858⟩,⟨⟨Z503,(R (R Z5656 u36 36) u100 100),Z503,Z503⟩,(R Z1602 u93 93),(R u117 Z2758 117),Z4296⟩,⟨⟨(R u71 Z742 71),Z6724,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1945 u46 46) u54 54),Z3018,Z4836⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5232 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z7037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2254,Z3642⟩,⟨⟨(R u7 Z339 7),(R (R Z5449 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1422 84),Z7513,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2501 u128 128),Z3984⟩,⟨⟨Z553,(R (R (R Z5674 u36 36) u100 100) u107 107),Z553,Z553⟩,(R u65 Z1695 65),(R u126 Z2818 126),(R Z4404 u93 93)⟩,⟨⟨(R u65 Z847 65),Z6757,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1990 7),Z3071,Z4889⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5314,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,(R Z7178 u28 28),Z1197,Z1197⟩,(R (R Z2316 u46 46) u61 61),Z3716⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1439,(R Z7735 u28 28),Z1439,Z1439⟩,Z2560,Z4046⟩,⟨⟨Z625,(R (R Z5696 u36 36) u100 100),Z625,Z625⟩,Z1757,(R u117 Z2865 117),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨(R u84 Z906 84),(R (R Z6791 u80 80) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2059,(R (R Z3233 u61 61) u64 64),Z4939⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5343 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),(R Z7254 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2388 126),Z3776⟩,⟨⟨Z478,(R (R (R Z5589 u36 36) u100 100) u107 107),Z478,Z478⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7799,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2632,Z4216⟩,⟨⟨Z685,Z5838,Z685,Z685⟩,Z1871,(R u57 Z2946 57),(R Z4616 u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6845 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2117 121),Z3341,(R (R Z4991 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5196 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z6939 u80 80),Z1088,Z1088⟩,Z2207,Z3519⟩,⟨⟨(R u71 Z326 71),Z5398,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R (R Z7444 u28 28) u80 80),Z1373,Z1373⟩,(R Z2450 u107 107),Z3862⟩,⟨⟨Z525,(R (R Z5661 u36 36) u100 100),Z525,Z525⟩,Z1606,(R (R u117 Z2769 117) u125 125),(R Z4316 u93 93)⟩,⟨⟨(R u71 Z749 71),Z6735,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1957,(R u57 Z3022 57),(R (R (R Z4840 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5247 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z7053 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2280,Z3649⟩,⟨⟨(R u71 Z364 71),(R Z5480 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R Z7588 u28 28),Z1427,Z1427⟩,(R (R Z2506 u80 80) u128 128),(R Z3994 u93 93)⟩,⟨⟨Z564,(R (R Z5681 u36 36) u100 100),Z564,Z564⟩,(R u65 Z1703 65),(R Z2851 u53 53),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨Z859,(R Z6762 u116 116),Z859,Z859⟩,(R u71 Z2010 71),(R (R (R Z3097 u28 28) u58 58) u64 64),Z4901⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1219 84),(R (R Z7192 u28 28) u80 80),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2334,Z3733⟩,⟨⟨Z436,(R (R (R Z5526 u36 36) u93 93) u100 100),Z436,Z436⟩,⟨(R u30 Z1455 30),(R Z7760 u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R (R Z2582 u54 54) u58 58),(R Z4068 u93 93)⟩,⟨⟨(R Z649 u93 93),(R (R Z5705 u36 36) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,(R Z1761 u100 100),(R (R Z2900 u54 54) u64 64),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨Z915,Z6806,Z915,Z915⟩,Z2072,Z3256,Z4965⟩⟩,⟨⟨⟨Z267,Z5347,Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z7270 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2394 126),Z3821⟩,⟨⟨Z482,(R (R Z5593 u36 36) u100 100),Z482,Z482⟩,⟨Z1554,(R Z7810 u116 116),Z1554,Z1554⟩,(R Z2662 u116 116),Z4230⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z6286 u116 116),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R Z1897 u53 53),(R u121 Z2952 121),Z4704⟩,⟨⟨(R u84 Z1017 84),Z6853,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2136,Z3380,(R (R Z4995 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5201,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z6957 u116 116),Z1114,Z1114⟩,Z2214,Z3570⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,(R Z7457 u80 80),Z1385,Z1385⟩,Z2459,Z3868⟩,⟨⟨(R Z543 u107 107),(R (R Z5665 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u126 (R u117 Z2803 117) 126),(R Z4334 u107 107)⟩,⟨⟨Z774,(R Z6746 u116 116),Z774,Z774⟩,Z1971,(R u57 Z3033 57),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5251 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R Z7072 u28 28) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2289 u100 100) u107 107),Z3670⟩,⟨⟨(R u1 Z389 1),(R Z5511 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),(R Z7625 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 (R u117 Z2538 117) 121),(R (R Z4004 u36 36) u100 100)⟩,⟨⟨(R Z593 u80 80),(R (R Z5686 u36 36) u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,Z1729,(R u117 Z2855 117),Z4440⟩,⟨⟨(R u84 Z894 84),Z6770,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2018 71),(R Z3120 u128 128),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5332 u93 93),Z194,Z194⟩,⟨(R u84 Z1225 84),(R Z7197 u80 80),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2345 u125 125),Z3754⟩,⟨⟨Z456,(R (R (R Z5531 u36 36) u93 93) u100 100),Z456,Z456⟩,⟨(R Z1473 u61 61),(R Z7774 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2610 u116 116),Z4110⟩,⟨⟨Z653,(R Z5759 u107 107),Z653,Z653⟩,(R Z1787 u36 36),(R (R Z2925 u116 116) u128 128),(R (R Z4508 u36 36) u100 100)⟩,⟨⟨(R u84 Z948 84),Z6817,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2079 u100 100),(R (R Z3260 u125 125) u128 128),(R (R Z4970 u93 93) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5353 u36 36) u100 100),Z293,Z293⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7288 u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2407,Z3827⟩,⟨⟨Z486,Z5606,Z486,Z486⟩,⟨Z1566,(R Z7817 u116 116),Z1566,Z1566⟩,Z2667,Z4252⟩,⟨⟨(R u7 Z707 7),(R Z6666 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u117 Z1909 117),(R u121 Z2961 121),Z4750⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6865,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R Z2162 u46 46) u58 58),Z3390,(R (R Z5000 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17731 ok17731)
