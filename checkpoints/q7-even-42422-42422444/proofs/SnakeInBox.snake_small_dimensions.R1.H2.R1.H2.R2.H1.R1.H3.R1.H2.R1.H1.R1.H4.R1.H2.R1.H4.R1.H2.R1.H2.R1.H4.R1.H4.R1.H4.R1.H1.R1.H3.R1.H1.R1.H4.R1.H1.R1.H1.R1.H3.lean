import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082368) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 9150548925446248644652) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125705) (lf 891787499989942280) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 972886378143219782) (lf 811091) (lf 811091))) (node (node (lf 900799099506311300) (lf 1117021359777448042) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578930204810) (lf 981894675969933376) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916739) (lf 7969786150348663422988) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 1812127763) (lf 1117024657037197336) (lf 1812127763) (lf 1812127763)) (node (lf 101167016476820) (lf 9150566955237920948296) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510733373595) (lf 7231871356900223533078) (lf 121510733373595) (lf 121510733373595)) (lf 3342681)) (node (node (lf 85232590831888008332066826) (lf 1116994970222805032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 7305577260705321746440) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 7453277329477995986980) (lf 127008828350631) (lf 127008828350631)) (lf 119856096296984))) (node (node (node (lf 1138823) (lf 981894678989979720) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 1116992771199598646) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 6789068428839538032652) (lf 120410416455883) (lf 120410416455883)) (lf 13872496543862660726840)) (node (node (lf 81000834017446539126980612) (lf 119852807553048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1035944469373550656) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 7969669061156398088212) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 10537312403) (lf 819740898383806492) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 9150611993433217990732) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 909809593470238742) (lf 14832738461) (lf 14832738461)) (lf 3457381)) (node (node (lf 1279039888305635348) (lf 1053952271081603112) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 5903651732698609958920) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 891803991053746214) (lf 66527500738633) (lf 66527500738633)) (lf 94567328481320))) (node (node (node (lf 1409392645) (lf 1026932874287022156) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 9150611981338590085174) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495237412451287052) (lf 675616915288408076) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3350935)) (node (node (lf 647199) (lf 1116994970222805016) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1080989262411497536) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 6494001592850987663380) (lf 119311441649815) (lf 119311441649815)) (lf 3391803)) (node (node (lf 118209782210711) (lf 9150485866255372320796) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107371) (lf 9150621006130030886998) (lf 12685107371) (lf 12685107371)) (node (lf 15504023779) (lf 6494019610548032061466) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 8117414155484147122316) (lf 1080989262411497512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 738665112659066888) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442795) (lf 891809490222497840) (lf 15772442795) (lf 15772442795)) (lf 900814492534374444))) (node (node (node (lf 73735) (lf 1117010364392734806) (lf 73735) (lf 73735)) (node (lf 57728186064937) (lf 8412616119798322495546) (lf 57728186064937) (lf 57728186064937)) (node (lf 6375989323) (lf 7453205258689818394636) (lf 6375989323) (lf 6375989323)) (lf 3326223)) (node (node (lf 2214731785) (lf 1035937872303685656) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 7896161336625625464904) (lf 1466515) (lf 1466515)) (node (lf 66526426767385) (lf 972858890352525332) (lf 66526426767385) (lf 66526426767385)) (lf 3408201)) (node (node (lf 18143619751945) (lf 954857684640038952) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953509409) (lf 5682227753418909384712) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307497681061) (lf 828750299346173984) (lf 130307497681061) (lf 130307497681061)) (lf 9059893259)) (node (node (lf 18144022470681) (lf 1053936877918748716) (lf 18144022470681) (lf 18144022470681)) (node (lf 57730333745223) (lf 792708308187611144) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974507) (lf 891820483728162884) (lf 1974507) (lf 1974507)) (lf 102263910039610)))) (node (node (node (node (lf 155659) (lf 126453166161984) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 9150638997438796218412) (lf 15235080355) (lf 15235080355)) (node (lf 110514207752328) (lf 74773099577352) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 118754235842640) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 900805692213133336) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1080973869248479296) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 828739302619283468) (lf 14430134419) (lf 14430134419)) (lf 3440925)) (node (node (lf 14161191059) (lf 900805692213231644) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 9150611991234194735176) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 120960977551514) (lf 6789194535126662774806) (lf 120960977551514) (lf 120960977551514)) (lf 3473755)) (node (node (lf 120409073885339) (lf 119852807749672) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 666607518621007880) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 7453367401470543560740) (lf 66527500755045) (lf 66527500755045)) (lf 131950455947288))) (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8633977046484216512566) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 666609716033650700) (lf 129207314768067) (lf 129207314768067)) (lf 1941725)) (node (node (lf 112710479126669) (lf 131948911853592) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 981902372551442496) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 6789095454835348815892) (lf 121510330671253) (lf 121510330671253)) (lf 3195179)) (node (node (lf 14295474325) (lf 9150422815860589019164) (lf 14295474325) (lf 14295474325)) (node (lf 35737953443865) (lf 8486466160781729382484) (lf 35737953443865) (lf 35737953443865)) (node (lf 1576312102153994270) (lf 82470352175126) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3408231)) (node (node (lf 88521223397525) (lf 1117004865827602472) (lf 88521223397525) (lf 88521223397525)) (node (lf 7822338331541218279556) (lf 6493974564656153624584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 7305703380186586021930) (lf 66528037642281) (lf 66528037642281)) (lf 109960491499560))) (node (node (node (lf 4630814725) (lf 1117004866834595916) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 9150666024534118629430) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 6272586616372495335436) (lf 130305886822541) (lf 130305886822541)) (lf 3211529)) (node (node (lf 1187975) (lf 117653516058648) (lf 1187975) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 1117019159478976576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761685827734) (lf 792714905257377812) (lf 118761685827734) (lf 118761685827734)) (lf 3522875)) (node (node (lf 963870386419851398) (lf 9150539909450900865052) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550758555) (lf 9150621008329054142554) (lf 12550758555) (lf 12550758555)) (node (lf 15772475619) (lf 7969822186842263846938) (lf 15772475619) (lf 15772475619)) (lf 3539315)) (node (node (lf 2214846487) (lf 1117021358502264872) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 7305658325498614562824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177963) (lf 7305793459875714990136) (lf 16175177963) (lf 16175177963)) (lf 1053936880133685292))) (node (node (node (lf 1122439) (lf 1117012563684425818) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 9150485882748046737466) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695943) (lf 6494001588452941152268) (lf 1695943) (lf 1695943)) (lf 3162391)) (node (node (lf 5436088337) (lf 1117004865827602456) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8634031099575349706824) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 7453178242589612261398) (lf 14564384969) (lf 14564384969)) (lf 3490125)) (node (node (lf 48932092846101) (lf 1080958476085461032) (lf 48932092846101) (lf 48932092846101)) (node (lf 5033730115) (lf 7231754255613330292744) (lf 5033730115) (lf 5033730115)) (node (lf 129757741858980) (lf 909815091967901728) (lf 129757741858980) (lf 129757741858980)) (lf 9328459800)) (node (node (lf 10625473221738958618640) (lf 7822320301741961707564) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874309) (lf 7969822176946659196936) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925327) (lf 909834883848290372) (lf 1925327) (lf 1925327)) (lf 1035930175722176523)))) (node (node (node (node (lf 548883) (lf 131950724382784) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 900819985864589366) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 74773770780680) (lf 1663051) (lf 1663051)) (lf 8121147495)) (node (node (lf 1155211) (lf 1116978477548142616) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 1026932871938015296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 891789699013197836) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 12013756563) (lf 1053928081825529884) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 8855491107652069310536) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 7231952421693516349462) (lf 14832853205) (lf 14832853205)) (lf 3244383)) (node (node (lf 8043618172539944263818) (lf 131948912050216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 6493929528659879837704) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 6789194543922755797030) (lf 62129454243913) (lf 62129454243913)) (lf 85771235622940))) (node (node (node (lf 1597587) (lf 1080973870792310856) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9150503894947532996662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 5682272791614206427148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 991345)) (node (node (lf 7526974222789667537028) (lf 954857684640038936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 1117010363385823296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679573102740) (lf 6125039689778361270292) (lf 990910679573102740) (lf 990910679573102740)) (lf 3522861)) (node (node (lf 30238650343447) (lf 1080949679992602652) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 9150566961834990714964) (lf 16711622839) (lf 16711622839)) (node (lf 14765719712) (lf 7231844337501482516506) (lf 14765719712) (lf 14765719712)) (lf 3359083)) (node (node (lf 121506572230805) (lf 1117009263874179112) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172896167501956) (lf 7969714090555602108424) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925227) (lf 828755796233224234) (lf 1925227) (lf 1925227)) (lf 126452897726504))) (node (node (node (lf 13221568645) (lf 1035944469373550603) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 1035930175722225722) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 7453178237092054122508) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3326217)) (node (node (lf 1695883) (lf 128649974513688) (lf 1695883) (lf 1695883)) (node (lf 16107577516) (lf 7822338331533634011208) (lf 16107577516) (lf 16107577516)) (node (lf 66526426882133) (lf 882786896194338836) (lf 66526426882133) (lf 66526426882133)) (lf 3195205)) (node (node (lf 31337759301653) (lf 9150611967044938924060) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107357) (lf 9150621013826612281444) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 891797393983979546) (lf 15772442787) (lf 15772442787)) (lf 3424633)) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 747672311242735624) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 882806689014251576) (lf 16175177957) (lf 16175177957)) (lf 100064618348598))) (node (node (node (lf 1122313) (lf 1080989264223535204) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 9150566947541339553850) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 747674510937079820) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326231)) (node (node (lf 11879456909) (lf 1117009263874179096) (lf 11879456909) (lf 11879456909)) (node (lf 12685041829) (lf 8412679177889687191624) (lf 12685041829) (lf 12685041829)) (node (lf 16711885013) (lf 7231844335302459260950) (lf 16711885013) (lf 16711885013)) (lf 3293521)) (node (node (lf 48932092846089) (lf 1026920777309929512) (lf 48932092846089) (lf 48932092846089)) (node (lf 14161584323) (lf 630578721601978376) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 6494001601647080685604) (lf 1892455) (lf 1892455)) (lf 9328656408)) (node (node (lf 10805813393) (lf 8633977040986658373676) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 882780299124572168) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161873) (lf 972885278631592004) (lf 7584161873) (lf 7584161873)) (lf 109960223064128)))) (node (node (node (node (lf 1138821) (lf 918844284475113544) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1026920777310011446) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 6051198665889813790732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647)) (node (node (lf 1155085) (lf 4295295000) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1117004865827602496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 5903633724897170210836) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162407)) (node (node (lf 15944596496403) (lf 7527046286976412385308) (lf 15944596496403) (lf 15944596496403)) (node (lf 828762948696850582) (lf 8855392030659290234956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810637) (lf 882787995705966614) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 18143888236565) (lf 963880277192015912) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 7453160220494521352200) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273269289) (lf 7453313359374526644262) (lf 57731273269289) (lf 57731273269289)) (lf 1035913685262712860))) (node (node (node (lf 872488965) (lf 1117002666804314123) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8634040096878999814198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 6789077436038792790028) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 385041) (lf 900819985864507416) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1080983764853276736) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 7305631310497920057364) (lf 48934106488855) (lf 48934106488855)) (lf 3326257)) (node (node (lf 84023517438318590189256710) (lf 7896107269240841109532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627285393450) (lf 9150666041026793046100) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859683) (lf 6494001596149522546714) (lf 1859683) (lf 1859683)) (lf 3506539)) (node (node (lf 6936696433977169445004) (lf 1026940568519524392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 6789140484234552836104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 828759095439196208) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348502523944))) (node (node (node (lf 11074183301) (lf 1035945571099918422) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 7527172404258653405242) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465227) (lf 6272613637970259607564) (lf 5436465227) (lf 5436465227)) (lf 3211535)) (node (node (lf 927828394321723526) (lf 954873077803057176) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3959873587) (lf 8486421118188385828936) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 891794096388620308) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 48930482233367) (lf 819749693805658152) (lf 48930482233367) (lf 48930482233367)) (node (lf 1532087) (lf 9150666050922397696102) (lf 1532087) (lf 1532087)) (node (lf 1603338648727339076) (lf 747685506053357600) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3187075)) (node (node (lf 10671579287) (lf 918828887084367916) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 6789194527430081380360) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 909828285167910968) (lf 15906676909) (lf 15906676909)) (lf 1035927979182309430))) (node (node (node (lf 79791760605864921497911300) (lf 1080990361923141643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 9150666026733141884986) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107603027) (lf 7969759128750899150860) (lf 6107603027) (lf 6107603027)) (lf 3522841)) (node (node (lf 792721505079361672) (lf 1117012562409111576) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416491669) (lf 8412697192288196706376) (lf 12416491669) (lf 12416491669)) (node (lf 52232909840411) (lf 6125057705276382412822) (lf 52232909840411) (lf 52232909840411)) (lf 3424597)) (node (node (lf 84628054252200188107194376) (lf 102258876825640) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15235342531) (lf 6124985639985762959368) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238713586335782) (lf 6494019616045590200356) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 112159514787864)) (node (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 7453376393276635529224) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175169712) (lf 972886377069412422) (lf 16175169712) (lf 16175169712)) (lf 116557292929088))))) (node (node (node (node (node (lf 155653) (lf 125353654517824) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 909801896888844296) (lf 119310502109321) (lf 119310502109321)) (node (lf 811059) (lf 108858631241798) (lf 811059) (lf 811059))) (node (node (lf 109960357789828) (lf 1117024658043895920) (lf 109960357789828) (lf 109960357789828)) (node (lf 8633913990596238000266) (lf 1026930672914726976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 792710507210866700) (lf 14295916691) (lf 14295916691)) (lf 3326235)) (node (node (lf 10134659219) (lf 774704900767809564) (lf 10134659219) (lf 10134659219)) (node (lf 103366039732372) (lf 8486529204579442917448) (lf 103366039732372) (lf 103366039732372)) (node (lf 120410684874907) (lf 7305658333195195957270) (lf 120410684874907) (lf 120410684874907)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 109955995140136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 666607517010395144) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 7969786163542802956324) (lf 15503777959) (lf 15503777959)) (lf 126452897726488))) (node (node (node (lf 1204359) (lf 981894679258415176) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 7527172402059630149686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 7231790286609372577804) (lf 120410282221763) (lf 120410282221763)) (lf 2040024)) (node (node (lf 95117487743109) (lf 125351036780568) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 1053958868151468096) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 675621314945531924) (lf 121510599237829) (lf 121510599237829)) (lf 3326247)) (node (node (lf 14295408787) (lf 8633895967397272535068) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 9150621000632472748108) (lf 31339772715033) (lf 31339772715033)) (node (lf 52232909938767) (lf 909809595080851478) (lf 52232909938767) (lf 52232909938767)) (lf 3506533)) (node (node (lf 1279039888305635340) (lf 1080973869248479272) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 6125012661583527231496) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738601) (lf 891803992664358950) (lf 66527500738601) (lf 66527500738601)) (lf 9060220968))) (node (node (node (lf 4630618117) (lf 1035940073541779532) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 9150620988537844842550) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 675616916899020812) (lf 130305886871749) (lf 130305886871749)) (lf 3514795)) (node (node (lf 647215) (lf 109955995140120) (lf 647215) (lf 647215)) (node (lf 62125695672361) (lf 1117018059967332416) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 7969741118750436147220) (lf 118211661586583) (lf 118211661586583)) (lf 3440955)) (node (node (lf 819742003734659206) (lf 9150503880653881835548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107355) (lf 9150639020528540401750) (lf 12685107355) (lf 12685107355)) (node (lf 15772459235) (lf 6789167515727921758234) (lf 15772459235) (lf 15772459235)) (lf 3391859)) (node (node (lf 8117414157133615890572) (lf 1117018059967332392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 6494001586253917896712) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 909823888732012592) (lf 15772246187) (lf 15772246187)) (lf 900814492802809900))) (node (node (node (lf 188423) (lf 1035947767908483083) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 8486403096093294919738) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 7969714092754625363980) (lf 6375989319) (lf 6375989319)) (lf 3178773)) (node (node (lf 3288473609) (lf 1053952271081603096) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8043735289215570313288) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 81370840547348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195211)) (node (node (lf 31338296188949) (lf 963864884028997672) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362477601) (lf 5903588682303826657288) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 7453367399271520305184) (lf 125909316706469) (lf 125909316706469)) (lf 126452897726475)) (node (node (lf 18143888220177) (lf 1080958476085624876) (lf 18143888220177) (lf 18143888220177)) (node (lf 48933166964745) (lf 7231952413996934955016) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974503) (lf 7969885260326791331908) (lf 1974503) (lf 1974503)) (lf 900822189384204346)))) (node (node (node (node (lf 286731) (lf 128651921014848) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 972888033719779464) (lf 74773770665992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859763) (lf 118754235891800) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 954848888546885656) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1117002666804314176) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 7969822179145682452492) (lf 14698569923) (lf 14698569923)) (lf 3473693)) (node (node (lf 10403111059) (lf 954848888546983964) (lf 10403111059) (lf 10403111059)) (node (lf 11437512781245968695318) (lf 8634112164368642523208) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 990912328639266970) (lf 7305703369191469744150) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490139)) (node (node (lf 120409073868947) (lf 125351036977192) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 5903633718300100444168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 891802891542118436) (lf 57731273498697) (lf 57731273498697)) (lf 131950724382744))) (node (node (node (lf 1335435) (lf 1035937874786959432) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8855337975369133785142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 7969660049559096819724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941693)) (node (node (lf 112711552868493) (lf 136347495235608) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 1035945568885194816) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217476) (lf 7231817312605183361044) (lf 990910679573217476) (lf 990910679573217476)) (lf 3244331)) (node (node (lf 14295408773) (lf 900805692213428252) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 8634040113371674230868) (lf 66524816023593) (lf 66524816023593)) (node (lf 12913148743045081579550) (lf 6125039693076896153626) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424615)) (node (node (lf 88521223397517) (lf 963886874261880872) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 6789122469836043321352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 7969786166841337839658) (lf 62129453998121) (lf 62129453998121)) (lf 116557292929064))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 900822184887844922) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472097464516) (lf 6789095450437302304780) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3227913)) (node (node (lf 1302673) (lf 119852807749656) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 1080992560946430016) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211594469526) (lf 7969822183543728963604) (lf 118211594469526) (lf 118211594469526)) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 8043744272225569259548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846779546229620890) (lf 9150639022727563657306) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007363) (lf 7305793443383040573466) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 6375612447) (lf 1117024657037197352) (lf 6375612447) (lf 6375612447)) (node (lf 8486466154191170060422) (lf 7453232278088559411208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726117) (lf 7453367412465659838520) (lf 15906726117) (lf 15906726117)) (lf 1080958477897957420))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9150503897146556252218) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 6789149493632830849036) (lf 62127843418185) (lf 62127843418185)) (lf 3227927)) (node (node (lf 5436219409) (lf 963886874261880856) (lf 5436219409) (lf 5436219409)) (node (lf 12685090995) (lf 8855392028460266979400) (lf 12685090995) (lf 12685090995)) (node (lf 16711885015) (lf 693636812966674454) (lf 16711885015) (lf 16711885015)) (lf 3178833)) (node (node (lf 31338296188937) (lf 1116987273641295912) (lf 31338296188937) (lf 31338296188937)) (node (lf 5033746499) (lf 7305541231908302716936) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 87967239110688) (lf 125909249589412) (lf 125909249589412)) (lf 94567328481304)) (node (node (lf 10625612834976808763408) (lf 7896107278036934131756) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535120437257) (lf 828737105206640648) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892559) (lf 972885277557784644) (lf 1892559) (lf 1892559)) (lf 1053944576715079738)))) (node (node (node (node (lf 548899) (lf 136348502523968) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 918834384642506806) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 5534689831825006821388) (lf 50033081294923) (lf 50033081294923)) (lf 8121147479)) (node (node (lf 1269899) (lf 94560953106456) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 1035940071326974016) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531272257522516036) (lf 76972793921548) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244321)) (node (node (lf 14161240211) (lf 1080949679992406044) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 9150639012831959007304) (lf 12282388647) (lf 12282388647)) (node (lf 14832853197) (lf 7969822184643240591382) (lf 14832853197) (lf 14832853197)) (lf 3277151)) (node (node (lf 8043618171440365453450) (lf 136347495432232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 6789077433839769534472) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243881) (lf 7453277330577507614758) (lf 62129454243881) (lf 62129454243881)) (lf 900805696441352220))) (node (node (node (lf 1597603) (lf 1080973871060746312) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 8634031089679745056822) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 6051207673089068548108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 991297)) (node (node (lf 7527046280383705464964) (lf 963864884028997656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1026940568519524416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 6272613642368306118676) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 47830836387863) (lf 1116978477548437532) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644513974) (lf 9150611997831264501844) (lf 16644513974) (lf 16644513974)) (node (lf 1802400) (lf 7305631313796454940698) (lf 1802400) (lf 1802400)) (lf 3391851)) (node (node (lf 88521223348365) (lf 981902372551442472) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 720650714149552136) (lf 1630279) (lf 1630279)) (node (lf 199018786078794) (lf 828755796904312874) (lf 199018786078794) (lf 199018786078794)) (lf 126450682626059))) (node (node (node (lf 10000375941) (lf 1053958870097805396) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 1053944574500143162) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 7969687071156861091852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178765)) (node (node (lf 1302663) (lf 131948912050200) (lf 1302663) (lf 1302663)) (node (lf 131953275011216) (lf 7896125307828606435400) (lf 131953275011216) (lf 131953275011216)) (node (lf 48934106603545) (lf 7969876226739257507860) (lf 48934106603545) (lf 48934106603545)) (lf 3227973)) (node (node (lf 48929945346069) (lf 9150620974244193681436) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548461) (lf 9150639028225121796196) (lf 1548461) (lf 1548461)) (node (lf 8634112179769926238370) (lf 909811794104107034) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3449251)) (node (node (lf 10805829787) (lf 9150404810258172526636) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 747672311913824264) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177933) (lf 891813886658396216) (lf 16175177933) (lf 16175177933)) (lf 900819990092513334))) (node (node (node (lf 40134926082057) (lf 1117018060974129252) (lf 40134926082057) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 9150611983537613340730) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540187664) (lf 6494019602851450667020) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3408153)) (node (node (lf 10805715081) (lf 1035945568885194776) (lf 10805715081) (lf 10805715081)) (node (lf 12013838485) (lf 8486466154184659615816) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 7453205264187376533526) (lf 16711885001) (lf 16711885001)) (lf 3342673)) (node (node (lf 84628054252200188107210772) (lf 1053942375476805672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15235326147) (lf 5534689829625983565832) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482279) (lf 6789149506826970382372) (lf 57731273482279) (lf 57731273482279)) (lf 109960223064088)) (node (node (lf 88521290514576) (lf 8855337969871575646252) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333810761) (lf 7969876220142187741192) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454063665) (lf 107759119614020) (lf 62129454063665) (lf 62129454063665)) (lf 109960491499584)))) (node (node (node (node (lf 1204357) (lf 954873081225707592) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 1035927976698970166) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 6124985642184786214924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575)) (node (node (lf 42334217805837) (lf 109955994943512) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 963886874261880896) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530437) (lf 6124994653782087483412) (lf 119311307530437) (lf 119311307530437)) (lf 3211559)) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9150539935839179931724) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 882787997316579350) (lf 1810589) (lf 1810589)) (lf 3375461)) (node (node (lf 18143888236557) (lf 981894675969933352) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 675614716265152520) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 828753597881057318) (lf 66528037642341) (lf 66528037642341)) (lf 1035913683047514123))) (node (node (node (lf 1409359877) (lf 1117002668079775816) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375686) (lf 9150548930943806783542) (lf 126456052375686) (lf 126456052375686)) (node (lf 42336231399437) (lf 7231799293808627335180) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 647185) (lf 1053942375476805656) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1117012562409111616) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7453205263087864905748) (lf 52232641372183) (lf 52232641372183)) (lf 3359031)) (node (node (lf 84023517546408279848181766) (lf 8412616103305648078876) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 172627285393434) (lf 9150566962934502342742) (lf 172627285393434) (lf 172627285393434)) (node (lf 6913040483) (lf 7305658335394219212826) (lf 6913040483) (lf 6913040483)) (lf 3539307)) (node (node (lf 8117288054694580748428) (lf 1080983764853276712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 7305649318299359805448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 7453367408067613327408) (lf 15906726059) (lf 15906726059)) (lf 136348770959400))) (node (node (node (lf 13221666949) (lf 1035945568885194763) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 7822320309438543102010) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465223) (lf 6789122472035066576908) (lf 5436465223) (lf 5436465223)) (lf 3244303)) (node (node (lf 1187857) (lf 963880277192015896) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 8633995070778330677320) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 891794097059708948) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 31337759301641) (lf 94562295316520) (lf 31337759301641) (lf 31337759301641)) (node (lf 1532063) (lf 9150666053121420951658) (lf 1532063) (lf 1532063)) (node (lf 1603338648727339044) (lf 792721502327144480) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3219847)) (node (node (lf 1302683) (lf 954857684640202796) (lf 1302683) (lf 1302683)) (node (lf 48933703852103) (lf 7305703361494888349704) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 101162049732664) (lf 15906480301) (lf 15906480301)) (lf 1053942377423388726))) (node (node (node (lf 79791760605869320014209030) (lf 1117019160754192486) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129205167022243) (lf 918844280247222336) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 765688909446594572) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 1204243) (lf 1117018059967332376) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 8486484168583169130568) (lf 12684927125) (lf 12684927125)) (node (lf 1558297154224275530) (lf 6272631657866327261206) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 1269787) (lf 900822184887795752) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 6493920521460625080328) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 7969759141945038684196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 116557292929048)) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485861384) (lf 891787498379329544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974947) (lf 108857960038470) (lf 974947) (lf 974947)) (lf 117656804573248))))) (node (node (node (node (node (lf 286725) (lf 126452897726528) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303684) (lf 909801898499457032) (lf 118760746303684) (lf 118760746303684)) (node (lf 679987) (lf 111056983294026) (lf 679987) (lf 679987))) (node (node (lf 109960827576454) (lf 1117024658312331376) (lf 109960827576454) (lf 109960827576454)) (node (lf 1053944578863022218) (lf 1035937872303685696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698602707) (lf 7231952416195958210572) (lf 14698602707) (lf 14698602707)) (lf 3375389)) (node (node (lf 10403094675) (lf 819740897712603164) (lf 10403094675) (lf 10403094675)) (node (lf 103366442385556) (lf 8634103157169387765832) (lf 103366442385556) (lf 103366442385556)) (node (lf 120960977617098) (lf 747680008495218710) (lf 120960977617098) (lf 120960977617098)) (lf 3391835)) (node (node (lf 120407194837147) (lf 112155286831144) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042054213) (lf 7969660047360073564168) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008761233574) (lf 792723701350400036) (lf 127008761233574) (lf 127008761233574)) (lf 126453166161944))) (node (node (node (lf 1335431) (lf 1026930675263766600) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 8043681236124437119030) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243971) (lf 7305577262904345001996) (lf 129206375243971) (lf 129206375243971)) (lf 2039992)) (node (node (lf 112709673787525) (lf 126450682626072) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 1080980466318344256) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237781) (lf 6125012668180596998164) (lf 121510599237781) (lf 121510599237781)) (lf 3457321)) (node (node (lf 10537312389) (lf 9150404801462079504412) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 9150639015030982262860) (lf 66524279136297) (lf 66524279136297)) (node (lf 12913148743045081579550) (lf 82470352060438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539301)) (node (node (lf 1279038238836817932) (lf 1117002666804314152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 7305604282303086018568) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 972868785957175334) (lf 57731139051561) (lf 57731139051561)) (lf 9328656424))) (node (node (node (lf 2483200005) (lf 1035940071326973963) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8855491097756464660534) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 5903651734897633214476) (lf 112713566560397) (lf 112713566560397)) (lf 3383707)) (node (node (lf 81605370723245044590002182) (lf 112155286831128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1053968763756265536) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761685926086) (lf 747678908983590932) (lf 118761685926086) (lf 118761685926086)) (lf 3473723)) (node (node (lf 963857191810515078) (lf 7896161312436369653788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824107) (lf 9150666042126304673878) (lf 12550824107) (lf 12550824107)) (node (lf 15369789635) (lf 7305703371390492999706) (lf 15369789635) (lf 15369789635)) (lf 3424627)) (node (node (lf 1302559) (lf 1080990361923141672) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 6789149491433807593480) (lf 127008023060679) (lf 127008023060679)) (node (lf 129207851638955) (lf 972874283515314224) (lf 129207851638955) (lf 129207851638955)) (lf 981879286095626284))) (node (node (node (lf 319495) (lf 1053962168901124186) (lf 319495) (lf 319495)) (node (lf 57728185999369) (lf 8633977048683239768122) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893198023) (lf 7969732107153134878732) (lf 13893198023) (lf 13893198023)) (lf 3195157)) (node (node (lf 5435957257) (lf 1080973869248479256) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8412670170690432434248) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 6272586621870053474326) (lf 14564384981) (lf 14564384981)) (lf 3342667)) (node (node (lf 31337759285257) (lf 1026915279751708712) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187618644951072) (lf 6124949611188743929864) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 130307497435301) (lf 891800692518862880) (lf 130307497435301) (lf 130307497435301)) (lf 85770966892568)) (node (node (lf 35736342732825) (lf 1116987273641459756) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 7305739390291907379208) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974479) (lf 891820484667686980) (lf 1974479) (lf 1974479)) (lf 918836587893719098)))) (node (node (node (node (lf 548875) (lf 128652189450304) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 837769590544482358) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 972852292611670024) (lf 118760746303624) (lf 118760746303624)) (lf 1728691)) (node (node (lf 352267) (lf 963856087935844376) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 954875276826345536) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 828739304229896204) (lf 14698569875) (lf 14698569875)) (lf 3490077)) (node (node (lf 12013723795) (lf 1026906483658653724) (lf 12013723795) (lf 12013723795)) (node (lf 12416639143) (lf 8855473093253559795784) (lf 12416639143) (lf 12416639143)) (node (lf 120410617757850) (lf 7969786155846221561878) (lf 120410617757850) (lf 120410617757850)) (lf 3162463)) (node (node (lf 6862900449933387776138) (lf 126450682822696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 6124994647185017716744) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498665) (lf 972867686445547556) (lf 57731273498665) (lf 57731273498665)) (lf 136348502523928))) (node (node (node (lf 1597579) (lf 1053952273028038728) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9150485880549023481910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 666609716973174796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1810621)) (node (node (lf 112711552966797) (lf 94562295316504) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1053959967663112256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990910679573217428) (lf 7305604288900155785236) (lf 990910679573217428) (lf 990910679573217428)) (lf 3375405)) (node (node (lf 954848892909928580) (lf 1026906483658850332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 8855401042256591503444) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832836769) (lf 6272613645666841002010) (lf 14832836769) (lf 14832836769)) (lf 3457383)) (node (node (lf 103914654638235) (lf 1026937269984591912) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670170696942895236) (lf 7305631303900850290696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 792726999885283370) (lf 66527500509225) (lf 66527500509225)) (lf 117656804573224))) (node (node (node (lf 10000343173) (lf 963886877550231636) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 981886979388473402) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 7231817308207136849932) (lf 990904631520952460) (lf 990904631520952460)) (lf 3260681)) (node (node (lf 1695889) (lf 125351036977176) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1117021358502264896) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 7305793440084505690132) (lf 1777753) (lf 1777753)) (lf 3522881)) (node (node (lf 18143619768341) (lf 9150548916650155622428) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548475) (lf 9150666044325327929434) (lf 1548475) (lf 1548475)) (node (lf 15504007331) (lf 882790196339834906) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 2080595991) (lf 819749694476828716) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489772093574) (lf 747672310303211528) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906726093) (lf 882806687403638840) (lf 15906726093) (lf 15906726093)) (lf 1116987273641295879))) (node (node (node (lf 1368199) (lf 1035953267949748324) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 9150539925943575281722) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396576851988690042896) (lf 7453232280287582666764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079)) (node (node (lf 9731940489) (lf 1035944469373550616) (lf 9731940489) (lf 9731940489)) (node (lf 12416606373) (lf 9150539933640156676168) (lf 12416606373) (lf 12416606373)) (node (lf 136903762043081) (lf 6125039690877872898070) (lf 136903762043081) (lf 136903762043081)) (lf 3211601)) (node (node (lf 48930482233353) (lf 100059853537320) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 7453115184498247565320) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 87967910199328) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 102263909990424)) (node (node (lf 10625612834976674545680) (lf 8412616112101741101100) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 57730333745221) (lf 7305793433487435923464) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957100691662) (lf 107758448410692) (lf 131957100691662) (lf 131957100691662)) (lf 1080966174479351866)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 954863182198341686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979623499) (lf 5682263784414951669772) (lf 58829979623499) (lf 58829979623499)) (lf 8121147447)) (node (node (lf 1400971) (lf 100059182333976) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 1053954470104891456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522515988) (lf 972854492306014220) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 1116978477548240924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150666034429723279432) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 828744801788035094) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 918844280247222312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 7231799291609604079624) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 7969786164642314584102) (lf 66527500755017) (lf 66527500755017)) (lf 900805696709787676))) (node (node (node (lf 7158066364012550996100) (lf 1117002666804314119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 9150539923744552026166) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 6272568601973985820684) (lf 1679437) (lf 1679437)) (lf 925761)) (node (node (lf 7527046286980976582794) (lf 1116987273641295896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 1035947767908483136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 6789122476433113088020) (lf 52232775721031) (lf 52232775721031)) (lf 3244337)) (node (node (lf 47832447000599) (lf 7527172387765978988572) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 9150621005030519259220) (lf 1531963) (lf 1531963)) (node (lf 1769632) (lf 7453205266386399789082) (lf 1769632) (lf 1769632)) (lf 3441003)) (node (node (lf 103914654638221) (lf 1080981565829988392) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687899719) (lf 6125057697579801018376) (lf 56630687899719) (lf 56630687899719)) (node (lf 199018786078762) (lf 882798992432857130) (lf 199018786078762) (lf 199018786078762)) (lf 126453166161960))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1080966172667019322) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097415308) (lf 693631314737446924) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3195149)) (node (node (lf 1695879) (lf 136347495432216) (lf 1695879) (lf 1695879)) (node (lf 16107577488) (lf 8043699260418551283784) (lf 16107577488) (lf 16107577488)) (node (lf 66526426882121) (lf 891794095449096212) (lf 66526426882121) (lf 66526426882121)) (lf 3162439)) (node (node (lf 18143619768329) (lf 9150638988642703196188) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548445) (lf 9150666049822886068324) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 972862188887408666) (lf 1876069) (lf 1876069)) (lf 3473785)) (node (node (lf 10805829783) (lf 9150422824656682041388) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 7305676339897124077576) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 7969885253729721565240) (lf 16175177901) (lf 16175177901)) (lf 954863185621057590))) (node (node (node (lf 79790579942186610048679940) (lf 1117018061242564708) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 9150620990736868098106) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 6789167508031340363788) (lf 1728595) (lf 1728595)) (lf 3424537)) (node (node (lf 11879456905) (lf 1080981565829988376) (lf 11879456905) (lf 11879456905)) (node (lf 12685090981) (lf 8855401035659521736776) (lf 12685090981) (lf 12685090981)) (node (lf 1117012018962530504) (lf 7969714098252183502870) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375445)) (node (node (lf 84628054252196339615170568) (lf 1080963973643681832) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7969741127546529169444) (lf 57731273252903) (lf 57731273252903)) (lf 109960491499544)) (node (node (lf 1335331) (lf 9150485875051465343020) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 882780300064096264) (lf 48933703852041) (lf 48933703852041)) (node (lf 7583965233) (lf 909835981749305414) (lf 7583965233) (lf 7583965233)) (lf 112159246352448)))) (node (node (node (node (lf 1335429) (lf 954873081494143048) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1053942375476887606) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 6272559594774731063308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2039929)) (node (node (lf 80999653353768227677749252) (lf 116553870016536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 981901273039798336) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530389) (lf 6493929535256949604372) (lf 119311307530389) (lf 119311307530389)) (lf 3227943)) (node (node (lf 10182728842672787832836) (lf 8412490002516081475612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 8486466156383682871372) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804045) (lf 891795194960723990) (lf 14832804045) (lf 14832804045)) (lf 3391845)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 7969669054559328321544) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 7305793449980110340134) (lf 62129454227529) (lf 62129454227529)) (lf 1080949681804935196))) (node (node (node (lf 2483101701) (lf 963882479503720524) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8634058111277509328950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 7305586270103599759372) (lf 44535388872717) (lf 44535388872717)) (lf 3252619)) (node (node (lf 253963) (lf 1116992771199516696) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1035953265466703936) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 7969714097152671875092) (lf 119311441748167) (lf 119311441748167)) (lf 3408183)) (node (node (lf 84023517546408279781031942) (lf 8486403079600620503068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285327898) (lf 8486529212276024311894) (lf 172627285327898) (lf 172627285327898)) (node (lf 7181475939) (lf 7453232287984164061210) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 1117012562409111592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848774) (lf 7453223270889304653832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307900137643) (lf 882802290967740464) (lf 130307900137643) (lf 130307900137643)) (lf 837764098019508268))) (node (node (node (lf 13221798021) (lf 1035945571368353878) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7896107285733515526202) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 7231844329804901122060) (lf 6376005711) (lf 6376005711)) (lf 3260687)) (node (node (lf 2214731789) (lf 981894675969933336) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 8855355999663247949896) (lf 1532083) (lf 1532083)) (node (lf 48933972287513) (lf 909808493958610964) (lf 48933972287513) (lf 48933972287513)) (lf 3293511)) (node (node (lf 48929945346057) (lf 900814488306286632) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499295) (lf 5460866824533992112136) (lf 1499295) (lf 1499295)) (node (lf 1603336999258325028) (lf 7231952427191074488352) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 1302679) (lf 1026915279751872556) (lf 1302679) (lf 1302679)) (node (lf 57729796874311) (lf 7453277314084833198088) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855504637150434525356) (lf 972878681561825336) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1053942377691824182))) (node (node (node (lf 79174032212100) (lf 1080992562758418538) (lf 79174032212100) (lf 79174032212100)) (node (lf 837764100167843978) (lf 954873077803057216) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430150867) (lf 6789194529629104635916) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 1543675923) (lf 1117019159478976536) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500260) (lf 8634058121173113978952) (lf 103366442500260) (lf 103366442500260)) (node (lf 1558297154224275482) (lf 6493992586751244533782) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 50031738724379) (lf 1026922976333217832) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 6789068426640514777096) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 765702103586127908) (lf 15504007367) (lf 15504007367)) (lf 117656804573208)) (node (node (lf 11208532131) (lf 7896161321232462676012) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 7969885227341442498568) (lf 119310502125765) (lf 119310502125765)) (node (lf 974931) (lf 108858631127110) (lf 974931) (lf 974931)) (lf 119855827861568))))) (node (node (node (node (node (lf 548869) (lf 126450682822667) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 9150620983040286703660) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 972852292208951304) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1666396739890462770) (lf 972888577166475338) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1138699) (lf 85766202163224) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1053952271081603136) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 7453313345080875483148) (lf 14430134467) (lf 14430134467)) (lf 3391773)) (node (node (lf 12013707411) (lf 85766202261532) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855464086054305038408) (lf 1499191) (lf 1499191)) (node (lf 120960977617050) (lf 6494019608349008805910) (lf 120960977617050) (lf 120960977617050)) (lf 3440987)) (node (node (lf 102814874558611) (lf 116553870213160) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 666607517949919240) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 828752498369429540) (lf 62129454243941) (lf 62129454243941)) (lf 128652189450264))) (node (node (node (lf 1597575) (lf 1026930675532202056) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 8412616117599299239990) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 7453151215494289850380) (lf 129207314784459) (lf 129207314784459)) (lf 16711876792)) (node (node (lf 95118293082253) (lf 128649974317080) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 1117009263874179136) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 6272586620770541846548) (lf 119311307415701) (lf 119311307415701)) (lf 3162411)) (node (node (lf 117108525670533) (lf 837755296893321244) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 9150666036628746534988) (lf 66524279136281) (lf 66524279136281)) (node (lf 1576312102422429726) (lf 972859989864153110) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3359079)) (node (node (lf 1279039888305586188) (lf 1080976068271767592) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172896167502018) (lf 6125039683181291503624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 6789194546121779052586) (lf 66528037642313) (lf 66528037642313)) (lf 109960223064104))) (node (node (node (lf 4630683653) (lf 1053954472319729740) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 9150639002936354357302) (lf 31339370061863) (lf 31339370061863)) (node (lf 121509793800333) (lf 6125012663782550487052) (lf 121509793800333) (lf 121509793800333)) (lf 3178761)) (node (node (lf 1187979) (lf 116553870213144) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 1080990361923141696) (lf 62126769446953) (lf 62126769446953)) (node (lf 118761685926038) (lf 6494019607249497178132) (lf 118761685926038) (lf 118761685926038)) (lf 3506491)) (node (node (lf 963870385950048390) (lf 8043735265026314502172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824091) (lf 9150612001129799385178) (lf 12550824091) (lf 12550824091)) (node (lf 15369789603) (lf 792718203792261146) (lf 15369789603) (lf 15369789603)) (lf 3506547)) (node (node (lf 2214846491) (lf 1117019159478976552) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 7231871349203642138632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062978719843958954) (lf 96764003336240) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1035922479140667403))) (node (node (node (lf 581639) (lf 1117012563415990362) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 8855337977568157040698) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695947) (lf 738667311682322444) (lf 1695947) (lf 1695947)) (lf 3227925)) (node (node (lf 3288604689) (lf 1117002666804314136) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8486457146985404858440) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 7305604289999667413014) (lf 119311441764553) (lf 119311441764553)) (lf 3457357)) (node (node (lf 48929945329673) (lf 1053936877918584872) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 6493884492663606050824) (lf 4765294659) (lf 4765294659)) (node (lf 129757741859012) (lf 891800694129475616) (lf 129757741859012) (lf 129757741859012)) (lf 85771235328024)) (node (node (lf 87045020344130017658339344) (lf 7527172396562072010796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852101) (lf 828737103596027912) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 891820485338775620) (lf 1925351) (lf 1925351)) (lf 981886982677020730)))) (node (node (node (node (lf 286739) (lf 131950455947328) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 9150422830154240180278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 972852293282758664) (lf 118760746287240) (lf 118760746287240)) (lf 15168323762)) (node (node (lf 614411) (lf 1035913683047514136) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 981896874993221696) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 891789697402585100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522845)) (node (node (lf 14161207443) (lf 1035913683047612444) (lf 14161207443) (lf 14161207443)) (node (lf 12416639127) (lf 9150620998433449492552) (lf 12416639127) (lf 12416639127)) (node (lf 1810651) (lf 792716004769005590) (lf 1810651) (lf 1810651)) (lf 3211615)) (node (node (lf 8043492070650799079562) (lf 128649974513704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 6272568599774962565128) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 6494019617145101828134) (lf 66528037642343) (lf 66528037642343)) (lf 85770967187484))) (node (node (node (lf 1335443) (lf 1053952273296474184) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8633995060882726027318) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456714) (lf 666609717644263436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15839494332)) (node (node (lf 6346382602072256233604) (lf 900814488306286616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 1080981565829988416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990909030104334484) (lf 7969687075554907602964) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457325)) (node (node (lf 1237015) (lf 1053928081825726492) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 9150548947436481200212) (lf 66524279021593) (lf 66524279021593)) (node (lf 1802456) (lf 6789122479731647971354) (lf 1802456) (lf 1802456)) (lf 3309929)) (node (node (lf 121506840682651) (lf 1080980466318344232) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 720650712538939400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 7453313361573549899818) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 125353654517800))) (node (node (node (lf 11074084997) (lf 1035944471588290644) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 1026922976333267002) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062962225558880396) (lf 7305604284502109274124) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293449)) (node (node (lf 1302667) (lf 126450682822680) (lf 1302667) (lf 1302667)) (node (lf 11879678096) (lf 1117024657037197376) (lf 11879678096) (lf 11879678096)) (node (lf 48934106603593) (lf 7453367392674450538516) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 13745439023113) (lf 9150566931048665137180) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 8855473108646722584676) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 7453376403172240179226) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 6375596059) (lf 7379517379178834346028) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 7969741112153366380552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 7969876246530466807864) (lf 15906726061) (lf 15906726061)) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 1080989263955099748) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 9150548933142830039098) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 7969741114352389636108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463)) (node (node (lf 10805715085) (lf 1080980466318344216) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 8043744296414825070664) (lf 12416606357) (lf 12416606357)) (node (lf 14564368585) (lf 6789122477532624715798) (lf 14564368585) (lf 14564368585)) (lf 3244369)) (node (node (lf 48932092911641) (lf 900819985864507432) (lf 48932092911641) (lf 48932092911641)) (node (lf 13624713411) (lf 630578719991365640) (lf 13624713411) (lf 13624713411)) (node (lf 129757741613220) (lf 87967910314016) (lf 129757741613220) (lf 129757741613220)) (lf 9060220952)) (node (node (lf 10805829789) (lf 8486403088396713525292) (lf 10805829789) (lf 10805829789)) (node (lf 48933166948361) (lf 7453367386077380771848) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 107759119499332) (lf 1974385) (lf 1974385)) (lf 1116994971498381370)))) (node (node (node (node (lf 1106053) (lf 918844284206678088) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 963870381587300406) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 5903624713299868942348) (lf 58829979639883) (lf 58829979639883)) (lf 7986798679)) (node (node (lf 1663115) (lf 102258474024984) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 1080976068271767616) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 76972794036236) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195173)) (node (node (lf 1220629) (lf 774704902110019612) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 7896161338824648720460) (lf 12282290327) (lf 12282290327)) (node (lf 1810645) (lf 7453367393773962166294) (lf 1810645) (lf 1810645)) (lf 3342687)) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 7305586267904576503816) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 792724800862027814) (lf 66527500754985) (lf 66527500754985)) (lf 981870490002604060))) (node (node (node (lf 1089541) (lf 1117002667811340360) (lf 1089541) (lf 1089541)) (node (lf 126455045701766) (lf 8486466144289054965814) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 6493929530858903093260) (lf 44535388921925) (lf 44535388921925)) (lf 3162371)) (node (node (lf 7527046286980775231620) (lf 100059853537304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 1053962166686400576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 7231844334202947633172) (lf 52232775720983) (lf 52232775720983)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 7822320292945868685340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 9150639019429028773972) (lf 32439015923739) (lf 32439015923739)) (node (lf 14765719712) (lf 7969714100451206758426) (lf 14765719712) (lf 14765719712)) (lf 3457387)) (node (node (lf 121506572181645) (lf 1117010363385823272) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 6493992579054663139336) (lf 56630687883331) (lf 56630687883331)) (node (lf 199018785882154) (lf 891806190077001770) (lf 199018785882154) (lf 199018785882154)) (lf 131950724382760))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1116994970222854202) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 6125039685380314759180) (lf 1695823) (lf 1695823)) (lf 3162383)) (node (node (lf 1695903) (lf 918844280247222296) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8412634141893413404744) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 7969885233938512265236) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 31338296188951) (lf 9150666010240467468316) (lf 31338296188951) (lf 31338296188951)) (node (lf 12684992669) (lf 9150639029324633423974) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 6494001599448057430048) (lf 57731139018789) (lf 57731139018789)) (lf 3506553)) (node (node (lf 1319071) (lf 900814488306450476) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 765686710423339016) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 891813888269008952) (lf 15906676941) (lf 15906676941)) (lf 1026920779927552054))) (node (node (node (lf 79791760533807327459983364) (lf 1053968763756265483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 9150639005135377612858) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 3490073)) (node (node (lf 11879587985) (lf 1117010363385823256) (lf 11879587985) (lf 11879587985)) (node (lf 12685090965) (lf 9150548940839411433544) (lf 12685090965) (lf 12685090965)) (node (lf 1794139) (lf 720658410730946582) (lf 1794139) (lf 1794139)) (lf 3391829)) (node (node (lf 84628054252200188107210760) (lf 1116992771199516712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14161600707) (lf 5903624711100845686792) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238713586335814) (lf 747687705076613156) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 112159246352408)) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 882780300735184904) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177905) (lf 909835982688829510) (lf 16175177905) (lf 16175177905)) (lf 112159514787904)))) (node (node (node (node (lf 1597573) (lf 963880280480464968) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 1080963973643763766) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 6493920523659648335884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121032793)) (node (node (lf 81000833945388945089052676) (lf 117653515862040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1026937269984591936) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785941) (lf 6789077440436839301140) (lf 121510330785941) (lf 121510330785941)) (lf 3260711)) (node (node (lf 83418980732527781374738436) (lf 9150359765465805717532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 9150566957436944203852) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 891795196571336726) (lf 14832803997) (lf 14832803997)) (lf 3424613)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 675614717875765256) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454227497) (lf 882796793409601574) (lf 62129454227497) (lf 62129454227497)) (lf 1116978478823964700))) (node (node (node (lf 4630585349) (lf 981896878281670732) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 9150566945342316298294) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 7453160222693544607756) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3318163)) (node (node (lf 385055) (lf 102258876825624) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1053967664244621376) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 720657311219318804) (lf 119311441748119) (lf 119311441748119)) (lf 3359035)) (node (node (lf 118209782145171) (lf 8855337961075482624028) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 9150611998930776129622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 747682207518474266) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 1035953265466703912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 7969732104954111623176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442827) (lf 891809488611885104) (lf 15772442827) (lf 15772442827)) (lf 94567328645164))) (node (node (node (lf 1105927) (lf 1080981567373705302) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 8043681238323460374586) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302214727) (lf 7305631306099873546252) (lf 5302214727) (lf 5302214727)) (lf 3293455)) (node (node (lf 5435957261) (lf 1026930672914726936) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 9150503904843137646664) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 81370840432660) (lf 66526426865689) (lf 66526426865689)) (lf 3342663)) (node (node (lf 48932092846103) (lf 918828887084204072) (lf 48932092846103) (lf 48932092846103)) (node (lf 12483739806) (lf 5534653800828964536328) (lf 12483739806) (lf 12483739806)) (node (lf 1603338648727093284) (lf 7969822190140798730272) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3383707)) (node (node (lf 1318945) (lf 1035922479140831276) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7969786148149640167432) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175161575) (lf 101162049847352) (lf 16175161575) (lf 16175161575)) (lf 1116992772206690358))) (node (node (node (lf 900799099506311300) (lf 1117021359509012586) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053936882281627786) (lf 963880277192015936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698586323) (lf 7453277316283856453644) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 1812111379) (lf 1117021358502264856) (lf 1812111379) (lf 1812111379)) (node (lf 103366442500244) (lf 8855419050058031251528) (lf 103366442500244) (lf 103366442500244)) (node (lf 1558295504352788506) (lf 6494001593950499291158) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 1080966172666970152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 7231790284410349322248) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 6789194542823244169252) (lf 15504007335) (lf 15504007335)) (lf 119855827861528)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 891787499318853640) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 972886377472131142) (lf 974899) (lf 974899)) (lf 119856096297024))))))
set_option maxRecDepth 524288 in
private def p26646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac636786b08d1f1b3c34746798d9e19e237ec7190df91ba638c86e88d1b1c64346472f8e7e1cda396c73f0e591b9e39f86e68e431cfc390463b8ebe18ea393c75f0e611c5e3af87268d971b2c38b47018d961c02379c6cb0de51c5638a872e8e271cf438946958e7a1a5200ac75b00291b463ad86d08d2f1d6c34b46078e92181a3a0c7470c0d18ee3a08606802b18ec00a46378c6e0052743c0651d0d3a8608080631d4105fe0e3817e9d83075c7604e5f812a397a14ec095053910ae04b842a816f024405b40b3812202ca70ac06d1c2908d60368234885b025c2164431812e10c211cc06d047108de0368236847701b411d4285812a0a1213ec09504f909fe04a827e850702541414e1d812a38721e4c06f0791050e0358142829301ac0a4414b80d6052a042c069010902c604880b0815f024405740b5812202d20a3c06b028d05160358144810301a40404e138126384a0c7c093031d0636049818c8327024c0c943cb80de0f2a1e6c06f07990f1e03783c69c7b0dd471e4e3180a238c211ec06d04790aa6154862e8c97192c3a5869303d13a660358e9882ff022c07f819902fd3bb62a780349dd7173431746af8e7e1aba75bc0e31d6d3ba62e485f89dcf175c31741bb80d607540a141b9837618b40dc4ee586a6176c15744ed89da188a1e7c06f079d1b9636586e49dc7194c33dc7590cf53b8607e814d026d3b7e01883ae83d718d40f54edd83aa036276dc1fd04453b0e034804f0101031629380c51d861c4a32ec65d01893a6e02580691d353b660278e349ca3013c728407d804a007403e46998d32028276bc6d50c8d3b5633e86d69da71a843944ed183be14ca117c22f01893a1e15e8e868dc71d6c3714ecf812a0362217c097085d195e03080c50cae1d643238079000a1d0a766c2cd01b13abe0628eaf027110ce04b84328d573af43554ecb88b201841b583df077518f607184630aea18f232dc0c50cb63af403c46618cc20312759c06102aa04e231ec26307ca018431e4ead89763aea74bc65701893a2e1fb84728e873a2c11646a18eba1d0c303464f80c2090c01e8074801f018432787150d4208ac00780051d2d193e030864f0cde3aca117cead045d3b2606286570eb21bac31884728da71d2c3694ec782063a3236fc6cb0dbd1a6634c80c48cb319640624e27818a11cc71386569d8b07f47514e7f820601ac73f4273811a09ca360c75d0d8139ee034804d1cf53ac60348eb0854703c415182ce8d53024407882a30d5118fe31f86f28d4b1cfc3524ec38e7a1972382c75d0e091d463a987508cbf197c06246f78eba1bda758c0f51d613a0e0778e828c8303b43204e8d80d607747464ec181e607ca353c7590d4d1a763a5869c9d7f1a4c75ec74b0c953ade03282491d6d3aee03180c51d5e04f235fc75f0d7d3ade01d80748cab1d6c32a46b38d660b22748c6071d221c6a354c055015d1a6e34d875b0d513ab6756869c9d53019475b46998cae1d6432946418122012c057463f818a190433046398d321a8431c863f0c8e1b7475446d98cb6031231ec0c50cae196c31c863d0c8e1b64754cea900f13ae63a586d89d6f07ec1164eb586d612ec1df4eb380ea000c09b4eb1809a01f203fc04d00fd3aae75580c48cd71d2c3354eaf8cd63ab63a5865a9d57197472281368d6f18fc35b4ea9800e0eea741c09103663a0a334c7590cd13a9e031803d01c20554752c0751d0b031474286469d4701b418682348d031cf43404e939d261a62750c1cd026d3a7e3ac86988cfb1d6c33e46d58eb21b520c8c09303213a7606582ce9d3703b403e4e998206050a336c66d0e7a1a7a74bc13700ea3a563348e938eb2191a332c75b0cc93a463af8740850302541404e8f8c7e1a82399c75d0e653a3618781429d171a84062863f0cbd3a262018082832b024c0ca4e8783f608aa0cac10b03291ace06286b31d0b1d6432b4e8380a602ba740c06d03fa08d273fc1dd0285020e03480829cfb01b40fe82369cf703cc03e4e798126065273bc2070412183a73ac17d034139ce16d82fe9ce338fc01a4e6f80aa088a35dc75f0d751d1623c84948e1704d418547038e8a181a37cc6890cef1d4c37c46458e061d7c34246438c8619da27dc6450e0613ea363c70b0e321b1a736c6f51cd71d7c3814e6981ee0b3a733c51b037d399630387070ea61d12731c60f1cc300bc01885528153148405481f1037d397e106827e9cbb14742eb83a10895396e27886229cb3133c72bc4770925395600d80310751080610081ff0695394e1a5809503fe09fa14ec1ff053a09f2728c06901ea01f2712c3751c49393e04b846506ea10ca726ce4d180e0f745fe4e4d9c92302c1f08bfa9c970d3c1a54e4987e60f6c600407f80d203cc03f4e478db6391639e866c9c870d3416e82fc9c83034406a80349c7f0804101860e9c7b01bc23283c69c7704242474e398a32114271bc609098d38d60798e3380d201f2718c0f300d2100c03f470d8eb21c32717c103025938b628c84549c57176c3174e298daa389e3ac86ea9c4b025c232842a9c47088410d80349c4314841ab862e9c3f14843174e1d8b760a0238ec75d0e39386e2ed8e198a3218ba70bc41509fd38562c1823c9c27044c0c74e118c1208d42c24e0f8902120c01a4e0d85b20ce211ec205047925d6190832b12e9) (q (ReplayFast.packedGroup 6 0x3f4e6588b7704a232fa7e8c53d04de10542dc4fcf88fe142a7e6c47b1c2d3f2e2cf87ba9e2b033c78a46c58e5e1b127e4c7210ab13f1e1098f6a994f024404a8093189234b40cf8ca69e87117c7a14fc5890a14327e1c6c10d793526319879098c706746314c8b999635240ce8c8a9f83081411b420b84160834307463780ca07dc31b410182023aba7dfc42d08663ef62898f64842b090c0fb82149f77076c1a4818c9f7303dc7dbc1d701b13ed628c84430c5d3ece23483cc9f630a5c7d7c1ff04f93eb60188f7b1c1e04b212fc25f17c209346cb425f84c2091c12f8bd29f5716842cd8b0c9f53163c2ca8589160d3e460358f909f4f12143d94fa58a7a15727d1c05d1e0121067d18817070a21027d1c387070220927d0c439086e308a7cfcf9306653e763188aca9f3718d45ad4f998cee1cd27cbc63514393cee79d83b89f2b30ac0ae8c129f2713ac3114f9180de13227c7c0ef1851037622d83df01ba0ef21bcc3790afa0f227c6c30705ba3e1a7c5c3df07793e2627584c69f0f075c1af4f8581fa040460a4f83822239e27c0c0150c913abe0318eae8d571aac1394f7f83f609ca7bec05d006907e60fc828d04e53dee2a5860e9ef30764085814a9eaf11947ab4f7785b60d5417f4f7583b60d241af4f73869209f27b8c3310c4d3dbe27284e907513db629080ad03853dae29d855a9ed3145c3174f678a2e12aa7b2c4850a0d3d7e082818c9eb717243174f5786ea0f227a9c5590e321cd262ac5d10bf10ec62a382190ad10e9e1d3801f076130c6305856c90f30b741a546018dee1c742ac8601092521de23f84ae90d7087c181486388fa12b242dc2db060121461d0856c908b09e472548078cee1b0a3e3c5150f670624283479b8a8e00d23b1c6d10dd916de2a3854500690a4e23f8504810f021c384872f0dce023c04485b710ee1ecc422844106fe0a4c314851710a20e1c787886a8527021c384872f0b6e21dc04387090ec621e435782930f36173c3e347b38ec621e404387090d5e14642e6829381120234317835305261f1a3cdc0870e121abc044808d05270a4c16187b28b6f023c04685b68ec7021c384872f1ea51a161a7862e810f022c047868508ea021c27f8862810f201c34285e51eb61d8c043808b011e0224046848b090a12341e7885b0f3614cc0eb8f4b18aa313c25d814518611e6e24685e50a06076c3f4818d069214cc7a58c768d0b1a143cd88071eb61d8c04387e98bca07bc29946859eb6201c29981df1eae3d6c7af88630a0e022c044808d0c5e068c1a186850fd21afc19e41ef83e207bc06c4f6381ee07ca7abc08b01123d5c39d868f1da2068a7b0c1290605201e43c8635100d3d7e7ad808b011e3d3c27f885108f6216c7aec4e50a5d3d6e045808f0a1e145c4318f4f10a13d6635f86848ea31d4439a4f53811e02342f08f529eaf023c04685d10b9221ac43b8f558a7a16e27a9c5b710ed3d4623385ec9e9f11e427f4f4d80ca1b7475c8e8f0db2002c1164f4b812203bc06c4f498c5618b42254f4786da0ff41e34ed39da615e27a2c42f08660dbc71646558caa1b5a7a1c36b07ca3d061dd80dd9dae01e204ec04100c6037404e87370cd2194a04ec19f01393cfe01f80e304c60fc403c4f3d8a36070a79dced700ed3ce62878519031e006c05841bb821606ea79bc1d90216063279ac5db08a53cce0ec81429e63121428785049ddb04140e981a9031902861aa822305be0bfa021c0df008610f405046658b961992702c18d0322044c2824df78aa23bb26facdf708ba118c6fa4df79c0a116c6fb4f2f8062041c08483cf1e5b15f43074f2b8aa6183a2fbc5f705a50a9e153862e9e530de41bb860e9e4f1b7c1dc4f2586aa0bf2791c51908953a4e749822c9e433b8419c4f1f85560ea278ec1b50c5d3c6e0fb864f1d2608aa78cc2db05f93c5e323845d0d9d3c5601481429e2717342e34f11803238ca787c5430acd3b760358edc9e1b0d5c2ea82b49e1704b408382fc9e1315242e34f0786ce0ee2782c4b30289192e32580749e0707a404f86550d213c0615583ac9dff08b400983ba8ccb150c2e3411f8cca047a77ec7130a51198e331811c9df710f404f4ef9860e0d7a77bc0ef03e53bd62b2862e9de700cc1d54ef19c7e088a331c6690cc53bbe25d813c9dc31b243034eb586da0f3a759c51d0c5d3a9e75e80789d2f11a41b683c88ea70c3c3a94e498aea1d7e1b383ba856311a406c42ad856218ac156475d836a02ba3adc6691d410dce19a835e85570dcc1b8860e85530aac154475980ea3a5475047539d1a04341a5835e8e97013c719474982aa3a8234cc0890d311d0e0328742845f0194117463d857618f231cc0670c711d1e0e48ea68e7f1174239473d88c23ad239bc1c91dc11cc60e48eb28e570fd4724407980c201e203ac06100e901de030807680f7018403d422b80ca08aa050c0890141060604581808307022c0c143bb80ce0eea04ec0890139106e047841a8773019c1dc43bf80ce0efa1dec067077908c60328230845b0194116413d80c604f209cc063027104ee031813a826f018c09b4419811e106220ec08f0839027e044809e883f023c20f47038ea61c0a38fc7530e5519d63a986748e331d4c38f46878eba1a1a333c74b0ccd1b3e3ac8e968c6f1d6431b46cd8d9e1b32364c6cf0d91) (ReplayFast.packedGroup 6 0x34c064806f00d2008c00b8197033237940574f03833e3c0a3bdc77b07a201bc0348027002e1ddc1d4838117d9334e30484ae96ff334c5bf8efd80de01a477e8bed17f60fa46004efd80d23bf46888bf69dfb0f5c1e98c029dc70fa45fd4d1187ba4112325c1550c95334e68883f107d6334c0378dfc9a23334c5bf806f19ab41b46f04cd387ca0f7c1ec8b7f1bdd2e1e318878896ff2dfc5c383d1004e005c6698cd50752129c68883df1df9344603483d1004e005c1d484a700d62dcc5c484bb1ede13c443087ad8b5a1eb266acb7f07a234446698cd51dc63bf61f28cde9dc701a45c14cd99dfa1b6a153c0c9054e0b3a66accd300d20f7c1ee8b888c7f18fc2384cd380de01a46698cd919a9334e5bf83d119a5335e1378e0c99a7129c8344ccd8ce21b2c2944b818bf618825bfc52f07a2009c01180170a32146c28b83a916fe04b46694b7f8046005c096806f00d22dfc5c083ef19992dfe1f183d516fd334e0378069170a335c1ec8cd29bff038c12482bb0d9e3abc323800300e92fd6037806920ce3b8a42fc4bb10be169c4304b87970e2fd48338dfea0df07ec3a141f9857a07e2833c3e307ca0f7c7044dff970e37fc5fa4ea9857a3aa278dc2431e3537fe0378dff07f2380a771ce4d181e01bc0348e4d07b6302a5facb8717e937965d2834f031930462ea862e981b08fc7714bf580d201bc5ff8c0d07c230425c3cb8707a201bc0348027002e37945ff8c1107ae2fd2688c4a71a212fd68338bf49a233444253906a980701a46054b6f980610ec5b74de59bca0f641f8806f1c0537966f28b86a0db0fdc6f3506b804e005c1d685d70751419e2539066a0d3009c00b90669bcb0f440138023002e379425383ad075204b46f6c5d7175137960378ded07be3792833c3ad0752175c6885065a0ca0fd41fb8e00a0cb37e41fc8dfc99b32e041fb8cda970f2e1c0378cd8970f2e1c1f28ce2970f01a45c350638c761d32822c3d717e135762a085689a6741145e94d118046005c5d4812c98bf34440aa8d5c989f313c699819d18bd313e0cf8199189d418601380170ba617441d54ba181aa009c8304101839a04025bacb6116ee2d745b1c19b16e92d865b08b63033a2e825b0c19f03322d82830c5d30b9210b26e4cdc917c93d0600980051e81417e037806b00d22e7c1ee8b96a0bb01bc0348bb307ba2eb282dc06f00d216641da8c00a0b30fdc6b350578ba2159a82ac53b0ab137261ef83eb1b914126035806920911f563ea87aaa0a70f7c1ee8c10a0a3193c32382290d9d2f7e11f824317bd1f5642782270fa941365c5815f1755412665a9049209a2df4827c15716e54136035806902c6412e0a68b92a09301ac65a806917162ddc0a88baaa08f008c00b8355025932d665a816b02aa058464f4cb5a08e32d40ad8c98a08f053c0b28cee8cdb08c4336813c8f332ea43cc5045847e2f827b6c3571ed9410e1f28d24a08340d41d64e1f80de01b41f282511b412ede1258bb697530d5470f4ba7974e092c5d44d5784a2098c6ab4fd380da01a47e9503f99922dec1288cc0a07b1e0c3b983b50ef940ee2ec821f18620bf281cc06d00d60b6c18c503780de01b42cc83b51b4540d6037806d206715042c25031802e00941a98222a05f38cc816c01d04693bee32686db07be0ee400380769dc70aec3a146398c7208b2753c6090c1a083a07fc0df039e067427c8efb1dc603fa076c46d1d4e1bba025c04b01d93a260288e88a05739041e4502988d20f22813cd5b04923562812c44520470dbc21540ff81fe06740c05021821211fc096501f9cee08d280ec3511c3d060e27c8182a037018c0e8865ea0330df4307501780b60eac1d784a7081903b60768080a02b13a42974f3d86ae06fc79e81051cf1404e56385e71595404623385bf06fa10b2798c1ef20091c2639785b28bff1cbc38445fb8c22184c30a85ff0bf618c43198f310e761b2455790111572287c2878f6506b205ec19d8a54a023203c5638811143e17ac2f3835d06b203645658a5506720cec137817b02fa278c4988357014e146c0f781be9e632abc798880f158e204450f85eb0bce0d741ac80d9159629542d985b5082a10441378a9713c6146405585db08a13cc65638ab90bce3cc456584110b65403e036823700560362322c64503453fce04d8ff2a01b11f4307500b809a020a804c385200f14f42ac50058a3614ca801c4850a0a3d5c2655001870616842ac4fff83ae3b3a7fec3850c013fee14e86649ff315042b34f538a7a3d4c2d94ff785c2048c1814ff58a7a1c6c39385b2871f0e3c1cf80349fe7069c37c84969dbf006c76f4ff180ae02da784c097012a3c227f7c1351a293fb619282271b353fae04880950bb2087c15a4e939d2601e26d9cdb3191a0a2c6dc4ce584de04d46724d1982363f52620c2130abd30ee68c8c41086e30ea68cc439087634627f4c2bd0d9d3f9e27586269fb714647ed4fe58c1215a23a0c7411fc71bf42494fe18ba218ba7efc52108a132a665a8ca9033630827edc5d31fb53f7627784aa9e23145c2728862998f031c7884c7381220254639819d198d3f6e04b809108a13f661098cb38a7a156a653c095194e3f640cd819d19653f666538091012a30740cc8c589f9f025c04985111f9d1c2e30d870a9faf025c049850f0a113f5623b84d30929))) (q (q (ReplayFast.packedGroup 6 0x546f7411d802a3bf206ac1ab0161011623c8492802b00541e8811d01fe2dfc08b8231008a053c601829901aa01b40348bcd0aea3c4442c84bb181103560a783d1053213c4601811700d203548308f1110be302206ac3d1004e005c06a903507550356037806d0b0a15241e8814f0532128c317849b00d22ebc06a80d30192009c0f9811f035a38e428384328533009c00b83ad075241ac81a806d00d2300c14c857517990a66427811b0f31011608e804509e2047402283d101fe009c00b83ad206a13ac81e423196fe053408e80ff07a2009c00b823109d613c4820903c84632dfc0a680458f1a18cc3b7401587a2047407f8b7f004e005c00a814d008a0eac7b79035207901165bf8015029a1d8407481c901fe0f741ef806d00d210d414c8b7117a61114602823117c20a7402282a3178108c615d8230853b03fc1b5806907be0f740368bd316fe05340e480e905322dc43b0845b01fa2f84151876f178218dc375863508e10a660208f02813f07dc606405f8422157a00ac01501fe0f741ef811d00d20a7402f8b710892047a02fc11d07a203fc1ee83df00d2009c00b83ab16e2032400b80b30bb2047a00ac0ff16fe03f408b8041013e0a64788801507ba0f7c0348c0520a610e425d883c802b037c04c808907ba116c1ef806d00d2017c0128e390bb6173413f8bd3180a2f5c829836b057a00540e88658853b0f7c82e429981fe037c04483dd08b60f7c06a806d00d2017c013905d17a6414c0e884bb053210ac21684f70b8614945eb8713057a197214cc4430531027e020809e8533034c0648ba903e5027e1e883df004e026414c8017075210d406f808907ba116c06980c900da01a402f802520ba2f4c7da905303a207cc0cb835706a2027c13e86531fd22f5a14cc3d120d6009c00b8e39075108c607481c908b6017c2fa863e83f70d0414e41ed860e3dd20dac3d91bdd0606247860e82ff067c0cc8c52823b2fd407fcb7f01fe04740bf80d3019201bc036805f036a053c07e876103e6065c0f683f71c3e36846df8dfb0576038c75b81d10c8e003c334867b0d9e0c1c09c852306be06043bf81891aa107b60a7806f00da017c6d18dfd1b82380c15d80e51d6e074478b41b580de01ac68e83f71a3d05fe0bf83d100de06d40f4ccd507d60fc46fe41b58192009c00b906105a6176c2ec83aa82ff01bc832852d01a603240f9862f06ae39a208fc0d3019207cc2968f1c823b03fc08e806f1aca01bc82c411d96fe03fc037806d00d603840b0817f023a047c0e48d031a163adc326869506c607b208fc0ff16fe038401d806f00da01ac08f8da11a3a36fc124864a823f03fc5bf816101c201bc03683f703d21a4c75e811f1d6e368a08fc06f1b81047608f80ff07ee05fc5bf816101c200ec0da80fd039207a43498667023906d6037806b1a3d047e0da817f01fe2dfc08b806b00de347407e816101c200ec1e880c9004e005c1678f6d1bfa0fc470f8de100ea0ea43248491023d06d60bf80ff16fe05843b2417f81fe2dfc0b080e101a60324037806d0046005c0cb819f033205fc6d08c8f1aa202bc0c68287066a06d435482991b1636dc32781f7057a1aaa0dac02301a6063419a806f00da36846df81b51d6e191c3538fbb1efe36da0bfcb7f032e03fc1f583f702fe067c0378c910266032400b80b1015e176c0698023031e144c31741b580de008c15d82bd1f7636a20bfc199032e0584070806f019201b4035805f002e313c69d8ce71a9602c40e48447088a11246a782a7011e11646a28eb705763a12099c62d0a6503fe037806916fe04cc07f8bad17f601a4037806b172e072407e814d027219ac34980d30192005c07481e902fe065c0cf819916d62e9405880af1e7238aa00ac08d03f6005207fc06900de01ac5cb834317fa2ffc0e881b501fe21843d68c0081ff01bc034834317fa08c428d83d109ca3bf434880fe8463034c118434380d201bc0358b9702a61334264877c826701a40378bfb02661cac5fe4231819207ca099c06900de2fec5bf806b172e0f440138017068604d40a68133175a14b45ff86910c5e08c42ed85d907563bf2118c45d00da01bc0348bc901921cdc11882bb0bee2f6a118c5bd00da01bc0348bc900be009436c869d04622f542dd827e8b7b01bc0348025011a023c5ea8bf90b7a09fa39bc0c900de01a400b80df01d62dac5ed80b30ba60b4a118c1fb057a3a1c82d82308d23034c0648776836b01a40378bfb17fe1174296806d17920f4406980c900be009c00b802509e23bf483583a90c5e10d40f98197036a0d441ab8b6b04fa022402080df013e2f547f48652868701a40378bfb00da2f240358b9707a2034c064805f004e005c01287610d2214b45ff81d108ba1cdc2788c011dfa1dec1a183ad086a40d40f98783036a0d441ab859116d609f406f8bd5057a18fa39bc0d301921e3439b862f0eef0d540f9473787a201bc034873717da18c483087888e6f0dfc77e469180d201bc5fd8b7f175a03a40bf83430a2e13c45bf806900de2eb45fd80e902fe0f4431786910eee11ac3c4906117422fb421b8bf88d231e342e98b8686870f443bd85191dfa03fe835862e808f011c07f417f80d201bc0358b970392034c02f8de503d21a4c348866b0cfa1cdc183835f066a0d0c0bf8ba49bcb01bc034819f16d6) (ReplayFast.packedGroup 6 0x1eae1a8851b0c5e177435583590bc641c43ea884d109e206c81b87aa90a72c5c57089ab082a084c1608d889017202c23c847b1535202e1a8851b0c5e177435583a70ec241741ac8f791c563db4429908f101641c2847c351177a423a429c6ab151a214c50a8a9b14fa10541c190ad1a2d20861a8851b0c5e177435587611eda41c400a8820a1570e1c855509b954e18d459c503b957618d484d4d8180d201bc6c0903a9e83162c736476580d201bc6c087f083570d447a0876120ba1d940d5485390a641c2847ca7b070a423c73650ad826a231a855c38515a941c628d87e89d0b11e47424dfb88f211ec59747f1802a1fc26c0c4f3081906ae3b083511b020c0c71f8223003e01746fd81aa9b0306a48024765891e0aac1bd81ab8a3611340d590048ec30d447b6851b03121cec1ad87651b0200943b080a920e203622ffc5ff1c2d39be0ff8e6ea15317cc35950a78c1e0d8e2a58362a14b3bf401a4d0d85863432851c05d07564286019822290c70d6419944e789ce218a84fc3871a8a19aa84ec4871ef52fd616e8e5306960c0c135811717e93ed67da871aa1372d3484a8b1e9a07340c83d509986420c9c46350978e9e420638e86f71966420424a50958ba64072832c3331c853e968328fa4a1270e1c1c28adca123188c3918dbb899a1bf40224d89870601cc6c48dbb1ca22fba27dc4fb0e35423e4c285a514f5397e1c384771cbe19aa846c37f1cd9422e20a906aa1131c4c29250878dee3f527a0c351005e3d02842c52120f9420e1988624a103045c1088302a0ff016476d4bf597ea41ea83ec5d30c5d41ee29e85b4a0f31ac439250778b3e260a83ac0f3038541ce29f85798c32089c2bc507188421422836c4671a9e10ca835cf4f0bfe16ca834c06f0561419e019848e9b6f125c6089006977b10541c38045177a1bec0bd872f1b6e0d2a82ec73b069600bc82e50659cd61c6a830c5f91ca2102282fcf29079d4176019848f0415416e1c380451822157a82cc3871cd9414e08b84cd092941161bf9056a0870ccc17f5041826a0b041138cfea07b121c711503b802a20c2813c4870c1d3ed67358fb4a03304941108302905b00544164fed873e15aa732ce651c2d3fae2a0856a9fd317446ae4fe38ba215ba7eec1bd038203bc0594fc7882a2ef27dac4791c2d3eae00e803307513ea65408381151d3e9e2a0860e9eff18543088a1a8ee700543b94f6d812600ac39d4f41830e1cea174c2e705d200d279ec0930122070279cc547041d3cce1638a209e5f08cc78ec5851e2f11a41e34c038bae300a781c5d50d093bf62a6860e9a23014c07880ae8e7709fc1a5473987e60fb41f08de08dd3035c68844418e761ce434786e9088134460668d108883026c22081a506fe045c2574efb8a2211fc02e8059095d3ade3198aa29d0b11ec4fe4e6da00e397e7f187229cb318b428d818f0695393623b8b3a9c57119c2174e1f870e2ef2701c05d075918061c386009bf7119c2194de5819a0b3a6dfc5190a5d1dde25d8c2c8ec318a43bb87609b6f09ac7aa4da98e2a1b726a2cd450e45368e73485329b431334311479b899a14ba2bbc3b30aed0e8e2b7856907461e6a6c5c0151035140e281860e9b030d443174d658dfe19e40bc4d578b424022384c53d0e11354602a80b68ebb14541a8875c9a9f0dec80c4c6b844e026c6354d4b802a1e4a6a2c6fd093134ee246818b0a0d34de1c38e569a3b0dd4232842c9a2307cc2994c09819a3022685c5ad0b2a26fa681c7350e32401a363c6c7067d339e3978f5499ab00bc73c4c918c662b2a647c4870069318e1be843298a713ac2624c118dfa1c8a606c46718130a140198432980b18242624c03872e3fe25facf9909292f7671d860e979b00d417485f78912183a2fac5f50bed2ef623c8f4f1cda124a5d7c489027e132a5d6c7030e6a16e25d0c3851cb12e1e27a852e96ff0e6422a4b73840a0a12076c0e501d9247628d8f3c8687119c1a1491b81ca3bea48ccd57204d217e2cb8fec81bb039406e485988d23cba08fc5cf023d20f61f28d108307073c0c14215807a08523d9c5891f551eb62e985f88e7f03a439f473d80ce1cf23ccc5171fb91d9628a87648f13161c7b547838a2a3e9a3bfc10b1e651df61a98fea8ef7170472f477788ce10bc216803306f61ecc1414765831214223b0c62b0c521d760c485070c1a0d2a39bc737177a09246c04737847e090c5ee472b89de14ba355c4f30c4512ae27384aa8d2716347e3469181de1d7233dc5430b9615a231ccf410c7119ae1c38fa482ff05fc6318d368ccf145c256416982d22dca32cc0f70a69148e2ce85228ca716742c885a716a1192e1ef81e88c7f18fc2c785a9133d18fe4d28593161d17d62fa8e4c8c6f0d2c14b8e528bef17d4605872b181d17d683390648b7b2ecc5b88b9f013a2e222ddc523161216a44ce45238b56169c4e144a38b0e16742cd8b0e89232c247d48b0288e301347174447923224741c3891a888b07fc111438b8a1e11fc28343638a9a00d21a1c5c31f7d012602483e90aae0e2a169c10b1d190a9e1a9903a853b0b3c2ea82d4853303dc0f982cf05aa08c628d8357182106b60fe8238823f09e4157411d80ae02ba07fcb8502b6328200ac06b00d2005407f905f173503fe07f801500d60f7c821401581fe04741ec83df07ca)) (q (ReplayFast.packedGroup 6 0x69e287853282f328740bc8533198613ac51c84f1146611dc2798a29099a22ec0bc850f0a3614643ed8a3d124628bc71586ff023607941c0868f0342069c6b484f91976358c6b5c05b1caa04b26b4cd6b087235a2661c1790a6929160f290dc93a313bc298497386a618ba3eec05b07511f6e28c8493070228ba0bcc1791f2e29120bcccc3146605e40ef87dd0fb617940eb81ef06be287449188bb0a5e2744194897293a3046c3198a4709d63c0c51c89d11faa1bfc3668365058225ca661c179143a14bc2788cc29fcf436c52346278bca03620bcca1d02f2179431a8a4482f3145c5198a1d0a5a1f743ed81d71f723d2c45d817909be188c52341798c5218b428b851b0a5a14645178627147228cc491811b0a1e28f423c81df092a1bfc34781a70136274415b8179198718cc52341798a2e28cc2878a3d08f2146c491811b092a1bfc33c86cd0a5a077c0bc8fe68c4f28cc491811b03be134c7ea86ff0d9a19e434781a70c66026c52389d10c4e0adc0bcc31b1d8a0be40bc8365198609244b950dd88f2046c24a86f91ce9436e3198a1c999703fc6658be9029e344a229c091012e114a86cc2e30bed435e2a283950acd2e460b0814d1721205e31988168cfb19f4324505d874a417286ac1d31cf1434e2a390c4a1a30a1415a50b1844242c26d5c327113106fe1aa81c3037e04846d550cf85b63dea148c26f0521412e2cb8a84975732d45d5904b16f942fe1ca8481095d36ae04980349af7024c04a834a99ab335413e4c81812e42fa63cc355030e04840e04c6598ca36ac640828d1b0531966328289051e31e2632cc65051635ea866c0c7059d432e242860ea193014404150c783b20512862c5d10ad1430e0ff828282cb0b7417f40ff81fe05940a88b9ca183076c73c50bf86de00d285dc60b0ad13286218854506de15b25c2d0bb197a2e140aa8ca0a17b03f409c50bba1762e740b08cf4a17705340a78bb09beb11846fa437b86f610aa85cc31903ba051285bd0b5207b17dc81e50b186aa42c2080c4bb020142d616d860e9c9b37ec7268b30a163388c83c90b0a1670b8c30750b182420bfa393c7270b6942be18c90ad821e183a5f2c3dd07ee2f9284dc5690c160bf284cc5690c1615142a38303212f048401a509586660bf283cc2df05c200d282ec355072a4172171c2e320f1423e25f860ea0f30b9401a47a7802a1e9a6ffc0651bfd41760949036a0770c1418182db066540de7fb830305be00d26c4c129060922c66c488b0a0032fac6dc82491b353f7e24482e50c1d3f360568fde9f4b016c1d482db05553db67b688bd917a0c7418f88aa917b22f419489769edb28844c9832311a9225619683210656225212fc25f04ca09841278bc2820f041c084860e97b33db46c8825117b13cd62908f349f3f18fc4d18b0d0b2e2c527cec5150a093e6e40987a30b2e201248ec1ef01b2029c48e4f6d8496098c5e24f558b9e0d5c7a0c51b0c5d231e4638f4109ba133c46448c7953629f426b88c6916322c45534d899b1213446c484df11913d0646184d314fd3a16245842c91df13644774d899536136446348f191e2362426e84d315ed39b659c890109a62d12458cab109a6235226dc8b109b6137c45748b193d2138445848eb89b6138447548b39cda27ac27088b29cdb135426c88ae93fb27f426884df116527f64fe84d9116123c659788f109ae2bb26c4c8e7099e23da648c9ff1402134c45a479b8a361e6c0d54bf594fe284409a88c2977b2874468813515592cee29e9000965700543e04b178c6232424d5c26b13552aa67d28e16935710442dc48678a3614ba429c36d0795213e29e85b2909b162c5ac48438b42168c2cd89a2835706ac28d852f06a20b7409482ff09e2218a40bc015106d1ff63a7862083570b740d54761826a344a382c3c509d2102a0d5c817035618cc84a83590ec21c143fe8ab7152a28741c38615008a1bf43ab88430c42168c4c74843864e23423fec351212a0d643b08f6d0ffa11e45de8a130c2a210c840874f0c420c9c4624843a12a168c4c247fd8ffa41c2382d095153a2a8c5468a150c2a4264382874f0c42168c4c34705882a14f41a8871d0e0a1ccc8008f5514fa09ac3ea834b153605ec7e6481783561d8431988171f392106319863113c5205e31886330bf60d6440b83511572287c23c882d1082425c3104841864e234a416c5a31321206e23c84771551205e318880b8c662a923f4c387103506ae16e81aa8f0713a429b41ab86a23db40d58f93105a205c40581ab1f261e0c3eac51b20291e0e3c183511eda1fa423c8bbd15be1f543d58b268fd3146c43387e90bba18ba40bc1ab1f26205a405c1ab06a23db41ac8821101620b643f8acd20e23e6a405c3511eda0d64410880b0f060d644108351086a40ec23c8bf5200a06a47cf82fe90433e7c7f34295a0f20a523d5c3850b3a39b22aece910f1106ae0d587ab0aba0d447b6851b102e18bc2ee882106a22ef443f907090432124838481b870a2b7a40bc3511eda202e42a9071213515763b08b4b1662280c59d8b1f0a7a11dc1c384930df61c842ae821313791eae41086ab074e1d84715880b0f5611e423d8e851656214c47547ab86a2146c31785dd0d563db43d58817105a41c240bc3510a3618bc2ee86ab1eda2ef43eac5e320e2210c40b88411e81) (ReplayFast.packedGroup 6 0x7a206fc0df21061062388c3550a363cf234dc25104c609746b840df819e037c3d7835e81bf1e1406f87bb04a2098c132871111020d643f787d706ae031c34d829d1e811a6e0488095056617642ea869a8faf031c04a82cf0f9e09bc6c7830d1b4d1e163c287af0fdd1e163cf87bb0e22220406f826504ba098c3c2877d018e025404982cf0f9e09bc6bc8da71a820be463947858f76037c03887d710e91c4688688750b1a167c43d85df1109037e06f871118aa1e1406f910d102b03442f647e78fce09bc43247d9818e1df416747b5833a315a3c2c41901be15043c285848f53178c16a47858bc61edc18686248e2343343be80de8e1f2d8c5bb44ed989e329220cc7af083111be5ed857517851066067835e83f330642ab8c2281bf331c06f87a903f211bc88f85750056189411b830f08322e32237c86d10f61ed42d286ab1055117e5db8bb481bf1ea40fc870f0aea21b443d80df10ba13b440a40df8aea1f640678097012200a404a84b302961c443c2813516be2e3c5cc845f06d60eec36e8eb91d1e1bbc754859f1736037c21c846e902b20ac388c5a50f691c3e01582390e1e3c545c6470f805608e420ccbd101262e8c0e6809717960dac22f802d003212ec27c852b0e221c3c75c86e3077210641e883d7086a0eac5e347ed9d720eea3ebc59f0b4a1f5c442469b8d3621d23d4c7a90c4a21d434d87bb0b4a1f5e88d883a8f6f205431a88848f5f0254049834d10f11ea63d787a88e7b1cf476a81828f5f1ebc2c2860b06621eda3e5c7cb10fa09bc3f647b7819e0d7c1a68d7a8f5f00ac75147a990ea178c34dcfcb110907e604b809317f22e943d481f910ea1ebc3148f0911022ffc4348fcf0a261a6c42b47af81262e9404b91168d37212c88e911883f318941988571005608d42c2860b005608d45e48093012a033c00c81f91776088c725835e83f302545ea824503f21a6c75441f9812a2f540488b6b019e0dcc0fc47a9972e447c3db87af0b1a162c88d87a88f5f189401587af046e2f2411383310fad1ede438858d0b0e1eda438c8710b261eba88fc8750b1a1eea88ec02d0032212c1d784151f9e21a288dc02d00323f6c2068dc7081144661c38beca22f14245ff8868972f21ec3da886d019e00a42d2882b09da051442e8785172e04d484187d88747175c1d151158c5a18ac1cb84550ade1aa43d651138bae159a669c51d0742334c428511189161412887c4210a09443604a80970cc9047e13c834f023e442e15a80f1016108662a3821910a144261c39006a20f18c446951058a763a467488558a2072bac3188aeca20307fc7cb50ff84de0cfa13dc27904f6088a87ec10700693bce00e8ef2a1f7014c05b50f9861a407a87bc2df05f943d62ec821f1ab943ce2ec8568a1b3436401a49df93be2b141378a509a6743cc6998bc0a1e743cc12482431b0943ce6bb82551b2d371e1d784ef075536460e681cf1a5134be314862d056532c68788dc685370a6c16844fb88f214f41c38559082a13ea281c5030695312e6588c4b033a34ba6bfc5d70add34c608281090a0d32f628f84ae895711f42554cb1833e312a62ec19f0332311a184cb4111fa134c59a42538c32089c184424784a631741238db9047e366a62ecc5d04ae09146c84c5d9afe092c6b9425384a6098412d824f1ae1094e123824104a6365a123cd851aee091c6c34c4d989a06740cc8c5c989b31340cf8d30994b32946124c5b98b6306a657c01f010132b66158caf033632f2652ccb9033632b262dcca5033632c2625cc5b0332312a878d0f321e2270c4e58587138d43ce87990f51382163c4df50f58b12166c4e250f38b2e168c2d48b4ea1e343c45aa859316a143c62c6859f16b143be2d28b54a1db092463850e3807a438a875c26300f5344e01e8076973b344c5ce815902ae2fa25cecd13172605bc5ce4d1382da05ac0aa8d12a1d339dc11b4bff97fe13e45fc4cdb99be0f7c66d50e782aa328a872c20b04f9438e12a8074a09f17542e989f501362b7a64ec01b21c52e4616c833a82c7058c8274b7b993a2e445bd504f83be32d48278baaa1c700c41d550e1829a055c61050df80a202042018536a18f173c7a050bd840a08d2828c10b218d11962328375079d40667a683bb0027003400987429fcf18ac2fc4fad8a1e141a4fdc103028d27e60ee814888b3116423749f7869a0c0a395c5170e55257e4af89f90c6a27624afc5e312be27dc2cb859913f61aac4f34d658c5615a2648cd65093127f64fe8c90885310a42824f9780ba32027c0c1d303193d762e985db05a1196e030865a9e8b39dc11c4f3b812a024415687a09e6b059413e4049886e0122781c1d1096e42f2777c45f06d60ee275fc1cd02713aae0e88eee993b05840aa8c9c8dc31bdc3704d6981c601e26b1c64d00ed079e07081e71d7e01da67cc14f029a2eca676cf8100f1330e036806b00d22e346828ced04ba058467c82f9193532ee25d801086130b641844c0d8c1e12741814a3d885e174c7a24a398b0608da519c0ad1e6928be1aa9018943b170c60648518bae214208fc34f023d248e2878f64876317641d84165869a059248dc5171eb922ee0198fac8fb70194828475380c63aaa227c1dd0ea51136227862908991cc61f5803f00ed00460aa891b07be3914398801100063cea0bcc1791fcd)))) (q (q (ReplayFast.packedGroup 6 0x38cc617804f00a23fac1868051009e07e460c8c1301d6305c61090e104b6228a1d9c3531ce50ac622d803d07ee2dc432886f301ca17c4239420784b630ba075c2b1183630bc0798b67183e092c0758c25174a30740428ed907fe30640fc82ad18520a2410385f30ade17444b440eb985e092c07583b3185503ae61780f3010a3b646148401183203ac61242b1856238d2075c0eb07662d7a158cc2f00a2308c0278c19174e3084158825b184a03ac6144ba7861a40b471a42b180d203cc0eb802105612e9623480f300d23ffa336c009001619b243ec1c90d670c5c60940dd811a160c6128067185e036c06680cb018e03745ae80f3171e30a460b8c1f08b617cc15c828904ae21f435940dd985e097406e4ba38be630a22d7c5831849037661480cb007a15c42c18c2501ba12cc2bf85af02970c5c0a58b97821a42b23a3cb7918511b5e6148b7901ea2d7461480f7182e1b5c60d8b97184a1d1c11b4b9781ee305c07a8b5d1852036c3bb80108e8f036c07a8b5d01ee305c0198155039203341e483cf07a212cc6898c2d0c8e1c3429446d7811a0af41218b790e8d0dce0aa82738286304a130c2b905120dcc139423d896612ec36b41bb83a2073c0e58c13182a06ec60b41c78daa19a40e38307062e0c346098c2102b604ea0e3ce15047a30942b883bd07ca30ba0b7cc2f0be60afc06d83d103be03e45cc8401182630ac0e38c2102de09845cb41c7861e0b4c85e8c151836022c0e38065057630b422e8e26973303d460f8b99185e092c130825718362e6e6108ec518312e660798c17185203d460f8401185e30ac2f98159172f22a42fc86290a6d2e3e03480f501b107ae0f5873e971b0f9413283bb1dae01ea5bcc45d18592dae1558f7c806f01b48718075183200dc0fe803f006a0aac611488b87a6308c028888a8ec715d4617471581e63e3c5ae8b6304aa00f45b846d78296304a103cc1d1832307c15682890dad020600e80330412081c04080f30a691b5e12b89648103100425e83c7019a0202368c4631859155e0e88c2c80fb01f411b40eb86ce2d8c22d802116ce307c07585f30aae0ee43688467184e11643b180488da303cc76e85af8eee304a2abc55706ce1b5c3688049184e1b7438a8b6316ce119c60f85f316d616ba5b8c0e500f12dae2ba8c1b00da1b7c32880211e7e2d740798fb692bf257c1dd4b6783ae0a621d9c0f3076613345b3840501092d9e0288e3496cb03ac2f9847296c70f7c1ed83d316ba2d7e6158e31184508fe144823f0591257e6d485ae92330d140fd85e90c6d223e046906e911b30747ba8c1491170f440414885804230ba43ec1cb185921ee000800b1d2521e685e8c1c814f0d5c05381c290eb21d45f983df1bd521d61e983d9180d21c617e8e7310db01640964865989632a242ec8870c662242423c26304aa363225ec4bd0c1d20fe41f8bb11abe056c67a483fa09a05740b88cee905705740b3816d19312026404828d051230da404cc33051633f2401cc5f02d6056c67847ff9f4233423fbc7f719ba10ec61447f7887a10dc61347eb80ba0eba22cc43708b11f9e319898c8fcb2a0c3f0c633161109161228d871b36090c5f542458fc209441228bb88fc335cc12e8bc48fb31f646bb826517691f6612c825b17a51f260ed8e4a8f7f1efc3e48b6704962d923e4c25104c631a23dfcc8321da2dc22dec25f17b24002237c69b0f9611bc2de87bf04921f223dfc7bf18e111be237825104c633fc04e8c6888df11bc1258b8d013a2d92237cb7b08de2d9c0cf888e8f9724645d38bb28d3740fc34d8b89049233123e4cc83013a343a3dfc09d1a091c9e088818c8d371c9c1258b7888bf34cc3df869b08bd1f163e287c9128a137449c47c989ae134c49b47c59112222c267888c8f7f34cc12b825d048a2f0a0b1c6931305054665a8bab02c62ddc0a88b8a8f7b0f7c1e98bf68f4b0fa46fc479d81ea02123c8c1290f211e5e04d8c7e8f0f1e1c3df479186aa147c79e478188ee134424a402180421f62229c5d708a51db623c811b0929037e048809303721e743e58ca68043202406f882b0eda00843198791194e1ebc3f08781221a1df4406826f0f7d1db606f876d0c661e023c3c791101a1ffc3fb87790fc11e0606f87a50b46200a3bcc26f0f2d1db68868fdb10561df43c0876d1a92037a3b6c7af1056025c049876d12be1f243b587bd082a05f469a81e50f7d1db63d7882b012e02443bc87c501361e1c3b687eb082a31840f287e08f0f20ac048809302fa09bc622878703ca20323e2c7e504de211a3bcc7af012a024c3cb87e50ef205f469681e50fed1e5e04b8091012a024c04d8c77189210540be87ea8f031ebc04880950f021e5c41f87c501361f9c62c81e50ffd05fe0bf8cac88a714741d0845289570e6c255485781220254786483b89de199a415c0cf018e07cc404c3550a361f647f087d901be18cc40185890bc620223ecc0df037f18cc318881080433f3c0108091005a00a400c802b025a14540df472784a2098c660429d818e0b3c14e897281bf037c068802d0e4e3e4c35583c68e4f1c9c2f187b68f77176c710472781a221ec393802b01be034401683cf10f60064014902b0f76163441587d910e920ae27487d78bf21e16314852e8e4f22142c38875221a17b2356c29104de1c9c35641e987ca) (q (ReplayFast.packedGroup 6 0x4326807682170f4432b40c58a4a00a40118011018a036406d8265183601940858c150116043c08680b901f600c4017860f185a073c20e8c2708c213e432e865f0cc21a043898e8f0dca060c29583350966107c1428c1d1df23a1a20fc5b10a92107c5af836b1849149601480c504ca141e60d84f7886a30ba20ec5bf0839138e2348c24818b099460d841b08ae01940858c15011602e42338c2d184e073c27c80c4886b00441258251183e2e3c5ae441d886610b4289850684cb0c5c132441b81d230a2076c5810c1d02e605c85e701da00bc11b4265805e08d206ec41b027902e607680fb005e02e42348467185230946168c2701ba08e4183824304ca304c25d8eab0837391c7774265805e03b406e83170471090e1ef888b16b903762f580b981da030c05c80310036008c014802f002203641218285183a0ae460f8b8f01ee2d7460b82370ae215fc2c180dd185e309460c8ec51d02308418390b3062e11cc0b582650226304c00387591829090e014802301da00c400d802f05d2090c1f0c237068315fc307424380620cd407680fb005e043c2468113182610cc60a8c27048615c42c18c250e7a30b2121c359047103b605c80fb0062006c0118029005e004460d82bb057a307c60e8c2907c23ee45c78c1716ba106c19a82e906920d0460a841d04fe18dc7668c190bda00f41218c2d01da043c2468c1308660554613864f0cfa060a076c571018602e43078f2d184a30bc1ef8f4301da309c21a9010883b30b460d82bd183a170c61385b108360d2460a83350576307c008802907c22e3c5ae80231f72305c61480c3017e03ec01884f9030619fc3418ebd0dca1b2c20f841d0a4a001c1b58fa1096630947a38f1718560f4403e441b98360aec60f801100520f845c78b5d00463ee460b8c29057a307406180b9006200bc14285c106be0b942fb83690bce30b40878b5f182632ec61243e19836119c6138c2d057a307406180bf01f600bc2f48285066a0d2460a84f903061a0c365852686d31704307434388ba0044169830f1d1a30540a4810d091212cc2608c250c1e0f7c1a18c2709f23bbc84486da86873a340188011061e052416984670b7e3efa188c011028901de0248076844b09246b4420787a230b40f5c45d038b2d9461740e788d200444428b8e81c30aec07381c903ee08b434f8e8f0e2630b422e901b111e023c60e8c270b8638f472784b309ee149204fc069002203d4442862705a901f6070816d00ed004603e8b5d00220f444af407d802230a4024c3f7185d00466148b79185203a40e2804903ae305c0f58b5d03ba076c6098f85185a01f40088c2b096e04e433886f30e021cfc31884e2802307ac5ae8011184a10044af407d862230a40748011184a01f460d81c50196056461584011d861e7460c809f183d07e60ac8c2a83d7075c60b8c2901d201f460d81c5185e0944616874900f6193432886950de607aa074c0e501d2081a024c571002230940fc8b5d044a0ffc6178c23062200446128c2900fa306c03281c50092119425983430cba1b3c38986eb08da10d471284f70a4a30b21a1c011184a0dd403e8c1b057a30740ed8342809330a403e8c1b00ca071461387f706d211b437786ed0dd61b4c37186cf0092106c15e82bb183216c460e8c1f045307fc14b827e844b004461280d7019632bc1e441f98ae20044612807d1836071406b81f907c20f247ab836d184e308c047803f1772196a0fcc07d183608a411287490e9607e21f0cbbb18562ec41f08c2e97770044612807d183607141fe8c2f1846094401f83110cb5004600881dd18252ee61288c2e976f0f4c78340118eee00425d3c3d1080630bc7248c22802330a40eb8c1701d2116c03e8c1b00ca0714065801116ba076c60a808b174e2edc36c8eb9077a0f440424bb7974e30a4616845b00fa306c0e282bb183e2edc1e88cd907792ede61481d7182e116c07480110f3a2d725d3c07d0ec6306a4afc0cb01091d2e74a807a8e93075c0ee8c1702aa304a1f0c07d1836094461683f900f6191c33481dd03b6304c60a84b71f0a3afa188c08b03b6305212dc20b0509038e07380e3040f305c0758b5c83f3075c0ee81db182e1d24609407d83ba01f209dc3f9185d01f6609807d0196081c11b8235027628e42b88c2503f22d740aa831083f330bc719825b010a013c0288c1f07a2308c0fc8367185217cc22d895e840f032c00e8e330622081c609431183ae305a103cb5d00fa03840aa813b03fa306401e80750c8e19a40e281db171a3e1409c407d81960504817814100fa304c0658311184238cc0278207183101f61f0807d02810f860658235003a07f47198bb516b901f603e80cb046604bc617825b183e095c3a58c1880fb032c03e4141985e2d7412e8265173504ee11b8c2f1472309411a83070ae20714065814107c22d741f28c2d08c6077460984bb174e391c09d43e1985e38cc744804f1fd607e44514141985630b451c8c25046a118c25a83e1113e05046094bb59832097461743e1896e071411b8235147215c41838c25185e04ec1f086710dbe2e9a5d8cc2b1f2a05b40ea8c169757145c2574ba789760ef23a4c74918292e961838234971b12cc0198c2d097630942c18b5f88d20f3a2f8c2b9183e037436b4473862e0c346098c2102b62e3212dc0f5046e) (ReplayFast.packedGroup 6 0xf9431c40b98042019c5ae801118520364074846908ce30946138ecb0dba3a3c2f580811e8600f460c8e7d18363aa460e85e9045102060338b5d04a2097460d8e7d1831019e0338571017202040708c1e810330a405c80670ae202046128c2f004201a4008845b07ba036423380c5184e1bbc1b587ec8173019c05c8c1b0afe30bc07a8c1f1852020461283dd08b615c400880e718262d943778eb9077a12cc0a540e78172306c61780f5183e30a40408c2507ba116c033857100d201dc5b286ef1d720eec09e83bd06d6308c6138051171a320205cc081184a30bc61480f5183e0334010843503f1019e0408c25185e00840338c1b0172033407a8435183e07e461440b9810230946178067183615d401080eb182e004407380b9183e073c6148c2708b60f741b58c2d077638a439f40b998360204617802100d2004412580d9017230a2073c081184a30bc0338c1b0aea03845d18c1e81c302046128c2f004200440e78c29184e03a422d83dd06d60eec75c86ef08da3e840288e3280cf03ac60b823b1f8208dc73e887d183a007460c8e33011a02046128067185e036c07a8c1f18520ae4144825708b642a2040c20701c2039c60d8081046d039e61780e7183e081c61485f30202306412b80eb182e08f437886b70dde1a7407080e308d2004415d81f7047e0b241158c1d050e0c1c0b7877b06be0f341e48345204d04060708c2f01ce307c1038c290be6013c73e8c1b0576092c11e86f10d6e04041128c12847b038461780e7183e30a42f980e308d203ac60b822f07920f4439f8c2c81c330bc0738c1f185217cc071802100d201dc2b8858318360aec12580e10d6a1ae434e86f3045a07d40fb8c19009e00d4117c36d06ea308c61383e908b103861178c1d01ce307c61785831836092c15d8571040e30a42f980e3004203ac60b8077059604041b08c1302de308411e80e1183108f6034804f03fe00d41768f28845f039c60f8c2f0b06306c12582bb0ae2081c61485f301c63aa434e86b5047e040460c8c13009e08965cc8082840f11a4617802100d2004406c410181c603ac60b807705960d8408041f98576116c1ee857516ca1bbc75c869d1dfd073e2338b8e837701dc1884187809e020a09ec45b07a61d7a062c45b1116071205ccc2518360aec074845708ce309c616824301721d8c80c40b980ee00440e581d1182e304c07580b916ba3bbc36e86df1d1e1944062813c82b3072c60b413988ce309c616824306d6023c03380e908ae01dc0088205183a0ae409c86d91d720ee411e84bb0d6504e60dd811183a21aca087c46902160044807410b847639f460c8fc1183a1b5c359407d807a036c03e8079182e095407b8c1e82033a3461040fb84920aec071807700223af434e807b03063e54062c307028502ee2a1856c817301dc0088f04813f08d451c8c25046e0d9c2b88c2f185203a422d847280ef01dc61286d1185a00bc04f8c1b174a027c60d80c51826074403b8c25097602ec60a8113022202e407d841b1d7602340478c1d184e0d245b985c50c1d027e0808c1f018a304c0e88077184a12ec05d8c15017203ec008841b02163aec04f8307182e03dc1af818703e5027e0808c1f0836031460981d100ee309425d80b901f63abc0aa809f16b904060628c1303a201dc61284bb00c602e407d801b01c604045ae80eb182e042c757866102b21b7c6158ba70105042e017808d011e3074613810b0b860a12085c0bb06923052080c0e3018a304c0e88077184a12ec05c824900271d8c7a68013077d02ee05d80c51826022c03b8c250172008c01480110836042c06c8b8f01ee2d7460b8c2902aa116c0808c2c8217031460981cd011601dc61280630172115c2338661184e30b461486df06d612ec12183b88177307c07180c51826073405c808b00c602ec33086cb185a01dc61280c5182612ec0e68528817701dc3688c2480ef031460985570272306c0878b5d177200c401480230036031403b80b9017615c43a3810f16ba0c1c008810b183e0d7c1748c2901d2223c60e8f75182a045404584890e86195c0fb83d1183224641e3410b817615f423480b901c61d1c2b8810f16ba09244478c1d00ee0c1c018801b004600a4017801106be3dd45e68c15078e022c08541398b0602ea087c10f018a304c05d8023005200441e18b9901b1043e00d8082817730a461680e9006211a41e480c51826074422e80bb16ba03ac2008534817700c423483c907a20f3c25980c5182602e407d80bb02723abc72280011ac502ee018846907920f441e7848900ee0c1c0628c13017200447ca815507fa305c6118c2f007e02ec60d82510cb63e34046835f022a0d2460e40bb805e08e203bc469185230b4074803100ee0f242b883c7091212cc0628c13017203ec0e8845d1d76022c3368c1518360444076407780ee306c0178a3880ef07e45ae810f1c8a19343378e8f07a202e40c181cf183e02ec03b41f9821e19c43798c29040e039c60f41cf87a202e45dc813d827a01e20c1c249044a04f6002822a821f0314609855707a2031460980b901f600c409e81370966043c1e78b5d0ae230a461780e916f2060c2c18c1a8307094443d822e821f03ac20081f9182d01de0628c13017203ec0118029002203645c780db01ee30a45ae8c1702aa072409b87531c8a))) (q (q (ReplayFast.packedGroup 6 0x40038c1301020324063806716ba01dc01b8c1d0be2306474081fd000900de0078c1b0016001c609806716ba002460b81550102036c03b8011040a004c60a8759007a306476282971e69004e1a48fbb1ee639e428a80a6801f004c0038c1300ce2d740048c1702aa020406d800f1832193c324869700020aec60f82d1050e0852009c0071826019c5ae8009182e055404080db001e306432786510de6000461480c30bde3a2c617400f80020aec60f82bd183a0a5c0ff82d10bc209fa005c081019a031c283806702810026000808100ce2d7407b8c1f0576306c007800904aa002c60c400f8002020407b8c1f0572307415d8c1b018602fc0038c1300ce2d740068c25001e191c3bb81c6801f02047c7806716ba03dc60f800d184a0f7c00082bb1836001c60980db00f61c540ad8b9a801b000415c8c1d0576306c06180bf000e304c04080db019a031c0338b5d00ee160c70a830d0626308482f815b096600dc0e3864680031d1c000400b810207f406480c700ce2d7403b80058626002a000c0810192031c0338b5d00ee001460d800100120c341898c2104b230640fe800b80fa027c611400980ce2d747408bb48003001460d80071826019c5ae80110002056c610830d1d8a0d7c001c2dd13ed00060438005183600040038c130102036c0338b5d00c23a94001803d0ea630641838e808003001c609808101b6019c5ae8011011a022c05e80010012307460a80750692191c3348ef9026d00160338b5d0022001460c81f70102036c06280130c8e3a7c115830700161a9c0068c1f04c2307411680071826003c7ba87db039a3052005c005183207dc06280130c8e3a7c115808101b6019c5ae806101ce002c3674013800a30640338b5d007a03140038c130102036c03a807902aa305c0248f8e800b03140038c13010203240338b5d00ee00fc0aa8c171f1e038432380c1184600147478013011a023c60e9101184d004e04080071826036c80d8c2c800b031404080071826019c5ae803f02aa305c7c780e10c8e0304611805d000a1bac07b8c1f1f2a036c116822b0ae2039c09a8013185e30942f9822f07fa40a2002c06716ba030461180810192031c03b81f5000a00d405c836d184903860338b5d000e304c01f8155182e031404080db00c201dc74f800b0d9e039c0e6822b1d0e30540fa8c1d1f763dcc0fd81af054218ba005c08d0116002c60e8c1503da08aa01fc0c5000e304c0078557007d021e0038086807f003460f80c5000e304c04080db019a019c5ae80610d9e1b647528dff0c8e1a7400284b300f608b41e883b50ae20f34612400f800e304c04080db00ce2d74046808b017a307460a81ed001d003606280071826020406d806716ba03dc60b81c9001e0c1c006808d01162232006c0071826020407b8c17039230a406d80cd00ce2d7403086cf1d4a191c001803f00f600347578c2307be30ac2598f471849031604080cd018e13da03ec1fd16d5001e040806716ba01dc008800701ee305c03e837302d60c3c610407d818a306c0338b5d1772038403e830f02c901f60628c1b00fa3a7c07083071d0e30743868081000e06ec25980db00ce2d747d88c191e361d1c05f80e281c303a40708c1a81d3020400381bb01d23094260865881d301f436a8c29037612cc0338b5d07be116c3b183bc81c301f436a8081000e30a40dd84b300ce2d740858571203e130c61287471f1501f60dd80e1183601f461584bf1cee08d40708317183501f6040806716ba001c0708c1b0c8e03dc60b8c2901b60324063807707ea05b403e87311832308c74081fd062a2daa070c64700ce2d745dc8081000e03dc60b8c290376036c0338b5d001a30ac2608c25185a0f7c0e5807b02d60d0c610400d87ea05b403d40078376001c61284c11856019c5ae813b0376001c6128c2d0982019c5ae8c1f018a306c07d86ef03d630a2003c0070c8e307c0628c1b057606ec25987630019001e03b80110286307c0628c1b037612cc1838c2d0576019c5ae82490102118c00981cb182e3e3c5b180b90306001c79386a28027020406d8012818b01dc00883170285003661684630daa020406d806716ba01841de83bf07be00347c781590d9d020606280870376031404080878aae304a040cc290e8e021c61280e1183602040338b5d098230ac1fa80fb0dde0712062c0c5183a021c612806f00223b3c04384e281c714a461640c598521d1c0438c250102038460d82bb00ce2d7412480e300c2023444786d90ae23af40608c2306da40a40338b5d0102038460d824918523af40608c23010e30941e883fd01f5030601f83eb16e1021e06280c1010d039e1838077002204c413940c580ce2d7404080e301c2306c15d82490ec6031461740878102038460d82bb00ce2d7412480e3010e15c461786d10189021e04080e11836019c5ae8c2f0aea021c31e8c2c81c330a4036808100ce2d740088c2f0042098c1fb80d901c211a4612813908ce08e46168c27060e044435984bb01ba3bbc00186df0ca202e2070cc2f0b5e15c422b806716ba0fdc0408467184e3b2c75c86ef16c9020660f8081185d02e61ef8b70810302e42b8808101c202e401080110aea41a461240b980ce2d7405c806d183609443d487b081c3306c73e8c1901c2043c61240e180ce2d741588c28818b) (ReplayFast.packedGroup 6 0x138e1928321131507f60fe84e312420c9449944e3863a0cac49241fd920a24541908906814f3b1405340479a3634946218ceb194634a40238d2283d718a429941b1987607ac2808c3e814f141c74082db009e38cc73e80c700d2029c2a08363020a130a053c04f1c6639f406580c71db2138c0fe80690c1e13dc0898e0f094604b424581b1014e0c4473c45079d02013c7198e7d018e3a6c76c84e303fa01a42bf82db0682383c27b82fb020e399c0964501887a348227bc4c305fe18ac7fc44e39db2100c29a44c39db60d4c17f44c1939625ac162899289672b044168ace895313ac2974367894238ea01bc03704f2173c42287c90c5e1404709860e86230c44299434789a223ba021c3670caa010a0e5c1db068e1c9a032c1cb03a233da031c06300ca3412251c069009a43f2248c09b188511ce07e86631d41047628c85f908a203c408e40eb8582084c075446d870e3514060411d88a20474225446388f611760be822a88b7033406b81f284ef09dc10744599722115e7e18252889f0f24265408d8c5a18ac04642e385c600d42a8900c886b3e1c29844278c16182409f8114884701bc20687f0883f241c2d48930883b11f47b3441b8c5a14ba200c62d1eca0df41e743e3997e33e467b43bf8e4e398c0c6404b8c5a18ac02590c908a90df6242862d1eca0efc1ae850508ce3cdc1be90110b7e0634265802f06f215f42a991150bd90f3e0ed835e8787404428243bf890a3d9430781db0e4d0ef6306825a83eb07d428541018b2204021ddc3dd0f790ee6211911084a70c7412943758a1e14ba1b9c5550f3506ae2aa81aa86d713bc433436788b62eda02fc5db00bd05be18b816e86c30a7c737400f86a6003a1a7c50f221d0d262e98f22868b054c78142938a220a4a0ecc5cb1e1d06560ec8194868700b445d433585b640f218ac35521310b9617290ae8627175486842d385a6113a188c50f1cb108fe11f88f085d3225445e42cb8a321e0a164c5a11a1502960528b7e857b38f422840d581de035215cc0591ce1029e1a480cb2182335408280a680f301e443a83e307b60f545f8407980f20ae41f783e717f50ae66f083f517d901e603c8de2856337246e942578a7616242688256852b11d4304904509250a3618f826484af095c72b428b881e3ad420642738466083a132c2d90e15098e12b8ba084c3176c342425d89b21d8212cc5190a65095e7e486fa849f0e1c23b811b1fe501e603c8df8848b11fc77d8ef084870d4c10f903a84830e5c82b423f847e1354475423f847e136426f8ae0847f236426888da813302644048c34844b420c112423da1d20c62112c6251cb608944e7895d201608fc22f8e9d1d3222bc17782f70c4613341208609218a08f42f089f08483089472d862505de0bdc120860f0ba215bc2a280e10fb909064f682250c4a396c4e7895d201608fc22f8e9d1d3222bc17782f713d206bc2f189ef044e16346828bd31b3e05541c38d5913ce42147b1423f9cb60894312862304763fa411f89fb097e407a11fd00b0c4608ec2ef89f1099a22bc17782f712ba273c87c823d93da27a408b8475035e08f407089e6847b0e1c84f905904ba2e5409a8f9313d508be1988f18844b08944f9422d82fa079473a8f59172102ee2e5860d0902120c71180bb09420c0a115c4150bfe16ca114c17d1721089631a89d6842b0b6c85b42078b9a4072102c5cb0175044616c86a08217044408541fba1262bac1c18b1883f3230c31a88e483ef0e5c6bf41f58a0a064a0f6cbf108722fba0f5cc3b1a2d073e1aa8f40813302644048cfb051e341a0e6cf29078d071e00e802f0259071601780331f560e8c1d641bb824a04841b141af80b63c020c7c0ef0169060e02b8f0082e311542898433089905be0ee835e82db016402a81c082d30e1c6db41678212323a0afc5b50d8a0ce20aec2db219e42920acc5b7043e01220a5c353043e40da0a1c105031d050602980b0827b0cc4739413b9e520f2a09cc7510c41018610f86290c5a01846188302826f1894176860e826312342458e22821f043c2c3859113390446122824f0fb1043e4cf859d137d04062c58599138100160028653020216842ca8b4e8203194c0808b54821709143ec824d04822f02080c5550ca6213207fc03304f903ee017801b044503ae14a855a81d316dc2b540e78b9e09e41a782b481c7147483e40e18ba63862062c2210005021e0928086818715ac2b7860b0c560c0a060c3870ab102fe2a08fec817b0f1481940b986a621aa04fc07317d5020604085e30bf5023622a845106de10ca043c21d000502063088633156901f62ea85f8800f001c6418c67051231ea03dcccb001201ec64f8167172501ee0ae815316f901e643a83eb17f901de2a7902680eb01b403e4067973a20fa030c395074a12a481b405f8a2625ca024c5d90ad900fe1aa8f60807b0dfc02f40378b9e09e42e3401382563bec0014011884e3c4a007c21d02560c0a006c5db1f99002e29f86ac801303fc0af817102d1001e0038dad051a3612003c28f051635f2002c4910f66128c58a4001800a0c1c0078c1b000e304c00080811d0230642f88878800b003c60d800b000e304c0338b5d0012305c0aa80010102036c03b8011000a307c15c800d183a3094617820507ca43ac00986470eb63052002c00f1836)) (q (ReplayFast.packedGroup 6 0x29a453182570c9629743918dbb09890b5e2e29103000a11e43508b15161a2c1c0fd853b0c223a4416b860e8cd319a434e85e70d3e1ac457c8ae315fe2bec85586b38c961c8c37e862311ba13ac0118aee8d63179c33f8685070e1ab44f98b0d0c46133402286fb0e421a4c4d146ad897618d4542909120a912ee25d810e8d4f18d454246a3870e198a350c6310c6a2a2a34fc5cf12e51a7656e863514f51a5e57f86958c6a2a02342caeb0d0718d453e46818c2e14ec770467f960e19f631a8a828cd319bc2f386688ce3299c31a8a4a8cdf2b7c3188adc8cd319a4336caff0cd718c45804669800a0e9c33186530cd218c45754669870e1982331cdf31bd213e46a64661961218c4583465d8c6624aa32bc0b71fe20154102465395da1fa45844429802a138c21480348b7f143c30485bf0a09192628783390a5d144600a8df689e7144c77544bb8b26167c5814423821e268a19cc4f51eca1dfc8014321802a1d743e3827509c50c7e19c86030b69070e86a81c284c7174c71640438976010a125c015024a425a0f6c1ed11ce0c7c51641ed86420cb445c416b820605120abcb97028905360f68b6881a72e7c0b58cf68193056c0ab8bb280fb087c2ec909a80f7197c181406f825200fc3068cbc80db04a401f860d095901ae26f811b08d901a608d8c9a80cf09bc6814027870a14ec13140258b1a4152011c4d31cad005e2888876802b01ec3298067002a034c064806d00d2005c0128023059e117c17c822305ea1a6c013806b03e601bc28d807d0cc2192441b85a91fc220c203ec06b00de194c011801508460b0432487c080d701a4064865300460b3c036806708be0be434d807b00d61f2c5bd814d0cda092c661406f80fa019c329802300da01a406482cf08be0bd40128017044601bc2968ef5081101f601380690192194c01182cf00da0094033845f05f21a6c00b822300f60054211883716560b0433085a918aa20c2013c025002e008c329806d00d20324167845f044601ec0338015084601ac7c98331206a188c27987d310522cac820881e80470d4c32b85d51e82195c03e835301c217547b486690ca6034c14c807b00de01ac03480270046005c0968fd30cba2e14331807b002a1e4c08d8d8a8cd30d4c211807b03ca195c2ea806f00d2009c01180171ed23d04070812d1a961924331c4f30812090c1d7407d80fa195e03d865300ce034c064806d00d20b5422f86570cd219ac17c903110de1a6c6c088830b46198c336c06b00d205340b08b9e833f1f2c0cf87be8cd701b4034865301920b5410f845e8cd3195c03680690ca6032416a845f043e108c32982c700da01a406482d508be01ec03380d300d60be48188b7b0cc71f2c7a081f28caf01b4034865301920b5422f807b00ce005421185d905f21a6c32b882510de1aac16388730b52198232bc65300ce01b403480c905aa117c17c80150846198c16388310d56195a331c0690ca6032416a806d0d3601ec00a86610b3e168c41886ab11051986035806917c2053c687407b8ee619243b9842309e601ea329c4230c661ee43d384f30ca5197e30684ae8ca7188c32980150c9220da32ec06b00d220ac5c5815316ed195e31988828cab0d5c05685db056d019e211863300ce189421190390ca9019e312842300ce01ea324c06f00d2103203dc6330f19019e21186330c4a01ec42a865d2092045c32b806b00d2019c27488611faa1bec3908023002e04b428d865f0422411c324888301c23d6c7f0884910fe19ac439465f80f61974824904701a63c64721835e8cbb195c31286530cba21842748f908cbb189403d865310aa197408b865f026a40e43ef465f89a6077c0b990870ce5197606980c903e605947bb835e80f7195c06980c900d601a432e81f309de04a403d465d8cae01ac03484ef00cd196e0948355197a183417f46578846189440b46558fbe0c743dc46538c66108a324c6350847192421180c900da01a43d182d50b79192632485e3100919462ea89728c9b0e1c12b46498c9219343e8464f8a2e14ba326c42320711926324842300da217c3d1464988461894409442380d2108c18d87f10c9a203c2f18805099a193c3fd86510c2e1d9427788130ede1fe4310874f0dee19242f9878e8ca3193440785e30eca3e6a327c4e90fe119363f886310d56204a12ac255179d192e29d85870ab119263f884ef0ff2146c1aa80e11fc21fd469b88008c8f0d34070458b8a2e27421ddc3bb0b162d442d28b0e8b1716642c68b08877726944e1858b138d06d61dd8c0b036a37f231ec60b0c1a407c2c24639a1ca171a1ddc64b0776300231bc1131fb917ce08d8780813b35b4649809d19bd17c62878517091d16ee35882908a47148c42185bb160e16b44e045238a462c5487789ca8a47148c2dd859f134917be6948d6f192e027467143d787ae1e922efcdf11c020f4c70445af8b5e2a243188a8a8b5f18cc31a8b14811f029c0c340898112023c62845a1858e36e22c0c1bf0f6d15f6561863516a915ee6ad8c830336351a2bac7170af5037625d80dc8ae3105470f455785820b1c50545558c622b02295ced90a6914a627785170961149e70784ae8a4b409c86c450b8c622642283c1910229140623d8a9c89ef183c271c48d091600d2195c4e3148225c41958a1889c7138c4e1831d1585) (ReplayFast.packedGroup 6 0xde16e834d006e179c29c84bb018107ee00285af0a3617140eb863503f6146c0eb837315ea0d447a088e500461bec39083210bba27cc2f389a30d262c32190c51b03ae2b744198f55010e2c441a2832115fd0dce1ac8820840f176c4b941d784c2081c1b94005800a143c2bb81d7000a13f400a85e51fae178c337866b0ba609647dc85f88cdf076c0c6848d077d19ae7d68e850a1119a627a8dbe8c771bd416c863a8a1b347428646618a1e2e1a2bbc1d70aee001232ec01520e115de00a8fd720e115764eb863313e913f62f081d6898b0d547ad41d783ae1a12146c53b0c2e15720ebc5af0c4a16bc00284c50a2614bc27581d709fa2a244728af5051a15dc49f428d82363f5437a83310d760a3451544fd8b5e001426281d709fa19fa325c30f13f115de00a8fd7066215dc1af44fd8a2614bc27584fd0c960c6c31a88c31256046c7ea83310dea284435d826489fb144c29784eb09fa192e31a8a7e89fb1eec23b863513ae0cc427e8a108c0f381428444c58b5e075c002867f098a2bac5448add06ea13342758af511ca34dc37a86bb051a420c51545bb802a15de06b8f30898b19fc2d7800506ea133427586830c6a29ec53f838708ee34dc37d87210c962a142f38a8720ee41620f0c6010ff9075e3388a610bc6298c2628a610ce20784002857714b2296c00a85130bca14bc2f082590952133453281d714ba3d2c23b908d04c515de52d850f0a5e178c2f084cd09d6298c5328a5d08ee4164262c58d12f504f67708b90800b0054002813d0ba6146431785e504b212dc2f0835d1e96023225bcf8704b1105e0be8458882719744a041e183c229a20afc17d0eda201c5c8413d8d0a16bc002813d0ce218941158331082e2c1c4f98a2b1346057c2c68412882f19f42cf8635130504f62d78005027a19c2209cb110bce2c3209ec22b027a1a5a19dc4b7196504f623c867f06762a244f9813d14560b640af8b110b9a2ea449f817d17221b0c2f38b0d0a76104a0afc2d90a7a09bc0af413d88f23dc426688e5027a291449f413d86620b6c5d483551e4a173409e8211082e2c4219dc479098a18d44eb851909fa24ac0be82d906761b0c33b852f099a1db446144fd85b20c1c5d488210b9a29fc543861b0a7a09bc79044c588f218d450885191ee2230c26684c512563b4486e44c586620b6c5d483551e4a173409e8211150e105e37d8721196508ae1a98e1a827b3dc4829813c83c7015c34840ad8bb602b415a400583c600141158ad514b22b4456b8a7b0bc2105c56d44b78b761c9220bc53d08f2178c56c84171446005440c9071126a235c0f284c521b9105e16c86190c0e057c364826f1722279c118817d126908ae0f18005082e2b8c57285e115d2108c52d822b08f62b842fe8475082a265c2c6853d109e1cd438f857718a5108e2f18ae68457005429e881d045605f48388936882f078c00284170bc2108c27e84b70bc62bea25bc5e1084613f457e84b708ea11dc577866109d63dc2330c35f03ba3e2225bc387096e28944cd858d098a416227ec387068a13f42f18b0a89fb11e425b8a291342163482a87230dfa0114262c4cd1ee112de29d82d90c3236843a0442394be0d1453244178bc6298457c847916061784582853f002a209c115817d20e224ea0f1c1e314f618cc56f44138c321c0a1c4c5a30b12267a138c5971339078e0f18b010c662a020f1c0050fca09c41bd85e3070e078c5458a87150a162412b41e383c60e2219bc53d082a11e41c385711a6e1d0437d833719cd0e261c382570c662c4a1bdcaed0c6629f2138c5e10009078e31983ba83c318cc5254005800a1a720d2c479023636dc1c4817d0a7a1d1486e86fb0dea1bfc0f181e10e421cbc73586bf0d1e156c27f81a50426105c34c8271063d001634b867f0b5e00143428345882a0e1c31184cd008a1c2437d4005800a2c4431a8a8684af10547a94195882a0e1c7a940058d3a001453e8669000b095c00285e7032a19fc1c3834515fe2bec32587230dfa188c26684931a6e11d47c48aee868b19fc1c380050bce108c33f8387000a179c35640058bce19bc8818257000a06540bd83a70cc20e1c68d837b070e2bfc586834520a90dee0ca83871a3613141c3817b0c9619ac1a2c7230dfa1c6c73584791e9e011427e8497082612dc0e88ccd0689095e2f3869d0d0a095c1bd82d708ea19fc1c38695161a188c26684930df61c8482a858d13451a5634a86a10b0e1a9a336c02f20cd0dee2f3866f06f6440a331c09b03490dee12b8005074e19841c382d70d3e198c57f42d78bd20dea12bc5e70d3a1a1412b867f070e0b5c2118afe85af095c33f838705ae1acc57d42d78cfe0b5c2cf810e85af0b5c12b867f0cda0e1c1d386231a9a13340be80450df61c84325851b12791a861c383a70cc519b61c38a5f14ce298c848864a8b8b18d458342578bce19bc16b9103000a0e9c3518e250cc20e1c6a6866d0d42171412b46a3800a0e9c33083871a9a1a7c57f86a194ce05f428d893e8d3f1a8c33545c582fa18c428d894085af0b5c2f3869d0b8a1a12334c63515d5171634b867f070e1714211cb0d0c46133402286fb0e4241542c684228b8b0e1c35642d78bce19a4336910305ae00141d384790d42299c58a8b0d160e07ec308853b1a9a36d419b8e90898b18c45874257870e))))) (q (q (q (ReplayFast.packedGroup 6 0xcf20c1c44b0306114221fc6590fad10f630e82e50b36107631984b2882718cc46943b7820a064a18bc3c509d2301426483170b090cf60918034864318cc55e42e58c6218cc560427185ca42e2136c1670c1d099624386268417041409641ed89ca10720e8c5d31751068e16c803b84de00ea0cbc89b026a2662009c20b050500160028e5b002505ce2ea8f68827309bc5d6411982fa11ec2ff40e584e22c0a01dc41508f605f436384fe8027004c47380130c66230a009c7e5000a246c28b8413032e09943288139069a191c7b48f5b03a220e441a8a8b13ea2bdc56f904f1626079421e853d03da11fc7d6852f002605ec82885e306b20a4c26680b703462c3c51684111c7a1a24345813508821c6433a86e7187a16e4349817702e610fc1db826d0076039408c8cec83db2c4c56f8af7032e2c0423d841504b205ec1ac81ed026a28b212cc64509fd07b616e834d0e7627e40198431187e063c67941d183a20cb42bd41d19236145c32881970c8e15741a68f5b0c6629ec04d81d108fe3eb4009835920a202dc5fa8333187107465438a8114f629fc19084150c2613642c486210e9e1ccc42741398826065c3f280051236099409c8a8b13ea29a457b867703a207b42f0866f162617940cb8b0108f617fc19e8ade83a30014209819704ca07442f0866e83a300142098a690cee246c57b89f5032e0994580847b0cfe2c4c0e885ff145a2b7c07085e504b104e63f28413032e001448d82650aba04e4193867d065a29fc52585e10d0619be23f8fad0bc619ba341ca870bca065c540817d08f617fc53d833d81c20966046825906ba3bda09cc00512361f942ae82650c6629fc52584d90c260cf42f08a870bc60a4c29e826f150a10442c481390b710cf6002891b04ca104c3f2863314fe184c26c8a4b0aba2a040be867f150e09bc19e874f0c421624190433d8d820cf22ffc5ff1fa119fe2f082648cfb07b450844138826099400287910cb919de0bd817d07162c02338c671064e0c9444d467191720cbc4b745bb82fa385a2bdc8c3065e260a21ec35903d910ee17685c480f70d4c257807b0906120410e8217006910e6162857a886f32742e240439bae32346ef8ddb1a2a010c6e8415b836205340ad843b087a10e421b8c84887b372c21e8c86829b05345b78437087a2db221dcc891bb210ec6e641c3838607021bdc5e90c910d5e16a82ac84cb16bc72d800483a32e447e18264815b0d5c05640dd83a203f406e41ab8556371a0b1c0cf0b7500de0e38302800b0dec6d0816315ca00dc0d58004884703c405a40eb8a7603aa0d5c1ab126e29f41ad8647132e2b442f08ae90a7a108c075867113d103ae04d80ea8847265c2c684228ce3179440e85278baa0d142fc437b82c60dea00ac0150a4d13de00a84f689c700542714525802a1492171c01505c50ae600a82b88177005405d414b802a052a030c01500c103a600a80e8826300540984159802a05620e2c0150389059e00a81668c9300547984363802a0d8a313c015214d06ee00a81ba82bb00540ae45c5802a2daa2dbc0151f2d15e600a8fb68aef00548594531802a16da27ec0150c4d0c5600a8314897700546404335802a0cd225cc0152161085600a82148953005483c4497802a41721d1c01512390e3e00a83a286e700541c74343802a0d0a1a8c0151f710d1600a8ecc865300547a541ef802a07ba130c0151c45036600a80d8806b005401a41fb802a383a0f8c0151c21058e00281f106e607ec53f8477150600dc00288c3118e06ac495811b092a1bec39083290a3209842f189d702c62a12194c1fb1186001401b8a83118e06ac495811b14fe11dc24a86fb0e4229ec1c38983004a0c820fdc329000a00dc0f881fb0c8e0e9c7c986470bc60d1457988db12722b4c4cc853b0b1a046c0f283870ab21c8c34686fd0342125c0bd847508f23eb457743458bca0b740e685e30c8e0d1423b82dd069a0d642f0823b13f20d4446b899515b2288c56d84d30a76163484087290af10d461c383510236079401186fb0dfe1c84397868f034205ec1a5826b20f62c2c01289a086a30e1c23b88b91136238447182270b1a34046ce84b920b10d1649a89090f8a24f41c38d3718220092194c005006e07c40fd893b133a237c194811b03ca0d147c98af0868b134c7ea86ff0cf205cc09a8359144d07ee0fd8da1035507ee00a882720e107c601b800503e22a0c54581fb1256191c4618a7b070e137c08d84990df61c842f18a850b124152190c5e3150907ee3f9865c8357146c1a882311eb606aa0f8c7e1006e00141a680e103e218cc4738adf0ca6250408d85e306b217843248b131602105423c884f1f32125a0f8c0150f5e146c118835b098a06ac266853103e2189a01bc0370d0903064318164806f030454485af150600141a6907711860c84495811b006e275c1a2838714f6146470c84a90b9a29fc5438fd50df61c840fd8cb2868b0d1437d87211882260a01bc34d006e386c53d403791862a0c83b8387068a1bec3908037200e2a1a1a2c92b0236126424b84cd08f20dd45404321800a2a0c83b851b06e6075c53f88c714f611dc1c38d3720b21bec54387211eaa157c4eb81fb8426260a060c1fb0c6a00142d788e5127e03047c98af48183046c0f284d31faa1bfc33c89a3065205cc1ac81351455) (q (ReplayFast.packedGroup 6 0x300c87a80bf068e02dc3198aa5152e210408d809b0c1e0004084812c8d9301f446943ff87fe17b2363cac10b122b1a12ec32704b91b160a389fb0906199a35fc0310859107603e861d08390d1e0108346817f088405f46b792ea26441928a1e868f18f41e084a886430d1c59684df11e9028e10e80a3056d01f635b80f70c3a0c84199835300f91ae62d985b5082a09bc52646b78bca008432483210ba20ff42fc80f70c3a008474e8e69034e0ccc35686b702ca390c1a681431ca51ade07b83210d6b17442fc8e9d06bd1aa662d8c5d0f6a34aa0b8c5d103ee0e5c12087ad0d5215140b84579887e15e429a43218bc60c82359c1ff006d1a2e308868a8d5b182c16f82e106e6415a2ddc4790b751a9e0e581db1ebe0bfa350c3551e4a0c1409284a88d270ccc0b2469182fa3f1a347c2fd05fe03ec436403785be00da09cc2d902711a2e3098615146d169e04d85a68787143c1e143fd8d420ff435085ad0b2a1f9a344c5d50d070d4c7b444ad843607ea036c51f025242fc03684ad0906098233fc62b1ab919f62ed8eb2863f1b04399831e8cef0e5416f833c83d307a441e8ee317d90f965f28be707ca374a31fc895064e25b22d4c9dd157e09bc52745a7823600022cbc5d71c3110f63198990830b43040c2835e862f122413041f58a1e07d207bc43d062e03dc2cb863f0b4e16a233ac21b044207ec3cc45a7887a03dc2cb86750042169a33ac39b0d2d18fe1cd85d10bc63f8c86b861f96be41822d3c2db0436088434945978b4e165c07b843d0042174486b82db0436088419e81fb0c1e158c28b80148b2f03dc18b843d00421a4431f85d11fc6431486b83a50a8e052c1ac843d01ee0c5c348863f218a17447f183a10c16214c1d286770cde00fc7fb8123016e18b41ae83c3032217e414c867c8ad3158c33f441f8a1e138c7a8850487ff116c29a43c38c120f0a1c9c63314a90d461c9911281ef03dc1a885a882830ad415780f102810d462f38359087a0c5c30e83510ad20d7401090f50bd6036407b82d10442300c2cb856507fe0b6c7d381310cea18bc28d80b701f2077c30f841e8ceb187c21e861d062e0d442b4859707fe0d7401080f721ea0b442f580d9180608841aa80b701f2077c16d8fa70262107a2cbc43d0a820c5c01085eb01ee18741a882db1f4e04c42b3862906b214bc299864903be133420fc633083e18c452a8aa511a6437455c456981ee169a1a8c3510ad115de13e85738cca149e2f4842a873f041c096435185b63e9c87a8d5d0c561a3c1ac8576862b102c11f42a38a8240cc1b68f1c81ef0c5c21e80210ba2178c2f085e505b6417c07b8211043e086c11082370cea1a2c1ae83590bf20afc1518b8f06a21a0c1458409099a19740d385630322183c0838633062a1a9c14a86fb0d121abc1cf8917124e0a44497439f8236316c00085730e1e09444c643159132165c46740f7804210f42e885e50bc2178c18b861d1fc643141bf853901ee07dc1cf831506ba0d642fc8527171e0d4414584cd034e14cc316903b022e1a2424c86ac8d131bec39786330d121ac42cb8ac513be16d2358c90712f205f44c446ad8c661a9e4c3859715411a2e010831706ba187427e84f5087d03de21e83170042178c7f188530ba243142a285e106ba179406c85f901ee03c40d38a3d1c721f7472a835d0042179406c843d0ba217e407880f7034e03d42f183592182197433ec6330cfa16b4345890687fb18cc33e431792360ff418b85a8889f0c3410743fd889e10f401083fd0d5a10f422785d100420d742fc85e501b203d4351c4e9081d1a263448597130e26244c2908b131d1a2655a8aa1158a422c54943fda18a3f8c3448609027e131c1fe84ca862f0c5c227c43d00421a9c227813f0c89113e35386a30c7e008421e844f0d5b158c10a444f8bca17442b386090a8a113a353c6a30c7e10f40108fe3218a1a9c09f830f0a62016c42d46a7a18a18247f18e9709951a8e21e861d004215047ef86450ad116a6319858f8b1e16a42cb8ac68d07174412083970a8a1a0a350c5e30b4f187431985af0b5a169a34fce7b0a6d1a3e2a080211fd602fc18182ab09ee38ea011c0451142008c4d945a78d1e169c4c84699820a394a2c7c58f13211a5e010856b01861a562a285470679163e2c7898c8c7f1a5430e863f1346165c58646958b5a169c2ca89c4814f029c2b5469383f63e9a348c54100423fac1d283951e5e14222b4c5410ad23fac31585d71f4a40ea347c9830b522a22346c53f08c5052e19e814a8d1713b41f283dd16c22e0a344c5d1004215bc86983728d0b2d7c20443ff87fe023c8194683889a119c0b8467f8936183a33ed04b130519de010856f0ad20e942984675804214c42e290568cdf061c864856e8c8b09842a282148bff398408345b98c662a12268c4d11652136447644d189be1344479459b8a1e18ba293c0210a4d10f621e8321864210f42cd45a3882a05f4835459b8b12168c3f343218b36165c190459b8c66262a2c2c033003e088a1c4ce7b08110b2623e84ca81cb0b241c482c901c915ee0fd860e8aef15341198281041d157623f860e8a1307ec2bb40a7814e1022076c3c1091e03b227fc0fb091d12ce0298312890f3a6c2044451891612342168f810a110d0e00f8342887b178c21e444189aa138444f433d8256) (ReplayFast.packedGroup 6 0x4be1098cb30e421d5431086110bc6286a050c63300f600e430e833312da0cbc34a835500fa074428d8fe11426028450c8a1503c217f482c407b8c6600e434a803900fa01ec1a989210c3a0ccc2ea83d3143214f47b48a1500d63864509407b807208c434a403980f600e40f3407b8c6218cc03d409f8a82403203dc09f0072090c03d807d0c2a0ac431087570c861d3435d874f0dee1b0449889e302ee2a942f9811b0eda12545578ab908ea181424b81cb025e066679684ca82ef2644158861d066609745448073077a2abc09a817502ee045c0cc816507fa295212ec51709de12ac362825c848700e403d809f0c3a0ccc3198242872b19dc17e42439022087c12182a706a60bf402d84a9072a3c2a04fc631013e00e4209409f8c66027a25cc13512c5027e03d80390c620ac430e833300fa264440884b90062007c27287d51512020c04f44e5856218741998aaf028e3fba20ec5d91e810ee610d9094867f13946ee41c98cb61e441ca84b880f700e4172803903ce18cc318807b00fa185415886210e9e1c740e480390dee2a9449881551aae17cc28c832b800a4054557407b807201ec0f3c633220d01ee318807d0c2a0ac4310874f0e3a401c1bf8cb3007218cc0f6851705621874199899110222abc109813513c61b6403d41c98c6600e42aa807d0c2a0ac4310874f0e3a32cc10880390c3a0ccc33a850b042618c4310874f0e3a401c1bf8cb3042214f439981550db6278a0aacaa503c22a5a01cc633007104ce2e8834d1ed204ca058c34d026500e601c861d066602c419583d300fa185415886210eaa1cb40e481550bc641cc467415583ce01f4058832b0c3a0ccc1e9803903921854158862102aa1d3c37b85e304760cfc1a6835f01963a7404285bc867f178c11d85e50b2e3f84287842f04c6046c3b68fa90931079e03e861d06661854158862101620cac01c83d302aa17443a786c11ed20d340f388ad117e0b64137833f02f605f41c588ca83cf02c42e88f691236178c1a6807d01620cac30e833307a600e40e48615056218843aa872d02aa1d5c321874f0d8241cc2dc89df14a22aac03982d9026a0cfc0ba819902ed072630e83330c2a0ac431081550ba21d3c37b86c11132256c0e489870eda2624287852f0bc60ce20e4cf69069a25e416c826f067e05ec1c586b082ab17444958907110e01cc1dc4133883a0b7472181650b521cea01cc6330c3a0ccc158807d016237741e8832b07a617442fc84e91d3a43346f282cf026639a45c7817101e235845f58c8d0392055401c81e7115a026c46245a98442082a1e9c3530efa087c12182a71c860bf433b83d289670e5425443bd9e2213948058be8877319bc5f5432b81620c962e881ce856318741748324825f04bc1854263930e2a841dc82271b3102c630a861d066601f4058832b0c421d3c3608263077a12cc31982b0896701f430a86210e9e1a1c1a682dd1c8605943238e53022e05ec319892d13ba198c54843bd84c601f4058863307790f4e1a9903b006e12cc78543bd8baa0d4c30a861d065618843a786f7125a23347b48a9f0eda2acc1a4c50f0ca1098e319807d0c2a1874058832b0c421d3c37b86c1066608c413182b1949e16a4706426381422a7c1aa906505ba0594729811703121d1455940a18cea04a432d805d014102c631980b10c2a01f419286210e9e1c743998cb3200e0dfc13186dd0692104442742638c2a0c94310874f0e3a32cc30e8333200e0dfc0f686a1000a0ef413183491d3638f415883d307b22f9a350c4ef1bb90ef600286a11676084c4ec40b18c660d4c36f86150c3a0ccc03e83250c421d3c38e8cb3042240ec17e8e4305be0c4c0298f0b077a1b3c05843bd8baa0b341de82ae8dbf18cc30a861d066601f4192862104621d3c38e8cb3042219d40e886dd8dba084c4ed81e113b11b764c381e113090c961928daa8d43261459d89828d2b18cc3188a1e8bff17fc09644978c6224c4469880b0bda1db422d81a715710eee02d8f6e87732a3420a8a9c87631ba42f641339a2a04360a3814913f604340ea813305fd056642884530d2a334a024c3531fee0564024860b001d052e3be85d921ae0ec42b783a502950de62348378817f3f5c05f40a386a6028a0ebc52103ad039607283ba838b00ac0e2438f81160e3a1b8c497068f1e441a3406d8f2201b21b3c37106cd0d4628983b8811715141a8408981160222268c2db10e10cd63048334838b00740e2411f8b9e047a184c4d1061102ee88680ba80c31df403041598efa056225cc4b90d411b6e05689ab14651b664fd8d148daf37446eb83d31bb51b5602d8f0a892f1e4424b44d589c21352369c6310641072e30681cb1f591b4615583af80b60eba367c51d040d1b2e31886b68d930e343cc44d589aa232201ec03d0cb51a5e1b1857a8ceb0d546c4463788fe0f3c7d645018a022a6a1cecf87034d0e361ce838d067a07ec41d458f85f20dcc7f544ad8c52183c083863680fb18c403e441d843600da1fec2d921fd0d1e094806f197a0884256425d91a6097455740bf8bd6192203ec41d0cea01f41fe80f70c3a008405f834706aa15043078377066612e484a437780660ddc0f8407d8c6601f42c7467587fa008420e86c9073619d434b46c98c6601f4498863300fa163c20e86330d9201f41fe80f70a82))) (q (q (ReplayFast.packedGroup 6 0x6d425e84f489bf29e44ab8a4912022ce40af8b4c896723ec5998b4714e625445228ac287ef137c48043e387c60fdc5c444558b8a0c02212c3fd08a90f3637483cc874b0e9425943e786de0f76374843287b7197c18043d79e52390482f40b3838602cc0658e7881ff153c07f842487ab0f5c39c83d51bde0f6c6f343d78bbe0f5c6f583dd1bc50f561f383d51bf90e1688582ae87070e0c5998381070a2c821c1c383070a2c6a280c19d12ad13b62878d3a89d714b44b944e58b9a38b2270c1fb0d91137e5248135168913764a184db94d628c458f822d1531135e31a88d4823323fc44888f711f2230447d88e9023222d226ac949166229b458d8463165d093e504895516a62d0c59b824f164911ae59c890112ae2d3486e8a78884b1094789415b8f1223ea057cb2716aa2d640578b38812f025c048877502b62062126c24d10c9032623580c917d512e60da83f90be90c8e7cf83231bb909365ba824d0d5112ae13084a9a1ae18a485f44998242049417785310c1d06e67c181b888db182c87943d988da16b41ec446d921e165448a43f9894e35aa1f6c3ed12810fd6158800487e701e400243ed95be2bb447385a713e90b9e17389c887bf35b41ef8d6687c70f8c0b090e6862f183c813831685630fd415883f907da0fcc5f8419f833e1a6a132c21b0a8209921ecc59912a5066e2768b7507b23134000846d033632aa132c5f704ca00d224bc7f70ffe333a236ccb707b232e2225c54920190a265e08be105122f5a1f8c00707e10fd615883ef87ea0fbc1f38c0a87eb2fdc1fa8dee84ab117c003825487e3136c4ff84dd11690fae2258f5703690eb601883ac87d315ac06185470a8a092a158c2b107e20fa41f58c0e87e3301c1f88e088883147c29083a687ef33e45cf432591560c944bb428f992a37146c68c0f1a4e0a3c42383f687f737c41fd8c0e81d3030c09580e8864719c44d2867111ce19c41918a2c874311041d0432789520c9a235c80307b20fc40648dd687cb0f9445543f792b212e444942b19be237ac1fb8bf284ab0ac4449424984aa2f7c5df82491b0509566ca82551ae9119e02d839e88ab016c1d642b192ca259c48182b112c1114e128824d1bae0f646e842b980b238fc30782b90a8a088a069c82f10321f8c3e187950ef2208a064c0c901a5104e85083ac87fb00c400f812c87f70fac70443e58c6222a21e9c1b500090ef61e3807883d33fd465941b583d206d21dac8b509ae28021d0c8ab09ae26da1cdc8ab136e25dc1cd81351a3d0e6e4db83b5138d0e562f583c6843308641ca83f707d22f8a1cacbeb07d637421c7d00b030e0c1219fc3e517d6376c1ef8dd6864f0cf417f4325826a26da185c13514810b9e4d48415137908be1178dce8563046c1c28d4520110a9e17e82ff00b238ba117cbe907b2375210ccddb17ce0fc46e64207854e087c36a830480e72b343558073150e234426b8f93155901ce355807283bf046c0bac587015f14ec236407391a22a1c565892f015e2a54235898f0b5601cc0ba8aa309e23dc448d8bbd0d8a349a0bac38102360fec3708498815f203449780af02ea05641d084f1043608840fd8f6682eb3e4c468892f1546046c543898f00e62ab47ea86ff0cf205d48418bbc815f14644688a8715962afc2ce80af15463ff41c2811b0ce6126437d87210abe08444c78073188232440ba89e103be0d4c117853709d62ef2057c519159613c47b88f93177a1b1410389e105a234344c7401599a6114c1d0851d0bae42fc22a8055002a086405780cd08663972131c35d0a1e0d643038467085a19ac018818c84bb18443098aaa84873a0c29b41ed890a131a0f0c22718e105de5468045151d04ce2a084f68143072c30740619036140200bc3a1002d0126030877d043e012405c90bf074a12a2045c2e704ea0d2c3e48142807b022c130838e8073028409980a10072137c01e8eb6814305dc05081770072137c0f086331429078601c84d902ee18cc48d8a1682ef18cc0bb8039099a1dc431888d30bca15e20bbc63303c200e426f861d064e13343188aa50bc6179411d83751b7e05da0f0c633123600f401c84d50e56230a01ec63303c200e427084d9099a246c53f839b1ece182482b803c83c300e4270872b000905de199842f04c500f6318891b155d00e601c90db007200f4099c63311a100f6319803c80f70164222403d807a00e403e82b10c2a18843a786f70d8224bc03d8a5302662a8c2f9876d155a2adc491817b172104ce01c807b14a60b6403e82b10c2a18843a686bb123605da03dc0390562263c01e807b00fa278430e8333069a0b74721816500b2394c3bf8105025a0784099833f05a22b2c5de82c31a11078601c82b1131e00f403d807d0c2a18843a7861d066605947218059069a0b747298105025a08444f0874d0d761c7455f8c410ab60dfc30181ed02ef2ef4185407b8c6600f403e82b10c2a18843a786f700721874199892f06a601ec551811b09320dfc1538abf0c62180456580e1152904be1ca82a680f71a2458b403d8c660ac430a80390c3a0ccc58b8325157e01f4310874f0e3a00f4551860103a22a5201ec03d0ce900e601c807b014318cc45b407b8c6600e434a807d007201ec050896d065e273430e8333025e28640998a0d04de178c50d86110a7e18843a787330b69) (ReplayFast.packedGroup 6 0x322c1ec410d80020ccc180858501fe17a47fd902303b103262d3863508d500061998301019205240e9810d0cde00e433181191aa2000426d8954821b00e47b68333060218ac1108261045a44546a885f9021a06047288e69022605444328890845b13d411f8187079636fc6a883a9045e0fb20e9c039045905260648333060205240e983238e5603ec0a380391eda06b4199800501ca061c1e5839b17d6366c33790a308a5074e19983010436088413081fb030331540868e9d0a0d052601c8f6d06660c040d682d1029243c43958db9030e16f426041498436088413081fb0292074c08a40c986660c0406481810a861544111804f00ba01542f090f10c760c8c20784e5099a1622191c4f5047e0fec002418181920ccc180832301f60602191c333060218ac31680c9067e17841108ffb066607642328323072e15da191c4f5047e020c2fa8322867f06b400e81ff0436149c2f085c721e2119431d833f08aa121c272445589ea08fc002808307f50cfe16883330a5e1334744832b0b7a18fc1f2419b8c7e0caa064c333060218b406486090a86154425780fb08a903261998301067e15ec11180fb009e017402a8147032614a409d800501ca3e1c064819b10b915ee1998301044215ea19fc333060206b4315801d005e07fc10d81470a4e178478990f10e560b442328005010616f41cd83330d960cfa1e7c3cf12451b165248b4516b62ce411482d908ee186c29e8ee08ca70e74116c9f905021844235822d0d8a161a116c9fd0ca505e653b817911fe25541168b4a8d8b18d449988d514422ac455d8acd02fa339226ec4dd11d106f62f581bc866f186c19b415f92662354510815f14ad095e54c8abb04ae2b32335c363181906f628783cf0cd506167c3818503791b0628c83b08343255c4808b451672046c0d086f91a3101fe80a85ed0a660014780846900fe06d235fc05b00a638b22fbc3fd038e17da337c5d3023a1794219465b8bfa15b22c3ca570c6a29e2184cb59168a29e459c8b55149208a423b866e8453255c53c8a4904522d320adc4b308d6161c228815b1ed629d45648953166a2d241848a4488d72b3c4ab8e6d1202079423544518e461bf431a84508b0f12cc32d858714ea2b2459a8b490612291447e445191aa1a2422846bb959a255453b8b4b166e291447f46b18af2035a350c513080218ba321c5e1050118ee32184b30c6a23545108ac914ae2a9c40d868908a2186429d863a886b146421a415f82be2aea344c93311aa046c553465393a6275448f89ff116a057c50143838706194a01dc03b14e91a1e53a895316822d245218b230346281a340ca7512a62d241148a42851b0b64146467996422d4c539895114822d1c50281a3167d00ee4a98b4116922c8c01d8a0689ab2cd429f84d48cef0b5c2e346759f5e171a31cc8810f3e1fbc3e7884b0ef221a2103c353040d0f6e32f863503a90c16182862b0c5a18e41ed85e9204519ce1e18fd709ed19c631a87708a4f149c2e344b3967e23ec25984d31665170615880048a1b18242e082d30996131c274837889131224731415b9202056c47e41db890a0d7c26581db0a19169e2d388d48cc728d45988b2f166a2ccc53686631bf619be16c86808cc728d459b89ff19ae29b2228cab11faa2a9a12cc3871551093e2f081a70a1e116c228866b0a0a1afc7c040018b4e0794000824f166227fc58d8a6d1bf610540be809b04b1136e000892512a6250c4a8894d1252253c30c84d3066d000608d80010c82026c26d465f93ca24cc5108a991562295c55d81a3159905d60ba8ace8cb7254c2c389508b4f27944998a990b4e2a9a185c30b167d191e31a8ac883ab2d6c5938a49168a282c4ab8b4d034629e20dbc6510baa06dc15b40d781ae17b20a4c62d0292075429941d38c5a06440e985328c3b255c53c89010c3a2b3a321ce6d09bd02be73680ae82eb2b0c4588ac9153205d4553464193ca275445a89d3123e08b4501461d949208b45a641df8c6a24cc46a8ac91532077c5534615803e00742f4827d0856171a309c4891d1918460ed81908c0b282c301c63513c9047e31a8a9881cf047c02980e68c030e9480645fd855606021b7c60d0c720dbc0e5842b01af035c1af44fd86ba13f2205c50f1a610206309861101022ca458e905b16790fce20583f28bef154c5ee43918722353c7a445f38c6218cc172880b1572416c54b441f9fae107a2efc6310c6617ec0aa82e48b8b0d742878f510c0d1656319859505c9162636585888b730e4c3198f7f0b6318cc3188695152e2ae45528ac705b211e41c39104872718c41c9432b8b120cac17245898072162417244d98c6218cc46984d9155d16a623e82ef024604ac2d445ad9dda069a2d4c5110c1d166617286330b3218c452a45998d1618c450f8ab9158e1b1c55782d908f614ec8318b808b1318c42fd863302aa179c363432b8c6200e428c85b1101618cc49888d306561624809432b97021d3c37b8ffd0be60caa214c50f09da10a22cac6310d8e05522bcc5cd1c3106860f281a0841b155410681438e7609fc0a14555869615540a1427f84fe155224bcd310259100e02d8408836307cc29a414f8c82100c716414d892e05340a781b08aab076c1a54321864239b228ec4a70849142e28c85cd07d510e6448890111aa10e445a42b18562)) (q (ReplayFast.packedGroup 6 0x1a02012c3870a7a29d45378a71044e1634012905909f61c6c25a857482230b6429f81110e061af43838253157616ec49941ad94d6250c5918a99082e2c7a09ec0391392271c4bb8981122a26f429f82d902fa04f20b9c12f01d600041a9822b02e6072c287833305fa0bfc10e849682e700e400b8e4d02e6024c0fe853f035a28ec50789251462118c51f41ad8a7e161c16c81d30e06164c0d641fd8c8e2d620e9c2270a7e3b4a0d6c6c30451068e199820682e700e422a412f80020d4c0b9812e807700ec539412f80020124878812f06a611540d181d31491068e1998f6d13f234541fb81930292366a0c9c239035a43da0a4c2270c8d04be075803880930d4c3be8049043e0ccc09740eb80020d4c2e7859b01d5043623c8477129503ae0a4810d00020d4c2bc80eb03261784878819b0076005c72683090346074e31a8a2083470b6408f83871d2214ec323419b86022a9a0c9c1490bc2161a0bcc9af136a19344e241498bc2064c0a4800106a615e407581790d1616c20c9c10d0bc243c20bcc10d0bc20b920a4c5e107250436000810b843e19ea075c0010b9e1a0a01dcb47138625445a88a41082e2b0a00bc0171476185c52140178c32186c5a04001896e005c00081cb007600e433c865f03460f6404982c107da084c19d80ea807700040e5801705be182c30685e104fa0b44878833302160a341ec810d00760ea2086c2f321f6001a085c10b002e00042f081cb072d042e19980170002178487882d105be072c13e860d0c1600ec17990fb000e210201dc5170cce12bc182810d00ba371a00bc0010076042c1788596802b005c00a410b8bae42ea01dc00105c2072c0c9803b05da0bcc6a8810b007218e40d1865f04c20c7425481d305d21ab4117823f09ea322a085c03b1aa2000417982f105da0b840e581930c1a3d142f085cb1ed218bc0fe86310c66093449886b70a5a219201dc0010396182c0a48039021618e40d1865f0d5a174418e856d074a00ec117410b800205240e5810b03a5052630585cb06de0812085c2e1021600e431c83a501d1042e88683a5040903fe2328408812700e45238acd07022552000c3db06660004049837501fe178401c810b0a1e34c4127812d0ba61afa085c50f0e56129c1e68f6d000a039436b40ff82160f6c87882d10126143c0008d31066627ec1ba812d0d1e071c266805900a6016c3158239048e38b407f83fa8217024c00085ad0715024e1ed83330002024c17d85850d1e3da408585c90645042e000809305f60ccc1ed868f0e560f6c87882d10002024c17d83330b0a06b402c89fb000a402c1e585bd073600e42bc83ab0d961b5a049c3db0666000404981c707fa08e408581490bc219ba0a4c33307b6024c00081c70472042c08b90fb02f1042e168863b048e052407fc32b03360dca049c33305fa18ac000809301fe1eb408e8de51a22178451e40ff87b6000439580e50666045c16880ff00723db414686410c3a0b146dc40ff8002024c395900b07b6001419982fd0c5a03fc1e5810b048614740da410b8002024c395900b07b60394002833305fa18ac147823b02150a3e80589fb07420a3c28e8e2c81270ccc000811721f6024c0bcc5e102f1024e000833305fa18b41ed845709de1a7c04984650819024e00089fb07b643c487d833305fa18ac316812302560b44049848708ae13bc34f828f0b8e42f412384d907f5121e304855104fa14447a28007048e1e8222bd00b000a3ecc25c437385d22262180c301129107f622a81fd063b0dcc4f241fd88aa0b4422b81fd0b0e0c7454c8a21159204d455d431d8c6a0c74524445788ae2a644998a2118d62b2222bc2c10c6a31f4593809b12ad11560a889ca87b700041ed859705f605646df81f709e90f6e1998001022e43ec22a8457049e05e601c8f6d09ba197c0d186411c5605e4160823b0502121c13783db1251121e63a8daf082a114a22bc39d012511561ce85cb0a86000433d82fb0cea3da41fe8a1d0ae503ae53a892914d603ac52b4453929e026c58f4423844e105404d8c6c87f70c944d4896b092224521cbc6cb072d068e0d1896a87db163434341718bca05c20d1c9bd139224544db89771302068c4d4438187da29da01dc5d121a6328411c803a845f253c4a1894d1252254c49289551bf6105430b822e80770f64160830107b60e0416c83ed19ae115c01d4381945a28c451d8a3f148e0e04267869087db2d2c20b8b5687b729d45078a7114d629dc11384150136364c2118c6c87b30dcc4b5428d95762b0c4c989e514422b245588a57159e11ec109828c875318d418443978da616621b9c9d3140e275448f84171405002e4e489c712d62604260800a867f2d3456789cb16b229e4524841712ad0c065988a35166a26c420b8a6c849b18c442086330d2a1b4c4c88931152e2b1c04d822718dd054631a8992812700e41ed400181260e740004093812600ac00c8091018e033c78a823903e638cc19981510ed209343b340018002410a148c91f052224a2120c4d5166d08be29f8138845b29e45a6895707ee05f46754181922a164c4a941498c620c8209ac22702fa026c6234069844e04d4034410da17e1612000c333060218b40008033006216142a28193217e043401c81d31eda05241208668829318ac6a8856706e613d411f83ed1bba) (ReplayFast.packedGroup 6 0xaa42e782a5069631e401c817b006a030408b812905f23db47268143007643c40ba85a1015d050e4e489a9138626c412c89bc827300041a680430a3601ec16e90950f5e16140d6824b0402022e0d4853280f700041a6804300f6146c7f0407b80020b740218a2f02a21ebc0d68121049614c403d83770c1d01ee000834d05ba010c84a81ad05f2087c1688a2f1d023d042e5803908aa16f4024ce33019a17b2021c001069a010c70d807a808b26b402289b88087050c2f1800105ba0d340d6855500f606f414f82f900b2050c2f3803901160694726804904d60a1c1cf812d1eda14e400083fd13f60b7436881170bd6072442c8405099a010c09c84950df61cbc2da814b16a507260028523078e1b5a0d2c2dd0f5e003c09186968093176410f85410092041c32d407b8286000416e834d035a15540d2807b037b419400041a58002069483241ad8d2600020d2c00105ba0d342a0821b0c1e179c39d827f1c2505a654c8169154d066e16882e712d624544d484c10f2d064e0c9809b85a225ac48a89a90982026c64141558c6218cc17286d302a9064e0c9893315322b2451089e5013607820c9c635141629245ac82c1044e365a0a4ca99159a105455d414380020b741a683331c8605942aa814902860a8414b85f8828700041998e4305ba0d340b2855503fe17840a1414980020ccc0b289fb05ba0d342aa81931c8602ec10f8279052e43c401c8f6d1b7234546cd832507ee052479940bb80020ccc72182dd069a05942aa81ff00b211140a18543073e02ec307400b85a216f400541959c7e3caa0bcc16d1fb9058e2c287eb0d09057e2f480d882a30d5416f83b8829727242cf8b5a827326c4599859f1671044618b8302812727040bc89a680db0dc40e4806d068e0bb42b4403b8a960ddc307863d07820db429183831ba10006000816306bd000601d800101261784199840106be1a9c0ee8fbd03b5024e01d85e3096e052c000803b0bca10bc01c8f6d066604e41af823b1f0e032c0a88093034614d42748005074e021410c40b58d660a12049c0390c22190c05a811101260c741378daf1a8631d46d884f908a505465358a751302283c5388a77044e10546cc414b8bc200ea09cc91b000104d61d787eb060504464e38977130227244d889bd05ce25ac30c853f08f204e201dc0010076044409a85e70072246c1e78435099a137a09ac1110076000409a85e700722d6c53c8957164e2d5429e891b079e2ce42d18b4c826b0444000803b0bce00e44e583cf21ea18441688281033504460008631022218d448d8135154d0446000803b0222179c318863513262b0c2cf8a9912360f3c553838704ad04d61e78435099a057a08fc2c313c9044631886351326047c01d8001079e43d4308828105a227941618110823f179c01dc0010076047c5ac8a4914f2255c4e58acf08b205f41e78b4c823f00ec31a8ac91326164c0008a2113262b24113893314ae0f3c11d8611157605f469f40eb843e052a01dc03b06a61ac43188039000203ac87886331582246c1e785b8821718c421e40eb821600ee01d80d68143150c886860103b100ee00083cf00760cfc00083cf0c2208ec1688151063a0b0c0fe863514ae28844998abb044e05f469c403b80020f3c48d82d10726028487886310bf610f401d85b105c902860008393079e184411d82d10c6210f401d8657108218cc34a8ac7157224c409a8a9680773e1c11d86b105960ccc02585bc800300042f180eb000208ac2f381bd034a028400080eb21ea00ec08f81d3035a0c842cf89b71362134c455411f814200ec00080eb0456179c87a811f14ee29b45388a6b032a29ca0d2c1a5000203ac11585e7014243d401d81d3035a07542cf8b4d12ae2ce45ad8b2702fa15c20eac9c912ee26dc4d889bd066e26a20e9c98114f2167c53941a5800203ac2f3822b014200ec0d2811f835a047c36241ad8002184407585e70bd608ac21790f500762d4c4a88b47164205f420a89f911f60c2c67441a59c9a29dc5368a6b20b243d453940a181d608ac05081a4823f18d408f8a20814311fc1e180a0834b00ec075822b0002179c02485eb085e074c30881a5035a161c5a68a4912ae2d145ad8b2702fa11ec16c861b0a7a39920e9c72b0a4506b601d80eb0456000430885e70bd610bc02481a50b0e18d4510800101d6179c115811f85b2047c4998ab1159a2aec30d853d02fa11ec73241a596a629cc4a88b47164205f420a8d52821b04344a2847b128d046e82c811b092a1bec3908cb304261f3450181a513a904f613e8faf006d03ae00085e301d604f40004173833605cc301419b941629e44ab8b5b159e2d34137817d058235020b9c2c30c6a04464998a57159a044455d413d8bce00e432940eb8002178c075803b027a0a0431b8611025e0b441998f6d13f21cac291822d1b7205cc16189d482e708b46dc82c702e504f601d80eb050218dc308812f05a20ccc7b6813d0b0e18d40b9c9e5159a0b0c1378da6827b075430e8117002904be168896b1392260448a84c1137a0446137817d1a8103ae2f38000807700042f38038804b14fc22e40178a7a14fc4df4001825e03ac00081730072005c11583490336393409e8093034600ec0128a43141e24945188a3f0b1a05f47da9108804b14f400b81ad004a0b6408887030d86)))) (q (q (q (ReplayFast.packedGroup 6 0xecc18d85e301b7036c057c0f708d612cc2cf80ae81b7177c23584b308a2156a05bc4cd01f642e418d80b6817700040458e3f00ce0b6c30783c3003a13d4266800b0176036c2ea85e520be418206dc06700020b6c30783c3001613340458e3f01760ecc18d8211010343c40ad80810b29033672882b28177000416d858501f6154c85c85e106360222045c06700020b6c30783c3099a002c29c803310b640ec18d83530116152405bc5e3013b184404e80b181ee11ac259859f025d027630885df08d612cc72686bb023204bc22885591fb2111c08d89fe8117000481d885b0636019c16d860f0786007427a84cd001602242f2905f081218b47608532811343c42ef846b03be12ca00ec00105b60074038ce7707c1007603384f51d12002c266800105b6183c29c8033003a152477e85eb0bc601c4115839905a2088c22f885b20760c6c04480f708a9022603c82d106fe011400381e3034d01e64ad863312d501c600082db055613341e187eb1b8e04d4216885b00ae0d4c18d82d108be066c03e85de803b019c27a800b003a08ac1cc8ef100ce00741158e8906fe00041ae84cd00160b6c307885b20760c6c31580710f5a04742f08f63034e41b2038c53921e2030402285bf0b89011602284b3139611442ac404597021d3c38e86f70ab2011200ec0671d12000416d82ab099a002c30787eb1b8e04d442d801d06a60c6c2a985e121e203042ef845480cf002c00082db09de145c5d582ab00e2216c186806680e338fc02e82230d9e371a033c37f2192002c002800105b6183c019903b06a601c42a485eb1e8e178c168852308be018c003828903c6336c1ef8161112e228c03388a680e3000481d83530c560b6c15590c9001600141ae860f0066039442980711cc2154c1df81451de63eb433783e7018238e409781e307c6079a038d03b06a601942f082d080cb3ba422f8063000e0a240f18cdb07be05841f2406392d218d44ad400b8016000416d860f1f4e150c000837506ba0b6c05c80390ac6088402f840f027601e42d785e51b7e034c21f80d880bf061c71980cd20be1012028c18f0a6d012622f803a808f014471a85368077042c0974023916218d4190400b80020b6c30785471f4e08dc00082db0c1e150c7d3800b04c617140b88015802a13d2005c00105b6183c2a28fa70046158c2b08bab09ea187c000802305b6183c11085431f4e012400082db01720b44011860f0ac62eac27a822104220d740c885430a8e3e9c01d800b0b7a042a01dc64b022a0f5c204402380020d740c882db0c1e150c81d862b0c5a008c2fc82990a65008e0618e8906fe000442d831b099a0b6c05c803305a2117c097807d17021d3c37b803b09ea07dc7f88023000e258201dc07d05a2030c00a8ff1000e18cc4ad403380020d64019800105b60d4c18181ff050a179c019800105b60d4c18182971dd2000416d8033017243c41a9830303fe08dc0238095043a00ec27181fb0c120a5c1b0830706ba08ac308815705ae02242f4815f20be036c02f823f0a560a2a02fcda519c237147038d551a4e382c70080fd057611846c88eac808f000416d803301720d4c18181ff043a025401d81fb09c61824150829704220d841d9831b050e0c1c26684f506ba08ac27585e707a218440ab8ee905ae08dc04490f10bde018c2f4815f00ca417c06d80f91bea01c47448047013a017c0ad8b810eaa1a94134826705763b2202fc09302b500ee00082db06d100ce000835905023ebc0198039883640ea019cfaf000240ec316803306ba170c3034033a1ca00e413e801d005e00cc247849b2076179c31684ef079a020c1e940398b963ebc7f24001800200e41a681ad0076048416e834b03520d6c188403980be00ec00087af007206b4092827502ce0b7473f824b1e52132a02fc03900020ccc02f407b8a86044202fc2dd069a1ebc721816500b207fc0b384450c1e0ae42a18698807700ec01c80010f5e246c16e834d06660a9c0d18e4302ca085c10e8167041604b40cc8845091100ee05d80390002246c16e834d0a1e0dd424290150c1e02dc2a083388073000416e834d0f5e00ec01c909503121454100816d09c61f1a01cc0010f5e02c40de821d0076085c271808b00f60b741a4850f00be13b428286270b6e43c401c8333025a059201cc0010f5e143c27185051a3a00e4270800506663db436b40b180f6000416e834d016202da060c2d108bd02de199868e815f27244d489c31362397c4db408b80f600ec00082dd069a02bc42285cf031613cc05b821d011502de0738002815f00ec000834d09e601ec05785c905a206f46a88e810bce43c40c9800105ba02bc1a6807b0b92179c058868f0d1601ec878831b02a9024e3188092816300ec03d8245037902be000803b069a166a045c00105ba0d343d7827b0a22140c2e3407b807600041a6807b0a263b9a043c18112ad01ee03d8039037a087c11080010f5e00ec1a682dd1ca63de410d81331d02166c2e88087066602c2043c2d1016e1384199838f0b7a0fec4e589c70b22269203dc0010f5e00ec0de8221043610a2021c557159e155c08f403b80020d3416e8043212a146c01d8231098a394c04581ac8077010c03d803b0002075c1a68579007215f201dc001069a010c7a0851b00f60b7484a82110f5e04e404382a1042e) (ReplayFast.packedGroup 6 0x1c1f1876a81030014291800711660ed200bc17f170a1d9a004c0150bc6005c03a8023001101066648c831a8e343c020819d02a611ca004cd5100220dd4064800b002a179c000860906ba055c00882db00fa02c418d8271011e00240f340758cfe40ea033c2d1003b319400e401580020b6c00a8353060608441d9831b01720044005860900660dd403a8089010217942ea905f00e2101c03340818046020203ac001001618241ae815705b60d4c1818217043a0a1c00883070902120c28b81fb1ed20f5c72084b10552031c01082a5008e07cc80783e308de1da200ac0110016000416d8375002e0054297862d00e60c0a033c3a707aa001200ac011002a1964167401598aa00441ba800b002a005c03380738b0a13fa033c017002a004400083750066216c81d831b0c5a0144033402586ea182416b87850b8d005e008864e802b002c008837500660ffc16b86648023009400b8211099a000416d8011076602e42f3822b0636098c00a85e3005f02bc2ef846b09661aec2288cb2802b0004008802505b602e400585eb005e005a008c0250bd600041ae8017042213340058609006600542c280fb0be20274043848f00223f5c0d385e30c0e39a41948ed9082201d418d830d00e603dc22a869b0f7e1a2431a8501034101d61ae82db05fe09c403a80e680e702dc2be81e916b618d403940b78c662e043a7871d108218c458b82e51fb22642043c5eb010e000204ec017002a03ec2c280250016000404e848f0bce098a04ec0170002005400580250bd6021e16d802f893613bc0c381cd07a5005601285e7005e300c00a402f804a179c00085e3001617ac00b84cd1aa2098c01780871ce60c6c04e80c901632e04420874f07262c5c137831e810f002c00b80250bd6178c01985e70002098c0178d5105ea027406482d1010e18cc31881e7065e2642043cdb3108100be240849b090613bc25583c7030e06d40694025802e0844266800b0066000416d8025005e0ecc1a9821d04560c6c0438263016213d404085e50baa417c0d590608163085c10e849b090613bc1eb8044810f18242e7859b0ced00be012801700020b6c07d80b70162021c2e28e7d005e038205dc13b008902de0058025002e161407d85f10c1200cc0588eeb009e004424740b1801618240128001002e0b6c043855d0cc2058c76c81a6810f005c012800b01f61614247849b09de2d7c022c18707a50096000800b0c120d740ab80170422133423a803305b602e410d803906360bd42cb8d51008a098c30880870ba23da482b8fe10bf239f4744852d057e009407b86bb0b4e090414a86fb0dfe1abc366829106ca2dd435481e504a222aa012c3e3004a18cc35d889111d223dc47c88c10d1a23f2012c8c511a2221c46788cb004a22fa043c0330016005c00082db017218241ae8157043600e417a8597008a098c3088d511cfa00ec04380a58c520ec204ec0f70191021e00082db01720b442b3862f1d1214b40cf809d01ee021a04ec3e303ce10e2045c1bf0c71011688681d90cca17a409890228073182416d823704e100be17a90b8802f00cc0058609000240ec31580170bce3f941a9862d10b60c6c26682db06ba17ac0ab802f09ea178c01680391fae0d44246830d01b2181c073820f014a12ea01cc62b09ea13342f385e3005a053c2f5835d0c22023419480b107c6079c26b846a805b098c30880b1005900be304848109de0c3478e402d84c602742ef84b30a7a1aea00bc00b000240ec3158fe506a6133416d835d005a013c27a80b7029e0aac00b85e10f5a19bc7b181a6802f0dfc000800b0c120d7481d835310b60c6c01990f1005e17141868e13018204bc0228017162d00be000903b06a60b44878862b00660b6c00885c70bd217f4812802f000e08dc01c404f8c5a18ac24d84ef000a012c1f5402d8002002c304903b0c563f941a982db005a1794127905f009e13d42fc82cf01ea1024044cedf0bf9013e3158fe5093613bc00281b50f3a3f9a016c00106ba002c81d862b1fca0d4c42d831b099a00cc87882d1005a022413185e9061a069c1948ec1000e00e60608078805b000481d8353001618ac7f282d121e200cc16d849b09de001409d81b51d36001c00ec8410c09002e00082db0c1e002c00e802d009e152477e8f7b00720dd42f5822b0866088c02a805d0899013e016800b00020b6c30780391c7e08ac2c282230aa6015402e84e4805b000416d802d001600e400e86670422183c2a4853906ea013c1d9831b0bc6008c06d404f805a17ac00082db1ef6002c01c801d0cce1fac77e8223009e103c1de800480e33a6c066405f8bc20222016c01d0016000416d860f0a7200cc1ba835d0cce00e471f80710766087418d808b1cc206541eb802d0556017c32885e5068a036469780ef0a69017e108800105b6036c02f8314811708742a787eb16be000416d805f07e501c62c282230fd6013c20783f48073007401c4067a1e20b44044800713f9007600082db003a01c4045401d803a0004033835d09ea002c16d860f045602ec2a48efd1ef617ac073830301f6088c0c680551f5a318c22640e78a3218ac7a48e2d07ba0ca40d340bb8456000416d80b7060615e42c28194816f08ac3158f49029e03fa045c067099a002c00082db0c1e14e401983c30116084405d8549016e)) (q (ReplayFast.packedGroup 6 0x76005801d1b7e0004012800880970df40f6830f1ce5009620d8e73027a0c3c26384c9004a11a42f6401d803a002c004804b0b0a013c27486c1030e0014701850a809f0074025858501f60844005800100120b6c6a887eb009e432c1ae9011031a3f12027d0f1099a0b442f984550b4e13a42ab83831b79012e00e800100120b6c025804f0d82002400e800b0081017e000863900b3191400b8214809f443403d404b85b60bd418c813f211e19142a188148083088400082db09d23c7c0ec85ed01a211a45d78644803b40ec20d8041003a43c4004800120761004316862b05a2002c16d84e9076217a4002804b00ee0f240c1850b143a0192020d03b08360074000800920761004316862b10b6002c16d84e907620c3c1d3800500ee40a426586090c2a020c158401da07618b400e8543076100766b2903a802f109c1ae81908017246c004c00106b2002400082db0016005c17d805905f2007409682a70212178c11e401d85f20b6c09190b90bc639f200bc00b0012005c0e3801d0bc608da00ec00b0bc60072016c987131622644c2806b120d0076000800b002e002416d835d02d60c6417b80e1049e00742f085f6803b000416d80170012002c1ae816b06320bdc07085e50ba2007401684cd009d00b6005800106ba005c00482db02d60c6418d82f701c2093c1fe8e3b0c1e150c0208539022e00b2027c56f1e3e3154758828a805b1744127856f06fe00b472686bb0482124c37d872f0b6616d40a4804f04de22d45018a45123d013e535841514e100b603e863304ba0184310874f0dee1ccc0bb849513b61ae4551401d8ba2016c2b740178002002c00482db024604ac00b815901c60bdc85c800105b6038c1c88fdb006a08cc73b804f1b7d005e00585e30012005c11b8e77093a127c29740178012048c00082db21720bdc00585e51ed2417c00b8609003a39ec2c5900a803b174400082db003a3d9c1559016803b174425384ef07a5005e7b485d10a2e000416d860f181a128434f83f28017002400082db0016005c00e82fb00b20be409682a702120d0418c401d803a005c004800b00020d747af802d038e0ff41ba8fd71f5a408427a857f0b06128c201402d8012000416d800b002e00741fe805e803b00b400b80090016071c2f38285003a0d4c2ed8ee500470ad405582d4803b002c011802d0a3214cc00082db0012005c01685e7003a175c1ae816b06320c6c03c8e7b05a2117c22a408185a201e40b9812e80f301f405b4067861a3c62016c00105b6005c01685e70012002c1fe826300bf38ec1a0402d80020024005805f005a0d4c78c831b002e045c13190f50046019c07b857d08d618d42cf899280cf177c726857d08d61aec31a816880bf179c00b402d8002005c004800b05b6179c0e3827d07fa0d74131816b1c760c647d3802c802f002c004800105b6005c17d805905f204b415381090479005e004800b038e08dc00080170012002c02f82db0b8a00742eb85f680bf005c00080090b9a007616d835d1c3205ac17b8318802f000400b83530012002c16d801d0081012615782ad0bb2014c2ff4041838e098c14285f70bb2050200ec00106a6021c00483fd05b6007201dc54308ce081200ec5cf06ba166c71d836902be0abc07882b4802f002400581c7046e002487d800100160b6c00b8109020608f418d90e5008200ec1688023003900ee08282d1022e1334205803b02e601f45c086310c66079c3a78aa5210e2aba020c0010012005c08482db0206439411e831b020e43ec168800b0a8643c400389fd00f2030473d81a700bd005e00490fb001604b4026801721e20304049809a802f002400581c707fa04b402d80170506000402682d106ba098c0c680488017002c1a9867d00020b6c00480670686002c1a9812b00820be410b8581064d010600082db0012019c1a1812b0246002c043815d08fe0d8c284823304ee10c413983b7093e0d4c0408f690d3e0a6c02084d90b0e022c31a893313262aec0a4817d0111022e5ad89cb12ae2d34593817d082a022639b8d3c810f025404880c706ad020603380090256048c00082db093a160431340739d363ac415640678012002c07580010a2e14bc16d84a709de0146805804782760f4a005c00b0c9d0106124810b08a900ce3c386330c7100be0608f3a802f44341308204802b001c22f8f3a8017000416d8009093a183c168812b024613bc00585491dfa3e9c34b82810446148c048801080170024277900b024600041ae8145093a129c16d813b047a0bdc005859707a5002e004849d00020b6c091835d028a08f417b8f6905f213bc0c68fad0c1e129c168812b21f6002c2ee80e521ca1444008c00710821f3a005c543011603a2004c00106b200240088dbe801300542f1800105b600241a9830304220ecc18d80b9001600542f380110c120c1c1ba835d0c22055c00b8023005d005e1a98303042e087424186970a2e3da404880c7004212c415281f321be005c1f180410f161da41638770801300542f1804700120044005837500e600cc00a85e70002011c004885b005b0c6c011802c808f002c00a85e700121774008860900020b6c28b8f690962011c17a805d098609c2023c0110a2e12c40288001001618241ae815705a20024019801505b609cc023806701020e34063802103e6) (ReplayFast.packedGroup 6 0x32011c00105b6183c00b8007003a00241aa8303024a048401f851b045601fc368866d07ae0a1403983f3081213d200ec00906aa431c003401780120d5420e80068027010c260400780120d5400082db060604941ae8007219a005a003c0090cba004c000835d00120d547a082db0606049479282d1002e0dec14085dd061a001c20f86491d4e0d3a003c00906aa3d04009800105b60c0c092835d05a2005c1bd85dd02423c94186828121e239e40548e33018240140d98007108225aa00bc095018e0344807802e802b13dc70e844e802700241aa8f410a36000416d8303007e37b42e885cb002640542f68fa501a20fa2009c00100120d547a085cb0502174416882db06060494792830d0026031c0174013800200241aa8f410ba2172c16d8303024204941408f25061a3ce420f84990a620d9c2b5400f812a0052005c53109ed00260008359003a178c00082db00120074007800b043a004c17c835312360e7c15386090331003e0008009003a003c009801720fe002e000800f00ce002400e800105b6003c009862d0016005c297857f09d21474002900b0561005e16d8541013e0e7c23382211fd5004e007800100260c341d94013804a003c0098edb00ba023c0058001003a002416d857f0e0a1702009c001001e007400482db1f4e02e42f38075011e0cd406380cf03e6037c06780c703e600840b783e30ce1003e00e85e300260d4c007800105b6002c00b82f9054e0c6200bc009003a0004009800f042e08742f3800b06a60b6c84e835d045602d413180170122031c16a81f31a5e14ca009c01d0bc600cc004801d0bce003c86180fb1236000416d909d06ba0634491801309a20b4c18d8081099a36fc2648135078a061c002852307dd004e004800f006603ec000835d031a248c16d801d213a179c2f58fbf2186246c168862b0026106c01184e90c1214e40c385231de2097c02a812f07ca38e4196802c8067000416d800f003a00241108265221a246c2a0839f1f4e12140118597037e017a011c2db05ea106c8478318801f00742f1800f0002002400e802306a640ec2f3808706a63c6401b82db016a3b1c0cc816700a60ad4156862916ce14ca011c01d0bc6003c01981c70046007400480010bce0a0c01d837d090a3c6418d8048807700cc00780090002007416d803b06360c6409f812d00a611c417e862d038e008c2f3828305a2106c80a84cd000a148c12a403b8076182400e80230bce00cc00781c705060126000801d00120b6c009819905a63c6201dc00900020b6c85a803b06360bf418c84bf083500ee0198001001e0e7c029801d004642d42f383b7038e0a0c00e800105a200240098f190102184c26684c9078a001429183f0806700742f180258002002400e802305b60c0c42d831b00271004308841b0bce0a042668080801f000400e800905b64034225854d00260d4c0078ff70d2e0244189808680270004004801d05b640342a6847d08964274009802502560cf406390cd005f38cc00ac02101220052012c00100120b6c806830310b618b42738379061e0b22011c00900020b6c00e809f0a82008c2338fea8047000416d801d0cfe0c0a00ec01d1cfa008c00e8025038e08da012c001003a0c3442d4023803a002400082db201a11f410483e0803b002400082db003a016401185e500020d7400e80250016071c142802f06a6175415a804901220d12017c009000200740058025005e17fc02d804d038e0ff42a982db0d461702017c01d0016009400480230ba200bc35083fd0cdd00be00e800b004a008c00081c7050a0ff4004802f1e320b4c8628fe3077638da017c0090c5a106c80a83f91fc500962f08023803a002400082db005e0d4c027801d0016071c01280230bfe014c0178353050a029415a4023803a002c0e38025005e0d4c2ec803b00660a14011403b8bb2071c1a98285028100ce0e38353050a0122012c02f0002021c00483531e3200742d4803b001216a40e385cf00020b6c03b835306ba08ac286815f0da20e7c25180a30d4619640128004805f0074004800105b60164017804b07fd00be00080090096007416d8077006600bc0e382db00ee106c6df83750bd209f42978f19085618a428685c6805f43c4168812302560b8c04a8091018e001c719802e80970074004800105b6012c02cc2fb009f0be418c891b054d012e00082d1003a002416d804b009e43c400583fd038e17fc1418553009a014c86580c1000e0edc420812e809f0074025800b001213a436083b11ad618a42b7404b8002007400482db00ee00cc48d81c721e20b4427485e904fa402c1e480c1175e04b4029800700c500ce00480a10075005e01a80170a49007600e800105b60d4c1818217043a02e41d9800b00120d7418780330baa178405a8071009638dc29280c70361012e00082db09d2013c0028f011e5206d2019c00107660024187822b05b60d4c1818217043a02e4019852f099238dc31484690a4a17b404a85c700963892019c21d06a6000416d84e9030e001478080250bda11a40da402589d21434158401d803a00943c285351cd217e2012c01d004a002400580330b0a013e2f284e9030e001470183c9036900ce00e85d100120004019837d0b3500ce0128009003a178400080591fb600ca012d03b003a18b42998e691fcd))) (q (q (ReplayFast.packedGroup 6 0xb8400e860d001218f471e81f5028e0b7c0078005099a00cc2f1801f05a2179c11a845f0036004400b83e30b3a002a008c0111359002e4dd8991001626ba00fc009001a00641758033000618f416f822b0bd6179c14283c7003e07ac1c24019801200340078003060618ac3168019038a0e9c7808057057a07c430785490bd60e740464019801a00240078005060618b4299845b002707340da400f81860a8c0e28234801b002417782f92016004c094800d001e183c1bb80bf1c75003e304901e801b00540dd800d001d005630783771e39004e80582f90666004c0158019005204b411a8623094a0a74007401385ee0be41778009003a004c00a8ff7025619aa00ac51d002a001200dc10d1226242c48687ab122100561fe900b072a06d2009c2f9002a3faa006c0c7219a215c16a40098832004c17682f50012003405d805d05563c0407183aa802700c4006800900360d5484280130046009a00dc021000600b400d80270012003401b862d005e368c3d6402f874e00ba01bc0e1004500be1e681b48037009c0048353003600341158023874e3ecc0da4021804e003421283fd0796402c0da401b8baa3a6c04282cd056d0026006833300120084011805d004a104c11182030036188a012c2ed042e1eec21b402380120034010833306aa008c18182e10c1a000c220862f0882396c1d3844908863e740e1402385de04a40d7402180120034010818705da009c09d81b480430094009c35520163a6c042801300060c0c06580f30a2a06e2004c00d0046002402e82ed00623c0200dc49b026d002600680270042008c864802f00620e9c0e282390036051c01983e30012117c11582d08067000c7c3401b80360eb2004c89d113e22944518009115100c672d8332805f0ccc28e8622804f00340024023801a008c0c382ed008d008e00680230006009c016c08501960d7a010c0210b5604042d28b4e804f0034012cfb307a5008e17780508043040408789c4803b188c199401585ee165c1fc400d866608ec006862280273a6c83a8084801b003480581872192030a006c3330c963ecc00981d9036a13c400682ef05f20bdc1f4856f0ad635fc7f185d90c120f0c10690fb05a2089412d845f0132065c4b7400d9f6606d40ec864b01860bd4110821b043e0bb42cb800d039e146c7ee85d10ac213dc715869d03f2053406a9004801b00346a88e2b002a22e444d88e111ae237445788890846238a00ac14d1446265449a8ad115b201a456940138666192c2788013002a0e740108fab1caa10ec00e86b50666192c2788013002a0e740108013002a3eac72a843b0cf6035a009c2ef05ee016c00940218bae37b401e85970c220b8417a8fe50229007623680b8802f226431a88a8802b0d3406282dd0027165c78f40119316228c486897d148a26e2006c3c3039613da005ca4512fd00262ce8026800f147c00d812703850006000835900020b6c005822b001a087410b86730012002c11880070bd600041ae858107450036004800b0462001c2f5800106ba021c0f781a70745002e00580070bd600041ae800906aa003400880fb002602fc73c40138a3605b4054822300560362008c00100120d547a0800705b63c941818121024a00447eb836300290046000800906ba0d5416d830302423d04003800b001a17341408f5d03a217ac86080a901b202440108010801b0d547a085e70bc61772005c00700120d547a0851b00020b6c517806d1f4e15042ec8597095a004c10d856500160be400e800d04da031c71987050a5e12f425f81b5012d003685c8017001900767eb8132802f150407680a6802700241aa8f410b9600042ec82810b2e0b6c51780070a8212b47d38f25060609cc009858f1fd63f5c1b3830d0179004e004835500020b6c1818f410b96176414080070a8209cc51785e300da00342c0826c801b13d4433400780020d64003801305f2002409281290242007400b852103a2003400082db045601fc76d90b88027002400b801d0a420034003800105b608ac2c281950c12004c80a891b030e001470182b08027001c000801d05b6003400b822b0b0a065407d800906aa3d047ae835d1eee0c6c2908f3d03a243c41088307028a219c2668023091e13d40d383d10c922d7c76c84210d0a0dfc01280131992343c6e18cb101ba3702012cb810e9e1c742af82e4804708ac2c2819506d6126c05d401d802e37b400440178012001c00b83550a3608c47f0801d024a088c015865c803b146c79e865c802f005c0068007000200241aa82db0a363d042ee821d042e0aa400e812102520be403f82372171007628d8f3d0382007486080310226065200ec3c309ed005e003821b043e0024000806d05b628bc1aa851b1e82158430784ad00160be401c80410a5d002e00b8f3d001500360048001001a001a00bc17903860154059400d86aa0b6c28d8f410b9e172c07d800d024a0be476d8ef1063242e425f852e801b146c79e837a800f00041ac800906aa000416d8303000e00340db8857059a13f2006c009001a145400b8007000200741aa82db0606049401f822b07860dd403f86d10c1e13d42458b5f0712069a006c0090002001c00e800d0046182400b835505b60c0c01f86d1010e049428d835d04b601fc03983a30a5e13d42348408801b195405682d51812) (ReplayFast.packedGroup 2 0x5a003c355007e01bc7fb82df0c7a0db401a8e3d0526015c0034005801200440c382ed1f4600142f5801280230034005835506060b84001851b0309002e19980090016005c2a08e5b0021005e1768e810029004600582ed1f46002c1768009002217ac0e64011808a002e018800d000600b400680030032)) (q (ReplayFast.packedGroup 1 0x1aac7c98009001a002c001806d0a82005c0074003801a002c3888009000a0044001800680231c44176801100ba00941118edb04060052008ccbd0c12) (ReplayFast.packedGroup 0 0x86250662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26646 : (runProg 6 (evenMask 217) (s26646,get4 s26646 0) p26646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h90 h96 h104 h111 h112 h116 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s26646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4446 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5283,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1853,(R Z6867 u116 116),Z1853,Z1853⟩,⟨(R u57 Z2945 57),(R Z7828 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4716,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1073 u87 87),(R Z5590 u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2117 121),Z6988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R u1 Z398 1),(R Z4901 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5685,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2330,Z7219,Z2330,Z2330⟩,Z3732⟩,⟨⟨Z621,(R Z5113 u84 84),Z621,Z621⟩,⟨Z1723,Z6741,Z1723,Z1723⟩,⟨Z2655,Z7516,Z2655,Z2655⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4482,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z910 90),(R Z5441 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1899,Z6891,Z1899,Z1899⟩,(R Z3095 u58 58)⟩,⟨⟨Z270,(R (R Z4760 u76 76) u84 84),Z270,Z270⟩,⟨Z1109,(R Z5612 u96 96),Z1109,Z1109⟩,⟨Z2171,Z7049,Z2171,Z2171⟩,Z3505⟩,⟨⟨(R u90 Z472 90),(R Z4953 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1401,Z5741,Z1401,Z1401⟩,⟨(R u126 Z2394 126),(R Z7278 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3780⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5134 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,Z6764,Z1755,Z1755⟩,⟨Z2680,(R Z7613 u104 104),Z2680,Z2680⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,Z5497,Z972,Z972⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6912 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3328⟩,⟨⟨(R u7 Z315 7),(R Z4824 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R Z5640 u96 96),Z1193,Z1193⟩,⟨Z2224,Z7096,Z2224,Z2224⟩,Z3591⟩,⟨⟨Z538,Z5000,Z538,Z538⟩,⟨(R u95 Z1475 95),Z5809,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u121 Z2535 121),Z7332,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z703,(R Z5180 u84 84),Z703,Z703⟩,⟨Z1794,(R Z6804 u116 116),Z1794,Z1794⟩,⟨(R u119 Z2758 119),(R Z7716 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z5526,Z988,Z988⟩,⟨(R u7 Z1992 7),Z6940,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390⟩,⟨⟨(R u7 Z339 7),(R Z4844 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5663,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2262,(R Z7168 u116 116),Z2262,Z2262⟩,Z3653⟩,⟨⟨Z557,(R Z5063 u84 84),Z557,Z557⟩,⟨Z1623,Z6715,Z1623,Z1623⟩,⟨Z2593,(R Z7451 u116 116),Z2593,Z2593⟩,(R Z3895 u76 76)⟩,⟨⟨Z759,(R Z5243 u96 96),Z759,Z759⟩,⟨Z1826,(R Z6837 u116 116),Z1826,Z1826⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7798 u104 104),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4452 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5308,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6875 u104 104) u111 111),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2961 121),(R (R Z7844 u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5595 u96 96),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z6996 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3454⟩,⟨⟨(R u65 Z422 65),(R Z4909 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u31 31),Z5696,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7238,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3738⟩,⟨⟨Z635,(R (R Z5119 u84 84) u96 96),Z635,Z635⟩,⟨Z1732,(R Z6746 u116 116),Z1732,Z1732⟩,⟨Z2668,Z7540,Z2668,Z2668⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5450,Z935,Z935⟩,⟨Z1914,(R Z6896 u104 104),Z1914,Z1914⟩,(R u126 Z3207 126)⟩,⟨⟨Z288,(R (R Z4765 u76 76) u84 84),Z288,Z288⟩,⟨Z1119,(R Z5617 u96 96),Z1119,Z1119⟩,⟨Z2180,Z7058,Z2180,Z2180⟩,Z3519⟩,⟨⟨(R u90 Z485 90),Z4977,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1411,Z5756,Z1411,Z1411⟩,⟨(R (R Z2426 u48 48) u63 63),(R (R Z7290 u111 111) u116 116),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3786⟩,⟨⟨Z679,(R Z5146 u84 84),Z679,Z679⟩,⟨Z1760,Z6782,Z1760,Z1760⟩,⟨Z2684,Z7636,Z2684,Z2684⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5506,Z976,Z976⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,Z3352⟩,⟨⟨(R u71 Z319 71),(R (R Z4829 u76 76) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1205,(R Z5645 u96 96),Z1205,Z1205⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7126 u116 116),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3596⟩,⟨⟨(R Z544 u76 76),Z5019,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1487 95),Z5830,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2544 121),Z7358,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3841⟩,⟨⟨(R u7 Z710 7),(R Z5188 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,Z6811,Z1814,Z1814⟩,⟨(R u126 Z2800 126),Z7741,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z5530,Z996,Z996⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6960,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3422⟩,⟨⟨(R u7 Z343 7),(R Z4857 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5668,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2273 112),Z7182,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3677⟩,⟨⟨Z562,(R Z5070 u84 84),Z562,Z562⟩,⟨(R u1 Z1666 1),Z6723,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7476 u111 111),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R Z780 u48 48),Z5248,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1830,Z6844,Z1830,Z1830⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z7806 u116 116),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4460 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5431 u96 96),Z864,Z864⟩,⟨Z1871,(R (R Z6881 u111 111) u116 116),Z1871,Z1871⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5602 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,(R Z7020 u116 116),Z2136,Z2136⟩,Z3470⟩,⟨⟨(R u65 Z430 65),(R Z4917 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5702,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z7249,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3753⟩,⟨⟨Z649,(R (R Z5124 u84 84) u96 96),Z649,Z649⟩,⟨Z1743,Z6753,Z1743,Z1743⟩,⟨Z2672,Z7578,Z2672,Z2672⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5462,Z943,Z943⟩,⟨Z1922,Z6901,Z1922,Z1922⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z295,(R Z4774 u76 76),Z295,Z295⟩,⟨Z1125,(R Z5623 u96 96),Z1125,Z1125⟩,⟨(R Z2188 u122 122),Z7069,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3534⟩,⟨⟨Z499,(R Z4988 u96 96),Z499,Z499⟩,⟨(R u90 Z1424 90),Z5766,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7299,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3801⟩,⟨⟨Z685,(R Z5155 u84 84),Z685,Z685⟩,⟨Z1764,Z6789,Z1764,Z1764⟩,⟨Z2719,(R Z7649 u111 111),Z2719,Z2719⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5516 u96 96),Z980,Z980⟩,⟨(R Z1974 u104 104),Z6926,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3359⟩,⟨⟨(R u71 Z326 71),(R (R Z4834 u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5653,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2245,(R Z7147 u104 104),Z2245,Z2245⟩,Z3633⟩,⟨⟨Z549,Z5045,Z549,Z549⟩,⟨(R u126 Z1536 126),Z5855,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),(R Z7378 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3860⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z6815 u111 111),Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R Z7746 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨Z141,Z4684,Z141,Z141⟩,⟨Z1038,Z5564,Z1038,Z1038⟩,⟨(R Z2054 u48 48),(R Z6969 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3430⟩,⟨⟨(R u71 Z363 71),(R Z4866 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1319 90),Z5674,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u112 Z2280 112),Z7194,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3694⟩,⟨⟨Z566,(R Z5096 u84 84),Z566,Z566⟩,⟨(R u65 Z1694 65),(R Z6729 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7490,Z2613,Z2613⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R u112 Z799 112),Z5254,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1834,(R Z6858 u104 104),Z1834,Z1834⟩,⟨(R u64 Z2895 64),(R Z7813 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4472,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5437 u96 96),Z897,Z897⟩,⟨Z1893,Z6887,Z1893,Z1893⟩,(R u57 Z3033 57)⟩,⟨⟨Z247,(R (R (R Z4755 u76 76) u84 84) u96 96),Z247,Z247⟩,⟨Z1105,(R Z5606 u96 96),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z7038,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z441,Z4926,Z441,Z441⟩,⟨(R Z1391 u123 123),Z5714,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7267 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3763⟩,⟨⟨Z653,(R Z5129 u84 84),Z653,Z653⟩,⟨Z1751,Z6758,Z1751,Z1751⟩,⟨Z2676,Z7591,Z2676,Z2676⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4507,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5477,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,Z6907,Z1928,Z1928⟩,Z3318⟩,⟨⟨(R u7 Z305 7),(R Z4801 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5629 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z7075,Z2198,Z2198⟩,Z3551⟩,⟨⟨Z515,Z4993,Z515,Z515⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5786,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2507,Z7321,Z2507,Z2507⟩,Z3808⟩,⟨⟨Z699,(R Z5166 u84 84),Z699,Z699⟩,⟨Z1787,Z6796,Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7695 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,Z5521,Z984,Z984⟩,⟨(R u7 Z1981 7),Z6934,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4839 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1248 57),Z5658,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z7155 u111 111),Z2252,Z2252⟩,Z3645⟩,⟨⟨Z553,(R Z5058 u84 84),Z553,Z553⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5866,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7421 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R Z5236 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6829,Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z7754 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4352⟩⟩,⟨⟨⟨Z164,Z4699,Z164,Z164⟩,⟨Z1058,Z5584,Z1058,Z1058⟩,⟨(R u57 Z2089 57),Z6978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3439⟩,⟨⟨(R Z386 u104 104),(R Z4881 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u90 Z1328 90),Z5681,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2310,Z7202,Z2310,Z2310⟩,Z3710⟩,⟨⟨Z572,(R (R Z5102 u84 84) u96 96),Z572,Z572⟩,⟨(R u65 Z1701 65),Z6735,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u55 55),Z7501,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z4008 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z6863,Z1838,Z1838⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7823 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4430 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4448 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,(R Z6869 u104 104),Z1859,Z1859⟩,⟨(R u57 Z2946 57),(R (R Z7830 u111 111) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4722,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1074,(R Z5592 u96 96),Z1074,Z1074⟩,⟨(R u121 Z2119 121),(R Z6990 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3449⟩,⟨⟨(R u65 Z415 65),(R Z4904 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5693,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2339,Z7220,Z2339,Z2339⟩,Z3733⟩,⟨⟨Z625,(R (R Z5115 u84 84) u96 96),Z625,Z625⟩,⟨Z1724,(R Z6743 u104 104),Z1724,Z1724⟩,⟨(R u119 Z2658 119),Z7518,(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4484,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z5443,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z6893,Z1902,Z1902⟩,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z285,(R (R Z4762 u76 76) u84 84),Z285,Z285⟩,⟨Z1114,(R Z5613 u96 96),Z1114,Z1114⟩,⟨Z2173,(R Z7051 u116 116),Z2173,Z2173⟩,Z3506⟩,⟨⟨(R u90 Z476 90),Z4962,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1402,Z5745,Z1402,Z1402⟩,⟨Z2412,(R Z7281 u116 116),Z2412,Z2412⟩,Z3782⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5135 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,Z6766,Z1757,Z1757⟩,⟨Z2681,(R Z7616 u116 116),Z2681,Z2681⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5501,Z973,Z973⟩,⟨Z1956,(R Z6915 u116 116),Z1956,Z1956⟩,Z3337⟩,⟨⟨(R u7 Z316 7),(R (R Z4826 u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1195,(R Z5641 u96 96),Z1195,Z1195⟩,⟨Z2230,Z7103,Z2230,Z2230⟩,Z3593⟩,⟨⟨(R Z540 u76 76),Z5010,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1476 95),Z5812,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u121 Z2538 121),Z7333,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3835⟩,⟨⟨Z704,(R Z5181 u84 84),Z704,Z704⟩,⟨Z1797,Z6807,Z1797,Z1797⟩,⟨(R u119 Z2761 119),(R Z7721 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4631,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z5527,Z989,Z989⟩,⟨(R u7 Z1995 7),Z6942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3412⟩,⟨⟨(R u7 Z340 7),(R Z4845 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5664,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u48 48),(R (R Z7170 u111 111) u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3663⟩,⟨⟨Z558,(R Z5064 u84 84),Z558,Z558⟩,⟨(R u64 Z1626 64),Z6716,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2596,Z7462,Z2596,Z2596⟩,Z3955⟩,⟨⟨Z769,(R Z5244 u96 96),Z769,Z769⟩,⟨Z1827,Z6840,Z1827,Z1827⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7799,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4454 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u116 116),(R (R Z6876 u104 104) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7849 u111 111) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5596 u96 96),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6997,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3455⟩,⟨⟨(R u65 Z424 65),(R Z4911 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u31 31),Z5698,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2346 u125 125),Z7241,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3739⟩,⟨⟨Z644,(R (R Z5121 u84 84) u96 96),Z644,Z644⟩,⟨Z1735,Z6749,Z1735,Z1735⟩,⟨Z2669,(R Z7547 u104 104),Z2669,Z2669⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5451,Z938,Z938⟩,⟨Z1919,Z6897,Z1919,Z1919⟩,(R u126 Z3208 126)⟩,⟨⟨Z289,(R (R Z4766 u76 76) u84 84),Z289,Z289⟩,⟨Z1121,(R Z5620 u96 96),Z1121,Z1121⟩,⟨(R Z2183 u122 122),Z7060,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3521⟩,⟨⟨(R u90 Z486 90),(R Z4979 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1412,Z5757,Z1412,Z1412⟩,⟨(R Z2427 u63 63),Z7294,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3787⟩,⟨⟨Z680,(R Z5148 u84 84),Z680,Z680⟩,⟨Z1761,Z6783,Z1761,Z1761⟩,⟨Z2685,Z7639,Z2685,Z2685⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5509 u96 96),Z977,Z977⟩,⟨(R Z1971 u104 104),Z6922,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3353⟩,⟨⟨(R u71 Z320 71),(R (R Z4830 u76 76) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R Z5647 u96 96),Z1207,Z1207⟩,⟨(R (R Z2241 u111 111) u123 123),Z7133,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3613⟩,⟨⟨Z545,Z5021,Z545,Z545⟩,⟨(R Z1498 u125 125),Z5833,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2547 121),Z7370,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R Z5190 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1815,Z6812,Z1815,Z1815⟩,⟨(R u126 Z2803 126),Z7742,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5540,Z1023,Z1023⟩,⟨Z2042,Z6961,Z2042,Z2042⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R Z4859 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1315 90),Z5669,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 Z2274 112),(R Z7186 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3689⟩,⟨⟨Z563,(R Z5071 u84 84),Z563,Z563⟩,⟨(R u1 Z1672 1),Z6724,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7480 u104 104) u111 111),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z783 u48 48),Z5249,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1831,(R Z6846 u116 116),Z1831,Z1831⟩,⟨(R u127 (R u119 Z2868 119) 127),(R Z7808 u104 104),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4462 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R Z5432 u96 96),Z877,Z877⟩,⟨Z1873,Z6884,Z1873,Z1873⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4751 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5603 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7029 u104 104) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),(R Z4918 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1378 95),Z5703,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2382 126),Z7253,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3754⟩,⟨⟨Z650,(R (R Z5125 u84 84) u96 96),Z650,Z650⟩,⟨Z1744,Z6754,Z1744,Z1744⟩,⟨Z2673,Z7582,Z2673,Z2673⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4504,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5469,Z958,Z958⟩,⟨Z1923,Z6903,Z1923,Z1923⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z296,(R Z4775 u76 76),Z296,Z296⟩,⟨Z1126,(R Z5626 u96 96),Z1126,Z1126⟩,⟨Z2189,Z7070,Z2189,Z2189⟩,Z3545⟩,⟨⟨Z500,(R Z4989 u96 96),Z500,Z500⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5777,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z7300,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3803⟩,⟨⟨Z689,(R Z5157 u84 84),Z689,Z689⟩,⟨Z1765,(R Z6791 u116 116),Z1765,Z1765⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7650 u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,(R Z5517 u96 96),Z981,Z981⟩,⟨Z1975,Z6928,Z1975,Z1975⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R (R Z4835 u76 76) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5654,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2246,Z7148,Z2246,Z2246⟩,Z3635⟩,⟨⟨Z550,Z5049,Z550,Z550⟩,⟨(R u126 (R u90 Z1544 90) 126),Z5858,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨Z2556,(R Z7386 u116 116),Z2556,Z2556⟩,Z3861⟩,⟨⟨(R u71 Z733 71),Z5220,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z6816 u116 116),Z1819,Z1819⟩,⟨(R u126 Z2812 126),(R Z7749 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4322⟩⟩,⟨⟨⟨Z161,Z4686,Z161,Z161⟩,⟨Z1044,Z5575,Z1044,Z1044⟩,⟨(R Z2055 u48 48),Z6971,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3433⟩,⟨⟨(R u71 Z365 71),(R Z4871 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1322 90),Z5675,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2285 112),Z7196,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3696⟩,⟨⟨Z569,(R Z5098 u84 84),Z569,Z569⟩,⟨(R u65 Z1695 65),Z6731,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2617,Z7491,Z2617,Z2617⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5255,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1835,Z6859,Z1835,Z1835⟩,⟨Z2897,(R (R Z7815 u111 111) u116 116),Z2897,Z2897⟩,(R Z4424 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4474,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z899 90),(R Z5438 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,Z6888,Z1894,Z1894⟩,(R u57 Z3034 57)⟩,⟨⟨Z267,(R (R Z4756 u76 76) u84 84),Z267,Z267⟩,⟨Z1106,(R Z5608 u96 96),Z1106,Z1106⟩,⟨Z2164,Z7040,Z2164,Z2164⟩,Z3500⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨Z1394,Z5715,Z1394,Z1394⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7270 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3775⟩,⟨⟨Z654,(R Z5130 u84 84),Z654,Z654⟩,⟨Z1752,(R Z6759 u104 104),Z1752,Z1752⟩,⟨Z2677,(R Z7595 u116 116),Z2677,Z2677⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5479,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1931,Z6909,Z1931,Z1931⟩,Z3319⟩,⟨⟨(R u7 Z306 7),(R Z4809 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5630 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7076,Z2207,Z2207⟩,Z3572⟩,⟨⟨Z518,Z4996,Z518,Z518⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5794,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z7325,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809⟩,⟨⟨Z700,(R Z5169 u84 84),Z700,Z700⟩,⟨Z1788,Z6799,Z1788,Z1788⟩,⟨(R u119 Z2749 119),Z7706,(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z5522,Z985,Z985⟩,⟨(R u7 Z1984 7),Z6936,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385⟩,⟨⟨Z334,(R Z4840 u76 76),Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5659,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,(R Z7156 u116 116),Z2256,Z2256⟩,Z3647⟩,⟨⟨Z554,(R (R Z5060 u84 84) u96 96),Z554,Z554⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5869,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7442 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5237 u96 96),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1823,Z6832,Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R (R Z7761 u104 104) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4354⟩⟩,⟨⟨⟨Z166,Z4704,Z166,Z166⟩,⟨Z1067,(R Z5587 u96 96),Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R Z6980 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨Z387,(R Z4892 u76 76),Z387,Z387⟩,⟨(R u90 Z1331 90),Z5682,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7203,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨Z599,(R Z5103 u84 84),Z599,Z599⟩,⟨(R u65 Z1703 65),Z6737,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z7508,Z2637,Z2637⟩,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1844,(R Z6864 u104 104),Z1844,Z1844⟩,⟨(R u57 Z2939 57),(R (R Z7824 u104 104) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4434 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4450 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6872 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R (R Z7834 u104 104) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4724,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1075 u87 87),(R Z5593 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2121 121),Z6993,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3451⟩,⟨⟨(R u65 Z418 65),(R Z4906 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5694,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7225 u116 116),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3735⟩,⟨⟨Z629,(R (R Z5116 u84 84) u96 96),Z629,Z629⟩,⟨Z1726,Z6744,Z1726,Z1726⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7520 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5446,Z924,Z924⟩,⟨Z1903,Z6894,Z1903,Z1903⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z286,(R (R Z4763 u76 76) u84 84),Z286,Z286⟩,⟨Z1115,(R Z5614 u96 96),Z1115,Z1115⟩,⟨Z2175,Z7055,Z2175,Z2175⟩,Z3512⟩,⟨⟨(R u90 Z483 90),Z4964,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1403,Z5748,Z1403,Z1403⟩,⟨(R Z2423 u48 48),(R (R Z7285 u104 104) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3783⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5136 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z6772,Z1758,Z1758⟩,⟨Z2682,(R Z7628 u116 116),Z2682,Z2682⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4535,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5503,Z974,Z974⟩,⟨Z1957,Z6917,Z1957,Z1957⟩,Z3341⟩,⟨⟨(R u7 Z317 7),(R (R Z4827 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5643 u96 96),Z1197,Z1197⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7105 u116 116),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3594⟩,⟨⟨(R Z541 u76 76),Z5012,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1484 95),Z5814,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u121 Z2541 121),Z7346,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837⟩,⟨⟨Z705,(R Z5184 u84 84),Z705,Z705⟩,⟨Z1799,Z6808,Z1799,Z1799⟩,⟨Z2764,(R Z7728 u116 116),Z2764,Z2764⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4636,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z5528,Z990,Z990⟩,⟨(R u71 Z2016 71),Z6955,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3413⟩,⟨⟨(R u7 Z341 7),(R Z4846 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5666,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2269 112),Z7176,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3670⟩,⟨⟨Z560,(R Z5067 u84 84),Z560,Z560⟩,⟨(R (R Z1627 u30 30) u31 31),Z6718,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨Z2605,(R Z7469 u104 104),Z2605,Z2605⟩,(R Z3974 u76 76)⟩,⟨⟨Z770,(R Z5245 u96 96),Z770,Z770⟩,⟨Z1828,Z6841,Z1828,Z1828⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7800 u111 111),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4456 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5418 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6878 u111 111),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4742 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5598 u96 96),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6999 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456⟩,⟨⟨(R u65 Z427 65),(R Z4915 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1372 95),Z5699,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7244,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3750⟩,⟨⟨Z646,(R (R Z5122 u84 84) u96 96),Z646,Z646⟩,⟨Z1740,Z6751,Z1740,Z1740⟩,⟨Z2670,(R Z7562 u116 116),Z2670,Z2670⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5452,Z940,Z940⟩,⟨Z1920,(R Z6898 u111 111),Z1920,Z1920⟩,(R u126 Z3209 126)⟩,⟨⟨Z293,(R (R Z4771 u76 76) u96 96),Z293,Z293⟩,⟨Z1123,(R Z5621 u96 96),Z1123,Z1123⟩,⟨(R Z2185 u122 122),Z7061,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3527⟩,⟨⟨(R Z488 u76 76),(R Z4985 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1413,Z5758,Z1413,Z1413⟩,⟨(R u112 Z2493 112),Z7295,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3789⟩,⟨⟨Z681,(R Z5151 u84 84),Z681,Z681⟩,⟨Z1762,Z6786,Z1762,Z1762⟩,⟨Z2686,(R Z7641 u116 116),Z2686,Z2686⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4554,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R Z5513 u96 96),Z978,Z978⟩,⟨(R Z1972 u104 104),Z6924,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R (R Z4832 u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5648 u96 96),Z1224,Z1224⟩,⟨Z2242,Z7145,Z2242,Z2242⟩,Z3619⟩,⟨⟨Z547,Z5027,Z547,Z547⟩,⟨(R u126 (R u90 Z1533 90) 126),Z5835,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨(R u121 Z2548 121),(R Z7375 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨(R u7 Z716 7),(R Z5209 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1816,(R Z6813 u104 104),Z1816,Z1816⟩,⟨(R u126 Z2806 126),(R Z7743 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4676,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,Z5549,Z1030,Z1030⟩,⟨(R Z2052 u48 48),Z6965,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3427⟩,⟨⟨(R u71 Z361 71),(R Z4863 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),Z5670,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2276,Z7189,Z2276,Z2276⟩,Z3690⟩,⟨⟨Z564,(R (R Z5089 u84 84) u96 96),Z564,Z564⟩,⟨(R u65 Z1689 65),Z6725,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),(R (R Z7481 u104 104) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z3996 u76 76)⟩,⟨⟨(R Z784 u48 48),Z5252,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1832,Z6856,Z1832,Z1832⟩,⟨(R u119 (R Z2874 u87 87) 119),(R (R Z7809 u104 104) u111 111),(R u119 (R Z2874 u87 87) 119),(R u119 (R Z2874 u87 87) 119)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4464 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u26 26),(R Z5433 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1879,Z6885,Z1879,Z1879⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4753 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5604 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7032 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3472⟩,⟨⟨Z436,(R Z4919 u84 84),Z436,Z436⟩,⟨Z1381,Z5705,Z1381,Z1381⟩,⟨(R u126 Z2384 126),(R Z7255 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3756⟩,⟨⟨Z651,(R Z5127 u84 84),Z651,Z651⟩,⟨Z1746,Z6756,Z1746,Z1746⟩,⟨Z2674,Z7584,Z2674,Z2674⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5471,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z297,(R Z4782 u76 76),Z297,Z297⟩,⟨Z1127,(R Z5627 u96 96),Z1127,Z1127⟩,⟨Z2194,Z7072,Z2194,Z2194⟩,Z3547⟩,⟨⟨Z503,Z4991,Z503,Z503⟩,⟨Z1447,Z5781,Z1447,Z1447⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z7301,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3805⟩,⟨⟨Z692,(R Z5162 u84 84),Z692,Z692⟩,⟨Z1773,Z6793,Z1773,Z1773⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7665 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5518 u96 96),Z982,Z982⟩,⟨(R Z1976 u104 104),(R Z6929 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3373⟩,⟨⟨(R u71 Z329 71),(R (R Z4836 u76 76) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5655,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2250,(R Z7153 u104 104),Z2250,Z2250⟩,Z3642⟩,⟨⟨Z551,Z5052,Z551,Z551⟩,⟨(R u126 (R u90 Z1545 90) 126),Z5860,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨Z2560,(R Z7393 u116 116),Z2560,Z2560⟩,Z3862⟩,⟨⟨(R u71 Z736 71),Z5233,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,Z6822,Z1820,Z1820⟩,⟨(R u126 Z2813 126),Z7750,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4330⟩⟩,⟨⟨⟨Z162,Z4688,Z162,Z162⟩,⟨Z1054,Z5579,Z1054,Z1054⟩,⟨Z2083,Z6972,Z2083,Z2083⟩,Z3434⟩,⟨⟨(R u71 Z366 71),(R Z4873 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1325 90),Z5677,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2292 u76 76),Z7198,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3707⟩,⟨⟨Z570,(R Z5099 u84 84),Z570,Z570⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7497,Z2623,Z2623⟩,(R Z4004 u76 76)⟩,⟨⟨Z811,Z5256,Z811,Z811⟩,⟨Z1836,(R Z6860 u111 111),Z1836,Z1836⟩,⟨(R u64 Z2898 64),(R Z7818 u104 104),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z907 90),(R Z5439 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,Z6889,Z1895,Z1895⟩,Z3071⟩,⟨⟨Z268,(R (R Z4758 u76 76) u84 84),Z268,Z268⟩,⟨Z1107,(R Z5609 u96 96),Z1107,Z1107⟩,⟨Z2166,Z7042,Z2166,Z2166⟩,Z3501⟩,⟨⟨(R Z461 u26 26),Z4931,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1399,Z5720,Z1399,Z1399⟩,⟨(R u126 Z2391 126),(R Z7273 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3776⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨Z1753,Z6760,Z1753,Z1753⟩,⟨Z2678,Z7605,Z2678,Z2678⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4518,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u87 87),Z5484,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1937,Z6910,Z1937,Z1937⟩,Z3322⟩,⟨⟨(R u7 Z308 7),(R Z4811 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5638 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,Z7078,Z2217,Z2217⟩,Z3574⟩,⟨⟨Z519,Z4997,Z519,Z519⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5802,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2512 57),Z7326,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨Z701,(R Z5170 u84 84),Z701,Z701⟩,⟨Z1790,Z6800,Z1790,Z1790⟩,⟨Z2755,(R Z7710 u116 116),Z2755,Z2755⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,Z5523,Z986,Z986⟩,⟨(R u7 Z1986 7),Z6938,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386⟩,⟨⟨(R u7 Z336 7),(R Z4841 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5660,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2257,(R Z7158 u104 104),Z2257,Z2257⟩,Z3649⟩,⟨⟨Z555,(R Z5061 u84 84),Z555,Z555⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6713,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7445,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5241 u96 96),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1824,Z6833,Z1824,Z1824⟩,⟨Z2821,(R Z7764 u116 116),Z2821,Z2821⟩,Z4356⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4712,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1070 u87 87),(R Z5588 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2112 121),Z6982,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨(R u1 Z389 1),(R Z4896 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5683,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7204,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z609,(R Z5109 u84 84),Z609,Z609⟩,⟨(R u65 Z1704 65),Z6738,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2651 119),(R Z7510 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5268,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z6865,Z1846,Z1846⟩,⟨(R u57 Z2940 57),(R (R Z7825 u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4438 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4451 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5305,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u104 104),(R Z6874 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7838 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z194,(R (R Z4738 u76 76) u96 96),Z194,Z194⟩,⟨Z1076,(R Z5594 u96 96),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z6995,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3452⟩,⟨⟨(R u65 Z421 65),(R (R Z4908 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5695,Z1341,Z1341⟩,⟨(R (R Z2344 u111 111) u125 125),Z7227,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3737⟩,⟨⟨Z631,(R (R Z5117 u84 84) u96 96),Z631,Z631⟩,⟨Z1729,(R Z6745 u111 111),Z1729,Z1729⟩,⟨Z2667,(R Z7529 u116 116),Z2667,Z2667⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5448,Z926,Z926⟩,⟨Z1905,Z6895,Z1905,Z1905⟩,(R (R (R Z3120 u122 122) u123 123) u128 128)⟩,⟨⟨Z287,(R (R Z4764 u76 76) u84 84),Z287,Z287⟩,⟨Z1116,(R Z5615 u96 96),Z1116,Z1116⟩,⟨Z2177,Z7056,Z2177,Z2177⟩,Z3517⟩,⟨⟨Z484,(R Z4966 u96 96),Z484,Z484⟩,⟨Z1404,Z5750,Z1404,Z1404⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7288 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3784⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5145 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1759,Z6780,Z1759,Z1759⟩,⟨Z2683,Z7633,Z2683,Z2683⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,Z5504,Z975,Z975⟩,⟨Z1968,Z6919,Z1968,Z1968⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R (R Z4828 u76 76) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R Z5644 u96 96),Z1200,Z1200⟩,⟨(R (R Z2238 u111 111) u123 123),Z7107,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3595⟩,⟨⟨(R Z543 u76 76),Z5013,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1485 95),Z5826,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2542 121),(R Z7351 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩,⟨⟨(R u7 Z707 7),(R Z5185 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1813,Z6810,Z1813,Z1813⟩,⟨(R Z2770 u125 125),(R (R Z7730 u111 111) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z5529,Z994,Z994⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6957 u116 116),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3415⟩,⟨⟨(R u7 Z342 7),(R Z4847 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5667,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,Z7181,Z2270,Z2270⟩,Z3675⟩,⟨⟨Z561,(R Z5069 u84 84),Z561,Z561⟩,⟨(R u1 Z1663 1),Z6720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7472 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z3976 u76 76)⟩,⟨⟨Z779,Z5247,Z779,Z779⟩,⟨Z1829,(R Z6843 u104 104),Z1829,Z1829⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7801 u116 116),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4458 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5429,Z859,Z859⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6879 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5600 u96 96),Z1088,Z1088⟩,⟨Z2131,(R Z7017 u104 104),Z2131,Z2131⟩,Z3458⟩,⟨⟨(R u65 Z428 65),(R Z4916 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1373 95),Z5700,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7246 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3752⟩,⟨⟨Z647,(R (R Z5123 u84 84) u96 96),Z647,Z647⟩,⟨Z1741,Z6752,Z1741,Z1741⟩,⟨Z2671,Z7567,Z2671,Z2671⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5460,Z942,Z942⟩,⟨Z1921,(R Z6899 u116 116),Z1921,Z1921⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z294,(R Z4772 u76 76),Z294,Z294⟩,⟨Z1124,(R Z5622 u96 96),Z1124,Z1124⟩,⟨(R Z2187 u122 122),Z7064,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3531⟩,⟨⟨Z493,(R Z4987 u96 96),Z493,Z493⟩,⟨Z1414,Z5759,Z1414,Z1414⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z7297,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3799⟩,⟨⟨Z682,(R Z5154 u84 84),Z682,Z682⟩,⟨Z1763,(R Z6788 u104 104),Z1763,Z1763⟩,⟨Z2689,Z7646,Z2689,Z2689⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R Z5515 u96 96),Z979,Z979⟩,⟨(R Z1973 u104 104),Z6925,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R (R Z4833 u76 76) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5650 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2244,Z7146,Z2244,Z2244⟩,Z3620⟩,⟨⟨Z548,Z5034,Z548,Z548⟩,⟨(R u126 Z1535 126),Z5854,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z7377,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),Z5210,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z6814,Z1817,Z1817⟩,⟨(R u126 Z2807 126),Z7744,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4682,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5557,Z1032,Z1032⟩,⟨Z2053,Z6967,Z2053,Z2053⟩,Z3428⟩,⟨⟨(R u71 Z362 71),(R Z4865 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1317 90),Z5672,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2279 112),Z7192,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3691⟩,⟨⟨Z565,(R Z5090 u84 84),Z565,Z565⟩,⟨(R u65 Z1692 65),(R Z6726 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7486 u111 111) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u112 Z788 112),Z5253,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1833,Z6857,Z1833,Z1833⟩,⟨Z2878,(R (R Z7810 u104 104) u116 116),Z2878,Z2878⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z895 90),(R Z5434 u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,Z6886,Z1885,Z1885⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4754 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5605 u96 96),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7034 u111 111) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3489⟩,⟨⟨Z440,(R Z4924 u96 96),Z440,Z440⟩,⟨(R u95 Z1384 95),Z5708,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7266,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3757⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨Z1750,Z6757,Z1750,Z1750⟩,⟨Z2675,(R Z7586 u116 116),Z2675,Z2675⟩,Z4092⟩⟩,⟨⟨⟨Z35,Z4506,Z35,Z35⟩,⟨(R (R Z966 u84 84) u87 87),Z5476,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1925,Z6906,Z1925,Z1925⟩,Z3317⟩,⟨⟨Z298,(R (R Z4800 u76 76) u96 96),Z298,Z298⟩,⟨Z1128,(R Z5628 u96 96),Z1128,Z1128⟩,⟨Z2196,Z7074,Z2196,Z2196⟩,Z3550⟩,⟨⟨Z514,Z4992,Z514,Z514⟩,⟨Z1464,Z5784,Z1464,Z1464⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z7303,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3806⟩,⟨⟨Z696,(R Z5163 u84 84),Z696,Z696⟩,⟨Z1779,Z6795,Z1779,Z1779⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7668 u104 104),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5519 u96 96),Z983,Z983⟩,⟨Z1977,Z6933,Z1977,Z1977⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R Z4838 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5657,Z1235,Z1235⟩,⟨Z2251,Z7154,Z2251,Z2251⟩,Z3644⟩,⟨⟨Z552,Z5054,Z552,Z552⟩,⟨(R u126 Z1546 126),Z5864,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z7412,Z2576,Z2576⟩,Z3863⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5235 u96 96),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1821,(R Z6827 u116 116),Z1821,Z1821⟩,⟨(R u126 Z2815 126),(R Z7752 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4348⟩⟩,⟨⟨⟨Z163,Z4695,Z163,Z163⟩,⟨Z1056,Z5582,Z1056,Z1056⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3437⟩,⟨⟨(R u71 Z368 71),(R Z4874 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1326 90),Z5678,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2295,(R Z7200 u116 116),Z2295,Z2295⟩,Z3708⟩,⟨⟨Z571,(R Z5100 u84 84),Z571,Z571⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u55 55),(R Z7499 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z6861 u116 116),Z1837,Z1837⟩,⟨(R u119 Z2908 119),(R Z7820 u111 111),(R u119 Z2908 119),(R u119 Z2908 119)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4478,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z908 90),(R Z5440 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,Z6890,Z1897,Z1897⟩,(R u64 Z3088 64)⟩,⟨⟨Z269,(R (R Z4759 u76 76) u84 84),Z269,Z269⟩,⟨Z1108,(R Z5611 u96 96),Z1108,Z1108⟩,⟨Z2169,Z7043,Z2169,Z2169⟩,Z3503⟩,⟨⟨Z462,Z4935,Z462,Z462⟩,⟨Z1400,Z5730,Z1400,Z1400⟩,⟨(R u126 Z2393 126),(R Z7276 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3778⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨Z1754,(R Z6762 u116 116),Z1754,Z1754⟩,⟨Z2679,(R Z7610 u116 116),Z2679,Z2679⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z5486,Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),Z6911,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R (R Z4813 u76 76) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5639 u96 96),Z1182,Z1182⟩,⟨Z2219,(R Z7080 u116 116),Z2219,Z2219⟩,Z3589⟩,⟨⟨Z535,Z4999,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5805,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z7330 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨Z702,(R Z5178 u84 84),Z702,Z702⟩,⟨Z1791,Z6802,Z1791,Z1791⟩,⟨(R u119 Z2757 119),(R Z7713 u104 104),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨Z88,Z4610,Z88,Z88⟩,⟨Z987,Z5524,Z987,Z987⟩,⟨(R u7 Z1990 7),Z6939,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388⟩,⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5661,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,(R (R Z7165 u104 104) u116 116),Z2258,Z2258⟩,Z3651⟩,⟨⟨Z556,(R Z5062 u84 84),Z556,Z556⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z6714,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7449,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3881⟩,⟨⟨Z758,(R Z5242 u96 96),Z758,Z758⟩,⟨Z1825,Z6835,Z1825,Z1825⟩,⟨(R u119 Z2852 119),(R (R Z7766 u111 111) u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4362⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4714,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1072 u87 87),(R Z5589 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2115 121),Z6986,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R u1 Z392 1),(R Z4899 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5684,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7216,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z620,(R Z5112 u84 84),Z620,Z620⟩,⟨Z1712,Z6740,Z1712,Z1712⟩,⟨(R u119 Z2652 119),Z7512,(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z6866 u111 111),Z1848,Z1848⟩,⟨(R u57 Z2941 57),(R Z7827 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4440 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26646 ok26646)
