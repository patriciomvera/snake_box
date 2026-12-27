import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506547) (lf 936849887629803542) (lf 90117)) (node (lf 15235063971) (lf 1008900880973791256) (lf 15235063971) (lf 15235063971)) (node (lf 15772246211) (lf 9150638997438796218412) (lf 15772246211) (lf 15772246211)) (node (lf 1062978719843958954) (lf 9372026969911710318676) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155085) (lf 810742494416699403) (lf 972891881070067792) (lf 1155085)) (node (lf 1044936280432214152) (lf 1080983764853276696) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698586323) (lf 9150593965840568942644) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 9150666053121420951658) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 12886007872) (lf 5570224147) (lf 5570224147)) (node (lf 8855301943827497320592) (lf 125354795368476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853149) (lf 9371999931821271629878) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7305649318299359805448) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1008926169741606923) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953510063) (lf 8633895976193365557292) (lf 12953510063) (lf 12953510063)) (node (lf 57731139018789) (lf 15301640278) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277117) (lf 7969759128750899150860) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597575) (lf 3473791) (lf 972878684917268506) (lf 1597575)) (node (lf 15369281699) (lf 1144013269854748696) (lf 15369281699) (lf 15369281699)) (node (lf 15906513037) (lf 105565196386356) (lf 15906513037) (lf 15906513037)) (node (lf 62129856929839) (lf 1144039658134208598) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253963) (lf 981879282806915083) (lf 253963) (lf 253963)) (node (lf 3288703013) (lf 1144050653250650136) (lf 3288703013) (lf 3288703013)) (node (lf 121510330671253) (lf 9372062981116543303732) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 134702523875376) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122309) (lf 1116998268757737483) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557072917) (lf 1026906483659030556) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862875) (lf 8412670166292385923136) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 8781415865796572561416) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489035404) (lf 1053965465221333003) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 11543429164) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 131956428636256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 7305604288900155785236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 9060401176) (lf 8560262115688654241824) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1053947873035026456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 126455917625396) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 9150621008329054142554) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695879) (lf 864790093830291508) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 7084360458003596869660) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 131953610063926) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 5682263782215928414216) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447000599) (lf 15436177510) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639127) (lf 9371954881531346681884) (lf 12416639127) (lf 12416639127)) (node (lf 1585320401457315920) (lf 8855419045659984740416) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749209) (lf 1080992560946429963) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021443) (lf 9150539918246993887276) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 139654083887216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211615) (lf 999900282278887444) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1237127) (lf 864776899422322716) (lf 7453367404769078444074) (lf 1237127)) (node (lf 15637880999) (lf 1008922871206674456) (lf 15637880999) (lf 15637880999)) (node (lf 1513271052884099088) (lf 1035926877187522612) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1657386792662138928) (lf 9371999954911015813216) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731940489) (lf 1116991671687872523) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 9371765730346996776988) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905995) (lf 1053942375477067830) (lf 52232909905995) (lf 52232909905995)) (node (lf 1121530463204868280) (lf 8559964864919107715080) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 48929945329673) (lf 1080980467862077524) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780468) (lf 810742496698466348) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1013430876934635680) (lf 9371981922920320254016) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244331) (lf 5903651734897633214476) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 85767678558232) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 8412724198492798189612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801099) (lf 8412724220483030745172) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 7969714098252183502870) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 1071957876451164182) (lf 286731)) (node (lf 8338730055520019054755) (lf 1116987273641295896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027415749) (lf 9372062976718496792620) (lf 14027415749) (lf 14027415749)) (node (lf 1941739) (lf 1053962166686400598) (lf 1941739) (lf 1941739))) (node (node (lf 9887652997286160605194) (lf 864785690750451723) (lf 1044953873154637912) (lf 9887652997286160605194)) (node (lf 11745468587) (lf 1053965465221333016) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 8855464075059188760628) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 134702523547656) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 105558888153099) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 136349911810076) (lf 3557187603) (lf 3557187603)) (node (lf 1810645) (lf 12885606464) (lf 1810645) (lf 1810645)) (node (lf 3326211) (lf 6494001586253917896712) (lf 3326211) (lf 3326211))) (node (node (lf 1946378261) (lf 1053962168632688730) (lf 1946378261) (lf 1946378261)) (node (lf 1499295) (lf 105564659515436) (lf 1499295) (lf 1499295)) (node (lf 1603338648727093284) (lf 16643981398) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 85763786211339) (lf 7969741125347505913888) (lf 1335443)) (node (lf 15369347237) (lf 1008906378532012056) (lf 15369347237) (lf 15369347237)) (node (lf 990906280788394124) (lf 8265006135112823734324) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 61030076833839) (lf 1117024657037197398) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 1053936877918584843) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 8043645207327418089526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 1103509466550960216) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 704519) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 1116978477548617756) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612319) (lf 9150539929242110165056) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162383) (lf 7969786148149640167432) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 126455380754476) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 128658162139236) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 828750302298767380) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 125353386082328) (lf 972878685588357156) (lf 10000375941)) (node (lf 15503515811) (lf 14227767320) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 139650057355316) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 9371999951612480929882) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842271574581133446) (lf 954862086109429812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 8043591149838238384156) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 8043735279319965663286) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 7969660047360073564168) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 16643981319) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16577388711) (lf 8855473069064303984668) (lf 16577388711) (lf 16577388711)) (node (lf 123710025212065) (lf 8486511185782886891584) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 8560262102494514708488) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777233) (lf 1144042957273284714) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295802051) (lf 1026915279752052780) (lf 14295802051) (lf 14295802051)) (node (lf 13282196226605860044900) (lf 1026937269984608340) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440993) (lf 8191291198819703324692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 954848888546885643) (lf 8781623050071129653290) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 1080980466318344216) (lf 12416491657) (lf 12416491657)) (node (lf 16175079633) (lf 1144013269855027252) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 9150621013826612281444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715081) (lf 864791188308672523) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 8043645193033766928412) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224209946) (lf 8634058111277509328950) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16376496348) (lf 6493947543058389352456) (lf 16376496348) (lf 16376496348))) (node (node (lf 10330573015638421454856) (lf 119855827861590) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11946770586) (lf 8486313016404165951532) (lf 11946770586) (lf 11946770586)) (node (lf 7181492323) (lf 9372026958916594040896) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7305604284502109274124) (lf 3211569) (lf 3211569))) (node (node (lf 8265006124671624773776) (lf 1035913683047514136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177349128326) (lf 9150593961442522431532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 9371954912317672259668) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506539) (lf 6272631657866327261206) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 8560262110191096102934) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 98961818288152) (lf 55528357404677) (lf 55528357404677)) (node (lf 15906463941) (lf 819754093999734836) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 1026943867054456918) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537279629) (lf 11543863340) (lf 8191291225207982391364) (lf 10537279629)) (node (lf 15771984035) (lf 1080989262411497496) (lf 15771984035) (lf 15771984035)) (node (lf 1531272257522516036) (lf 8855473082258443518004) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 1103500665357533196) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8412670146501176623132) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 126456722931776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1117012563415990362) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019870683611294) (lf 8265006130714777223212) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 9003056068993060733092) (lf 126458467762266) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 8191327223218675843084) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 98965106622488) (lf 999900283084193824) (lf 1089541)) (node (lf 99517413499013) (lf 1144014369366392856) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472298741900) (lf 8855301945472603127860) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 110621361574202983892762670) (lf 8634085152666482901082) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 8264916049926136627228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 47834326425623) (lf 9150449851752004452406) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 5903588682303826657288) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733704834072708) (lf 14630838362) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 8855419025868775440412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9371954918371161129118) (lf 1026926274868330560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326223) (lf 999900281473581064) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 1053967664244621323) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 139649520484396) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 128658296356966) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7969714097152671875092) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 136347495104523) (lf 7969759143044550311974) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 15301640216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8486457135990288580660) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 8486529217773582450784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 98961818288139) (lf 3288473613) (lf 3288473613)) (node (lf 1433767) (lf 8633886960198017777692) (lf 1433767) (lf 1433767)) (node (lf 136904298930389) (lf 8634031089679745056822) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307046488) (lf 6124994647185017716744) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 819742003734659206) (lf 17046683659) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 9371999917527620468764) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709890961617) (lf 9371954901322555981888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260709) (lf 5903624713299868942348) (lf 3260709) (lf 3260709))) (node (node (lf 53330676293657) (lf 1144046255204073483) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 1116987273641639980) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 1117009263874195540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391845) (lf 8781695095570539806740) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 981870486713761803) (lf 7969885249331675054128) (lf 106507)) (node (lf 15637881009) (lf 125351037157400) (lf 15637881009) (lf 15637881009)) (node (lf 1080987069898670224) (lf 8634058110177997701172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 9150666049822886068324) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027071633) (lf 100061329932299) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 8633941003393546321948) (lf 16174686381) (lf 16174686381)) (node (lf 999920078253867210) (lf 8855446061760190873654) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 210015244697694) (lf 828750301493461000) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10404368998033136959498) (lf 125351037157387) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 434221) (lf 9371756731943835041836) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 125358553464916) (lf 15369789603) (lf 15369789603)) (node (lf 3277107) (lf 8559982881516640485388) (lf 3277107) (lf 3277107))) (node (node (lf 2617548835) (lf 1144000075715018776) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8855464070661142249516) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 9150611997831264501844) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375473) (lf 7969741119849947774998) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 7969714100451206758426) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1035926877187244056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832771269) (lf 8633895980591412068404) (lf 14832771269) (lf 14832771269)) (node (lf 1957999) (lf 1144037459110920278) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 94567060389932) (lf 8781623065464292442182) (lf 11610988677)) (node (lf 3288703019) (lf 1117021358502264856) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522401300) (lf 9150639001836842729524) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 1103492969715548186) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1053947875249963072) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 9150539909450900865052) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 139650862661696) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 7305676339897124077576) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 1144034160575987723) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526449) (lf 8855301941074556616748) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616135) (lf 139652607492186) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 828744804740546580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1105944) (lf 8191237162221244547104) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 981890277923356696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 12080300084) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 8634103167064992415834) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 819754091852234763) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 123157516910646) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 6493884492663606050824) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 15301959780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396180759362289702) (lf 8486511165991677591580) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690018385) (lf 1116998268757917760) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7969885227341442498568) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1144039658134208523) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8412670155297269645356) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 131957099724906) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 7453250299084138692628) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 8560262118987189125158) (lf 188423)) (node (lf 15637733541) (lf 16643981336) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092566125297862) (lf 9371900851529957670964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 8634112177562782056544) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1035926879670681652) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 7084369465202851627036) (lf 35737416622125) (lf 35737416622125)) (node (lf 16644776148) (lf 981884780365398070) (lf 16644776148) (lf 16644776148)) (node (lf 1121531563521933528) (lf 7305586267904576503816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143619768329) (lf 1008922871206674443) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 6715425585324827770924) (lf 12953526453) (lf 12953526453)) (node (lf 1013431976714764496) (lf 9150611986836148224064) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 774704900767711256) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 8634058105779951190060) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8634058127770183745620) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 828750302432985110) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155211) (lf 1080949681804935196) (lf 972886383511928902) (lf 1155211)) (node (lf 1044936280432230564) (lf 139646433148952) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6107619411) (lf 8412724202890844700724) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 9371999958209550696550) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1080963975187660854) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 116558702215196) (lf 12953460881) (lf 12953460881)) (node (lf 999919527894007962) (lf 9371972910223507357750) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114718431) (lf 7969714090555602108424) (lf 17114718431) (lf 17114718431))) (node (node (lf 14698143899) (lf 136347495612427) (lf 14698143899) (lf 14698143899)) (node (lf 1581239) (lf 819749695953223724) (lf 1581239) (lf 1581239)) (node (lf 15772442819) (lf 136353669906516) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7969714092754625363980) (lf 3359031) (lf 3359031))) (node (node (lf 3422904355) (lf 11543085080) (lf 3422904355) (lf 3422904355)) (node (lf 13893198019) (lf 8855473077860397006892) (lf 13893198019) (lf 13893198019)) (node (lf 131407411765419) (lf 8855491114249139077204) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 7969759134248457289750) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 972878684648833046) (lf 286725)) (node (lf 11476983971) (lf 1026915279751708696) (lf 11476983971) (lf 11476983971)) (node (lf 15772377291) (lf 9371999926323713490988) (lf 15772377291) (lf 15772377291)) (node (lf 1071985919098699946) (lf 9372062998708729348180) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 999913478834339920) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1117012562409111576) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 9371954894725486215220) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 9372026982006338224234) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 12886040640) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 126454307012636) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 9150666024534118629430) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 7453223270889304653832) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1026940570868416602) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953510047) (lf 8855256905078282829868) (lf 12953510047) (lf 12953510047)) (node (lf 1603338648727339076) (lf 15435874390) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3506559) (lf 1044936278955327514) (lf 1204363)) (node (lf 125905692565667) (lf 12214255640) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832672909) (lf 7822284277342989189172) (lf 14832672909) (lf 14832672909)) (node (lf 69826572574823) (lf 1144040757645852758) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 105565330604086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007221) (lf 1103500667773452336) (lf 2007221) (lf 2007221))) (node (node (lf 83417800140907063963435012) (lf 1116998270033264704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 1035913683047989276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 8486457142587358347328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1080987064931844192) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 119858310889516) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 136354475212896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 7969687075554907602964) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 119852807421963) (lf 8781623044573571514400) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1080969471201902616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 128654940913716) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 9371981937213971415130) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 98966515908636) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 136351656640566) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 5903624711100845686792) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 15704580202) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16577405111) (lf 8634103132980131954716) (lf 16577405111) (lf 16577405111)) (node (lf 1585320401457315872) (lf 9150566950839874437184) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244315) (lf 7969903241739952013320) (lf 3244315) (lf 3244315))) (node (node (lf 53328528793625) (lf 1117021359509012586) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042021381) (lf 9371900847131911159852) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 139654620758136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 7969885233938512265236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 864776894657298443) (lf 7969903260431649685546) (lf 1368199)) (node (lf 12416589989) (lf 1026937269984591896) (lf 12416589989) (lf 12416589989)) (node (lf 15101206735) (lf 1053941275965440052) (lf 15101206735) (lf 15101206735)) (node (lf 1657386792661942320) (lf 9150666047623862812768) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 1116991672963498036) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 105563585773596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 1080963973643943990) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 6051225685288554807304) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233353) (lf 1080980466318344203) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466539) (lf 8043591158634331406380) (lf 1466539) (lf 1466539)) (node (lf 1859683) (lf 9150639008433912496192) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 6272586616372495335436) (lf 3260715) (lf 3260715))) (node (node (lf 864779649745649808) (lf 981870486713761816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736550504854511622) (lf 8486511174787770613804) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 8634085149367948017748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 8191075027137100775446) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 7969885235038023893014) (lf 548875)) (node (lf 1351717) (lf 1144008871808172056) (lf 1351717) (lf 1351717)) (node (lf 14832771275) (lf 7084369478396991160372) (lf 14832771275) (lf 14832771275)) (node (lf 15906726061) (lf 1080983764853276758) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997285959254020) (lf 864785695783780396) (lf 1071975470918910040) (lf 9887652997285959254020)) (node (lf 11611234467) (lf 1080987063388209176) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 9150611980239078457396) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007251) (lf 1103500665089097736) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 981890277923356679) (lf 14161191059) (lf 14161191059)) (node (lf 11289650596080848748562) (lf 139648446742556) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14832803997) (lf 119859653066816) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1053962166686400523) (lf 18143888187405) (lf 18143888187405)) (node (lf 2089143) (lf 7822284272944942678060) (lf 2089143) (lf 2089143)) (node (lf 128108474179749) (lf 17046683734) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 7453376395475658784780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 85771235328024) (lf 891813892027105312) (lf 1597587)) (node (lf 12148056197) (lf 1035927976698888216) (lf 12148056197) (lf 12148056197)) (node (lf 1062963874826322060) (lf 8412580087702768582708) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 69826438324303) (lf 1144046255204073558) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 1053936880133685292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 7822194192156302082076) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 8265006136212335362102) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1103512765488545886) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1106006) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 8265123215508996046876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144037465621479630) (lf 9371900858127027437632) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 1117015862219309152) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 128654404042796) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 131956697071716) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 7305631310497920057364) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 126452897726488) (lf 7969903257133114802212) (lf 11074117765)) (node (lf 12282355879) (lf 704536) (lf 12282355879) (lf 12282355879)) (node (lf 16040730831) (lf 8043735278220454035508) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 9150666044325327929434) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 954862082686615563) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 8264952078723155656732) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 8265096208204882935862) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264484952) (lf 5682272789415183171592) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86871553228934) (lf 16644104312) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 9150620974244193681436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 8634085138372831739968) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 8781623031379431981064) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 1144042956669141003) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 1035922479141011500) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 1035944469373567060) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490145) (lf 8191327227616722354196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188959098322862084) (lf 954848892238331932) (lf 936849889374634032) (lf 1188959098322862084)) (node (lf 15637880997) (lf 1117009263874179096) (lf 15637880997) (lf 15637880997)) (node (lf 15101206673) (lf 8265123228703135580212) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856721) (lf 9371981942711529554020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 8265006121918684200988) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558295504352788506) (lf 8855419040162426601526) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 7305604282303086018568) (lf 2089087) (lf 2089087))) (node (node (lf 10330573015638421438472) (lf 123154362794070) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 532533) (lf 8633886968994110799916) (lf 532533) (lf 532533)) (node (lf 15504023779) (lf 9372062987713613070400) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7674539165976971395084) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453079184) (lf 1053928081825431576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457193447558) (lf 9371954890327439704108) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545428901930) (lf 8486529211176512684116) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244399) (lf 6493992586751244533782) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8781623039076013375510) (lf 1106053)) (node (lf 55528894275589) (lf 981883680853491736) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713357) (lf 8043600170231632674868) (lf 13624713357) (lf 13624713357)) (node (lf 1941733) (lf 1053965465221333078) (lf 1941733) (lf 1941733))) (node (node (lf 11611021453) (lf 954857684640038919) (lf 8191327254005001420868) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 1117018059967332376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522515988) (lf 9150620987438333214772) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 134702523645972) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8486457122796149047324) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 128655746220096) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 8191102041038283653128) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1117012562409111563) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 128657491050586) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 8781623033578455236620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 98965375057944) (lf 1071957877122252832) (lf 872488965)) (node (lf 125906229502117) (lf 12885426200) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 9150449850652492824628) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 8855446081551400173658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 8412490002516081475612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 116560447045686) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 6051162634893771505672) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 14630871130) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 1144037465621381278) (lf 1035933474257289280) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227925) (lf 1071957875511640072) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 1080989262411497483) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 954857684774584364) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 131956831289446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 8191075026037589147668) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 139647037456408) (lf 972878685722574886) (lf 13221798021)) (node (lf 11879637157) (lf 15435874328) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 8634031088580233429044) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 8855464099248444571744) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957261) (lf 981883680853491723) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 8855392018564662329398) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775456473) (lf 6272568599774962565128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143619768341) (lf 116554004594695) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 9150666010240467468316) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 8486529200181396406336) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 7305577262904345001996) (lf 3309861) (lf 3309861))) (node (node (lf 87045020344130017658339344) (lf 1144050653854679160) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 1144008871808516140) (lf 15369543813) (lf 15369543813)) (node (lf 16175145191) (lf 1144030862041071700) (lf 16175145191) (lf 16175145191)) (node (lf 3424613) (lf 5903651740395191353366) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 1026906486007955484) (lf 7969903263730184568880) (lf 221195)) (node (lf 15637815433) (lf 126450683002904) (lf 15637815433) (lf 15637815433)) (node (lf 1728595) (lf 8855419039062914973748) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 9372026978707803340900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202705) (lf 981884783385329718) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 8855301932278463594524) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867162) (lf 9371954895824997842998) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 210015244632158) (lf 7305631303900850290696) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10671595675) (lf 128651921014870) (lf 10671595675) (lf 10671595675)) (node (lf 434205) (lf 7084369473998944649260) (lf 434205) (lf 434205)) (node (lf 15772475619) (lf 126458065109076) (lf 15772475619) (lf 15772475619)) (node (lf 3309875) (lf 8781343810401557757964) (lf 3309875) (lf 3309875))) (node (node (lf 2885984291) (lf 810742494416699416) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9150611975841031946284) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900334283) (lf 9371972926716181774420) (lf 130307900334283) (lf 130307900334283)) (node (lf 3408241) (lf 8560036930209727168534) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 7453250302382673575962) (lf 1597573)) (node (lf 10773348927599370608644) (lf 1053941275965161496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15906513093) (lf 8855256909476329340980) (lf 15906513093) (lf 15906513093)) (node (lf 62129856929895) (lf 1035953265466703958) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11611119757) (lf 94567328825388) (lf 8191327260602071187536) (lf 11611119757)) (node (lf 26941055131661) (lf 1144042956669141016) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 9371999930721760002100) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019663920054450) (lf 1103500666968145956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46731190542357) (lf 1080969471201902603) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 9371900838335818137628) (lf 1466531) (lf 1466531)) (node (lf 69825364451407) (lf 954868679890862144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 7453250292487068925960) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 1035951068658057312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526433) (lf 9150449846254446313516) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616103) (lf 125359358771296) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 7969669061156398088212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1138712) (lf 7969885240535582031904) (lf 2483134469)) (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 119858847760436) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 8855464095949909688410) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 864790088797028359) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 125356540198966) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7305541231908302716936) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087519248516) (lf 15435874311) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1396180759362289686) (lf 8634085118581622439964) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332690018337) (lf 8265123235300205346880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490073) (lf 8191246156226359771144) (lf 3490073) (lf 3490073))) (node (node (lf 1826975) (lf 1053968765970890854) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 8486457131592242069548) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 136355146301546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 7969786154746709934100) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 810733703893778460) (lf 8781623047872106397734) (lf 319495)) (node (lf 12416589991) (lf 17046683672) (lf 12416589991) (lf 12416589991)) (node (lf 1712209) (lf 981883680853770292) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8855473106447699329120) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1053941275965161483) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 100066027552796) (lf 62126769446959) (lf 62126769446959)) (node (lf 16644833497) (lf 1008906378532274230) (lf 16644833497) (lf 16644833497)) (node (lf 1121531563521933496) (lf 7453160220494521352200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 7084360466799689891884) (lf 136902151184565) (lf 136902151184565)) (node (lf 1013431976714764448) (lf 9371972915721065496640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260711) (lf 6272568601973985820684) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 864776894657298456) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 8855419034664868462636) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712081641) (lf 8855419056655101018196) (lf 16712081641) (lf 16712081641)) (node (lf 3424615) (lf 7305631311597431685142) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1269899) (lf 1116978477548142603) (lf 999907981276201030) (lf 1269899)) (node (lf 1044931881714614408) (lf 1008926169741606936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5839151123) (lf 8486511179185817124916) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 9150666050922397696102) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 1116992772206690358) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 10469687324) (lf 16174817457) (lf 16174817457)) (node (lf 15101305051) (lf 9371981917422762115126) (lf 15101305051) (lf 15101305051)) (node (lf 140204243271902) (lf 8191075019440519381000) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14698111123) (lf 136348770959446) (lf 14698111123) (lf 14698111123)) (node (lf 1581231) (lf 8043600165833586163756) (lf 1581231) (lf 1581231)) (node (lf 15772442787) (lf 139652204838996) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7453232280287582666764) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 954857684640038936) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 9150620983040286703660) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469458690250) (lf 9150639019429028773972) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3359091) (lf 828759098526138390) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 999900282413105174) (lf 548869)) (node (lf 12013887651) (lf 1053936877918584856) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 9150666019036560490540) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177963) (lf 1008926169741606998) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 819749699509993516) (lf 1044949475108126800) (lf 9887580933094851559428)) (node (lf 58827026571307) (lf 1144034160575987736) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 8486529193584326639668) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 9372063010803357253738) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 954868683179196480) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 128653330300956) (lf 3691421747) (lf 3691421747)) (node (lf 1843421) (lf 9372026953419035902006) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 8191093033839028895752) (lf 3260675) (lf 3260675))) (node (node (lf 2214830107) (lf 1026940568519524363) (lf 2214830107) (lf 2214830107)) (node (lf 17114341559) (lf 9150404810258172526636) (lf 17114341559) (lf 17114341559)) (node (lf 1603338648727339044) (lf 15704342614) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408193) (lf 828759097855049740) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 1105931) (lf 8781623041275036631066) (lf 1335435)) (node (lf 12148121765) (lf 954863182198259736) (lf 12148121765) (lf 12148121765)) (node (lf 15906414733) (lf 864790090273521716) (lf 15906414733) (lf 15906414733)) (node (lf 69826438324327) (lf 1117021358502264918) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647179) (lf 1026915282369413164) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 6715389547731715719196) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7822284278442500816950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 134704671424600) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 1144019866924613643) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 1053928081825906716) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202833862863) (lf 8634031095177303195712) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 7453277314084833198088) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1080987063388209163) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 123156845821996) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 139653010145376) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 6051252713483388846100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 123154362794008) (lf 8781695102167609573408) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1116998268757737496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 131953475846196) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 8855491117547673960538) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695903) (lf 12080021515) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 7822230220953321111580) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348761) (lf 139650191573046) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388647) (lf 8855464061865049227292) (lf 12282388647) (lf 12282388647)) (node (lf 1585320401054597152) (lf 9371927879724791709760) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277083) (lf 8191264170624869285896) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 1117021358502264843) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459212463387459588) (lf 981879282807259180) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 981901273039814740) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375457) (lf 8191246162823429537812) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 864776899690758172) (lf 8560199070791429079082) (lf 1630343)) (node (lf 11879620745) (lf 1035944469373550616) (lf 11879620745) (lf 11879620745)) (node (lf 16174948559) (lf 1080962874132316212) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792259289136) (lf 9372026976508780085344) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879456909) (lf 1144013269854748683) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 7822284264148849655836) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275530) (lf 1116992771199778870) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 6125012661583527231496) (lf 2007261) (lf 2007261))) (node (node (lf 10330573015638421454868) (lf 1117009263874179083) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1466523) (lf 8264952087519248678956) (lf 1466523) (lf 1466523)) (node (lf 6913040483) (lf 9371999937318829768768) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6493947545257412608012) (lf 3309867) (lf 3309867))) (node (node (lf 1008894837821505680) (lf 1008892084880637976) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 8634085127377715462188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 8855446078252865290324) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 8560009908611962896406) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 7969930271034297679894) (lf 286739)) (node (lf 55528357404707) (lf 864790088797028376) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027415693) (lf 100067638165556) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 1117012562409111638) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 11543830572) (lf 1071978769453793374) (lf 9731940485)) (node (lf 15772000427) (lf 1144037459110920216) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 9371972909123995729972) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 1103466580496564236) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 981890280943468608) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8043735265026314502172) (lf 12282405043) (lf 12282405043)) (node (lf 1810589) (lf 123158187999296) (lf 1810589) (lf 1810589)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 2214830101) (lf 1080983766396960858) (lf 2214830101) (lf 2214830101)) (node (lf 2089135) (lf 864785692227010604) (lf 2089135) (lf 2089135)) (node (lf 9003074085041039229124) (lf 123159932829786) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 7969903243938975268876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 94567060045848) (lf 936849888300892192) (lf 1597603)) (node (lf 15369412773) (lf 1080963973643681816) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472298791052) (lf 8486367063997741006900) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826438324271) (lf 1144050653250650198) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187979) (lf 1080958476085461003) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 774704903586414620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 8412580088802280210486) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 5534653800828964536328) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 704523) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 8412697168098940895260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008928926708908190) (lf 981890277923536960) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 1144037459715145824) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 131952938975276) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 136354743648356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 7453205263087864905748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 131950455947288) (lf 8781623046772594769956) (lf 13221601413)) (node (lf 15503581351) (lf 14630469656) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 8265096207105371308084) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 9372026973210245202010) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957193) (lf 954862086377865268) (lf 1140957193) (lf 1140957193)) (node (lf 1433771) (lf 8412526031313100505116) (lf 1433771) (lf 1433771)) (node (lf 66526426865689) (lf 8412670160794827784246) (lf 66526426865689) (lf 66526426865689)) (node (lf 206716307161192) (lf 5903633718300100444168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100065692762246) (lf 16644137080) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288719541) (lf 8855491083462813499420) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025179297) (lf 8855446067257749012544) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 8781695088973470040072) (lf 3195173) (lf 3195173))) (node (node (lf 35736342700049) (lf 1117024658043895920) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 1053936877918928940) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 1053958868151484500) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8560262109091584475156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 85770967367708) (lf 972878686393663536) (lf 79174032212100)) (node (lf 15637717129) (lf 1144030862041055256) (lf 15637717129) (lf 15637717129)) (node (lf 16174948497) (lf 8412697181293080428596) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 9150639028225121796196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 8412580074508629049372) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 9150566945342316298294) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1720444884563640414) (lf 7453178234893030866952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 123151745466379) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 8855247897879028072492) (lf 532525) (lf 532525)) (node (lf 15772459235) (lf 14227783764) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7969687071156861091852) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453062800) (lf 1080949679992307736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126457663250566) (lf 8486529189186280128556) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630361895557480490) (lf 8634103163766457532500) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 828752501456273430) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781695096670051434518) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1008905279020367896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832722061) (lf 8264961099116549947444) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 1080987063388209238) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 954857688062918700) (lf 7969930297422576746566) (lf 95118293049477)) (node (lf 1417261) (lf 1144039658134208536) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 9371981916323250487348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 134702523662358) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 8634031075386093895708) (lf 1499315) (lf 1499315)) (node (lf 69825498701911) (lf 131954281152576) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 8781397851398063046664) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 1117012563684425818) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362477601) (lf 8486367059599694495788) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041038983332) (lf 131956025983066) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260743) (lf 5682272796012252938260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 100064618266648) (lf 7674728328156437577760) (lf 1409359877)) (node (lf 125905692565637) (lf 954868679756480536) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 9371810779537410097204) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 9150593986731289870426) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695889) (lf 1144008871808172043) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 8486276978811053899804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 12214517814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6124949611188743929864) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087519248530) (lf 15033491552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 9371927859933582409756) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144036915530023070) (lf 1053947873035206720) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211543) (lf 7305793433487435923464) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 1117018059967332363) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 8043735273822407524396) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 136354877866086) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 7969732111551181389844) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 774704906874748956) (lf 999900283486847014) (lf 1105927)) (node (lf 12416508069) (lf 15704342552) (lf 12416508069) (lf 12416508069)) (node (lf 16040714439) (lf 8855392017465150701620) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 9150612004428334268512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731785) (lf 1008905279020367883) (lf 2214731785) (lf 2214731785)) (node (lf 1958063) (lf 9150395794262824747036) (lf 1958063) (lf 1958063)) (node (lf 15034163412) (lf 9150539923744552026166) (lf 15034163412) (lf 15034163412)) (node (lf 136905775325369) (lf 6493929528659879837704) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 116557292945492) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 9372026939125384740892) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890896033) (lf 8634103152771341254720) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407))) (node (node (lf 87046200935750735069642768) (lf 1144050653250650123) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 8265123224305089069100) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 8265123246295321624660) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 6125039690877872898070) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 1053928081825431563) (lf 8191327243009885143088) (lf 352267)) (node (lf 15637880969) (lf 131948912230424) (lf 15637880969) (lf 15637880969)) (node (lf 5839167571) (lf 9150566944242804670516) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 9372063007504822370404) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7674638256168252833928) (lf 1008906378532012043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 9150449837458353291292) (lf 132504104607917) (lf 132504104607917)) (node (lf 999920078253801626) (lf 8634103147273783115830) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17114783983) (lf 7453205256490795139080) (lf 17114783983) (lf 17114783983))) (node (node (lf 10537361555) (lf 131948912230411) (lf 10537361555) (lf 10537361555)) (node (lf 368669) (lf 100067101294636) (lf 368669) (lf 368669)) (node (lf 15504007363) (lf 128657088397396) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7305631306099873546252) (lf 3391797) (lf 3391797))) (node (node (lf 3422855203) (lf 819749693805658136) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 9371972904725949218860) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307900334251) (lf 8634112170965712289876) (lf 130307900334251) (lf 130307900334251)) (node (lf 3441009) (lf 6494019608349008805910) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 7969759136447480545306) (lf 1204359)) (node (lf 11611185315) (lf 1080962874132037656) (lf 11611185315) (lf 11611185315)) (node (lf 14027366541) (lf 9150404814656219037748) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574827) (lf 1053967664244621398) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6346382602072256233604) (lf 981879282806915079) (lf 8781650096957661364312) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 1117024657037197336) (lf 3020251173) (lf 3020251173)) (node (lf 121510599237781) (lf 9150666023434607001652) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040053) (lf 134702523793446) (lf 2040053) (lf 2040053))) (node (node (lf 46732801155093) (lf 1116998268757737479) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 981870486714236956) (lf 1466515) (lf 1466515)) (node (lf 105785658223678075989245982) (lf 8043735284817523802176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293449) (lf 7969759126551875895304) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084556) (lf 1035951068926492768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953460897) (lf 9371810775139363586092) (lf 12953460897) (lf 12953460897)) (node (lf 57731273252903) (lf 126458870415456) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 8191029990041315360788) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 116557292929048) (lf 7969930276531855818784) (lf 4630683653)) (node (lf 56628540137507) (lf 1026926274868150296) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 123157382692916) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 9150612001129799385178) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302663) (lf 864790093561856052) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9371720694350722990108) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 126456051843126) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7453115184498247565320) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 15436144742) (lf 30238247673875) (lf 30238247673875)) (node (lf 1396180759362191382) (lf 8855446047466539712540) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332689952801) (lf 8412697187890150195264) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522841) (lf 8560181037701221892104) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 1117019160485757030) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8634031084182186917932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 139653681234026) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 891813891221798932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 810733698323546123) (lf 7969786166841337839658) (lf 581639)) (node (lf 15637815463) (lf 116554004594712) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192783) (lf 1008905279020646452) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 9371981940512506298464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1080962874132037639) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 7822239228152575868956) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 1026920777310191670) (lf 136354476007636) (lf 136354476007636)) (node (lf 1121531563521802424) (lf 7969669054559328321544) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346057) (lf 1053958870097805396) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 98967589650476) (lf 16711622837) (lf 16711622837)) (node (lf 1013431976714698912) (lf 8855473088855513284672) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309863) (lf 6493929530858903093260) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 10469212184) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 9150566939844758159404) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465828) (lf 9150566961834990714964) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457383) (lf 7453205264187376533526) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1400971) (lf 1144000075715018763) (lf 1071965575314260038) (lf 1400971)) (node (lf 1044936279761125512) (lf 1026940568519524376) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6107586627) (lf 8634085131775761973300) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 9372026979807314968678) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1116992771199516683) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 119857237147676) (lf 16174686353) (lf 16174686353)) (node (lf 14832853205) (lf 8855491097756464660534) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 6272631650169745866760) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 139647037456470) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581215) (lf 8264961094718503436332) (lf 1581215) (lf 1581215)) (node (lf 8634112179769926238370) (lf 14630469718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 828755799320117260) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 94563771711512) (lf 11476967587) (lf 11476967587)) (node (lf 15772278987) (lf 9371981911925203976236) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458690218) (lf 9371999948313946046548) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3391859) (lf 7969786155846221561878) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 1044936278686892054) (lf 155659)) (node (lf 15235113123) (lf 1080958476085461016) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 9372026947921477763116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 1026940568519524438) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887652990688889487364) (lf 864785695515344940) (lf 999917876880851032) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 1035951066443415576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 8634103146174271488052) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 9372063014101892137072) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 105562176667712) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 131951865233436) (lf 3557187619) (lf 3557187619)) (node (lf 15101304989) (lf 116561118134336) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1035947770123173978) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499311) (lf 9371765739143089799212) (lf 1499311) (lf 1499311)) (node (lf 1603336999258325028) (lf 16107044950) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 936849886958714892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 85770966892568) (lf 828753601639006240) (lf 1597579)) (node (lf 11611185285) (lf 100061329932312) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472298791108) (lf 8043645206227906461748) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 61030076833871) (lf 1144042956669141078) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385031) (lf 1035922481624170540) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 7084324429206577840156) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 864791189785149494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 134705745166440) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1080949679992782876) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612367) (lf 8855392024062220468288) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293453) (lf 7674638242969750470664) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 125355869110316) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 126459138850916) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 6125039689778361270292) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 123151744958475) (lf 7969759141945038684196) (lf 13221568645)) (node (lf 11745419427) (lf 1144019866924613656) (lf 11745419427) (lf 11745419427)) (node (lf 14027448519) (lf 136351522422836) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485263) (lf 9150639022727563657306) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695919) (lf 12080734260) (lf 1695919) (lf 1695919)) (node (lf 1450159) (lf 810733700605444124) (lf 1450159) (lf 1450159)) (node (lf 66526426882073) (lf 954863182332723254) (lf 66526426882073) (lf 66526426882073)) (node (lf 1144050661371723958) (lf 7305577260705321746440) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 84023517546408279781031942) (lf 16107266160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282290327) (lf 9371972895929856196636) (lf 12282290327) (lf 12282290327)) (node (lf 123710025212113) (lf 8412724209487914467392) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293467) (lf 8191327221019652587528) (lf 3293467) (lf 3293467))) (node (node (lf 53328528777241) (lf 1117021359777448042) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459221259480481796) (lf 1008900880974135340) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 1008922871206690900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 7969930269934786052116) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 10470088732) (lf 7969930282029413957674) (lf 1122313)) (node (lf 15637815461) (lf 1053958868151468056) (lf 15637815461) (lf 15637815461)) (node (lf 132506252353743) (lf 1116991671688151092) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 9372063005305799114848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 864776896133988380) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 8412697182392592056374) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 6272586614173472079880) (lf 1941725) (lf 1941725))) (node (node (lf 10330573011789929414664) (lf 1144030862041055243) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1400987) (lf 8412526040109193527340) (lf 1400987) (lf 1400987)) (node (lf 7181475939) (lf 9150666030031676768320) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7231817308207136849932) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880453079196) (lf 1026906483658555416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 113263053914246) (lf 8855446056262632734764) (lf 113263053914246) (lf 113263053914246)) (node (lf 1630363545429098570) (lf 9150593983432754987092) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 8781370837496880168982) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 8191327228716233981974) (lf 548899)) (node (lf 55528894341157) (lf 12080021528) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832722117) (lf 7822239241346715402292) (lf 14832722117) (lf 14832722117)) (node (lf 1974509) (lf 1144034160575987798) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 11543085067) (lf 1071984267011932264) (lf 95118293082253)) (node (lf 11745452195) (lf 1035953265466703896) (lf 11745452195) (lf 11745452195)) (node (lf 48933972254741) (lf 8634112153373526245428) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 134702523580428) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 8265096193911231774748) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 125357211287616) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 1080983764853276683) (lf 88521223397525) (lf 88521223397525)) (node (lf 2089119) (lf 8043645201829859950636) (lf 2089119) (lf 2089119)) (node (lf 9003074085041039229092) (lf 125358956118106) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 8560199054298754662412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481304) (lf 972878685319921696) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1116992771199516696) (lf 15369281669) (lf 15369281669)) (node (lf 1062970471896088716) (lf 8633941016587685855284) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 110620845065368920025317422) (lf 8412724223781565628506) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 8043555121041219354652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 8633941017687197483062) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 5682227753418909384712) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 1138774) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 8634058096983858167836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1144037465621479582) (lf 1008911876090413120) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293455) (lf 972878683709308936) (lf 3293455) (lf 3293455))) (node (node (lf 1319071) (lf 1144037459110920203) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 139653278580836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 7674566191972782178324) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 136348502523928) (lf 8781695104366632828964) (lf 11074183301)) (node (lf 15503646887) (lf 15033171992) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 8412670159695316156468) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 9372063002007264231514) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731789) (lf 98965106901044) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 8486313007608072929308) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 8486457137089800208438) (lf 66526963769369) (lf 66526963769369)) (node (lf 206716307161176) (lf 6051207670890045292552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100066162565254) (lf 17046757502) (lf 100066162565254) (lf 100066162565254)) (node (lf 12416639157) (lf 9150638988642703196188) (lf 12416639157) (lf 12416639157)) (node (lf 123710025113761) (lf 9150593972437638709312) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 5682263784414951669772) (lf 3227941) (lf 3227941))) (node (node (lf 53328528744465) (lf 1117024657037197323) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369674949) (lf 1080958476085805100) (lf 15369674949) (lf 15369674949)) (node (lf 15638257893) (lf 1080980466318360660) (lf 15638257893) (lf 15638257893)) (node (lf 3375461) (lf 8781623037976501747732) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 85767678558219) (lf 1044936280431722544) (lf 1138699)) (node (lf 12416589961) (lf 119852807929880) (lf 12416589961) (lf 12416589961)) (node (lf 132506252353681) (lf 8486484157588052852788) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 9371999957110039068772) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879587985) (lf 100064618528822) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 8486367050803601473564) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 9371927874227233570870) (lf 122610245001371) (lf 122610245001371)) (node (lf 210015244697710) (lf 6493974564656153624584) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10404098780955983101962) (lf 125353386082390) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532509) (lf 9150395803058917769260) (lf 532509) (lf 532509)) (node (lf 15369789635) (lf 123159530176596) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 8191048000041778364428) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 1116978477548142616) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 8634103141776224976940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164155175485482) (lf 8855464092651374805076) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342703) (lf 7969732112650693017622) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 7305631313796454940698) (lf 1204357)) (node (lf 10773348927599370608674) (lf 1026919677798285336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15906463885) (lf 8412535051706494795828) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 1117015860944044118) (lf 1941677) (lf 1941677))) (node (node (lf 10537246853) (lf 954857684640038923) (lf 8560262136579375169606) (lf 10537246853)) (node (lf 26941055131685) (lf 1117019159478976536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 8855491096656953032756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 134702523695130) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1053947873035026443) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 8855392004271011168284) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701903) (lf 136352327729216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 6494019600652427411464) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 1144034161180262490) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 8633941012189639344172) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 136354072559706) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 5903633724897170210836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 105562176487448) (lf 7969876233336327274528) (lf 2483101701)) (node (lf 125906229436549) (lf 105558888153112) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 116560312827956) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 9371954915616207143002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302667) (lf 819754097288069172) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8633850931400998748188) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 119858981978166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 6272523563778688778248) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087049461892) (lf 15301927012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396146124410372118) (lf 8412724189696705167388) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1843297) (lf 1080969471202082880) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7453376393276635529224) (lf 3227927) (lf 3227927))) (node (node (lf 1302679) (lf 1117018061242564708) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 139653412798566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 7969741118750436147220) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 7969930279830390702118) (lf 73735)) (node (lf 11208532105) (lf 16107044888) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 9150539922645040398388) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 9371972933313251541088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 9371756723147742019612) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 9371900852629469298742) (lf 136354476007636) (lf 136354476007636)) (node (lf 136904835801273) (lf 828744803935240200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945346069) (lf 116554004594699) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 9372062967922403770396) (lf 16711622839) (lf 16711622839)) (node (lf 123709622460577) (lf 8855464081656258527296) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7969660049559096819724) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 1144050654123114616) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276495052932) (lf 8412697176895033917484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 8412697198885266473044) (lf 16175145189) (lf 16175145189)) (node (lf 3506533) (lf 6493974572352735019030) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 1080949679992307723) (lf 8781623053369664536624) (lf 614411)) (node (lf 828759099600830600) (lf 136347495612440) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 9371927873127721943092) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 9150639029324633423974) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675923) (lf 1026920777309929483) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 9371810766343270563868) (lf 132503030833297) (lf 132503030833297)) (node (lf 990912328639266970) (lf 9150611981338590085174) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17114783967) (lf 7674566185375712411656) (lf 17114783967) (lf 17114783967))) (node (node (lf 14698127515) (lf 136348502523990) (lf 14698127515) (lf 14698127515)) (node (lf 1423172670111186972) (lf 7822239236948668891180) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 15504007331) (lf 131955623329876) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 7453205258689818394636) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 864785690750451736) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 8634112148975479734316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130307900137643) (lf 8855473099850629562452) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457393) (lf 7453250300183650320406) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 7969786158045244817434) (lf 1335431)) (node (lf 12148056227) (lf 1116991671687872536) (lf 12148056227) (lf 12148056227)) (node (lf 14832771213) (lf 9371765743541136310324) (lf 14832771213) (lf 14832771213)) (node (lf 62129856929871) (lf 1080989262411497558) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 139275) (lf 981879285827190828) (lf 8781695132953935151192) (lf 139275)) (node (lf 24741897609229) (lf 1144046255204073496) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 9372026952319524274228) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 1103500667102363686) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 1116998269764829248) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1008892084881113116) (lf 1482805) (lf 1482805)) (node (lf 123710025195727) (lf 8265096213702441074752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 8191120055436793167880) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 1053965467167572064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 116559775957036) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 128657893703776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 5903651739295679725588) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 116557561364504) (lf 8191327234213792120864) (lf 4630814725)) (node (lf 56628540203047) (lf 1035933474257109016) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 125356405981236) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 9371972930014716657754) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433735) (lf 864790088797028363) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 6715425576528734748700) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 128655075131446) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 7674476113383164837896) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238650343447) (lf 15435874315) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639143) (lf 9150593952646429409308) (lf 12416639143) (lf 12416639143)) (node (lf 53332287299617) (lf 8634058116775067467840) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162395) (lf 8781541966586139164680) (lf 3162395) (lf 3162395))) (node (node (lf 53328528793629) (lf 1117019160754192486) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 136355548954736) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 972878684514615316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 810733704162213916) (lf 972878685991010346) (lf 1122439)) (node (lf 12416508041) (lf 981901273039798296) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192721) (lf 1026919677798563892) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138960) (lf 9150639026026098540640) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436219409) (lf 1080962874132037643) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 8855256896282189807644) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 1035927976699150390) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 8191029983444245594120) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143619751945) (lf 1053958868151468043) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 7822230229749414133804) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976446263456) (lf 9150620994035402981440) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195179) (lf 7969669056758351577100) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 954848888546885656) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512300269574) (lf 9371927868729675431980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 9371927890719907987540) (lf 1925227) (lf 1925227)) (node (lf 3228009) (lf 7674566193072293806102) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1663115) (lf 810742499986800684) (lf 972888582535184458) (lf 1663115)) (node (lf 1044936280432230536) (lf 1053962166686400536) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6107586579) (lf 8855446060660679245876) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 9372063008604333998182) (lf 811091) (lf 811091))) (node (node (lf 3422740499) (lf 1144014369970962486) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607889) (lf 123155772080156) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810651) (lf 9150639002936354357302) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 6493992579054663139336) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 139646433148939) (lf 1286173) (lf 1286173)) (node (lf 2089153) (lf 8412535047308448284716) (lf 2089153) (lf 2089153)) (node (lf 1876069) (lf 15033172054) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7453250294686092181516) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 981879282806915096) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 8855491092258906521644) (lf 14698504387) (lf 14698504387)) (node (lf 1071986469458493610) (lf 9150666041026793046100) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424627) (lf 8560081966206000955414) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p32463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3640587d28e07200c381478990061f7a3a7c8030e9d1cce40187328157204c05546fd90261bf23c3c7890f0d1cf63c4873c8f971f343e547bf8f9a1efa3dac7cd0f691eae3e687aa8fb31fe43f347d58ff21f723e1c7f90fa91dc640d87708f17206c3f0478390361f623c0c7830fdd1c263e187088ea71f0c3a943778fda0dda185c7ed06151c0640a87008ee720543c5474d902a1d32342c8010d091dc63fd868486ef1e041bb430b8ee20c2a384c7730615004638480108e0b1c1400847038e060042380c70100211bf637e8010859701f416550dd8d3a4372864c0652191163e34f858e865f1a8c197425180c60942149c07d05251b6634e86d8894b1a84252415180c2054204ec0790139052e030814a8b1b1a7c2c645958d3e16522c8c69f0b21164e34f859289531a8425444a38d42128a253c6a1094d0cb6351832c86631a8c198432b8d460caa36dc69d0db51b7e34e86de8dbb1a7436e411380f6044a0bec07b02f90fae03283ea87db01941f6510f8d7a443a875c6a321d5439e1d990e6a14b011c86d474980c642920e9c74903a505260d68061029146662bc802ea2a704140a6c06102993eb60d6814f80c2053a7aac617055d1d7e3af818303023d523afcf77030e3eb2036d1530ebd0106020805f00d9465e2a986e8a32b06c42a681e487df01941f7519381e211c28c8c7950a65463e30582b0a31b14545e2473f8e42204c39f414381ee054c0a1518b820e00ba865c047219546261678656a30f114c2de424380b6090a398c0f308920322043c731010d1e4617480c88f1f1e3c38b47418e821e423cdc8150f350bde17b80c8880f01fc2035141a282101a3cfc79f08c1450601080c88e5311b406440ab8e5202aa40bd14104851ff640b87fd0d09461638d876a8e871cdc3a15149802202ac8a487008ecb1f0c3b2478d90061e323ccc7830f311cc639880aa8e571cac0555183859219ba8c0c47922ff1444273428780ea0a1a8aec7650f861c9a154c07901ca0aa48ae517da2f6286c629811b15a145ee8bd8119023a2c528bdca67023e27aa8bcc477099a44ca388c7110f5545de87b8542a2eb1a9c3665173903a1ee640b87b89013202c404472f8e5e02aa8b8c7b50f9a208a3d2c8170f4945be2e98676a2db1ac428a86f0a2d7170c861514f873e2066071914e8e17206c40c912a81c30384385513d816202dc89e475990061d628b4c7490e37200c38d516781e2155c0f55165875a10c2391c8150e451d9e3b382e2a2c742d43e751458d0a45143e7515d809602723cbc757102a1d7a3aec1df073d1d5602d915c8e631ca440987208e1701e4020809c8e0f18745fc46ff8f3202ac3858730800b1d543ae86ff0e0e1c5c3cb80048e5b1cb40554005800a01aa8b0c0ab07c21cb43c9c8030f25457e3ae87c30f2d45760fb8242a2b70e9c25983e4a2b30324011814aa2af010c86d515581060b843919153902a1da28a8c44501911cde40187368edb1c1c3b64005800a0f828a7c079032e44f23a2c7ed0e89451e8a38754a29b204c3aa4741902a1d028a5c44f0a691e3e409878ea29320543954149820a05228a3c8130e2d451640d87faa1cb01fc8725143903a1f8e40b87e2a2831d7405587070e5d1d9e055876710261ca289fc267073d44f6024809ca277127c09b47f790421984387c70f0fed01b6070806ca2731a9c3779137a16e1b2a89ac45b084d42ee11690ec8eff1a9c85d47138e261dfa881c50d220544ce24991318f561b3c388c711101d1c5638a8818a25f071c2a1512d812210c2895c6a70de144a64038775902e1dd2893c6a3224d1c5638a88050d9d449e186832ca24b1afc34e83550db9443e34e910ea2471a9c36751218a8611d43e4911f8f4e124a88ec6b30de11de640d8778a2371e9440b87c6a2331324367511789fe1ba288ac14106751ffe3ff86848f4f202c3d351138282059239dc7110e751ede40d87b6a2231edc40d8804a21f174436c510d83be1582386c70d0efa0cea885c6850f76202c3ff51098f461ebe40d87ae85ff0bfc17580c8a20f199c37451058a1a02440ee819ca207076c048819ca2031ae426290ff828212da87ec68921890b2e1658292a1f7182427f8403084d43e62a090f79012202c3e450f58d660ce2879c475092143c61b4807d03fa0b3414950ef80fe11341d98406a1db1a8c1ac832a8f2b02d406281e487cf01941f347398f2a1fb439c50eb861e0caa874c0bb018200ba0ffc1ff04021a6a873c065089a0f9a872c44f080d438e33786770592438622b80c8a1bf042c2454fc58a0a10b27cecfcb1f3a12bc7e250dd8d7a1b7a86dc0e921b3017c03650d7820a04ca0f6c5050861079e0f680b103cd435630b86e88dc31a7437050d38d3a1aec36e50d18d761b042ee50cf8aaa1ba22a3c5470dd143362248471016214c2297c6a3045a1652223c44707d301941d583e88a5714bc062852aa197017c076806ca193111c1f350c78d5a133c36750c58a1a1ba2861c6cd0b0a430640387d1902e1f4285fc5050dd142f635385b90b7a16fc30c90bb8d9a42e637790b7900a42d640d8818a1671aac26386ce8227044c0be50b18d5a1b3a857cd2706da2efa856c36f06ea2e62855caf306da2ae2854c483090a00ba853c2dd0cc9429610182cb04a1428e288847909c9428668484c31a19) (ReplayFast.packedGroup 6 0x124a435c07f00f613f497a483f90d62334419811f107d233608d8119119921ae415885f023a21aa97cc6b922294bde23a84c109251ffe03c8023002a01ec3ff8198a5eb120427b52f38a1e139a2d2c5a50d354bc630882b08f1f10e43c751b980fe01f48dc52ef8ace171c2c252ed844a0aca975c6ad25d51c36386881e8e271c4c19d52eb86761b3c389c71310214ba628984e6a5cf01e403d86e7033a05240cf52e58a26187484652e38fb6207a970c6350ce53de60c38f78840b0814103869aa5bf1a6c1038368a5bb428c261851121271ee43e385429d6301d415b872e8dfb016c0f886fc87c7167c1f140db81a2036c758503983e2085281bd0370a7214fc81c5037a12614f481b52db8d5e1bba96cc1af01914b5e28284110dd14b5607792d383620322968c45507d94b3e1b68d54a59b171c6d952cb9aa64b261b68bec9ac30db46b052c797ea0db46ad52c59ad20db460352c38b8a170c6d552c19abe0db45fd52bf8c4636fa95ecd6725770db4602470b8e16201284bd09f20b2167c84b52b998024ade1b68d62a56b11dc27352b39a2e0db45d752b186da2e9a957c5c70b124ab686086cca5573024954c36d1ad54a9e94e8d42a54b2f04951c36d1a51161e2b38586a5434a34064807b06d14a7e692836d17794a761b68bdca53747b42f452998cc24a5e387880ca52b201c3d28492867b45cc2734337866e19f419e40f981fa05bc07c815d1f75457614d915c81f303e494a474382aa1d0a94ac15502dd4a4e0278136a2bb020c8ae8286a36f06948db529191164a3e1b58882a51b01f416680c8a5171c0438c474381ee061c0b7c1a502de1d0c0a2528980a600ba943c5750d8a1a6a942c2f30c2e4a0e04982b080db0adc170806d050d4a063098592889b06cc0868150876711341d9527f8d7e0d4436e527d8f7e208c3de87d90c3a179c93dc6790dd9146e28d862b0dd949e6286809b034149ce939839ea4ef42d437652758a0a156a939c7310ac1448625e9120a4e315942c2526f88ea12f4249526da27e1b823c1c7830f9d499623a9264a4d712f4934c51522da499e2a187cb1045499625e916d09261e9c40f526385da0e7a930c35d0659497e1af86e0a4bb089419551e18a16478292dc5030dd1496628184a282771a9c8bc41358276005c09a52578c3a1bba92ac6950b19494e1668390a4a31204251524f8d3a46d21f7c6050dd10ece1d983eea49b1a7486a524b8b0649263e687e4a48f183433b52458d2e164a921c5130a85490627e8481094948fe1878368a47b1e943e885830cfe1242276c51909d948ee23a87a5092148e634f86e8a46f08cc1975235861e0cba919c2fb0ce148c61168330a45f1f642f6522d8a1e44aa915c3cf0b2548a635190bea44f1a8c3745225851a0da2911c50f09e5488625f9132a43f18742f5521d8ada17ea90dc68d0dd1486627f840309e148562809214a42f1f1c2a0521582ee13ca909c571005d13a628984e8a42301cc03b91df08ee447e88f87baa41f182c374520d85f60e7a905c8070d9d482609584a6a40f15c42b7802ea40b13242498491022e0efc0d08431037a116c2a25203890213c217bc07700ea17aa173c2e705ed480634386e88c7b18fc31e80c923fe11bc2ae51ff83ba075c06451fd825a0cba8fdc22d065547e614685fca3ef0bd433951f583fa0a4a8f9c35921d547c603b807523c547be36591ed90121f928f5d18123d31eec8f3c8090d9d112622491e588de03228f1c5670bd9478609684a4a3bf11dc27551dd80f2038c06451db8a1a440c06480790339476627f84f6a3af101c1d681ec8f1f0e9c39cc3e10f1e01aa0a3c059096610ec39c8146a3ab15cc2fd51d38a0e06827bbd1d31dea03347bb51d381aa033c75e51d18c2e10ba8e7c5730ca5468630391a08e2f1c5c03545518aa21ba28ccc57b233147362248532a39714248e4c6a10dd1471e28586e8a34f069c8d351c5858e0c021dbc1af03c50ed61db83b50d35470e31e86faa3830c3419551bf8c1218028dec56d0b1946ee30291b98c6a17fa336c66d0dd146de07e816ea36b183c37451b38c220aca8d8c37d01911cc616381bb0e6143860dd90e081d703ac86c51af826604ec084832aa35b195432991ab8ae618028d4c6370191469e21f87e6a34b0ec41eb515f88ae457a870c2d521c1468e22983eca34315b4300519f8ae616e28cec6050c0145a6082814a83ab45a40ea519b88a60f9a8afc6f92159456e28484a49f173e2c2ce8f8e8cd719ac37451558d3a1ba23cfc0ab0f3d42b616a8654a157049410f802ea14306dc0a742ab85561ba240dc5090dd10fa622a83e8902f011486c48158aca430a409c6090dd1202e37c82d50721043e014810f065a08e2401c0f103c90ec61d883af0d3520063e585408fff04dc285819c8ff7034401d82a30fd91fe61a981ea8fdf457c1f047ed80e24552043c071010d1f9e02d88168fc3010c86c400580ba001221dc43b22b51f7e8508d168287068c0a1406b80ae01aa034c05700d105be039816e8483016c120408b80e2022a0b8c07302e10f8602e83e0810701c404143df80ba0f7a1f2c05d07c90f8e02e83e2848b016c122414780b2051a0a2c05902890fde03b83f6810b01c4042408980e202223eed0ad21551f6e40587fe8fa7202c3ed47b390161eca3bec80b0ef9)) (q (ReplayFast.packedGroup 6 0x5640ea8068a70f203436853798c4616829b8c7110da14cae31192daa30b1aac3674755857a1d52841c70b22e940c63a68768a057184437450278d761b6280bc02100261a8434f83d69fcb1a7c7eac61321893dd63658f318ee2201277dc7110d9520c62b5858e810f0a8c043481b803a004c09b81330b771a8c86245b78b761a3c2db41879036405c0c38f749037062c0c08f688dff1a9c37646d7880617ea1f2c617013610c21f1c39b03d50e163609370858309c4339405582a6150a008c0110f320f92002c8391036001436986d700c6018402a83150695015605e9185015e07ac40d80050dae0e14032806300c2017c02a882526e623ac81590271de23f64818843701b204fc0a0880b20660b0437f83e2800b20c4002892b028223ac39cc35726f1001677d80bd230a02bc0f5838526e60012007c6b908ea4cac24a400581b2030405e806500c601847f18fe51fb63f5429984370b3a00140018f310485000e00780030e713cc616086f91fcd3bee05e9185015e07ac030805f1df64dcc7664efb906240f405e9185015e07ac02f93871df63cc484186daa70f46149b94831a30a02fc05e8831106e4de41c848378d761b6a418d185106e0d7441853858c1a16329c0c03900d20f1c3b98718a6fb0bd41cf5185a30a20e29bbc4ff244d49de030805f24ed46161bc881b26fa461436b869d018202f403088eb125605042ec8937200a14b427e86e92702230c03093770c2e3fb4107888ca7034e049c1c12d26fd4e0649a80bd015e01840f28867038e3f629bfc30f06594df626a881aa30b46141aac6bf06aa1b6a8c2c8eb207a018499b835f1e62401284dc141201d415608e84989037415405e80af00c220e440d835f06ae07ac9b988eb1fc240f60a0892a92d74614171438592d63cc41c286d926fe030405e80af03d6176c238905526e640f282ac8391256131449a4f31818202f4798496ba6fa0d7c1c2896b21364df405f80bd06ae0e4435d86fb0cd21b624b5c96b26fe018405e80af03d641529bfc35f26f925ae4b583851e8e057441c4f4780ca018402f8f471dbe12bc79d496b870a4df402f896b26fe3d1c9c08907108202f4057805f03a207ac77d538180c2017c76f884102b60e6c77d537fa6fa0d7c9bf51cf8b72473c2dd537f92d6241c9bf8841017a02bc03081d103d63f8a9bfc385120e25ac05e80af03d621040e8815d207d4df61c2937d00c20194843907b200a12bc495537d818202f49be481b818202f4030881b26fe05749be9004a6ff030405e908726fb1b74798c6bb0a65206e06080bd00be1b7435d85331e612006797815b1dad0e161c2881b100149de41a92771d8a018402f937b82a63b5a93bc061106a017c7784835906a05640af8f98906b3ea40aa8fd89037030405e8532900302f4057881b106a200440d937b06be49da9bdc92b0282420e1ab88ea9037135434e908310364dbe06080af0c1e11c293bc06120ab4dcc7f1483586be07aa400c8010dae0e1406080bd00c614cc82a8801070a20d405e80c10a661b5c03290830cd241ec2cf908c906b200436b8385018202f4057884b0ba211c429990828f8b49dc3e24801a6de4de441a8845070a214c25d911d1002208a9bcc6bf0db54dbe36a835d266e4dba9bbc013003e184c30b8238a6eb14040bb819aa6e724d441c81d112010e161c284d4a6df20dc418c36b10610e1605786bb070a1b5c99b83570d3a03049b784710c1e206a9b8c06500c618ec2dd536f817a02bc0f58061126a20e448088eb125607440a08fde9e5b140437443858d761b6c06080bd015e01842ed8471200220e479681eb070a4916495814111d540b630a8233248a0caa796c06100be4004796815920594db6032806326d715ac2dc4669818202bc334510988ea4da48849100a6d30474937536785721f9a9b2c00504854d8e34a869904114d860d9814aa6bf0b04121535d826e04c428584a2a6b7431404e535989c605c28aec2b722b91cbe02c81a90e5d4d5e071819101394d561dd869aa6a70784235855ca6a311ac9a7d1ff0eed4d363ec87bca697475c7e249e7a6964d344f3811d16214d3608c811f14c54d2e50b8acd0236313a8acc06122b14d2640387d10b054d1e31d93458d821bea9a1c6a90d954d0635f83570db94cfe2b385828eef141c2ae467d8b8e19f43e185850cf21a043669129064519f63bb880d064619f4366533d835e4a3293ec51324fa19fc33d85e72677450c376527d8a2649f499953398d4e1b2a99bc35f0db5492e30e85672496179a99ac313024e0cba999c51309c94cc630d85690bcd4cbe30b809b056146ae03f807d23554cb603c807d0c2a08cc159532b8f461ebc25b53298a224c7a993c0bb017201fc03e868f0d7a1aec989532582364bda991c11709254c8635e86daa63f050480246698cd211c2981c50526054c7685a86eea61f01fc03e91a100f2009c00a8609261d46e630291b8a6371eac24853198f5e440298bc50d08594c5617d8676a627180430186050ca94c4630c86eea5ff13ec97f489b8282226a981c60f26054c3e1eb842ea61b08a4156530b80f201f417a92f0a6130d6409853078dce0ac297ec07900f64bf2982c20f21854c0e03f807908d210b2980c5670b094bfe03f807b0a4213d297ec50703be067297dc697065d4bd626588cd88ee) (ReplayFast.packedGroup 6 0xeec9f240f5a8be03d2a34c4c31ad948be3658477245d519e3df946588ee4ccaa30cc27184630a46198c3528a311dc99986a728a1517e228846524030bc43395139a402470a630d39d28ae311c35386cb2272201c31287b918c2428c637545798ee2b5c63494571941517602983d681eb0bc407a53e58d763eca07ad431080e0eb41dd83b901ea1a7c2c68593054e442c205867327ca1bd47d9510b8cd610c207ad4312896442c153945503ce03d27d9c3630d3503d6153944b01ea4ec4a2a945b28960fc496e83f10506512c03f8289080e008406494550056006c09c838f28b23eca96ecad1185e31f40e592dc81eb11b407a826d0ced442ea18840728b60084a2583f1056a1034049841528c6442c0de92dd06d6518457552dda826517c6138c3325ba3092885c3f12862512c2038021075a00ac00d813928b60ad4206841500fe0a2404980c928c60e3c1c490351f920dac885830506e62b6281ac283206a3ecca2e836f15922b5456b8abf158a123e2478477216248be8889332a2172bac9f8837315d22bd457b8aed08ee1a9c2b3910b26653ece6138ac1185230d49178513030a06247d95463a67a1572a30c37315d22bd496e8ae6a8bf0dbc5648ad525ba2b1aa2ec36f1595488623a9220a7630dac430c37315c51f7e26d87df276228d44ed88611475516e2ed9155081619daa2cc36f1585515e0e592dca45f48bc611545588d2475a274c37306d62bac5748af715da1ef42745453a3be514688886cca45f309c61591df0f7b159c91787bca8970a2403f82f52892101c01083b907760eb4a25944f0dca102c339867706c60dfc34d85a72311513e218944d88da46c2a25c2f5289201fc04991b0a89311942288672a6a30b349a8928ca26344c424c544789921262a22c5c72185510e17982b4a88343dc368543f8e161b3a2f7c5690c4a17ba89bc61d0b8e44daa1ed13124dd50ee0fe8592a8734ce436586ab18d150c61b39430a86f0bb415a54359b6236e2910c11f244150ce2e7858ea86313fca17c4f3285b1a2c374542b8c3a44e2910c6ab244150a638a916ca84f2b4c1b78c30a84b326c8b68c62a847487c30e94218fb22084377541fa16e42c2a0ecc2915823094932818d24d5506e56b836f186908d61e982350b2550664049174a82f1f6c3f2541589b21562167c2cf0ce52bae1b9836b15d5504e565836f185150462eb858ea81f0dac6a549e5823a047c4f2540d8452164a8f6d1ed2685502e9248584a813159c2f687e50f9a1614a03cb09280b171c5835403899250061b58d16a7ff13246dd53fd8d4e430a9fdcac306de30829fcc7a50fc6124433f85eca7ef08a415a53f5a3da487a9f9c36f15994fc69f8837306d62b929f8cac506de308a81acad106de30ba430c11f2069216e430885a8dab1b543698278a7df12f461c53ed8bae16529f5c2cf0ce14fa626484bd1b114f9e25e8a4aa7cb19cc33b82cf0b96195a9f1c2ef056942461b98b3aa06f0b3c2e98656a06b3ec47e3853d1f9521861b9836b10c13f261b5837315e114fe16786528a730dcc433448f89763f2429c853f206e123c7d94fc99f92424429d9034a7c31a9c3568c1ea7bb4ce48588c1ea2df45bc32b539d8992311a9bccc33185e30ac61a93390ace47b42f64fc9891e3f2429d8fae90b7216c1b788bca15708ac855410f820a043a3f6c0d10fd94d262e19348a2bb1abc9bc47e181a245720a3c1a9028d03b607687e089731aac25c53598c164e7293ec61d24f9069e0d39358a07300dc81c52cd8b864b32042c0d3010905be07e816e89db11e4276443b80ba10ea9d2c50127b910d627e93a4874b10d41d243e58a1a0f92987c505261d4d86086936081b7035c06d53df8b8249c2405c1bb101548c61ac9230828701640a1521d8c0e48729eec17709e94f6e0bb93d989e64f5e34c8368a7ab115c16780c8a7874f0c46253d386d60dc444453cf86e64f3a9e8c37310e94f3e1b88856a79b4f049e5c71121654f261b8888ea78f202436653c583be1dda9d2c177274922b61b888aca7870dc430b888ea783047497b53bf8baa20da9dec5c70da14eee8f490a2a77347b436753b78d2e16e29dac56d0c0e163a9d9c665252e1b429b2c0d70005406634c834a8bf3114416785f90ca1000e00193649ef3115c0dd86f90a6112e625f8475097106060c08f7920314ec641a8f2ea75f140c25253ad8d6a1aac3588e7ea75736c46db861b1b7936c6311861d1b614ea652c85c514a50a961b482a521e14e9e2e085c71b694b0e6d692c31b4d4e9624084f2a74715dc01751378d4e44dc37643a5874a0fda165c20305954e863048579080217ea9cfc5072055193e3278d1f097e353a327c4bd098634a20fdc1fb04a1193632680c70c9d4e7614682ae809b013404e514980e603f40d29148a737130426284c71bcd4d26354856526921b32422c845097a21029afc59f26bd4e6628681a0a72f142425353958c263db634f90be9d6311dc24847578e2a1bb2120c75704811d9614387651d61062e245869a8303062c0c08f6c8ff714142b04725881e1ba2041c2a303e20ae43fd808307261c943a787592072090418f833306c1020e1518082a7270db4171539189fe10b2034c1a301aa01a29c7c60f0b1d4e3628291b4a7171a54253499b870a266a9c4c41f0cd5075628684a680d3))) (q (q (ReplayFast.packedGroup 6 0x40962868c8d1906159c2f687e50fd21e9c81247bd991632843de8c8098df14348aa83f118da31d46358c770ace13242f687e510124ce485885bf0b86304c6379409849e16da9fdc09b0a1a01fc228840700420eb41f2846d019205cc0d7819ca7ef44e49f7c36727cf101c0cf802b003604da9d8c6cf100e4cc63d287b90926477c08b816d033d48be0608406a3df0eec20351e9899242c4848c50d21214446286807f07960f4c203802f016a03140ba81eb03394246403880f0f4a40963e592049f87143491c4fbb88d2174c3374fb388ee1434a3287bb0f721e9c3e392049d5711a49004b1d8136143403f82f523ee5124204944e962331f4563d0bf0d0e1bea0d9c45b0cbd04863d587d681eb1b042de40cba8620a0c1f880f501962c4434f816f036642fc563837302422c52563cc4b204a314a0d9c69f036623745638eab217e0dcc80f921f0c3a1a9c3ec88210dda2c7493e8afe963b2cac28a8b1c9d570dcc5a88b2f168642fc59d4b438d4e13248f49464958f1a7c62190bf158d2cfe567836f18592b667dd8ac8958f312461d927d1879237646e8373169e3f0c85f8b3e91bb32649fd90bf190106ce34f86c303660dcc58341b3992e2b4c85f81b28d872d0c64e45f9a832207a28dc4c9276107262648d9e837f1abc31294210bdd06ce64f8c7f18e6237435384c90a2651943df87b910461f1c37f851b0a86150431681bf03921e7a086c1b3021a05f20b7c69f07e20dfc85f85f906e60dac57593f115ea2ba423b84c907162b6418286ad25d61b3c40387a50f72124c8ef90a302dd1a0e34184928bf34fbc1bf8b2927e21a7c85f837f21de0a0c1f894271f662b2456584c90bf21b0c5638abf2146444485845f9a1de0a0c1f885f907162afc85888070fc64cc42f68eab159d17e634f828307e2186422885f90bd6101c2b587e50772202434d90b1062a2afa7d9c36f1852309c2648fb3266217ac2f68c2d0c323aae2b18eaa9f6711dc3f287e90f4e1efca044eab8d82173c2d9416f823a05ba588c0cb01ea0a24a1883f10dca2d4c5884b319ebe2c6c5988b3306e60dac39193f715d92cce1b9836b15e92cc6a0d921f0c3a1f644108b290d4e1bba596c5c70cc12ca656a836f18652c6e3b4942696230a0c22185050dd22cb459a874315be0dcc58c8b1b27ee2c4256fcadf06e62ca480f921f0d4e4ee2594c4bf15f52b7e1b98b3316ae1874755851916511d0e5a1874306e62c5a3a1c28306e62d543a18b4516621a9c2b384770bda1f943ed830506f22b7a5a9c4510ca52d0e1b98b52966b0dcc5824b2d965a2cd462c8c5518ae4fdc6274b35966a2d0c624921f0c3a1a9ca104b4398ea328423b921f0fd21efc272851918cd2cd66398c9f191211dc2b385ed0fd21efc272851918c92cb664d8c99190e325c6388ad118a61a9c2e384770e5e1b2c40387a50f725022397c4bf18c5110e221872f165a0dcc090c121161d2cb6596837316822cfc59b93f716792cb65a183731f861324596927d1f662d1a596cb35165a487c35385c723dd3f0e599927d16ad2d0e1b98b551f962d12397cfc321221cbc1b98b2f16a22d3c9178b428e5f3a0c722872f1d02447ea3284770992447a221d3e70886312c812d02518b1110e2218c791906320463f93f78b8e487c35393c7a78e1f92221d3f727f61324a36946708862b5aa36cc6d24fa3232a33c5670b8e17b43f287e910121e9c3df93390d9631dc33d9409a3be062424953fb98ea49f465053f798e6327c64487bd8f7a51929f3cc9b1932321c64b8c7118fa314c917c6a70992171c91746e58dca14143748687071e1bec228840727ce0eb4235809303d93ece2b385c70bda1f9440486d08dcb0dfc9f893f727de0e2c1bf83f10dca1bec352837306d62b645738ae915da0c1423a85670d0a1efc8518aea8dcb4fdc9f7838f06fe0a0c1f884510dea101c9f383b907760eb40498fb30dca10c407982b504160dcc1b5940915d94fde1bf93faa7df0dfc7af53e7880e0084946476d8e46506a2e6c5cd0ad63f22065d43127ca1a7407a83f10dd21414065876ca6770dac69240cb8196031405a90749bef37dc93e8373161937de3f68df71bb61abc2f7851326754ec61b98b40a2f70bb49fb50998d5e188c37650758d3a1ba428282ed06be07941cf502598aa49f4626501f86e62c2a7e5c5670bda0dcc3f4946716613eee1b78c26819750c407a869d0dd2141420a80cb1f753f2635e85b29f774f941f8876d8eda3d7e7e48c428edb4ec4a098c4918420dbc221476986e61d0e1b58af28e5f2d3408f8df88e470dcc1b58af681970bb4065453f8c3a18946d94443959249f456940cb856a032c1af80f989aa1b82065c40700560d9c1c9801b02720eec1dc802127ca14fc34e90ef07e20a542ea826d06c60de41be928d0d36054406586d301f230f41b98afe81f33eec7e580f906e604865868b1b24fa2c5a07ccfcf06e61d0c07c82bb05c204843b4876d08861c8c39780891ebd3f2e61b93ef189251ac3a14fbb988645ec7dd8fc386e62c527ddcfcf1b0a3f2c7e184b31f353e4630e86251cb51fb630e86251bed04867e58f910242047c3f640f9a0ea41c4794901f1f763ff408f84b301f13f3e26593e68e873e4c7e790132132409484e8f4b09661d0aa35c61d0c4a32429f2c69d0d761bec22884070772) (ReplayFast.packedGroup 6 0x4c7a599c5c7188923765998b288d87237436152099442431c60f5205880e1114218518b899e294288cc1cb13d543de2a190f70d9540962c982a708613ece03f84a3094a0eb48c54eab82fa02d401584069cf314547034e738a120f4490449c98d4e479a4b9c9730a2a27226b4c0c7080d25763dc92168197032ca1884e512ba19ec3e68c4d86d6341a588cc6f06d634849f38d2a958f1f3433d8e7119ea139414183f116220e2c563902518de0dac6908c4d194931be1b58d268f9b19ec7388cf509ca14341418c6f24720fc43e6933123c635a490f940e9ad30fc48f18d690d4e4ccc54847cd8f9a0dac6a293e71a7931be33d8e7119ea139404d850d05060fc45888ac7204a31bc99891e30bda19e49d88dd78992366a637c7cd18de1f94404836b1a7a34ec2e384c90da131be8f1836b1a791f361b58d408cf739c467a84e50512026c917828307e20dfc637867b22f6026c1418dd71cf21f3493e921f1ce637823e6cdf30ace171c8f187e50f9a51b273cc2831bde37948f187e90f7e428c6e74dd79bb6377c9f38dd69ce71e2c925467b813648bc63793bd01360fc433d933123c639cc90f85ed0cf24ccc54a4e739ca63ecc739467b813639e433d86a7243e1f943f188090fe6492c88c8e2e8cf7143471f8e370ace171c26485ed0fca1fa440487a70f961b2c33d92049cf3393471d8e330d4e4fe2738ccf509ca0a2404d850d245e39c473c836b22aa34a273cc50d07e20dfc8aa8c6f1c0637fc6ee927d1bcd39c67388e790d3e42fc8124e799ce233d4272828307e239e49ff93311d56487c1b591e31aad503e1b58d5a9ad30dac6b453ff86d6342a73cc28307e24f9473c93310bda159c1b58d589ce333d404d828306fe45ec286915507e24ffc99885ed0ace39c490f8e74a7ff14348aa8d96a6770474741c305064533d627293ff1d064cec286923909ca4ffc741946f19ea506c353933319fb0dac5204cf5a8de11dc27293ff1d06026c588838b158e503c264909119fa1b442e390b119e933f68588cfca8df13949ff93ef1d070a241bf8d75013645ec74153bd813645ea741c09b245e31bc1f8946f1d064ef454486a726654096145809b204a48be010922ea77b27246378e609d0711dc2648fb321223a0c9de8e6ea8df026c4c48e391c92391463786a70b8e38c426486cb100e42443e8867f28db16141059436a7ff1394286946d28de4ffc8aa8dfaa7ff0a2428693ff22aa514aa0dc36b1ac94ffe23b809b0a1a0fc48aa89c31d0a31bc72f851328ca1eec3dc87a70f8e4ffca0d546f8a1a4554723546da7ca0dfca29c36b1ac52576a1880cb09ca0a2404d850d05060fc47e193f727f6257458e89911cd23eeca04940d289f0dac690540d8506159c2f6836b0fca1fa43e687bf281a347c23483e50cde0efc2df8582a81b428c68d54098d4e026c1f893311f66478c28693b10976366ca01c4690ab14ec623b93b0a66704748bc4fbb9f760dac6954fbb87e24cc4755c36b0bda159c6ad4e69963a14348aa8eab1cd20dac6944e69963a4fec1f89331037e478c286915507e239a49998fbb1ca94cce23b851328ca1eec3dc87a70f8e500ca0d4eab86d635aa4c8c289163a4fec7e1899126663aac1b58d1c9d571a9c755828307e20dac69d8d3d27f313249dcc567277217b258ed3fb05ea2c74a248021080d4cce4cb8b1d06d635124c8c50d22aa264458e8e7986d6350a4aed43101960a249fd850d01364fdc27293f90392257458e933a83934fec7e1809b0a1a43bc1f884770392515423483f907ca15641df84bb09220f5c3d180510f6e067c0b691de839311dc286809b07e24ccc73c86a703924ec273cc09b1cc2132484890b11a021b3c36886a90b7e502473c533388ee14348aa83f11cbe3a1428993330f761ee43d387c7281a506e2a18493037a045c93c540d897a38929fcc28927f613944c48b1d27df0dac69f511185e20ad2272cfc309c9409688883e5088a1cbe20383bb2819139614183f109ca1cbc81293c727de4fe43f193310fe6313c62a8c5918ae492e2e3924aa7f317b42b38c8d243e32229f7cc6d18ea31cc63b93e78b8e487c925878b8f161fc29e3c50d22a94cc623b809b0a1a0fc43f287e90f4e1efc8ef816d033e045c24b83bf07ca11149f3524b8c3a492c32f83bf08b60f928f4c6b30ddd409604d850d07e2321c6388c53192e326c8aa8c990d4e171c812816d28a540960cf81170276286a637c50d00fe077c9a9819d0eee05cc8a8472f89ca0a0c1f893e50e5e2c441c58c6f158e40946278c5518ae313460750258136311c23b9025182e47a463c50258a1a159c2f687e50fd220243d387cb240a31fc60a85c70d5a1b32637cc6d18ea31cc6098c4d8ace171c35693c70bd92c4604d850d08a24fba3dec137033d1cbe27293e50136321c6388c53192e326423b85c70e5e0e2c60c86ad0d9a4244588472f98e211dc64b809b0a1a0fc430c8451080e0eb439783e508b6197c99887f289cb0a2404d850d21de0a0c1f8915527ee310c9fd84e5189e312c62c8c570ace17b43f287d90f9a20843de8c4d08d20f9433783bf0b7e4cfa3dec51322551396286915507e2139423483e50cde15641df85bf09764fe462488072672311a272c50d22aa026c1f88c6f08ee1ef48128fb318f2159c2f687e90f7e1394a0cc51918b9)) (q (ReplayFast.packedGroup 6 0x4cba81ac28305653dbe1418f6ea04b0beca2d49a18dca26842034a0b970e2f4c0a08a0a963b0dcc58e4fbb8a0a11a47dd855d073a51227e5cbdd28ca2fa27ddc40700361414a2a935301390aae7b282aa9ee711443374b1d82fe032c58e4f718a0a500a7b7c16d06060da217fc60f05fd3db61b68c329ed70db46154f6987124a32630c5150dd92b361ba8acc92cf1594354916a88270c1435b877085ff318417f84ff082610544b347898b2a163c1e992128e5b1e243964f65a30619da7b0c5d70ced3a362648afe954f1b141a542ff89fe48e417f8c61082613fc20a8aa699eb2e6c1b88c32954f13fc553837122aa2aea553d15515a921ce60083711931215608e89dc8e530dac56642ff98c2104c74682ff09fe105443a42ff9d1a318427f83fb082601fc7b2872908d215642ae8415097621cc1b88855154e076417f8f610ced21ce234855d15da21cc67a47299eca3a3463084ff0826105427f8f6907f601fc1b88855154e2ac437484c90d1613cc0bc82ff1ec20dec39486769ed310544344f6786e22e4a7b2c36b1d193d862b385bf0da2201c3e88585041e2aa27a7c36d185d3a3663084ff082a2b0a738c36d16b939a61b68b668f7b02443de4cf5a6a633d26fbc2fb0ce533d60ec837b019131862098b5386e62c72598c4690ab917462e886da963b0dd45ae4b1182821eb439e81648f2311a433742fd85fa1e4256fc6bf0bb60d5c36d4ad98d761bea563c371154d2b06551836d15812b1622d86190cdd139635484e492cf259c5624abf88b6186433949e586e22aea4e5c61923d1270628093da934b0ee49aa49a1888a11442eb866e932315a431285e68f430dbc3d0498b86e22ef24b3c3711555257e1b5895986e22e2a46dc4bb0dc12356568887586e22ada434c37115651f361b88b968f430dd45ad478d8b864d0a3a1c2f103911c8e1dd857c8dcb0eec1d685d70b191b0e1b58aee8cf715ac2e5858e8cb713ec37444e9891205ec27944e58b861b32247c2f10ced118618a92868887140420ac177285d104e27f800127b6032a155c4510cad072611482ae819700040658415088504e63498368819700040e4922f00fe04e4234855d035e268406541398002072415593f1000211840e4838f22aa0aac1f8813906d613a457541398392118406284070056006c09c83ad071e455400082ab07e206bc0da838906d21a34209941309ca515c5948ad906de123c55f44618002118428dd21b06d111868aa800103920aac0be802b080e44e49f8802b080e114423283f108c22bac1f8802b080e1194228846106d613a61b9872315ea2d0c5744461a8264b74178846089cb507461a44618cea16fc2e98c6128c10aae17a82af0562512420a82ab080e1a340158369036a05f2221c2f10561104e206866d0561032e17380cb05aa19ca0e4c07f00020ffc1fd84ff27b20724209817902f6216c17382af0562026410e802e88270fec17a82b1081a0dec8b791f683930fec000807f071e0e341bf885b01970b9c94180c8800300047e180cb2862000414183f109ca33d4738867b0f9a2b1c58840cba862000404d850d01960a0c1f8828909ca4fdc58e93fb039226447348fbb281250344ad41c9931607244af416f90ba0dbc45f4001850601fc1f88289000214148aa9431245e104c0b7844508d211ac06486e506fa2cc2209cf6d000106fe1b5886282df0004a18850522aa0a2406583f102de0004a18922f0a0a517ca31809323ad05be3728b530a0a455414190bf0ab212ec0b781bf0e862b7c1e2c37310d106fe47088cb10ba237ca3388d682df2cd446d400181960fc4a1883c50afe1a7c00084090816111420684070056006c1dd81390b261634136910b02de13a40df809f001601cc0388f671e9e3abc9c0811d023221a20dfc69f081610242068445080e0eec2c6910b1d5611c2000c3c50d3e50c48778289019601cc03883f106ce06fc221816f09d2104c5a98f7308c221d437480010c3a259c4ea851b0f19118603880731ee63da42e6893f0b3217647b84413878a1a7c20a86e882df0f14a1893e502dd06fe1e2917b07e2032ca18944b06fe13a41e2865b10ea0a0c209856b127e11840df86c3099212fc4b646c38d3e0fc436141bf837e1e364cc887d0e5f047c908465ba2aa10548bd44e991a6236c46a88df24fa2392209c2a708264a02230c9591bee259a221c9a10886103ca18872f0789110e1e2943128be101c1dd83ad20490f16065807300e20f14205840d06ce3a3437443c5878a0a24a18844327ca2d4c34e8367134a032c03980710dd210540008f6b1ee6196c7b885d527550f161b389a52862032c32c800128be13a4203809322c9000604f800b000202940398071082a103c7b58f6f1ece11843d0878d078a04d40f38f4f1ec214f44f288d489d32694a18922f0512032c039828300fe0fc4a2f9155080e0324015801b075a0e3c09c81af071240d42748f5e888750c414183f10dca110a4d0c451240121d64d0898b139621d44af89c5023e447a4d2d4310512032c039807105060fc4a25837f16a6110c8aa841506ce3dac7b9907505e63d9432e89d1134a270446f89631f9626ca83ac289245e0a2c83a802b0036492a83ac407018a41d2925c07f005e0fe48d84eab81623aaa90bc44508e1382e35e85bc9503382c5408ceb0a2a) (q (ReplayFast.packedGroup 6 0x34b2a04c6230b8a197aa01c5b90b6a11541f353fb8a164fbe3069238a7cb0dac5cc53d98c3a1dfa5c8c37106d62e429ddc61d0d621bba9d8c5d50db54de62ea9320a3bb14040cf819b07f6477286ec5d521b94d5e08b9351837a066a998c5d9106d4c6e3dd87b322014c560a0930586be4012964c7b30f754ab61b88baaa45f36e42e38da8a4271a9c3568d00a403184c8e551f7809202723e6c36b0f9947b630c8670a273130c6c2512d86e22f126a9c36b1aa539e62898e789867460c619510b8d8a15dc34d50ef8a32144c70b50758a2607446944f6b9ed62d9a812d0d9050130a61b68c289fdb0da416682929f9742c46064fbb8282083c7f64eab86e22e22000c0011cbf183c8e54d29a2ee1b3a67ed0c10d9508862b882210b1d2e2e306856b0b961632597c4a716530efc2c3498b897612920f4c4fd0902014c02784a68197144c40f912a8003032c0008c5303d2262a372c60d0dc900060008b290c1e4092594c60f00021a7486280cb27e12c76312899122864b6a562c3711785111634e83150d7e1a6a17fcac50525000600082ff06fe48bc03f844508a20deca26860f0cae174c98a444585fe48bc03f8acb088a11b456bc37b23612b2e3078df695830dc45e049a188f22eca46ac37116ed1e8630891f68003032c17f89a100022b2c69487a101960e2c65293471a4615a43568d210b8623549828b8a80030bfc3d08ac108d2032c4d08acb0c1e0dc40008b8a95970dac4d04ac18196268417f8ac0958f4ab499f4ac187e20dac68e8d2b1a52347c3538d1b155f130c9dd49e59322170c8f649a18196308c0f4887586da2d7a0f4c61120e9032e06588d503d20dfc3ef87cd01960dfc0f488d506d61f7e7a78b6a83d30bfc0f484690196183c28288d50aba1f7c7e547d7a67e4c6c3eb47df8a0a183c89c41e983d20bfc3d0c60d134107a6065860f11aa0dfc0f4869d218a1e3643a89e483d31e3417f80cb11aa0dfc0f4837f245e101c1d687a10c7e1f7c43ac36b06e62b1a434c37310d11f7e30790c50d1a0e3c950846d16391e86203802d158107a6307838b016a03142328451238651243378687218a09c413981e9029e04d41b587de8f1b032c1bf82ff019621d42b388d50c1e4d1c917807f07e22abc20383ad15ae186431f85e70f421f94404838f019211b458e8b29159613243c64b1d8a1a44b23c6cb290f1a2cfa56bc2ff080e00b406588d51583183c917807f0df60e341c786930d0e032414990c51d560da2557c0cb11aa183c8e18687218a27963d08ac091ab183c17f922f00fe2794885838f22720b9a43ad34707e231e46458c6d190a132435493bb18bd032e30780ca90e70dac5cb45ef86d62e3a065c5ef01961a7458e8873218a2352439c0cb0d3a279437440cb963a17bc55782ff08d22b5c0658f6510ea21ca568c11d092521d623486a715a24ccc59793c510e92cbe2348cfd15a32b445b593c51e9d032e17f8b1d0bde2abc2348ad7165e11a40658c99169e4f14a2940cb88d20fc435385050196026c2ac84bb27612cbe6388b2f278a4fba56bcc9b16a24f14a0d4aaf8bde0bfc83a8aae958b15c4a1d4aaf87e230d47b28aaf158a2b5c72f4ac59ede1a9ca328513099251443df87b90b7e208c3e386ed158a1502557caaf1ec93dbe1b88be49ecb2f641b88c70986b326c5a1c37118052b5e5a18ab186e23002557cc99168631f22f7c5ef05fe2abc2059154955f43bc2ed866f0cee3d942288657080e1af41dd86db04b616e24f2c50d019517be17f89a105fe2abc2348b1d15622b5c282855d0ab23f2c25d84510cde30d42f789e503be3f0a2f7c5bf07e21a9c99c880706d63dbc0ef85d31a164ccc2f78a3e9edf3eec5634c359ede30d27e1c36b26613dbe0ef9164986b0dc455e4ad795622abc58e82ff21de0fc428284690aba156425d8fcb08a22b5c56a8f6f16dd2b5e56b8fc318693f2e917807f080e475c00d80e326b64d5c04e868d06d2075c9a84fc38d4e19cc33785bf2672201c37487b90fc617bc34686870d12477c0b6836905060b2c1ce937923c616f49644c3596c62b240ef836d184d2b5e5b88ad703be30d27b7c36d03be30ca558caaf05fe11a4900845123ae026c06540018002032c04d83e505660eb4a2e4aaf963a0bfc1f88fcb0d3e3f0c372840708ca1144374866f0a1a16fc7b7921313ca2abc5a1837115612abe1b88aaea4272b2456a945115953dbe55e837115ad17be2b484770f721f8c3fe91df1ede17ba8bdd17b18513f0e7e58fc301953f2e17f83f120ea484c9a993d927ca4fec9ff847728060dc47e554038ace1efc1b88379170a0c143598684a7ff0dc45ee53fb86e22fca9f2c3f10d4e4f949f3847716860dc49fd84bf178d4fee2b3837916fa4fe6182920b8ffa482a9fbc37117a94f9e1b88ba2a7cb4f6c5a1837117c14f6e1b88bd6a7b34d4c1f893d918ea3204a3285130f7e0de4411911d18394f661f88c3b168630f29a9d35318914ef61b88c08a6ab0dc45f5535386e22ec296ec37117bd484e83a82ff07e245ac96e9212a6630dc45cd5213a2de484c6198b4318514b76941836b06e22e445a18b9aa5070dac925c371171d484e8bd8b4323070db45b7517b86da2d928b7cc2706da2d8a8b5d11f22cb0dac1b88b9ca23f2dc461ac36d1869442e0658001265d41d6065800105e2) (ReplayFast.packedGroup 6 0x1cae39583a517411cae88a89ff178a2f640e884c50d6218743e2854288bb2e341d28b8e850b5034222816d292a0db4286924f0e560dc4142845d074a51ea395cd37074a350222ec30f26ba143414283a51a6a11741a889fd065a04b468d445d8c3a4d7465394a7103a1f443dc87e325d2139caa88d1d08e60a740968b2e874b46043df882322d90a169ae890b1a5a34fc51c890f0d6213142b3861d0dda207441187d10fc61f2caa885e70a86150414e82850386073c22e85870e561e6c1d2540daa6a532a8c6c6b10d6633728b2c36b19194456289918c8dab0c3c7344445a2ca1b54a4a8445062a1434181924f06d654ec9ae87cd0c3a1bcc40f877d06e22dcc5c689f70d6644529aec51328194596222830f2a651b56222830f2a6a45aa222c44521e23f94a858e68888b1434a9a8fed06d2081c9279165088a494c0d7819d0d3a00a4071801921e21b54a85935d084a4312a10d4212aa11b5628695351fda0da4103924f22ca1114929869d25be0a3c0588301059643c436a5165aa6a5254295850d01c63fb40168029091604b424d86912aa651d48b2836905060dc45e5881d0fc61f341b595510c4a2e528b2d535292a14ac28680e31fda00b4014848b025a126c348955328ea54d48b254758c9a51d4a3987df213a553eaa78c44aaa73fb41b48207059600b42ea9402aaa3159c2f447078c4a1c1a5e5d16d179e4cac5e5554fa8d6186c64a52dfa5be3fb2a4ac1772a6a552434c8fed003243c424484810a02542ca4a554d87fe516aaa5cb7124ca2d82aa4c17723b24854aa3c3fb2a8b06ec29955438a0205dc1879253037606bc27a8417882e0672a9ac37f2a69550673983c928b554fe2df9336aa7b0dac6ab553986d654eaa9ad53506d654e2a9dc371173154e67559535aa6654d41879537825a4982a9ad31b2a6739c461054fd86da2ee298dc6bb06ba53f268ed31b1a39444e69a8caf22262902102c50d0a4e52247f683690032007c01482cd040a0e3c06484810f79149e29383fb09e94b2696484b6aa6334f41b68bd6aa5f34c41b68bc8aa2b16fca8a534da3be4d342f349fd88ee139c3dd87a72a5e132c25e89fd06da28daa97c4770926045c9304497892e048499f552d86e22e9aa5fd4bf25693d9e1b58f66aa57176c8135529987e549e1b58d0eaa4b546ca904e69aa4a0dac73455259ece30aaa91c7cd0fbd54867558c20aa3f0db45f7551d86d62d8aa8dc36b1ce154660bb80e2aa2f045c24c495992b2308aa8ac35d106d544e4fd8bb303a254462888542a637329451a8d1b08f24c6aa87cfed06d200a4a87531b8a224c6c8c0550f805a122c102550d861e43c4a85c35d21d5536e187835b29b554260cd819d009204daa83cd6d098a2922a82cd7f0982293aa3bd47709ed53f626a86dc9ad753f46b555038a1e12daa80c36d29ff30249328bd0a9fb499469c50b9a1721b3aa7dcd3506da2f32482c36d120947ae35591eaa26b0efc89a54f983260cb2a7bd179151553d640790c6a9e70db468b490da592428a44fc89f06da243202ad2f700aa12daa78c6ad022e45e2a77c34f065953b618790baa9d7247c1b688aea9d30c3c1ae91faa9cf08b42c854e586da2eeaa71c5130d4e1324a1f54e1877e109aa6fcbeb06da3542a6ecbe906da353aa6dd0f1065553665e1836d1a55535e40290b5283553561b68bd8a9a72edc1b68d1ea9a3352c1b68be4a99f34341b68ba4a99b0db468954cb9a320db45d854c9861e522401780bf0721531e68e836d176908de0948237065d53165d1836d1a15530e696836d178953061ad80f8a97f1eec3d38eb0a97b145484c54bb99a2373453394b988f2144488054b78c3a47a2a5ac6930db525ce4b98004a4a7494c1b454b38d5e360aa58c2dd0cc152be2ec9336a95b186c72e54ab8fe242d437954a9816a14caa53c61d0d661bb2a52c2830bd1528e22d850f0a8152860b69350a93f047497a467b8c1a19eaa4ec60d0b2943e687c86cea5d311dc974422f8bae08bc2ca529ba5361b32a4dcfc3186521d64af88751845526635686a9199d4dc61b88bae892b4dc424a5497860a1ab419c5495826e038aa49cc3d273b4e7461b5491a2da4474672548da91a230a6edcddb2302373a9f4c01f04120a3c064539ba9224fa4a338a6b27363742a48cd6f291e368a884c5152211523e25f8d7ea91b0dac480548b816e02e41c8548980f600947f6548790fe52161b688bc99f71a9c35686a919f528465088c4698b731d42618c5a92bb4604288895c95b3113c2288ad8a9070c3c096822d065d51e66318a1b183251e423c9100a90315a430d85e8a8ff1ab43558c10a8fb0db4610547b96c20db4612547998e214446315477889e14ca126c5b90b6609343295475941e131461c5473a8e631dc2888c68a8e714542898c5aa8e3284450aca15098e317288fd46f2856447aa37cb6d06da30c2508c4cf09862842071c0e3035e066aa36ca09098a2f42a33c4cf0986292aa32d45b005e518e0ba8feca8c3293c2638d7ea8bf2f748c08bd0a8b70c6c18e802ea8af01ec03c819ea8ab1b3ca29c6ad0d56329a071c19b033e038c0f554519d020b746005205a40a10baa26c42f01ce11c2161c2c30525512e35586ad19b550ee30e86fea8630dc45f4541d84aa1b6aa0dc62525b5503e362824f0ad6173c2da540d8a2a))))) (q (q (q (ReplayFast.packedGroup 6 0xda4141850117c2125c264946d097a0db469c4be182ee0c3c1b4828317c232ae51a836d13f531ee0bb830f0d464b7c60ac6f72429125e24b8493077e1ea421487d917ef0fc48f14be18a022f848f183f107ae10a25f0c7e51012431c95245d18d7a1742142c1412592139a090c1210b0d081628581770902081427b8e732a99065663d8285032a3f945f08c15050a06547f28e2f17ee536c708837f02da29ec72b4c7b832a3f941428bf717c205dca6d8c1586e231e25fbc1951fca0a1451dcbe106da351a3f8d31d0fe10a160ca828517ca28ec1b88c7c94770a140ca8a3b29b6384c0b681771c620dfc53d8e6094770a140ca94d091b70dc463f46df86da2f52142cbf70dbe0dfc1bc81950a1a493c46d8a3b0ace2edc1428b6518ba31fc63d85190c3a0a746558c14850b0dc45e38b7d050a2f9a63dcc5d18fe146460a881d0fa234049ef8c7a976f4fdc6354a3b97d60dc464148db8a1a493c5fb86df06fe0de40ca830f06b6536c195832d02da082c08b812d176e28ec53d8cdb1c2a371c359861d08ee1bbc40e87d10f4a4c0424985bf11b529ee35884790a320cf43784a3b9c0a28ec53d8dd5103a1e9497b4bb79c3239945468de925ee1ea43e1930127be16fc9908e5c8dbf065436f8dde972300a4a3142858d6211e428c82849477381471993bb1c6d1b7e18795370a1a493c5c88bf7032a1b7ca868a3b02da2fac5ea8bb716fa2f1c5f3861d23d211dc28c833c8dbf0c3c34e86bf06a20e24a87832b02ea052c1a5825909aa1b7a51dc19517ee2e44286924f06da354469d8d2f1a3e28ec6a684770d62146430e86ed103a1e943dc92f709ce382e08b816d01c52e460ca8b911bbd30a63b887cf26012e4670583652a6e065498d8c2917222d92614c19506e230a2707c35d0db9382e0ca8e0b1c1e30f4715c3711749389e16e8ffc9c1f142c09680e29c171a7435d8bf7032a543c1878ddf972245ea670c07f2281305660a8c83294e31fa5fbc1770ace0654a4a837906fe536c5fb954908e61a5434c910329120da47f6837d06f60a0c165801f01920fec9d2850f08ae114c7058ce10f1655446798e1919061ed43f24ce19f2252b47324caba2865542636ccab06da2df2505ca3b06da2802007c141001d25ce6808e428f6b0c1435c87da850b0c147074195850a54d47f2819514162a044b9852b1cf22ca41bc86b70f6a0dc45e48b7f262a280a3dacc5f190e305c50b847922021ed441194a717ee3222594d3db18d925ce7f2828506f2463450595352a921a4434c8481091205dc7f6801f00320dec1be85012a12338409b81bd0dba477425d93a50a1e25ca540cbf506e23232505c28506f254d47f2830f06b6536c35b832d02da05dc096852b14162a0473c918d0de220743dc92b523023722540ce2119f24ca454a4a0b9c7e339c53e8e071cf24c7a4b9d2670de11ade226814d00520c747f641958d6e2a040ca95350a560a145058973186a144c34e90c506f22ca46ef8371179a2e0498a8a049bbf51e43da88232849282e35b8a81032a54d429582851416144c002869d218a0de45948dde9c1f4b8ca534ddf8a1a493c28983791bbe0dc41af8d010c9a4b945e78b83263e281a6efc51306be3404326946b211934061af9378950b458c9804a0b8d6e2a040ca95350a560a1454280050d3a43141bc8a0b16524c12670cfed073600a4a844b29889a053c9739103018603148d84a0b94160dc46348c1f02822882542c51128e60dc45e94195aa6a14ac1428379061e0d6ca6d832b065a05b4226820b022e0654096818f03262a14594851319c2207440f87b90f664ad4a5d4ce1a2da44746704b299c4e34049948a9a950b493c1cf82d7150a144c3318b29103a1ee495a8dda965345b488e8ce28cc7144c93e861d07e21bcca558663103a116c3e88b2908512a16542851123021eec3d3926f19ae4c7c5364a859ba638ac53c92f50f521f0c9ef93011c4616fc9904a818d6e2a045424bf9a2da447466c4bf78a1a493a542d3e718752a06a9a86b70a560a141bc830f06b6536c195832d032611341058117032a04b40c7839f05ae2a145fc924f17ee2a025fcce0924ca37625fbc5670c3a2fe437994ab103a198c3e887e308b62fda5fcc5151af92fde2c385e7077e2f2e1f88428950b0c3c1ad832d025a045c195820b1c1e39245428ddf25ee1ea43e193010b7e530235bc2852a6a05dcaa484730d2a1a64240948906d23fb400f837d05960a0c0bb94db0a020de4881924f251a0fec9d2850f21c2114c70586b717f2327c1b88bcd17022f2c5fb86b1060a20742b287fc993f318c6298c95a4d64d5c9324bf98f161874312946b06e22fe23c5d55122861bca35bc78b0d6e30d23c5cc9f06e2301a35bc5670f160dc45fe8b870d6e186c18294172aa11e2e5b88c950b82186c222878b2aa138ee93d85e897b3131484990a2965f074426585429473045c105832e93ff0d2c12c86da93fb0db45bd472b9ece2d9a222c5670cc20a64150940b2aa10e96105950a850b11140b6850d249e54d4a4a8fe5050a4b1c73c83a51c76387c35891810f7e208c37843a5850a3f94a4a9535088a05b496383a506da1caa1d2cd31074a34f2485c36b28dd1f16a9d8c3088bb0dc46134285888a05b4286924f292a5034142911508ba1cac5e78bdb140e46040e884c52125) (ReplayFast.packedGroup 6 0x30245cd8a09099607440718bdd0a26150c3e3850d0f4a1ee497a8e0b25d1038e0ca81770a02038c08b94fe838706543c592a9256e0db40ca8d43148a132c289891d1242379c0b692e90f7e1ee441187c70de6150c2a0861d0c5a18ac0e181cf0f3d379e18790f11ad70d3c875478b832a05dc28080e3022e0db46b54663861e0a6439581950cc61e2c6048bdd170a144c88e873d103a05b43d290f1065e045c97a8a088f170654a79473d8a264ba48b9911c8cc70c3c0bb90f1065e045ca808d6a853306545e0873d1c2a06546f3872b1c0638dc6ee8dfb17820a64721429d8c3a529c8a185e88533144c18786a30a1a2f846ff861d0f160a7414c866306b253e2721c513061e1a8c6fd836905061e2c30e8be11bfd38de1878e151c4f05dc70bd0f121d938560ca92a49477143c23992148e57081c395837f1fca28ea5ebc37118bd1cae1bf8e27040e3f947178e370e563f941c584c916fe42c440387a50f7238545eb8e1717913856187817721e238545e44e379c4e3f941038e2f1c6e0db47214c1786d6305a721c371185538de1b68fe507160c3c2648cad0d5a38dc69e91e70f76390c878816d230234c2721c30f065e045c8bc8a3c9c6f0c3c264817721e234c41978117287938bea7e8d209c4f081c7134c8b86e2322a713c37f1fca065470ccbf306da356270bc30f24de460408b816d21e20cba70ac32f1c27045c9374e05aaa2197c33080df00d9376e5cb8b8f16e6159c23b83f49a9f171c2224d3b86da1172697c37118e933d67e18b6e995f18ec9a386710e6219ba3dbc7b72569193e23b8c250416193a654c7c3270d329e18786a325be0da434a82cb0b693096264830f065e045c94a86d0981f0a5caa84be797c2392a46ac12904560cba3f9c8d5181d111622287f30fa21f8c980829d2aa125661b68958955f257c5af4a3986da0dc4611464f8c9e1b424aed0c714691d9615b8764917b037c32e88bb85761d9a3dec36d19491cf61b88c56892b2fa422fc37119010fd635693f885430dc45e842118422159c558421186e2517c5c287b50f75081e1bf8495040e377a106cf312161081e106836b092a1cf41068211071651fc10384c906da2d8c5ac8b61216214446578807101e045c3dc87cb2302150c28694a0840f0dac26487df071651fc2b3836d16b22d848588475040d08461068495032a3f0c8c1420d94721cf45f384c9092a3f94106838b04221f342b38371171a2dcc3558475060a1ff440394548423132445e947f184a309c55783f10a1a183c150816d04210a86288895d226a52fa108cbe10d1a2e44307850d06d23fb41c78019005a1ef4946846507ae109a106c38b099208341b88b8d172e2e6435585c7195e0c8436f420d89922d6c45d8c2f186251fc6128c270b8e11d42888aaf0dbe1b2c1f983f5053a084410682a1100e203440287b90fc61c3c3d784e72aa2199425b862108be452251cc73d17ce125451c838b0992329c1b88b8d172e2dcc5cc86ab08ea159c18285c71ee9329e1c58c2f186251fc61285670b8e11d43658207900e1ff4181820697cf12540ca8cf494732f84346820694171aac861473d892a21d2103c1770a02149ca448b9121e20da47f682cb071e006410387bd27d11b7e365864fa1824c0224ac6a317c2065418784950e7a329c654864f0716512c36f836d14162f945f385670b8e45e451c90c28c9f352c6978d4d0c9e1aac23a8d378b8e1b2c68ec80719631f443d293011472124a654c73d032a5372653d4d30e7b1a8c39e8be18c1e43123d6d1010f5e201239ecbe10a1a12540ca838b0e7a05b43d649fd86da2f423d6c30f0f5a38146588ca713fa47ac1b68b78994f32a48f58ca68f5b1eb435684c9195e1b3c08b8807065e1f441058d1d09920db45d091eb174534762648d1d23d634d49778d369a3b34fc9778d408f5b347494e87ad08ee132c1b6945f17a21eec35c81410a221ecc25b4d1d9a86291469c851108ee132c142c6b905091cf61c586b7032a135c18786a32a1e038c35286f7022e32bc39e8cb199620db45c24caf89921b3c40387a524de124c23b94c28e7b32bc39e87ad86da282239ec4cb03a2346c3d6873d06da05940a08bd09a3749bc97a8e0c995f350c5228d390a22132c84d4c6d8fa21ee46ed85c721864c0433f8dd922fe37325f0c38b092a06545f0816d1a3a4a946558d3b099e431c40787cb06da544c5da4be1871a0e2c24a850d1fca0c3c35181952a1e43c41b480e30596045c9528cab17ee34ec5f0806721a209ea5fbc30101ca03bc0ce4be1899e431c407873b02d6059c0e881411a3512561878b910d4606540bb90f106d20e2c7f6838f065e054400f811718f611cc5f084d705960a0c2808527251a02440ce80f101d203bc13d85bf29a631b48da8a0b17ee1254a684bf7899a368a24accaf092a1b441df880708521f8c5fb4caf97d2385c6a78e630282389a5f0c5010d4646d40ca8fe518f611cc0bb838b061e43c419781171fda007c1b482cb05060e3c2808527251a02440ce80f101d203bc13d85bf17c234ec7028497195e0db45c04e058992132c5174d3b994a0db45bb4be1861e05dc878832f06d20b2c13d8501033a06f408b8fed005a00645f0929f1a7629046eac36d140934ee26584930f5a1eac3c3873d101e444c8639451072d2f862df830f02ee)) (q (ReplayFast.packedGroup 6 0x5fc53d916d02da207440f8fed0ffa1ecc0f78103096e1c243a391b694770a6410880cb28fa1c565b08b590a2211e485888050f5e44044f942a19952161214cc2a10422032c14c864f0e2a28ec53f84c3225929fe353837128522f1251dc0cb04220a8414c864f0e2a4b741bf82a08e2b0dfc38a837918251c56a398c7718e21c54a1d8e5f18e51c5640f8809218e284a14cc2a10422032c395829914761c541bc8f6514fe159c1b88bf9976a2dec5e2847507e91c56a39837914fe1a9c38a8bf89477084414c80cb02ee0da451d8c2306e229ba611c72b2a921a2c239837118462f3461ad16d1392207a611c501050605dc1bc8567120e0fd499c85c717c22e0a51dc177050606549ce85010d4e327c4c3c6cf120f201c40287e3216a478c89583f10a1e13d2150c211130e1a9c150864f120e44545e284c3287d0a864c38a3b054129fe26184c91b8928ee1088371147629be26184c9176528ee353836b28522e32483c3710543032c150890693134a1c8859464920f241c065916f0dd6084406581770a0226245b08b5f098649a49ab954a931305dc280836d28f632546114987920e0a64065864f0bdf34ec2f749078532032c150c64f22dd08464c38379120e038c0ca80cb054226240b6821114f6319a4c4c51306d20a0ca48881f13120dc46008b8517a2159c23c8d429313326460e8567053a397c64e42a1930e0654065898884230a8426f8479042126261bf93bd1941261e0ca80cb1f86247e0ca8c32920f038c0ca80cb0c9e34bc5ee489982823f62327c1770d42120421a95490dee4b7a065c89901c60a6406586a70992193ca71845f06f228ec53f8ce9218e201c3d290ed06b2082c878832d031e045c90684931c8a19fca224899825a0cb41ac889891e7087c115834f29912266096832d065e43c40b6891f11e6142ca448195069e2262477c4c323d52266477822b043e261c8f58899184923be115821f130e241c8f588ef1849261e25d84c3099e129442090a8920f1ab4367836d100e1ee48c08907184923ce48f812d065e43c40bb832d14de0d3c096832f21e205dc196850b2912065410f822b04d623cc3568987131230924c3c12d0d9e201c3e8832f21e205dc0b9820b0a162e44a4486df0b0e170c2e383bf094e120c85494c9131a0e144c348f391e63092537c4c3099e29ba48fc12d065a0d6448f49fd93fa34e248fc12d065e142ca448195123e22bc612491f825a0cbc0ca850b291230941b6891e984b08ac10f90a909b612925f4c21f045600ba51dc4c908be538c353873d0b8e43b41ac90f1065a063c9068d948c9f132422f94e32989117e353817721e20cbc08b86cf100e20143d290b5092628ec89540cb8532038c22f864f06f22fa46ec8a6719a2431c40480ca97d3193c22f80e305322fa461a84cf184930d61bc8a5f144a144c8768359041643c41969301031e1f3c90690b5294e29a2612c6a70e792fa61bc86a70b8e43b41ac820b21e20cb40b6818f241a334c53490c718da201a3ded0f1031e0cb2327d29f08be038c14c864f0f7a1a9c5f486df041635aa5f4c6a70b862fa41b68bb520ea27ea5f4cb911a461b1454dc34f049e25761a583890295193e32787bd899e32aa327d4c70a26193c5bb941f2239193ea6387bd0a260db4385895c88bf038c14c86a70e5605dc1b490f11fda0b34875801f08be0df41cd946923b61b3c1fd8805274a42d4916445fa53e05dc87890eb06d20a0c353845f03760d3c929445f8a0205dc27a946907e24ee214cc0e30e560a6422f864f15360de461a84c90ace1eac562cbdf08ee1e2a54dc64f0e56117c14c8c350e565524239837901c613242b3878b0f570dc4624478b96e20fd45c3464f8e56117c14c80e30f160de43278e4924262a6c331c66322f1193e1bc84c90ace1eac3278a2f99de1ab437990c28f570de426485c7145e11dc876835921e20cb408b818f092648343d58d0529ea2a7a517c5c70d462f84726478b8d46117c14c948901c61cac0bb836921e23fb45f0910306fa007c946954907f611cc34893a5184a43842df85c30b8e329c73e445f8532038c395845f158a316222fcdfd06f229b466b84cf0d5a117c39ec6df0de7082c876445f8b8e3804876835921e20cb40c7920c85331caca6541c387220b5416885b681c706547f280e317e6070c1878c8a83873f940ca80e31be22fcc72a872b1cea0a646ac81c31c7a322c1bc8a9319ee1e2c3d192f5022e0cbc878816d0e79070e07181951fca0a646ac8bf30386322a14cc36d17e5038e0ca829917d2038c22f429981c6065414c872b0de628bc5b78c010ace06546048cf517ba11dc2898d1a9a870c1435987da9a370de45c283050d664b8c88e4cf5832a05dc2808c0929fe2f4408b935124d528be0718371032a311a379c19501c61bcc67a491d8e561e7e34c95488de706540718fc31ed9038e07181951b4518ae307843081c7038c1bc829901c6070c187872b032a370c3158e4719fe2a643c587a30de51e2e289862da16a4472315c1950e560a640718dc3061e1a8c315851323e643c40b692e90f761efc3d388230c5a1bce97a8663822e073a316ca2f294e2f8454e462b832a1cac14c80e30386370c1878ced039e2a0c08b8d1b1c1a1e8c28a84752631073e1ac832c83870c3c71340e38532065439586630386) (ReplayFast.packedGroup 6 0x38e2071c371190d01567f2849500aa0c3c181869901c6032c2c3837f23162ca454088db0d4e39e43678479100e20143dc87e30ffa42d485185e50bc238ea02ac7ad1fca015424a864f01c6032c4b784c311b525be59488db0d560dfc288943f1501236e5eb8bc88f5b12540e780548dab1a8c87892df065e11cc9914055892a0de439586d51fca032c071899f1306015473c911d103e202446d90c729c6298a02ac6ad1c4237cc71f8a950a2211e402a90b28dab3f9406580e3133e1cac0bb85010daa2a0435387ad06e250a45e447ad989e325462f46d582ee385c24ac0cb1fca1b540658fe51cd21eb424a491f825a53ba24ac49501c6032c7f2891f12de54c41b68bb929c62fd248fcfe50196247c73447ad8c9e038c0658fe5025a0cbc878816d0f59267e6eb84c31b91260e6668ce729c633e24b7cd211ab6538c69e491f892a038c0658fe52a5e247c2618bb908be2fd248fc0cb1fca54bc1b684c31a42117c6ad4495892a3f9406586d491b7339c8638a7c892b3f940658f6701963f947b59489092a1cac28580e3019606547f2812d065e43c40b688db11de25bc61248db825a0cbc285898318491eb6a9888ef2a5d12560658fe51ece1cac2408c7b01963f947b540e39fca032c0ca8bf301c6322a102d541094d038e06581951fca0c3c071812d065a2fcc1b683591ab1032e065830f040a12547b78c7c892b081471584948f3f171c9ec44958f5a1e7c24a47ad840a032c187837f1bbd12560ca820501960c3c24a479f840a032c187868d16ca320c6368be111b508160ca82050f3e44e46dd479f840a4ab410280cb061e065464c8b6b0f3e0db4617830f184631c23cfc0cb0f3e0814065830f16d60dfc7a745ef86e227e2103cb7b16ee4ccc4fa4205840e032c18a830f0d3208142c3837f0bde0dc43d681030ace28ec48ecbd308f21e2a3d6cbc517be130c53f4747958a2f0a2f7c0cb061e1a64102858706fe51cc18a820728fe06543a38a11287e17ba3a3d47328fe316ca1f8c768e2b11dc90545ef8f5a307a102c715040a081c2b380cb062a0c3c2f7471581960c3c18a8207040a1c54a3f8567060634ec3a3947b08f2482a2f7c5ef06e2040c64f471596c62d842618714840b032c187891d0d32552448f886b0d261a341b8836b110e081248fc0cb0d325524065830f123a21ac349868d290e0812103c56701960c541818699032a081c2c3891f170a2f445ee86b90a2211e43fe87b12202282248fc19501960c0c18783150ace081c34c858706e2307463386b918ea144423c87fd0f62440450f458786fe5522103c1951f86032c187891e8197032c1038f6f1346032c2c3899f0c9e081c1bc856706e22f1c5ea8b7d08f20fd42638a009347081c06581952861241e2ba93a28b0f081c0658f6f0b0e06549cd45878b0e038c10380cb120e1a9c367831f06e22edc4cd8bc6920f1cac10380cb26a9161e395899f2a921a2c23980e3019605dc1bc8369050614042b3820707ea33cc48393390b8e2f8467842078196268c1038c7d17ca04b4196836d06b2352a103c9a70196161c50a89a30c9e032c2c389a7040e31ac62e8519226e397c63f4beba16a14643784587934604b41968359134e081c4d1812d065a1a9c19790f102e6142c3758b910b0e201c36784bb11e612922c3c207134604b4196832f041643c40b9850b0dd62e443e88587077e129c479c48311e5268e4d382070d4e032c4d18c7d1bc62fac5448e270cc638c25f5c0cb29a2268e4d180cb1879268e4d189a70196523c6b749a3934e081c35380cb133e268c1ac832b065a082c87881170dbe063c2e3920d29ee37924d1c9a7040e261c35380cb06b243b4196820b21e21b7c0c785c7241a38ca4cfc0cb299d266e28c870a930f1a9c0bb850106d20a0c4c34207840e269c065899f142a142c25d80cb025a12a41df8da5269204b4197820b065a142c0659489032a0e2ca258c2504d64abc4cd499f840e269c065872b1bd213345464207819652240ca89a318fa267c73082070a1632024d1c0cb17d6268c0e7837f1905073e09681ce93472fac4d380cb1bbe159c065812d065e082c15085bf0b86171c4d194de995742a4654c3c9094d268e096832f0a1652240ca8c251337266c4d14beb8ace269c065872b19062fac351836d1aa243b45f0820b1cca171c1504c81825a309419749a7819606544d38c80980745c425b49a781960654071812d065e142c4d39489184908462e385f92875040e2618ba08197084406584c302060a661b88ba081970a641088a3b0196040c3e6837106fe300a065c299042228ec0654ca786d63aaa650c5670bce478c15f949703ee0a1c3b087590e061d5410985c324e1032e2b38103053208440658ca106e20dfc5e9847906f21e2a650c56706e2327c1c5916a993f327c23c83f506d62dca64fc36b171931b630e8d4e8207040c06581951421308e63186ab0d9e137c40287af06f251e202ac807100a203c3d287af0f960152081c2990422040c51dc5130e11040e08183790206032c51d837f183d28ee065821102060a6451d8c230f5b31a4510920908f21eb2611c37f020528ee26f837f28e51f7e14187e32aa1040e108810301961d1e261947a8207032c08187de8e131a9ca1f4103853208440658a3b07160ccc2b384df28e645ac353947b08f2))) (q (q (ReplayFast.packedGroup 6 0xe4405f945b06c2542401880970a9a153c7c4908120064084042873f236d26f600a813728ad260e18e89bd06ca260a4dec30f2a49269e1b8947c9347148490a4973861e21d2248cbaf06e2311a090c1211d610f0635c83c081f709641a5400f801e015428380fb12e6077c0fc849108d215740dd853508ae01542348aca892325cc0fc805503be141c2488dfb1c4a3a14723851906f22a641428cfe892325cc6e189a3113e362428c86b100aa077c2838379134e124430e8a9d050a340a4d3cdff14d6335430e81410f61268e0fc8e4b0c3a07e46ee8e0d08ea01540ef850706f22a0c67681410f62143c26c855a8f631ac460186ec850b11d435c8141050a12dc0b687b103361e949914973a57225cc30785bb29351056307805502ee105400f8fec92e74aac4b992a7257a18744fe86b1092125ce955805502ee0da414182cd110e148c1c493a507e2478c3ec882112de1bbc30e8dbe92df1ac43598ce4882b141c0bb841506d2441428f8523251921ce359851908f2050460194a6867b1f8c60740fb972203ec4398379130605b419e8dbd12de11dc6c28cbf12e629524b7cdcd19a225bc533433d80aa03ec4398507249e0cf24d0c53508c615824c1c05503be141ca6d9508913b117c5e544458a1e117c9e243c18ace083c1828c28867b227419e86a50d7a0f046c3853f09210f0630e84911742193c6c1433d878211dc1bc84df0d3a0154a87816d088a0cf46c38cc114ae25ce28c8284867b187419e8ba10e0b0dc461c43c187821a9435e87ed09222ecc3828dce87830de426f869d2a1e05b41e08dcf19a629a44b7c51911b711e4142489d913a1af46e08bb10c9e36da44ec055088a4d4a439c873299a2eaa439c0550a0e493c07d8873113a1a9435e92c510fe2f3c3838490913b0154283924f01f621cc26f869d2a1e05b4962887f14f62f3a43fc36d1a2921ce43986a50d7a21fc30e84911742193c1b68d3290ff2ec43278d6090e7137c34e950f02da532c30e833d1a120db45d047df86da3462382c64f1b95124628c833d0dda05b440e87df06d10f0630e8d6d067b1ac428c8479067a1bb207dc0550a0e493c07d81f907821af46c98d951746193c6c843c180aa0f047b2844583be0d6c195839f04ce1b6a1e1c0b50a690f065d18d950c9e25cc30e953f088907e61bd837d110d03ee02a8507249e21fc4398333070e0e244438d0b29aa159c1b6889d11422f7c5e28bdb0c3a1ac423a86ef103a1e943f187fd0922124caa8836b07860f0407d81f906161c12439c0550a0e455443994c4915f0db45d1487f80aa141c8aa887f070e0e24a638887a91201540bb8fed220a007c06483fb0a3e4e9243fd4c710e72e4402a850702ee550c92981d72a1115f634e86bb071a15f434d47d788ce479231ed14527bd1796283838d08be50522c3c469039e14940648091269515f60b9869d032a522402a83bb092e15f400c83d70bc9073e283863d0df5003e00781cf06fe1aec7e141cf86fe003c0e78fc306e2161c1b588868b0f0154283924f0d3a0e2ca448b91032a543c010869b0ac605cc1c683710f6a4f941dd84970afa21cc0f785868f6b11dc4d0458786d62dcc5ca8b8d0f6a170430d87e50fea38120e7c00f032a4a0a007c1cf001e1f5c1bf85868faf1a1c35d86c117c232645b78c930c9e32722c3c1cf001e30cc0ca805517225224283869d249e543c0b6817300421a6c1c685630b0e2dac5af887f16da11dc1dd849716d2170430d87d7115e4d322c3c0550d3a52245c881952a1e00841c6869b0a0e493ca42858728dd22be1df83f10929161e0b980550d3a0654a4483bb092e0db4617864f1859125e02a817308be15dca328097040214948ff91ef2732014424a42018df61ddc32591fe801f0dfc3518be1001e1aec360889f0402270c45789cd0c9e26f2100c49702e605b436086bb00aa1a8c5f0948904022f046008c0517f6159c2e0861b0fae4d341df83f10b0d227e23b84791ba1080636086bb0d462f8410044978d821aec02a86a317c2522428390f11fda0da4197838d071e1bdc00f8283022e117c3bb819704022f046008c0517f611dc2e0849684030db444f8d66801f0154351819517225224a8780210bc253ac02a86a329122e440ca950f00420e341c588d50d3605cc0b68be108be0eeca328201065e045c0c787770a1e14948f7849512de0efc46d8bc1170a2f440078a0892df37fc6818a9d1c5211dc14243bb87620eec24a48db8d3615dc1b6889f9ac6193c6af45e18bc21eb6446872b86da24020e7c195039e0dfc8b741cf86fe0654351872b113e073a395c6bb0d82391c5f38bdd1c82193e2e0861b0889073e02a94891722065435181cf00424a9c2f0c6a30d3605cc0ca948900aa0e342f092608bcb125456c84068bc3117c3518129031e1ddc29291ef234a1252010c1730d22122c01083b10772161e1c684958a0e117c214819101221ddc29280c888bf11ac23180c8839f1a8ca8786bb254d065602a94890a0e05dc7f6838f071a007c88285270191038e34c95408197142c252405581963f946cd80cb032a3f9402a8e6d01c6130c70e40e39fca032c02a8bef01c6032c7f2805508be2fbc18781cf259d117e7f2819501960154736872b1cde37b424a8fe5032a032c02a8e6d0e5639bc6f68bef01c60c3c22f4495a9c6) (ReplayFast.packedGroup 6 0x2a62102c5670bcd065e28382050d32268c34986a1071a0e3c1b29105032e1ffc0ce80c90a4a153a0cbc50722ce15340cb85e50df5081634c94570409065e24f8197085117962288ce084030e3ca448055071613441c6845f0cc617940ee854d06021b5438a82010502193c0fd42018a9a141c85290db094e0064348820104a11c5613f881704f11b5686882010bb9198e02a94890d420e3c1c6845f0936127c24a90d10dee1ddc0ee818f22ae0c0487882808c9f1b0410045e5871a0e3c28381a109c2024429292a089c30e3c1c6845f0eed125602a9489071e117c0ca92df0d36063c24a8777089e47ba042c00f061e04b41968359010911fe3508be088fb1ac45f54085801e0c3c096832f1722522402a850711aa1eb40424445861e04b419790f100aa05cc1968b9111e64eba106c30f025a0cbc1968b912912015410693af09060d744a58be8841b0c3c096832f1722522402a850709a223544a58085843e32ac5f440318952106c2ac400f80620de4042800f03374ab4621400f810a0154018800f0d460c3c0fc837f242608346c9847723ce1eec0cd81172265066e0ef8507033606840b692f30a9d08369098cd11bb2299c6fe90b1100a1ebc6e682078a321792042c0850d1a2f8402a85070062021434686e9062a0c3c18186990ace077c007841706fe11141038747067a1a9c38a420788ba0dc423b856718921a9c90540858ace00c4007808503f208341bf83790c9e1d1c353847d174611fc1038b5888ff01542838469130642c223ec6a70ace2ed4449889716be2ddc1fa847d08fe1b3c40388050fa21f8c85a877919421384378464f86fe07e45c880550c9e198c36a86a700aa141c23489868dab0dfc3d5466386e230ea327c64f0d4e4bf40ef850706e22324a8481730d9e0dec40290b50de2143c3eb93c48c9f0dc462c420d806202140fc8567001e08341bc84450b0e0cf423b8b5d07ea2dd22c3c371189231b4622445d86e231cc3278c76888b159c2228bbf0f3e1d1a222c3710f8a3152106c37f0061021602a803103be0214090c35924190216042803106f201540ef800f041a04841bf833d088a227c5c1444588ee1a8c3568d37180e1174503433d97b6193c5ef4121841a0de402a92fd0a0e0cf41bf844508ee161c47c89050f7604822c3cc6d19891116675864f19dd0cf610686a300aa4bf40ef85070d5a0dfc19e84771a6e479c3dd844508ba2134090d0ed06b2082c878832d024205b40b9837b03260efc44e84ea88bb1ab48bc86cf022e1c2c9cc850f0a9d11163568663153d0cf635683790ace11142e386cb0dbe28bc36a88070c3a0cf2222c6ad00aa4bf44c68e4d21da1b3c878880502e60dec85a8444841b0de402a820d177e2ddc2e390b1101a1c3c1bf8bc3226e1874287865f08b64f12106c37906fe08346698c6d19ad083602a92fd0d5a42c440290b5041a38044b090ed21e205cc1bd8445888a1bc2106c5c70e7902167138031810a0c3ca9180850d1a2f842c38085062a0c3c181800f08ba00c41b5856706da2d8c5ac84770d5a0832018c085001e1a6402a89a30d9200c23dacc1f18d2288439fc141200511762c38085062a0c3c1818699001e1b2402a845d134600c222ec95908ba11dc1b885671862302c2e386ad1ee9161e4b980858b0e021400787b50e7e242c02a895f082a5474283846922d61a9c4c3c6cf1307183c403870b0f4a143c758800129c1242e1b6873f971202144af873e8f6b02144af88748b0f0214007895f0f6a548c1c5895f071e0654a4485671216260c1b68c9f0b0e01524c1c56706da2fe45b1490b8716065448589599bb62d6a485c38f032a522402a83710b0f521c2c347b5810a257c4858195010a003c4af856712b22ed43da8b5e92b302144af89588b0f2f843078687071a161a4afc6a317c1242e4af8c528f8b31b462c4085810a546c3e247b58f6a0fd41c58b768f8b0214a90473f86e2308224bc90b0f890b36a15916a810b003c04282cd092e1cfa4b7cbe9065522566a28d3f0c9e350239fc73f112a2eb41b6873e920b27246824895912a171c1b6890508ee34dc3538bb0920b50ac5ef489f96f6227c5c3473f9a2a344c39f8b9d171e227e35384771a6d1cfe6368d18892f125c39f889586da2eaa39fcd13092f0e2c1668497175a2dd43568d3708ee2e8a24bc38b059a21fc1b6849728a634da24bc47708ea34b2166d29f059a125a36ac61d25324ce224bc497177e2f0c327c5c72855125e1b68d2718da34aa166c6a307160b3424b45e588f243fa24bc38b00aa52243648bb516ee1ab485889fb100a1ebc5bb8895071e1ed45d98141096e143c2f243bb8a9e0672166c3bb0c9e0b34360836d1a450eee1b68d26859b0154a448b912a1e00841c6869b071e171c6a786190df614948f789050776125424b83bf29322b1a042c00f02ee0da41668055110e148c1c492150d22021434288070f4a1b52342c6cf0da21aac35685c719c5021694f8195130e5362007c00f130602122a7c5070dd210843bb4085862a0c3c34683030d320154283808503be1ba46238ac106fe105c558805503be141c2b38dc312de4ffc44f87710d0a1e8c3df8493022e4e640cd842102da4bcc9e2441782ee105c27b4085861e526a018c315061e0c7434c80550a0e05fc0bb921509ee148c03f83ff02a2)) (q (ReplayFast.packedGroup 6 0x154283800f010e077c35086e902562f8407f8085032e0dfc1008f65242648bc36588050f5e2d0c1b88b81179a081c50242018ace080435383352186083c19e84e10ace0fd423c879f179d080696e83711239065e5f08b3328fe0dfc36588050f5e065ca3f8c191eca326c50d820718c5065e0cb833d16e22db424a8b60832f2ccca3f86cb100a1ebc22e8c4918da319450e8207183504ae240841681ff003c04380ff06f2015409584d10d422f84283894b04020b341bf8ab1032e4ffa100c055025613440fc837f156213449ff84d10d422f840cbc37117a230246028b8510e6282207fc00f010e021407f812b80aa141c35086e903be15842ad841b084206ec251819d09020dfc44e40ff80aa13446234087810a003c02a8507010e1b2407f869906360c540cb84a5094604ac1b0823904024124107830b111a038a185c36b1115080604280ff0636003c02a85070d32065c252812b0472021c364831506c2128c82482011186038a100c07d00f2220c82f829f1f11065e00786a117c2021c02a800f01fe0c540cb88d50a0e0b343e6836b0402492a0cbc197001e03fc043808500aa2ccc18a93dd100a42d440388c30606141c1668c4328fe159c3fe830b08f2319463494b718210c2e6398c77296e304a166c6991ce605dc2124197801e015407f8085059a23540cb42cd80aa230c0cb42018ace0dc464f40ff801e11fc043808501fe08041c5830b2a460b34a9c430b810e03fc2e39538840303fc043833500aa003c043820101fe0c2c3e280850a0e548c2b386d10542201c10787d1267e0efc251847307ea1e2c5bd84e196f22e0c24ac519226d0cd61b88364861703fc10088d5077503fe0438085092a03fa0f7c5c30b8e324207fc0852a46159c1009489010e1b24042800f00aa141c59988c307764f7440388050fa242d499f83bf094612a4239812b28fe0d8435b90a90ffa1ed4801908903de03fca0d85dd0492414c19a824506161d6a1ddd48900aa0e3c1a1c38d0c9d08060078087010a0eec10095230716224c1b58567112a0d0c36882a1100a083c85a8b9d1732153c5c643438b8e3452100c0852a460eec043800f00aa224c1a180850a0e159c27082010d0a0a844038805041e1f4485a933f077e129c23983f50f162e0c5bd8b790a9f1464a1d42018776021c00788d50d92021410044e18b8e21fc1b243bb810e02141dd8495aa462ccc1c5911e87770214a918087001e02141a188c900aa141c599947f0d96201c3e8933f077e129c24188930d420d8c0b983bb012e474c8b383911ad210a21ddc6a106c605cc34a8b3328fe1b2c40387d12602082c46194892152198c1c882d1018e4fa21b2c5c717590d0e04295230ace0d9404386c9001e125424d812b0d421384150820f111a0e2c24d812b0d420eec32685dd0686423c383874689c3171c966894507750d96043800f092a0e2c449849b025602143508b332872201485a83651286325c6388c6319360eec28c9099191d0d96043800f010a2ccc36484950716126c09586a111860eec32685dd0686553c847434380aa0e2c449849b29121a841a1817306ca0e1c22f434386864b7a24ac0852a46021c3648085001e01541b088930256045ca448495117a05cc1b2846b21b2138446a868508be201c3ba88f30416153a479c3230cfa0c1466044e1801e125445e80870d9202141b08b3328fe230c36f820b09c122f6350836289c3003c449812b00aa52240b9836508d6117c86c854e892b015400786b7010e1b240428361093e126ca4486a11192235424a86a50d82434496690070d96201c3e887e3260247c410784e100b20e3c1b4910520460e3437a928d0602069422f908f086641bc45e908491ab0dc444648c9801e021404388c30d9208061b0820089c3063c37b84e08e7b0a0c39e4495871a125244fc17709ed021e04280872935227628389a10061224e02a8177086a3fb41b491050376147c405c01f25191f5e0eb818f24a51f160bb84350bcb06ec92940878bca021c00786a100aa141c8aa87c50d320c6c18e84a5094639cc1e492d7083643a42ac85610376063c27b85348f8b17949a08055001e141c8aa85e50d42021c1b1803102ee05cc3d5c535018e0e423a3cc070c362ff239ec3f10bd91b562ee827a8cc702cc05883908a9f0b1c1688276884b1a64435954d09ed0eeea44898886cb141c24f818f03261ddc8a5842886c7015428392530376075c1dd4087801e11fc04340318a0e00c40c7855a810f0154283800f0d421ba42f2808507160e341c783c10d320c6c18e836306ca128c739823902a22fdc96b841b0ab2202c043836120be153c84585e320fd021e02a85070d3239cc88290d90d421ba4251842508364b5c349817f0db21b741308087087a250c071443d92320db445540878cc61b5439e85e3087a414480e8ff920ce3c747c0905d00b60ae40d280df006e021a39ecf4b20b641dc8348f93006e07c43f046d59e8641cc8318f8d006e07cc3f04663a08e412c2f1904c87830e3c1c6838b00aa141c35086e92912193c00f8fed0cc6063c9d784730d22252c1e086d88cc7156c2b086f70836252c25186d908e60f062df88c3128623ac49583c11119193e283845f0bcf15642b0852523fd11be233846f25411796042800f00aa1344a4d454f9802326467f8e251f76) (q (ReplayFast.packedGroup 6 0x273229cc0c1017a0dfc29988c30d22485429c4a01926a130c49549fd86fe272449a496982b2150a1fcc93507f21454289896893eb214c28a8840939b24d44a580050d7627264958515129d270e2648d288e17143c3854717a52e1b3206ac0d701aa0e5a37ec0370dfa1c5a4d6d28b00d5269e94a86ca93471f443f19271134355441058283055d263630882f50ce1262630591f88f7b18143de433d81360cf244fc501113d149e27f8526846b185c11a49878c2648aa111c615044510ae27e925081070334041442988561b9c21447ef8b3e1fbc9af4983832201524b9c4d91d492586189832c92b30894875491f8416162248ec60d28210b2616492d492333efc797815520051c2e38593389217144c88e4905811e510a47cc69f032123ce03c807f085d235603d807f09ed23261b588c2845f18341e9822e917b1a7c5f0489d8ad62256362824f2805224e2b783cd0b19220e0ef920c90ff02dc29945af8b5e1a6a439c6c50b71105e1ea8416844715c4111858e9017042c0cf41a1834206740839292882b43bc20a8e3486074eb418147db89c219ca3e6c6390bf91f1641a8ef126f63b123dec6330bf91ed603d807d06d11eae82f906d05363e223abc07f0ead1e7e0ba8125033d1e2e34894028eb714cc27a4757875a00ba3a3c7071f623b240ac8f9a8e270bd415a47078e0e3b740af8fe08e0f054c0aa8ef88d6f1a5427b43c381620f0a342c2d50cad193e35387132245125636284950d3517e6a33946082230d2c088869a8bc3163c34b832a8b0f163c34b856f0ae20cbc2bec125005d153e5378ba489cf0c44189802e882f0f3420b4495862e1252270c0b3016a195a24ac319005d117677084b31e7911162228a49099e35ba222c4cd0992293a21ec6a7217110961b58c4888431a9c3ab4417825a104220ac5151c19104699a832f062200ba1fcc9ad132e14444be42cb8a1e0b2a1e0c09b262d0eee68b8d07099234321b2cfcf2a0d0d8e3be881e8687141c8aa41098212042c34d433d8a1a474219ac50109e10c6e047819c86071aa471142f384520aca165c5f90dfd07e637a869a83bb1a7c30590c483af1a7c796419b8c16064628386e88257023c17982b0812f1ef41954031806235ea042cd07097e341c2668a368063362c2608a5a8043003c25d802100aa141c0ef855b03761584231846b06fe14d40bb81f9033a1a3404b842126b5008600784bb00aa141c010831529122e4401880850c1e11a45f085610ab21a1c0ee81d7025606441b48fed0596007c870814b21c619cc138834a810b00841c5808506360c0c0cd800f1b7a1a9c18a84bb00aa141c096832f0952082c1df92af1b710c6e00784bb00420214018838b060608342c38bb1175a2e845d1851904210c0e00784bb00420c0c9a0949a86070214010820d862a247a042c00f00420214a91800f004202141c5820d04020c0c25f837118d231b463243038606159c2e38c6d18b2374c1078a0a841b003c0108085293612ec9a0408587160214100820d01c500c618a805502ee00c488283691fda118c00f8f68841b083425f84cd14f231b453a420d841a31b4181cdcf098e29a2106ca6d098e374a018c17706d23fb4018828f110d03fe1068d74810b12ec93f80ff097649fc04240879af229642608d888043003c25d80550a0e0084307846917c215842ac868d03ae10540439253032204ae21691d707f24392043c05517c21a3420a81d703ba11a4307838d0a4a338409581911f89008600784bb00aa00841818087088a0c6c5d88bab0d4e0d9425d85070ace0cf43668ac7100a0efc25184730ee20cd41828b788637003c25d80210606021c222831a867b1e7c5b64087810e0084100800e810f0084043800e86070c0c18d8ba1066b131c4fc431b8e0a131c1b88a0e8617008c4de430389760154283830f059a04b41dd832f0952082c1df8945255e1aac49542cd810e08065cf84bf1741038e6ba84bf1b09021e04384bf0401021e6b684c7149100860438021293500c602a81bb03ae157a010c021001e0b3418580550a0e12ec44680310d32128ca4580e280630154283915506061a741b181730f5600c2185c2cd010e003c19a8aae860701542838481113e104425142cd810e269a010c02100aa021c00784bb0a0e223419a8b9f07821a64251889101c500860438021293504ae7f6880b06d10086043800f09760084095929f041b0c2c52a412b80aa250c28383c10d32128c21e80e28043003c25d8055010e141c8aa8567025628e40ca80210d320c0c18e89a306e230ec23b820d0ab615842878421033a05b427387bb0fb6303435c8c38841b141c0eb89bd068506561b888c2825712ec02a850707821a6418d8e7309460dc41e488c3118e5192010c6bb0d3a0654010857d2a1d021e007820d010e12ec19e82cd00aa04ac231830f0d46141c8aa954306c6156c0b98534867b0c3c02a87d7065a0d74166c0ff1af20b3452c433593f213045d0430b89823612166c4c104030db4684419786da2232043c00f0976021c35d8e0e810f0834043800e825701542838561061e015428381d724a605dc1c880c70a6a1562043c08701ff2f045e884c11411021e106800f010a1a8c1878021032a1aec2f0950e810b4a8c4fe84c106da2912010c1951722522402a86910042543a007c08706f2) (ReplayFast.packedGroup 6 0x78c76647e18b7e409c25d8797016e02b403f807900fa3af478d8995135609547818d0104b600ec0f9829f055a3c94417888b114a1f840e2800f03c63bd24d5c07d00fe3c6c03d8eed0b2e01bc2df8f0f0b6e0af40fb86f9234e3d124cac07f00f23af405b80d31eee3d041cd916691373adc77e82a31e2d1e5e360857315b1160603f807d00f616fc79b8f191dd616043cb89ab0dce46ac4e385e311363cfc37c8a2f09fe26524d5cb87171a1b0437c89aa971b2e1c5c688d5171f02ec05b8534971b01f403d93d6970f01ec775807f170d26ae03e8f1900fe3cdc79f85b30bc615cc4e3489b80fa3c6403f8f370bc63cfc05d80b913564c0c8d647978b7e1af444d86da8eab1e5c3aa489b8d7a01f478c80790b7e2e1412d825511363c8c1568f01052e20ba5c2c07b00fa16e44ebc69706d1226e05b802306ae054476c807d1e3201e412d82551e460ab47808297113622122c0c0b7015a008c4a0894d170a16044eb835f06ba0d5c0a88ed910762e34779930303d52e36011801502a6056c763913b1e71275e49c85c1128d160603c807f002a01f40128f3512721604780835d04c608e498391d09357275c05d80b7135614cc79d851512f52e1e27a8a2f13292e162df88370db602ec05c8025264e1afc32b825116fb3cfc2cd8f0c8f13184c3c4458d8c2616325bdc27b00820ad25bbc509079e4e2c4c34b7399fa4cfa28fc3fb0a3e13c25b8c61524712dbe03e807f23412db611282ae96d71144856420587e208125b4c0e9102d09160f8824496cb13345074b6383be156a3e6cc4d186d1b8e34486e30f992d862668a570b8e294258ccd710b8e35da56acb19023a2b5231fc63f0ce1092e174824b04fd2d761b58d0885930b243374a85950a495a5adc60b0ae617f25acc50912f92d0e2b4861b0b8a4a6a594c2d70d712b9e35091c682231a841a581b70222052a56cc6410b652b2e11486150b1d2b1628483cf09450b2622b82c89583100c9d24ab18d8219042da405980ae016402e8ed88dff144c37f4aaf80a2128a54cc45714751ef62b987bc951b184c2ca4a81919e2a8253fc29326fe487411c4a7d8bae4ed253dc353049e09e253cc509095129d62ed925e94df134436c47178e2e3d4a523c653233e19520c1cf571f46060c7d847179f56060c7d046658e2e19924dbc9b71166083c47147278ea61c9a522c329073d28ee16a8652900320040b18159200528e651c816302b23ff251cced502b63ca251bc503239128be79d84e31e6d27f62c589fc837306e40a74a219f2a05647604a1b80ea01cc7b1406d83e60a5c0364a15967227a40e88aee9423053c0a680b1002e43624f0c515142207440e589e0942328dc0e38ae69417282c6a88a47038e2bda505ca0b168207145464a0b83a2072c4f849698c1a25a229ec6070a7928262b59432940f010413b4a0588064762500c7a527812056354881492d7035c4b5806a85a70b4c0fd49fd80a608e24e9c4c3186927360969126934304b4920497d8c12455231bd4490c6e17ea4bbc7d5104125a617d85d70ce1255620284f091f70d644ac48e78a12489a467d32b22c64f7a45bcd0106be17641aa874904f1216e1a691268fb30d348e046b98ace1f0c3ec89a10b0919a6029875681530ae49b240a7835601ec0789150802302a405380a300210f7e21c83a707bd14f62b685fc8a7718d433844ab8c6a17f223dc32127bd0f8e49583f908f624d40328061116e1ae442d8005204e434c28786fb07c612ac1f18005126a14ec29e8669028220e2334c0610cd2403242dc8b711860c1449a885b129620e40a092ea90b7130c4e646b9916e0fe426d88c310720504002850f126a144435c830506761dec3d29369124e24c41bf843510b522de1fc837f07f222dc1c588e6916f0fe41b5838b116d14ee03280611fc212cc81d43f987f214ec427c6c909b521062b989888ff305540af8fe28e1b1ac4386916c8a77252c29cc935139200121fcc0c1017a14cc23d893500c2017c29d83f90a721fe4420884f108b27d40024841898a24623fcc6dd12ed14e6030805f0a72210426789188a73018402f84c3123227d484343f9926a253c3fc88452246201485a916d0ff2253c4229123100e1e9429d80c1017a14cc057806100be233c38483f9248225544208747023a0794249817f08e614e2422ca010ff324d44a787f90a2a00144a547f98ff224d429d8977000a0fe49208955099621123fcc94f0a76030405e853300c2017c3fc88410e8e0f8e05e80af07c51fe649a806500c214540028f47201e3e740aa884e8a77030405e8533003a004c3fc897d11f614ec429813112d2274c002843507f125a64be80c1017a14cc49a8061230a203c21a87cb07f23d1c4b4900e8a7727f449a44ab895a12ac29d8fda93fb131442948fb803a004c09b47f9803a004c09b892b13fa0fe450280c1017a14cc7a38005126a02bc0308a07109e1314807814102b223ec3fc903e940f01940309005210e12bc83d4a05926a130c38449fd818202f42998481003a004c90a8130939b1314427486d8d22305229cd21510d911ee464853881ef03dc23d84b6932f08fc2d145398a72240247fc5012a311fbe22081f10fdd14e649a89cd13fa0dfc29c8a0512fa265c4298479216620143d7910106f223fa502ca0513fa1c244e64a059402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec05b807f00f61d6a006c139001904fe1788670827302ec01383e681fb182c8d540cf8c2e4312006c0110019033603c807d25e101668d685fe801b00344a685bf019a01640e180cf016e008c0a880ad002a01ec09881e31076019c07e815502be3f4a07eca211f3d036e05c80b7028e0e4202cc059019f1ffc2df80cd016e02b40f587390a0e02e405b802307221aec53789bc80b316fc06680b7015a078c02c40cd80fa01ec09c933680b302ec05c80b7015a033441f915910d6033c02c883b00fe05540af87f91fba138c49940cf80ce20ec0b08706819b0054011813100fe01e403d80fd019e1d7c0668373106503362df80db120602e403c8025038a3d447d480cd00660d5c3c785970b3a09447d340fd802a008c09885bf1056217c06d836b10c9036e05b802306aa0d7c0a8883480b302ec05b886b09a214b2006c147001a16fc02c80db0ad62b2c07e80b9015a0c0433d8253057d03f62b58b6f017601f403d837f06d21a4c17d824c81b700342df80ad017205c402c813f0602183405b839101b6098c07e40db801a016406d80b9004a09442df8837137e3c2c2ce8f2a827f16fc006805901b601f403d837f027d05c6006861500f201f417940db80f201f406d861505e5036e13780110b7e036a07ec82f0b1d036e03e807b06d252d428e405985760162067c1870e2d01661fb801101b6003419f8345074e0dfc1fb80b9004a09445b780b700fe01bc011807d00f616fc8138151019e05c445382b700b23c8c7928f171dd23c2476a8439057a07dc0d287e680b301640068b6f0afe01fc037807d00f60b6414d82dd01fa3b9c78d8ed30b92069421c872c856f01fc03c806f00fa01ec75b8ebd1d763abc75c8eb51d5a07dc21c81a526cd05c603c82b702e23aec2ce8eb4856f3c8c2ce8f0882e3016405d80b900fe01bc03e807b01fa16642ce8f071e1e3b947688f1505360adc21c81a50ca219643b340fd80b201fc03e807b1e6e3c647758f0d1db20af40fb829b034a03f445582870eca1d8c1f9874502e10fde0068011074e0dfc460833f06e2222a1d3c345017202dc03e807b0b7e0e4409fc369027e1a4c99b89be868b00342df8345057e0cfc00883f709be0e9c28ec8e306e222ca26fc37f1246222c41b825509bd0afe03e807b057e0da21fbc56b16de02ec03e807b04ae097c33d83690d2652d4126837f12450d16006856b017202dc2df839307221b042dc833f07ee097c41b834487ef003405c80b707260e442df856b0d8216e419f801107ee20dc12a928f09bf01e403e843b913610ec75982971d7110ee14d829f1dfd0fde1c9949a827f02e40068b6f0176195c0128251027e2df21d3cb6f017602e42e683a70c1a194a09fc59d027d0e9e2b586bd0b725074418434586da22ca19fc07900fa4c32006c0ad002a436400642bf8d264eda15dc0ad002a4362006c00d129a070e2df8738828f0c543da400d801a160405c80b70b7e070c0a3813f0b3a26fc99b8390827f02e405d807d00f604fc32b89d7034d04fe05c802504a201fc787807b00fa04fc78a85991376275c301414781720094128807f00fa1bac15d833f1e0e3c3c09f8f1508720e9c2cc82bf0c62051c3f5433f8b3a250215dc2bb0b3a26fc2ce85bf106e0d7c1ae891506d6236215dc023016e02e401282510576054476842bb8172009412886eb05761be478942bb80f63b940d2807f1e1e0e9c21c84b309c614743e0879b07ed070e34987b4834f02ec05c807f00fa4c4a09fcf070bc63c52006c07d00f604e403e807b0b7e00344eb85b2801b16fc006833f09be04fc21d81a70b0202ec05c80b700fe005403e8025235a28ec30587b5068a0aec0e144df817602e48e7433f80fa01ec4eb813f0876069c0068581016e005401285bf0b721ed41a281c326160aee0088d01136e08e44bd84b31e0904fe03f807d00f604fc9eb84f8827f003409f807f00fa01ec27d93d709ed069e2cb858100fe0aec19f8edb0876137c1d38439034d10ee0068b8e867f00342df80bb016e01fc011807b02a214cc29a834709f61adc43942bb857602dc011814a8577165c2c0807f00f63b2c76f8edb09c610fc1d381a787ee1e740a3c79307c104fe05d887e81b70dac471400d801a16fc41b894c802301f403d923e801b16044a6837f0fc21a742df87970d82165c05b8079004601f403d80db00220d5c09f825504b60ab40a8800d0df23f2434a869725bd0036006807b034e07cc7718f05028e3b3a0d3c07d00f63b9c7698f1f028f10ec3a081a681b716fc813813f04b6033e05b8079019e3ae406d80df22ce3afa067c0d101a6033c79391671ddd04fe360833e80231f841d3843900ba02dc03c802300fa01ec2df813f1dce3adc0a380110df216dc79082551dfa096c01d81511e2e3b4c15d9148802316fc03e87e1027e01ec773814700f23adc1d384390d82165c02e80b700463c7c19f82551dfa00ec0a88ed301fa12cc0089148867f16fc5c241478b2e0ccc19f83410b6e3b4c37c80fd028e3c7a09fc7e1074e10e42df902709761e5c3608597027e2e12417c6970f6904fe02e80b700f2008c03e807b067e095412d8151055a04fc7748eb91dfe3b5401d829f01fa452441788850282004209fc079027e0a6c14b8eb2827f02dc0118151015a20bc4458885114a1d9400781c1027e) (ReplayFast.packedGroup 6 0x16022dec3e70b7908163f1820495ab13244664a6b8ba6043a52fc22905e2287ea4e8b63083a0ad20b1c1c502c63b0a509c5e32111087610e8227005d1d9e3b38a5f023e284a4f7c9ef15aa046c08c8c5693df29ac4f7811f143d2cce5998c4695a711a433b4a8b95a6352c59d81c51511290e5458a43039627b25c8c9dd15c6074457f4b8f84524fb25c6d40516892e1e1b58c42970b0dac61c4b7d882a393a318c0f10c61074e47181d292ef17044bb4b638c1a3d825afc6b118c118de30286368f171a543c540218afe0082007c57f001d2b262818ac890ff1a2443f48598a0a2162598c61726ed2ac62848ca882a34bf40a8451f89f6147a54cc6f91531286e2b98ab08957181425543038d920c0a389c6110e2506ae27e9202831f063c0d549958c0e46f2260c07114350a1626082848f17121c3c54097861e025a103c6b1040d043e1c28cae802f005c08743038d4e0c0a043c995010d1d0e30a8742962f183ca244b139afa366428a8d8c87e70fcc13f4b0d89de439256cc691203121fe347869710fd2b4e56981c703a22bc2569d11914812b3e2679441225d26de30c940e8e67142486a45418c222b9a0e9c0cf00a9068e0a087e082a70be40ed839e824726344db87fe81ef45dc8c240dd88ea1aac26486cf1386201c402880f0f4a1ebc3e5818721e612dc07b8541007a068c0a9812301ba1ccc0e941b183624642564c4d109492a8e283927294df185c5734a2fa5321b32510c507221928661df95169417141c5b14631889618c239fc4c70e7d2826a1684f093d3046c9e5818693af141459849c78c1e28da0e4c61505da07224dfc9bf1cf6189474049bf8c3a188c73b49bd9cfe3a1c30d8e84937740cc80481591e6526de225920d01e218c24d5c5d7159525de2b2909912ee45723f8c7f10cbd26564ca84c7099a35b24caca49097e292a164c2c90ced0d961b295051add0a6e28484a28103020414d8f5a92f70d3c09a4947852208224a0c1771fd924ce13b892385a2094248fc1b507210d461a891c092330d6c19586930db91f1e26886e0831b1ee43e3818d0a852456105896691c7182486245b18c0e16c246cc5630cf24c442fe48c78d6e1a5450244c389864612460d199233922ce2e38dc291570be41cf464b898e24aa292c1bb0df214940ce845702ee14d2292c5010a0e3de2151c6c10a4a192c37d408181020a6c7f482a31fe90f9e1da83e6914f00640148132914b04a40928906913701448d242d985b2226c08d811f1431226e532811918a122461ae925c9117481c1198740882308cc2084885820e05f20d5c107035605f243fc3b507d521e61ac937e90cb282c0f3902e90bf105473346d78c121b5a42cc68721a920fe20191ba8b33166425a457b8af61ada41dc5c70efd20d6305828d056508c60948230906718441139110905f04a491a482b8906225231fc2e90c7d200631988408fff184417a86768ff318e48d447e7a5f616421e8c3d1272d1f8636881650e76203a3e0c117246d1ef61128d6a8f3b185c15a4231846248d23cdc27b04160a823cbc02b003604c23c7c78f02360474569478f962e046462a47678ec62c3408c8c4a8ec7046c08e8ac88ebf01fc22792d282c314445ec41579232055c7cc81611dad055e0ae81571d891d6e2b9856d0bb91d4e2299544853f200414f47458626049491b47418c2a164a396c3f10679193e0a084c70c9d1c763498691025a075419783bf123d1806305828d0c011c5e09781e924691ade20191be8cf708c4097832e8caf182430b80548ca7039c04e43c18c2e0f02328c61504522822318c2d525b1178e96192cd274e36fa2e6c64d0caa114430045c9a7363efa2c0c60923a900e601c84e2843307c401b84e304321d4c38e4245848a00dc2c045b18ada164a2d7c50508e116b620384ff09e516ae2d685b10d35169e2d585ae8b4b1bec34785fa8b03451c035452d876a432228ec3b12511138e06c806a89bf169c2d244398656449c027813287ef18441788b6c87e707ec140429fa05e3bc40ae8fd882c705740b081631f2d0a6e14d829f052e3d7214dcf5905363faa1d6c54f175d0e9e1d383ad1556047455143ad8232046c5af43a793f6276408f89f286af143421343458a4a470a0a3c14705650cfe1d683d685e706d41b442d993d22c4c08e8ace857f082c9ac42bb8a6204e406442b78d6252ca126c36d06de2aa20d3c12d034d070e127827e834f142ca2b419980fe01f48ce418788ea12fc24941838c26061a0c0c4770236124a0b8c34f224d033603c807d0c224bb205bc07900fa4bb2006c011001a231a056c181030500361b9800d015a01e403d80cd033202da066c31f015a008c00a8170816f0dac1b8886526162162006c00d016e03320c3c509079e23ca0b8c7ff02610336056831f06e61ffc43c40ad815a251c00888c7001a02de2df85c70b8a24e44a0856b15960dc444840ad816e02b406681eb03ca0546985807d0f6a01541bf86970f7a069a066c171002203340a88147030e01e403e91b2828f00540128146819b05440088015004a070c0668238838705c4008807900fa0ab40c3d29106e20db4460417182a200440568015004a16fc985823905f60e6c812406d81be01b20a8c5bf0d3e18340a8839d219e19da0a8c60d0d3e02dc056819103c5051e17882388273)) (q (ReplayFast.packedGroup 6 0x12cc1f081170a6a24d4604806300be249c495827f0d563014937453580720074009875d026512ce01c892706b220e446193cd12551106385894e87c3018402f883909b2055a1d1c50f14150e161f7805485b7183c91341eb83d60cba122c03900c6017c1768c24826f249c4958039015e0194030805f003a004c09b88c307c630440ab811d03be4654259421183be04c20f5c699275d073609681d4832f186ca58405d8b8a30a201cc9011826065ca46835d0072073401c805d127a52340cb834f11d60d744a584bb2162251440387d10d46136428586e903d6184c49b41eb825a142c9ef934904160efc8fe8699094d073626c89c709b5058e30a8ae680bb065c02e859c81ef08948fe405d925600e425d806500c6017c8c2880d0e1e01742db86190f5a253c1c286c1128a4db42dc89370ac62cb42e382d70f3502fe0e880f680bb174c4a285bf007212ec4809185101a1c3c36480bd015e136426d86a10a06017405f865f2962116c446855d019e078a05fc05d032e165c2e98945048a24dc364803909b216fc25d8901230a201c3e8806500c618649a2894f0c3a250c2b990bd0d8a0d841b7871d10cd0176364803909b6165c12289370ba625142df84bb018202f428780bf02c6186432e805d129e14d41088b99128501762878839104a24048c288110f0e20143d786ab0b2e2fac290894312622b1c3108479072e12d40e681c100b9058e364803909b6136428186a10ba625142df84bb12024614406870f2962435444640bf8d9200e426d854b0a9a065c2e9894509b209c42df84bb12024614406870f2766197c85382db0c32223441c890100c2017c53788670b3e07144b58faf02aa3bda01cc1971202030405781eb0daa02fc2df8271128a24f413583a30072116c2d7892b0d56199416e888d0c2e1e749138162874717544a5403983d602fc1228039125509162e7893c807300e405f819704e2250c135872b26b2223201cc0bf0b7e065c35586cd100e1f4413881eb00ca018c02f8839126e131c9808ac7048a187c22083a307c21fbc3cc8f1120ae1c7c01c42458e5602fc2df81970d9a201c3f18271126e2234135955105063d5205fc6d503d60194031806100be206c2db8619017e2fac360936d107a20e44a2892b128624dc26386ab0b8e1b7c80890591e9228bc0a080d7048920f640d86d5017e409c4a540bf97fa252c0cb8bfd017e019403185b70182291c36283610d22232449584c7097e20f48f08c2291931eb44a7481b83d624f236ac1eb10361b541c2893c9037174c49e46d583d61b544a781eb129620e449e864b0f5b018c03285b70e0f186421e46d5a21e24f22cfc617003a004c8e5813282c7230c41c8901017a02bc030805f003a004c0b141eb83d6065c2cec90112960d7446441eb8b3e07ac4a289370daa167411487ac8b3b1714031805f276a09ec2ce89428dab065c138826b126e1aa42e286cd0e56223430a88070fc60abc141948126b2250a2cec2d7185107ae0f58807107242cc49541eb8b3e24043d281eb126e16743068b8f0a5e546a0f5c59f0b3a07ac41c459d8bae24da0f5c6d50c1e249c51b80bd015e0194031893526e607ac26790292076167482046d5877e1b5480b938c8dab133405e80af00c2017c49a81eb0e0e511a2cfc6d5107252342cf881b1289239e26381c50345206e0cb834f0b86239c05e80af00c2017c49384cd0c1e16ec40d81e30e8d239e475890100c224ac263814106de404480988670cce2b9a0b1c1e310ce04c408c81630e8d167e0cb86d510720d3c475894511ce249c266903d0b3d239e30788e68dab139440387d10afe1b242cb806300be19649ef820b17f20b5c36a459f80ca018c030859f1fe12fe632c84e5101a1c3c2e1857f0d92165c5968619107217743258bf898531aa430d8a2e8f3b026c3ce4c25844a09da611c90106de209a60ec54d26e912ce7cc8fbd09663f0260dc12d03aa306634c832c982b045c0c34c1386de219a608c06100be1f1441c4c0f89f61572604c92b097e249a602c5bf1df5065e48081971191300e26883e2832f2404875836b118608940cb4bfd818202fc03280630d7a473a5fdc611244d2fe60328063212d1566281855897ef136c14f4bf38c36197a5f5c06500c615cc32080f48b3f167c80545838aca17042c14bd1898e448a18dc1db06352d9e34c848905220da2566c60b24364892434c869159a2d9a5a0c48102252cae08d8186963f00ac00e8171215635aa418cb2b163e14645a04773a8e62f4463540d381a63e1c06f8f8481a70344069906a8e6b184c41843c78e6a1dcc1e34441a12a1974838405d87460174220916097cf1a6c244c489090e00ba5f2d08b0cba41b2077c0ef073a0c025efc55b0c6215622f4c5d90e710a5e36688070fc628bc14b85e896871aa45a144518c0211444c442bf85ae0afa5eecd1517b70dac6224bd9899e03da5ebc373191125ae7ef8fe71d9a3f5c7cb865d006a25aa5eac28d231d2f4e03e93d497a350646414bcf8a2614446c54bcba1f6528c90c4bc7a16242dc8f44a1d8bc6177484449ed8f1e27b408f8a1c978b03cc23849bf8bf2368c2628a58937b26fc4de4bc38a0a11a45e0c677085a0394026453d851a14f25dfc699090612145f491fc976f17e46c44bb58d261a5c2da404d885a01342134b998806) (ReplayFast.packedGroup 6 0xe940c2872b8d3a074a1d2c7b71a1e06143f7872b1a1e1a74a8a8a3310362b8c08d90bf0c12342468992f70f521f0c1d293009037343c3f7c69d0a0e1bea3d6c7ad04991ede3db87ef0e15205608f811b141d1fbe3db824d0f5a06123dbc1850d3a074c0c2869d0a0e1bec1b5836d187e2e9c3d6c30f1121192e0ca8988854308943de923514a253c465d418585421eb43f7939b09fe2054332864b0f321edc1b78d0d030a342a3dbc30f0f3609343dd86ab08ea2c1c57f8afd0f6e46040b69224902b4e6c6d68d0f1b02366c5808d8f0396202ea88879b0f911fbe28282a08f5b1434150c2a10f591f861b78b068f6f171c36588071962344c3dac36f1609179e35a8d0e8543179c32b82a11a120dac2dd8c388543179c32b87b527360a8468b836b0b76311a150c4750cae1aac3f0830f0542008404d87ef1b4242443db47ef8b8e1b2c40390911962367a3f0cbdd0b8e1b2c2c08c211a1a1754653458186d6546c2ea8c3c854311d432b82a11a2a36841b68bad013642441c590b119810a86187879b0f760c7c355847502fe171c36589a7100e045c3e8923d065e0efc10593df0542158c3f0858106da343468880dd0c82144436b8d0a8b032e945d486410b021b5c1f890a317451f8604d83e508a22f145ea47b7a166295a3dad39b1a1e36046cd86571b5a11d41b68ba7013642448c245e78bce1eb63cc86a321aa09323cdc6ab097e479a126c24d15c60dd45c447998e161cae571871f86e63082385c36b28b1199668b836f1611179e00186650df61a343da838f071a117c26c80030bcd1bee86a88e300411b5668b86b786d6311a332c6651a1d1ad61b78b008ccb0dac61f86a321aa4ac21f0c5db07c1192e684863d86de2bea310c609080613fca2690fa8c3f159435a863c814f000c04d927907ca0cf4053819e8bab026c848454b8c6a183c2a5840b0cdd16be1b58c3e831b11a4307809b07820bc4a2492e123ad0626286897c830b14440c488cd22421e8c0c287b6831306240c692b48b4b0bb43ce459f8c2e026c159459d8e1e2ca4330458b9982171c661457d9a2a171c68b455587ca0cf43ce80f3242d152e00186050c6a19bc02f91b90e62169229dc22505da0d64198828122ae0e7a151c003268a0a8c30c82d503664d3a29cc69f00c914d60018a0502f64864201860506ce23042ff90e108da02349c844c989920d9c50244c98c12100c35b85ff0ae6457a122d2190d2a0912259c481088305dc502441b934204b460e43e3822e48d21f0c4d5204d0ebe1b68bac848b13fc20186b706ce13d2108c0030912255401741a39586083c580419580064662060c0030a424bfc5ef80c082af0dcc57d41378c822102060c5210df502f6118801e815f000c4b7406589fe204a030c9bf176d017e302853a80730a2c286809b00720ebc1dc91d08073000c01783671015007e00189c1242a0a2c244401d8c1e07b2009c3c90535001600181290af9000e01c8003003e000c01c835f00ca20e4002803900c2017c00e801302ae084414f4065800a000c2688136800b000c0028038803f0d6c875803900060d7c0608003003e02bc05e8061032a017c0d1829f02ae04b40f28503244e1b8436e869124b2162c35e90d30416183c4a7893700ca25120d1c039003e000c2688005926a00141bf89c8832b00e400f8003032a134449a800506fe27d20cac00321a606544228934832b00e400186e10dba1af434890d3003e082c92c858b14ea0652060c01f0072000c00e801307c6300c36e80c10d22077c09893ae803f082c01c8003003a004c09b81a31072091493b8133003e20dc990894f127a220ca748945119e24da122c039003a004c0ef81bd82664dfa0d1c00309aa434c0d14137826e20e20d1c5390005065642588531092233c42640c1807249b4001401fa27e00e2001c03900060bb400f8359032a223200fc839000600e400f80c105da22341ce9277025a0652060c94b000600e4030805f0966030426e8839073a0a7a060c839003e252c259803903be018402f84d9053d0196467893c80c7131c0d1401f800600e443382ed0a95000e4a58065000600e4030805f06b20914060875d073e155c00f853502ae20b41ba8826803f000c060803906b20e7c2ab86a3219e1554122875d00be018c13b80bd003e106c25484a307f20c9c5a08fec8183000c060936f23950306001894b07c224d42df803908b6030405784710242174c0de84c908821512264c4c9124d11063e48809268624f221bc23305690fe6304922887c300e4031805f06b209fa069c20b1029000e001894b01a6019603280391072230c49583e106f223aa1f0d185100a1de418292f881a721e401c40039296000c032c64b1071000e08b83e107f2140c01c806300be000c9e2855d0b3e06f413f85bf00ca20e492287e080cb0de401c400387f20f84220820b00720194031805f003a004c2ce859f02622914122822d0a9a206449b906d20f23cbc840905301a6259c15c84370005167e01c801d00264c222cec117007204b43ae88c306a623ac85891291d05110601c806300be0074009827b04ee16fc1ac813103be1ddc1bf844087f300e41fc835907c50fe61fc83e109b60f8c196869922b5152e1ba888c87f30f8401c854b06fe0fe22a5c0bd015e018402f812d03ca2fdc41c43e19296))) (q (q (ReplayFast.packedGroup 6 0xefc6de89890c8a1434053457da7be109610585a48837034c0ea8daf198a229c4528a5b100a1de4356841b21861a0497c8d8a88370c3c37943af8de64c02150c50d0df507560ea858b0d5a0a841d78d0f0afa34542ce824c875f075435a83af06de501a1d7c1d505421f843bf86190c4618741b6836f15522c0c4208b04854307540698b0b06de34620eac2a103aa106c0ea84250b161ab41d7864a8e3b12fc6c3464b9a2a30841b88b890b3b45d440290b50efe4cac92b86191a222104689441b96660dac2be43af97b645d440290b523d21864356932b24ae0dac7388c411082310a0eac2a101a6036c18781d502ee106c3cf41d58542109406980db075e142c09681d50b8e20f46ca84a5097616720eac425061e0ebc8fe820b025a4dfc15080d301b6162c356864b1b2a4abc1df883d03a9192e8ba8805216a447428c8d8722ea20143bc90b5100e1f44105812d0d5a4cac957871d21860efc2b1868103aa43d413584830476500c6c143af854210941d785c71b2a23042ced1231336361a1d7c2a1084a162c8ba83af1a16266c68443afa2ea201485a88070fa2034c06d91e90c32192c6ca8d7710ce48d410593011b720ebc18782310b39219e08b813b14ad192e40290b523d21864356932b24ae192c6c88d93108222ba325c6ad100a42d492b91e90c32447406980db0a320db45d0830f046236142ced22502ea192a150cd0f0b5e109406980db0542142c096841b1b1e167443387088b3b14646c042a1861e10942c58d0f1b56034c6b882a11b1e05dc929808703762f1c560861d1b510a861b682a1174d10962c586ad01a636bc6e088a71a321674212850b1b82036c187812d23fa082c95783bf107a129a2cecd19084a35ec452880d100e346406d830f0b3a36640bb879f9286494c04381bb1582003a2cec36d176208c404d86170b3a18644a2850d0f3e192c6de494588ee0c3c65884cd14b516763878b2d0b3a0b5c5ea8dbc886b0dbc56d441b890210d420d9548928705dc18785e50179162e0698cc5198232ec2c58ca306da2dd449ec77f0c32188c30e8cbd108232fa49bc633246524d63078ad2837306e480149319d1a2be23fdc4690ff524ae58985130a3235fa493c1a71079241e09681a7107a4eba481c09b0a1a0672386c1410e1924062898d9a91d720f425248c98c3a1672310d0fb1796188434a844b0dad230e65984cd144520e60ef92fd1072282a1d1c3a3210523065b08b189167162c65d48a781a636bc4598dc0914b1b348ba86ad198922663218645019101a601b806883032d4c0c0488d974e0dd4580488b988215061b88ba8870b1504350850b0709219e41e898a90c318448e5443b86e6283a040c08102ba10ea426c50321a9034e1bf80d28e670dcc62240d3909a034c3508733049921560e2889883c702d406281e2909b0dfc426485386e230fa426c0d30a161a8442686fb1a1d2136069850b0d421bec9588a6f01a520ae6238a0f098e30e213ccdad14a2131c6c0410382062e92075c24926c5011e13e8279008e03aa3e6c695105516f634a86990b79034e1bf80d28f53205442a4711986e0dcc57c45d5914e0cba1f0cc3f07770dcc580418da6d2061638884c283032b0c1b88aa881a7034c0c284bb2a5606140c080d327360e943e641858302341c3d481850302341c35181d30f59061606981811ae2341c3d48d070d46073c3d64181830206141f04181831a0604610886101a606340c28d17077606043078c211a1a342423a838b06e22e242ea9454830306340c283bb1a2e034c351860f03a61ba427f8d0b15c609343de8a33194642c4388818090970154126418d830a06341f0c3e101a5000e0018b669093000c5e9484580062f9a244c003091120f60018bbe843b000c10e4631800618c241cc00315450b2600182c88247000c09142fd80060bf2416c003118110460018410904f000c445475f80061d7a412c003120d206e00188a48ff3000c3fc451d80061472334c0030cd1125600184949017000c90342bb80060aea2c3c0030b0d1d5e00187568fdf000c56b44e78006139a20bc003082d117e001845e88df000c23747c980062fa23e1c00328b51e2600187888f6f000c7d9473180064cf238fc00325191c2e00192a085cf000c17344498006112235bc00321551a1e00190e08b77000c39840c980060322017c003005d160600190a8868b0dbc57f418d830a034c0c68b8527360d1438544ab96120dcc623434587161adc23a860f06d616047e5418d81a6183c2dd863d030a4e6c069860f0b761a8c37484ff031a0d146d18a591b2e072c0c0911b2a210d163cd89e90f92293c52681cb2a2106365848b9115fe202c57e418581a60614687818d15c60e9438f418d92060632185c2670ce5073e283939f07de003a0c2c1850f6e1c2a0c2c0d3030a141c3db830b031b000c0e7938d031a1a1c3448021071e0e341a284ab01920d9c88241cf80061484436838f039d1ede06983a58d464e320c2c6b501a616bc2838bfb2561034e0c28d07074a1eb4069931b0f51034e6b88d771af2171c9cd86d1100e1f441b68b9f013615546ba8137106a034c6b94555a67e4c041df820b0aa90e960c283a51a0e1eb61b78af8874b061468383a50f530dac61b43a5830a141c6b886a30df506160c287b7074a2b8c3d6871e874b) (ReplayFast.packedGroup 6 0xdb406a81a90a2e22ea35bc631073d1ad60a5834a8a63160434d40b5816202d42984681816252a233ec6a109021a6a338d23b1039197e1df90f28c770a2c1574387870e0e24064414b861a0d040a581050659167622987b688fb183c5e143a3825e0e8a233c60f0f21114e55784a4859300342df82c8866b2da41cf42c98c1e11a47b882c90ff50c5e353851321f1078e3738670808b19d4865827a802f1b240f180171056061431d804503c6005c61c9185100a16fc62484530b3a093c36287070b6a16dc18b847d0d2a439c233866f0dce1844278916e83c70614022836b1a12078c2638a3283c70614022836b1a1218ec68c859d049e16fc891880508a60cd421e8619062e11f423381e3181e342a229c24f0a1e108430c85b708a60c5a19ad123100a342436285bf0e0e16d42db847d0d2a439c19a8d0a862f093c3628bb50b6a16dc34483e683872d9461b4045849e1b1400685bf06a60bec0918a7b0386011418b8b69024208e231dc24f0d8a16fc31d93470b6a16dc2ba919a8b3b1b2432f84db0bf2167400b8c3913a630f22cecc490b3a0d3c432465f86d6346468689d31a11158e576837517250c5e01483170ac60d2a327c36f1a29192e2e394270b8e1da20c2c6c90bc6192c0c286c9002e2cca325c37306f20614364864f0b3a192c599464f830a171c5c6464b830a171c310c36b1a29179e1b98b4881bb145406e45898a2a02fa27dcc6f18a90e8e093802e818313ec060418586f2179c36481850bc50e06a278c4e830b093c0c286c9001a16fc2c4835303be0e7c41c838107060be425d80c9114e36041d18d8f0a321c222c4c59d2a510e8e3c5851e830b06141d183791a8d0e8e0c283a31ca61714728859d086b0dac63c4185886a16241d18171025a37bc08b8a91030a387a2cec6c5061a003458f8a9a8b1310d464483792a7a10d61d184350b8a05c408b812d002e37ac70d85c5151e06160c292f6802f0d3c00b45638706052a21ac3792a510e8e21a8b4507461ef41ba8bf087470e8c21ac4351601130e3948aec886b171421a834f0f7a005c1ba8bec886b0de41d7c36f06e630aa00bd0eb04561ef43518315001a16fc362824f0696005c0578825076a21ca1d1cbd7168909e6651836b181906ce21a8ca281fb0dc45d640a783aa03f44598279014e06cc59983050b8e295c3278d868367171c6c3835926fe23ec5d681b31b42045c26188070f4a0dd49378b07025a35da0d9c8fb07f2171c5d68021088903f607e8279014e07540d983af0302015400784bb07450ebe0d980d3014e229407e83af030112a61b89492875f1dfc30c860921fa1b5c1d783711876266c61c43af9746266c5d041b381a6229440387d104f2075418781b309520ebc6dc44a98366034c05388a501fa09e43538021096612a22a7c01106b21fbc0f0c1e1115512ce40290b524ad12a65d583751609116e18790ed06b2106e11590f126fe081e08381328367034c05388a5101e1f2c40287af100e1f4407e8279036633045d6841b1aee295c222830f0a1647f409684b3041636542c483bf0952361c25d820688371c7420d444586ea2c1a20dc60924523684a71923d1b2a0efc31041b383660d5e30491ca836706cc0ea80d3014e2294406870f01fa09e4353830f21da082c861856306b2182491480d30836116c32f86190dae433426e84451256421a0d9c1d501a6029c452880d0e1e09e4353860900220c3c876835904164dfc95786b7077e4e84200861903660d5a20dc011061e1a8c87683590456087c10589670a9e16042aa84db00c2106a2aacb0306ea2ea22a7c30f21da0d64269877f0c32167484485550a9d167613384df075a15561ba893089bf2f94840441ba112420413384df17c903f620d80fd160e07541b988fb188903f60ea80a704f2034c452880d083603f430b88c9160a0dcc47d8c4281fb09e420d80d3014e22940ea85550b3a0a34942884101fa18b22cec8fb0b172c0c1b98c408aab203438788070fa2188c9ef82bf1659106e53780d3014e2294403827903aa106c6bb871d1aee1f8c3e8923d077e0cf430b809b07e215546d9864b1b724c048f1820b206915564b389e5041620d46dc441b814e07542c5939b03aa029c13c80d3114a162c20d859d0c96201c2c582ed11f61dd43e885550f3a35d46218a5504164cea325c0fd0b49167606985dd05da16746d8864d09ba427a2cec28d265d162e97e837d06f6420c287845f2789106e49e8cc084f3106c65d80a703aa24e43538279174e0dc41ba8c3f16020c3c1ac90ed26fe2944115821f022e04b46b888c122f2448c6c7859d0a0205dc244922284f309e4580837311f630fa13ccdab0b1609e489145a58c160a34420812b0c59162e35388050b4a42d42c5441b9b56029c0ea80d3114a106c61f8805216a1a9c1b9837116022e9c2c585a59272182c146812b0b4a369c321c8410c5b190c3f745a5900a42d4406870f21325024287845b13824f144808d8e8837029c6d5841b174e0dd4580857d27b236a22cec62d100915f635188e28837034c05388a5100a42d46d586a70afa369c20d858ba4ae36a220dc41b108115f64028425a16a4caa20dc6190efd029e0ea80d31b5e229c20d8c491b82331445288070fa21ab41b98b0b06e22ec42be8db7084a0dc45d8867d21864abc98081170ac6)) (q (ReplayFast.packedGroup 6 0x22f402385bf05e2164415585c32a4d0f860918611008e16fc2c585c305e216241f045bb84521e722ccc69f019d16464c687ff06fe112c8c4932e8b1b184452f45898452287a2adc0470302015428393ef1116170ca9644678a820dc41a94461960617145834421802e32f42e28cc087eb35cc2e28d76808f005c02386c907ea10840534445888a2eb222ac36d1a1d105e30b91ca839f105c0e74437879a0c441d144218b7e01162b5804487eb397c023c0470ca2011c091822d008e16fc39a42c98d9e201c3d286130b1a4ddc1df8eb11b2904fe1ac84d9107104ee11687348247011c04bcfe50301011e06980170d92029c364804709760b249cd4047812e18440238daf1b02048c68787090a1e14646c7836f08862c02023c0970c22005c00685bf008e04ec1fa813f1af50fd60068017012e011c09d84211b1636f468c82f108ea159c1fa8c4906de08943ce8b0a8843025c023800d002e04ec30885bf027f2f1c30c813e827733146598cb504f20c3c112832f1446045c4f4813b15b6250c65b4047812e18442df8563084210dc0238d7a886f048c6c58dbd11f611d42b383f51891108600b81231989025e2108437012e0634224c3a500a9025e21b812106b2025c22d4437884239a421086c9001a13644348055141628841bd837d08911086007842108b60932091c611001a16fc02381228843003c0c04399982e32b21a9c5c517590d1e9d48a5686830f2c2c6426f8c26163a00bc38b002d03f60848132817f17146884045879e163200bc0fd017e011400b869f0b7e04541378323988a171462041cf845a073a07ec32301fa171405f80170b7e0d041e6889d1b060c0c6db8bd1100a42d42cc856d159615021a0c32301fa171400b85bf132a0d046c18db7275610da1a0c017063e156a191c58901fb011400b85bf064615b456580fc86470e6405f8045064636e46c38dc10c4a131c5e88421100e143c28c87e31b2a06ac1f8899086470114191836b08a90c8e05f80170d3e16fc137c56b0f9a118444a40bf802e045413780bf068e156c00b426f802e01141a080bf802e16fc19185c50b220d4c2b693b51596082c05f830304de0dc45dd40bf802e16fc05f8353864617141a9846706061b3c40290b5060616669d586ef1b6d16461918589863e005c36493a90ab7194421ec3792a4909be08e84cd04dd0c8e00b85bf064615b4565804501f902fe4ca856d017d0c8e02280170b7e0e641a9843d099a0dc41b5832308ab0de46ae443d808a0d4c1cc8e011bf21fb46e78437898e10f21ccc04514ad0d4e02280170b7e1b14127940f26d6115451d43478b8a005c08a8c408683045462243238d521b3c40290b5100e1e9408e905504de0efc10585950c2a301ca0d8bfe86330dc41b98055156909be36788070f4a1dd4341832284bf156c2dd85608497185421b41cf801a16fc2c887e7030b15bc2b883a281ab0e8c2084045802e18342df8a5f002e011445e81850b7e1a7c28283ef01a9072e0028170822b08b46b540ad942a07140e58a86808f0e648f6843c808b073c00b88bd0c1a16fc42785f90c6208bc12581e7008e0d3c4bd8599008a0d043a340458c1a09a486c825f04de16549da84e10089011e0e780170b7e1834110822f0b1222f442786310496079c2fc800d022a4d840828047045a08a42cc86f30082205c13280ad08da19d430c84e110ca40bc210871d13c220c2023c0170b7e18342ca8347008d045600b85bf0c1a08841178589063222f442786310496079c2fc8353045a08a409a85990f8a0104132825715b204541b38fbf0f560e9a2ccc9dd141e292c9108a488b1300342df859886a7005c2df860d0bc2005c30685bf0b1e1a5c34a8589117a213c318824b026a04541b387430f19092e11785bf001a0d4c17d924708da4364125838308691bce7978fbf02be40ba318c3cf24aa2b122ccc02f10160f2c9c24589801a16fc2ca83cb0f11158e9be800d0b7e12fe4c686310ffd10d623684650191083617d9246839f005c0c2cb8b0ad616fc05fc3cb1129005e0c284350d422f8400b80bf086a140c350818506f240ac0c64017817e10d43508185002e08342e18d8314a6131c0e7418d831a158a233c4671b96131c5324467899a12fc5394435830a02fc36484d905910aae1b58d10841b005c2e183791a220dbc58140d588ce183c23482ab178502fe069837901aa16646a380bf0b12083421a4599817e03541bc85991ab60dbc5a3820d22c9166605f80d50e0e1624106836b18be285c28a81d117b1162638380d506d64fcc3de818d86de0db455940bf81aa366c06a8379017e2a546ad8df306d638848598c8d100e05c43d28e12817f03544cf86f3031a02fc53185891b9102fe36480d50de6267c0c684d70d520dac3b485150b3202fc50b476994e2317c0e8834f0f7a0dbc4e1902f1642143c73c8ac1012d06361bc8a3d1a4234c40c68c2b0b330d3c2cc47299ab60dbc5a3459988ea1454354937f022e1e6c937881f0f462d7c3d785988e3b122490c84ff08061a06340804c8e0f035437dc3791a1d1bce06a801706f2354c64287bd2595145e1b78b2283530dd45ca40d5802e170c49f8379030a19646888d9d1b6e24ec3538a53099e07441b79123160620144078811216a1cec3e587872486364447f811702d605943778709072e) (q (ReplayFast.packedGroup 6 0x19447af86d1100e1f441d79301267e04f410583bf09b6185c2848a79053610ac479879701d504f6350884c81d703ac024920481ef0d642e7856b045a539c91880bd80a246ba054d15312c20532033c067003e0d64364937f01520154096813e8153007c008806708b60d649bf830f21d643c41be888509fa120c08380af0d92147c26d83c90945019e47d801f803e02a4425403f93b60dd44fb401f815217e41129235022e0c3c328829501520c7c02386d1100e1f443d287e304c605fc07b801f0bce10fc1bb933f26021d441df803f042a07cc39691e2803f0c3c3de826301ee011c11286d1101e1f2c39d88070f4a48d408b86510152007c033818714c637841518ccc80cf00445388e110bc2337200fc225246a0044131830f1036155400280a90d921ef407b84d7008e43ac368880f0f96201c3d287d122a6045c351801f0d56061c06c933f00ce332c51281d121ee544428780bd1991019e1df86d1100e1e940c38805216a019c530916d14da1b0434d83b90679019e368880f0e760504031816720220e540338271147103660238de319a20a8c533401f844a48d40088263061e1ef407b8231008e1b4440787cb100e1e9408b80a91b0a036466d8cc7144e2b54597801f19b1036611286d1100e1f4499f87e323e24c0491a8011061e206c2aa800507421ef407b87a5022e1a8c06c8cb1119a11cc34d86c1128635f206cc6ad007e1b4440787cb0e7620143bc8dc712a629740e8854502ca05ac06c813d0dfa26b40fa833884c7011c11286d1100e1e9491a81170f7a02a413183d91a12061c5728d1f194a28d40e38062887f352c692926f1a690f663d2836f0c7a061c5878add13be0a8e0e8806284c7089418780110ca202a435180470cf64cd407588250d361b04131843f0546351c5768d31147a0f64394443f808e352c5788d65148234d41ecc515159d098e351830f0022089433d80eb266a209434d86c1008e1b4440290b50ca202a41b7826305462cdc590916d0e510a8e0088225061e19ec99a88250d4603ac34d86a50d922dcc1df84db0535098e5928b5122da2cea054c735015212ec1668907049902a63a3830f00221cd43518597008e4e343b4813b0966008432f86830546514c6908d31147a32b43658475028220144d387af022e12e425b923526fe0f6421f90f104d609541348263089a3fcc22e80a91ffd0a8e1b68bb914062dfc5e490b10d5a05042c8879b08ea20145fa87f50f5e0a8a259c13b0e6a12cc0c6413b8b9e04ea259c7350d464e343ee87430ed21d1c18780470d921dd4a2986cb0dbe12cc10581e3246a048c1c78fed020e03040be477586da0dbc5568aa5155642c423a8d1c8ed30c3c00887350ed220f48fe812d156243c40ba87c88ed31cd4126465f808e1da4a298d551a4a34d432f86ca8ed30db45c08bcd17de2ef4858865f8b9e15ac40394e70f4a197a3a3c30f06971b14127834f0696052e1c4814a8e871d0c5cb837515e11d0e1b6836f156d16f634885bc8e6b1a8c9c686510f7a029e36480a68b73185c04993e28a9f0ef434885b887230bcc1c845318d8214c228fc51f0a9d14c641285308a4308ac028833081831b04060852109b20c3c00885030e2e19f4274882486a7069c1a9471d87461f24198470b861e1a8c8d2889b045648d21e8c31107460f4427342a3aa060a8a383c81d24ad1b3e1c78485871a1c2a20dc41b21d5120e1ac8699090a120c057420985060822361c2ed05011adea728d228d072a446ab8def1c3e42cc1b6880717e21e9411283e325ed15561248554803f143c00f463186ea2ffa1b1c36324ad17860e885e08bcf34c40c38d208bc3150c0b2850f028202f46e488cd1c0d17561f181868b2318745e34589904a19f22adc14d22a612149d7455585160822075c0eb0b01030636080c083df179c0f74517967e0dcc36144c38a2e34ca075c28b01d5119e04a8832875f0ebc261446182f206ec27a444582f213da210c00109e90aae35482aa8593047451841e383c60b220d4c1a9156a0db457741a986de06a21fbc2fb03f70a0413f82d103f50d4e09688ea868f0d4c115821f068d0fd61b88c4287c3003c734435386560cc409484e6868f0014273832c83c70dbc0f142c995ee0dd45ce41e386da2af20e7c30f21d6247c87841238622175205fc1e30d6e19da023c6c9001a16fc023812307c2178c21086ad017e18541118acb0a5e1a5c2b783bf068e48dc08b83a307ea133489840bf808e0f8421086ad02461b242f185bf07ee0d1c0e783f5099a02fc2e2835306da345485d8697059102fe05f8ba8839f08b400681ce817f36cc222836d017d111636494ed0bc50fde1f083f70b8a11121fbc0470aa90f8609186a3008e0f841fb860f13050fde09183f7008e0f842df822d271e1a5c85d824c87ef048c02383e10aaa170c44643e1802e16fc191c61107ee0894178874916f50aae35586ad19bd048e00b86c902460aac053832302c60f82191c2ab008e119c19143e1808e0aac230837306450aae02385bf055631042e18c3f0b1a011c1558c410b8630fc09193fb03010aae09186a10556142c815855a855716fc0c0858d008e162c2e183ba8247011c00b86c902460f84053832304520dcc230879d05da0aac2e286208557011c15543e18246011c1f085891882170c45e8c3e8b13) (ReplayFast.packedGroup 6 0xaac01a86cb100e1e94022861500c600dc69a9235022e233470480cd0d463cb201bc045006a00ec00f804705561b2c02d822d0c2a018c40387a50d461b2426c805d052a011c18f8141042e053c138827504c2428476e8fef1ffa3fc406b803720721d3438c806a80c71a8c0238a671a4a373491a811701b2018c0e28191162903361b78b2480b7011401a803b003e011c15586cb100e1f4402d80cd01be1d0c007951e81bf011c36588070f4a290469a8d551656003c57840cd808e37b45338d251b9a37d4938820b001e48d458a811711cd016e01a8d85008a00d401d801f1aea011c15586cb00b6201a02ed0bf246a384c544405b844a1e942ea403b808e00d43688807188601140b24035808a011c06f80350076007c15586cb100e1e9402d822d00ba0704659405d80b6011c01d801f05561b2c40387e3006a1854066805c81d709c43ce405d997a330402e948105ae0a0c5b640cd8bae0c8a02dc0470076007c15586cb100e00d405380cd00b606ca066c61105e232f40698cbb13461894662403b806a011436484d901be011c1b086d121122034387803b0b9e175c0668cbd16ea065c66040cd8d92136402390890b9e175c11480470da220343ea82ab077232f201dc045006a00ec3f986c909b20d840af805b801e32ea01dc047008a00d405386c909b20d8484485d30c220bc415581d104161b7c1cc403581be011c066803b003e016c1b68ba913f22e8401a8bac80b703ac30a803b045a016c35681670a5e163c1df86970f8244c20b3c0df06de016c066803b003e03ac0b390b1100e1e940b48615045a09c415782830baa2c9c5a184c282cf1ab40b34169845a0cc450c902c82cf08b4045816904e2059a045d32d0c2a022a0b3c745049602540b383bf07c644c20b4c331205a045c1df91308117163c34b81f28077033402d80df2162203438787d50d5a011436484d9008e0d8484480eb0b9e00ec09a8fbf13da0b640cb83d1074d00eea9280450d92136406f836101d615fc1149049052a05fc364836109b20dac04d8f890076022c393821a81d7029c066c0cd049a033422480ea819b03ac00f80df21620c8c2eb80cd06de201485a80d31616506c58140cd81d6089400f83230bae033402d90b1100e1e940698943246a045c0c388cd1af903ae02d80450d92136402383612112175c0af80eb07c1057e09a8fbf029b20543d48ac281d7011436484d9008e0d8484485d71d4a119c286866b07ca0cfc1e0405b81be42c4406870f008a1b2426c804701d6007c02d815f02d2050410b814f04d609d413882610bba0534857836d04762eea0a6c31f052a18545b6828321423fbc7fe8ff11dba07c415c903901ae1d2c3a7914d0ed6090c5a182e280b7037c022814d00b603ac224814d81d6007c35190b1100a42d402283230bae4e346b68d6f22da034c6bd40eb81be42c4406870f0faa1ab402286c909b2011c1b0823704a2053409a80eb1f7e287416c83d104750536022814d10e908ee0cb8b9e829b011406f86c906c208dc26c8047211242c440687d50d5a05342e782290475094636484d914d2085c6e7423b89f60dac11d8c50829b0114364804706c242c440387e30fa205341284237808a1b2426c804706c242242eb93f1008e1b241b08251046e003a128c6c909b2298c10b8dc8846f42c440387e30fa205341c041c186da48d460a8b78835b0b14128415f9b9e372c0cb8b4300ba057c5d9416994ca29a40cb8b4300ba27ec0afc28305ae08947aa405b86de0db45554035828242c4407873b101a1c3c3ea86ad0ad20f641ee81971686186c02e8bf30b460b7c02d823d0eca0a1c0e0876100c605a438d803509c5037e65180450d92011c26c80df003e0d8484485d30b9e029a06fcd0914660114a2980470d96201411b86c909b2050410b814f04d6057c2ee857f1a220c7ca2986cb101a1c3c3ea8d1501be48d48a98fee82bf175c14b414fa022053c8a98a11035a3f347a4815f20810a5e3658805216a3444069941b1a3108de36484d906c2085c51a8a3f141a11d420942178872284439f41f3846e161a06fc56907b22d0c30d805d17e607cc14b80df05c240c410b44398e7e053c8a981ad0de510ae2eb949c839b249c0e644138ad2104a208c36f06da27621eec5690c4e0f742d043d98ad218a44cb43b984763302022c0450772549428586c9124e04b4a4184a5014e0e9426d43d5814e34541e8c22904750ee65378044875f082c0e8c2af056a1d245034185845a060e4c38183030a2dda022c24d10c201120b5caf303a22cf2022c6c902d60d84053804505563d7c58d8229008e1b2c40687d50a2e08ee2b48b430c36017414185a305ae0ab411d8a0682d7029c11483a1079a0f540b584a116e10e8699a81670e821a5c33d4395a65a185444982230b2a0f5406a43778d320f421a0c5d70b190a8e1188788803b11a400e40ef858e03ba131c0d31b5d08c62b78340810707f453f40338066020a10ac30d087107d600887ee82d74cb42084167a65a209a0b2c36b1a4a29045008d34829b159c99f814d26010116075850b008a4fbc350804501d61b240338361008e174c84484db273e0f82022c13d0b9e01120a6c3bf041604fe2cf873d067904f636481d481d7019c07586c906c2011c26c90890ba6173c0ea40eb80ce1e3403386c9008e))))) (q (q (q (ReplayFast.packedGroup 6 0x4841bc8011043e061c241822d0a061a8c07b9259064e13442a6855701e609fc33385d301a61b1c0fa869b076a1c8c22c40f384b2248c2d3867480cf00440418067020a02ba033c08300c2019c92c80110905019e47d80610106140c07b806709a20de4079822d014e36ec0d98d8881e701842ab8061073e03cc00884630fdd03ee53b8a830a322a82033c2a9229d018687580831cbe019c07f80fb045a178c2ee806080cf23ec03380ff21ba081207fc4db01f71b24041839301fe03ea030c0d300c2193484f816582ca05a20c3c4e703a103de60c84a6817b1424217408386b243ac041835904ca0cd2041c6a30106048410a81870c0a0d64875822b03e208b40de81af046e19cc53a80870c6a0fe487d81b1052d020e10a8359030e03dc04187d9024602f414082dd0b621772041c083038a08b40c38359045606f406983f921f60d942958296810707140c383590456087c112821501ee020c35184d909aa09e416b81e1002206bc2a686d303e20dec0e04083a1ce0fac1f692d110fe00ac06386030266020a0e0c6a3038217cc10b41c18d46032422c85f1042d03de1ac90eb1a02061c2b981c101ee089416241bd87ae00ac0de421781fa4dfa0e2c18707f208541ac81c5073d08561ac90eb073a0b7c10a82fb06b2085c11684d9053e0b860538a5885bf0d64133818707f203e210ac26704a608b417d835906aa085426c808714250b76680893285af0d5468081ea858b029c10242ab8b9a17f214bc1f3210d09e61ad839e84a31bd4363423b80a20f5a11bd0cf100508ce98584be83830d340e0421b8056006c099421781520c34027421587060c3436286b4840b2c241ba8bae83ff16a41da90e907cd070635181c083e724ac5898bcf1b4907c68cb84d482cb4eac0b241eb924609fa0d9cdbf01a636b46e184290d62187410287068357205c86c812f0661057630e87f0820b127c9bf4037893e0f2401b40af8a12120c14d84a50792049c1bb80ae81ff0d6c0d584bb24fe246436e86e121a602a435e81050c9a09b407f93ab1e6640240ae8a5b1496293c28a84af211a468c83e41ab86b607ac0d586dd21a61af4326908b275603fa0d5c1eb035606ca07fcda11b82295c5838d87038e14fc07f41eb89a204120cbc6a300220c3c9bf81eb032d06ce47d835b03661b6c00886910d261a3c875937f21e20df410f849d093e0e8c44283ff09e21d4c1de41b38da623eca748d0106b61a8c0088483061e43ac9bf90f106fa1a6c10f8267036622120f5c6970aea15dc0e8c3a30659070642d82150d8a04220d5d4e901a5063e1b28d89161235e46d18a591986071c992811b1621059629f8dc0809f0cac196804f21ad03fe28a90330362423207dc16501f636ec25d835b0dc2246486986dd01fe1a443498105065a23ec10f8267073e06c40d781e5016647d41b4818f09fa16740d540fb82ca03ec5a788fb06ea300207dc0fb030e2d34284924d0c6103ee07d835b03821b8448c90d30dba1af43268267073e137c0e2c795232507060e0853b06b61b6c349832b030e0cb424f81270d1e1a44990801121e20df40be80af07fe06ac8d183bc83830dfc0e041b38e4606ca0e0c8fb29d21b4c1ad818701f61a8c008830f21d64dfc878837d0936049c097817d0d3607fc412872304ce06ce0d581b1073d065e24d869a817b02f4198418791f6116a07dc35b01f6434c36e86bd0c9a422c0b4d4351b7904161ad86dd0d260cb4348891924b2049c008821f07921c7207dcdb906fe134407d853b08b503ee680864d06b6134407d80a902d2155c6c28105030e32fc0a08a54830f4024800865d1ff505a61ad839f020b099c87540fb86b61f6442d830d0d7e08541aa810501f505960b28d6282cf1af41ae93b082cb0c3c448874282bf0bf45b1414f8786157a0a3c0d31891038e40c809d08d6158206fc37315d10366308807d00f2051c158401d8ff6206400e40d78c2642fa06ac69706260c442c983cb07a600ba066c50716e1021617e867280d700b4178821d0c2218ea01bc377065900d601b803501c600dc0428a41006a12ec035836f13d5021606680370f6a0212066c037006a13346ba8035006e12ec0668c4306d6021601b8d1280d703345c3403780d600dc0d9406b806a00dc4618035097600dc0668278806f00dc03582cd006901ae01b824d010a01ac01b8035097603341b6836b13e5021601b806b13ee00d425d8371141a033401f406b806a12ec03580cd006e0932035c035098e00dc3648ba106e220aa01bc08500d600dc1b789dc810b28cc035c06b006a133401b87ad00d6021401a406b81b200d406b84bb00d61854119932d072a07ac1d08437025e0f3419580d504e218ea035c0d90a0601ac06b40d9806a133c01b8345006a133c68640d78f3200de3648035097600dc066808680d71a8c03540cd8a160d4a01bc035006e1b241b5882a80d740ac0534037946600d40428035099e1b241b086ad008e01ac1148651006e1b3440687d507aa3442035c6a11a1a4e7c0534063838a05aa02ed0e50001016e1f28757078101164f6878f14d100ee26e8ea4806f0d84178861103a100d601b8035197d00de01a803729f600dc01d805b006a01146898dd5045a011c364814109b2085c0a785d704e22eac6dc923505ba454c7fe40378076016c1168047003e) (ReplayFast.packedGroup 6 0x48740928756836306c41b6803700260d7401580b302fa059c11692350ada0c3c0c693b50b7e06f45d741b1806e004c1ae802b016605f411693b50b7e059c91a856d061e06340de8b9b03820f2c0d841c186ea2bd20dec1bd00a22dbc0e0812503c506f60de877e83830f2c01741bd80a21864311921d0eae04940d441b7844a0c3c01b839105ca3d52036c06d0cc106c61878011002600dc1948129024a00140ca818c835b0c3c0bb85e51581059e1878037044a0a340b39358831b251c1488247072103de40387dd031a03dc0d4414f889a06dc92940c78aee155202dc05b04f502f600880050ae606b2034caf506ea2e6a02dc663238900ae009835d006e016c2ee85e3029e00d432689bd061e01a491a8fd1041609a411290f1005606c47a64069806e016c009835d029e0c3c0638035137a19340bf85e30bba02f429b832902521f5c8a9904f208a40540348f4d0cc643620dac6c7076106ce01a8664836311340aa901482e70ecc1f485fa82cf0b941c8405b8362089491a81b1044a059c05e80c70a0e1a8c0968129024a08ec01680270f3a185c04d805b05ca433c0ce817308bd059e0d88225246a031c01b8013017a06c40b38035064a0734283835d00221f5c4a182e11b86330c6bc8d971b12146414241b180260d7401b80a7256506b6124894682cf0c3c0088573044a4d644c4828d05de0bcc44c414f87f202f2090c36f169d031e01b801306ba02f435180c70cc903b655d836f1735031e01a8505102502f6009835d006e1a8c0e980c6816708b42e793b4810747343404013817a0e94076830f21d64dfc0099153006e02f43eb822d24ba1a8c0a781cf0166020c1508a510c9a04820a7c57d002503b605e8013006e059c187938321d64dfc92e91fb22a61f5c0768035039e02cc04384d9102e003c14f8a9281db00dc05e816700264e0c18791fb26fe1f5c00883470356454c26c82e1053e020c076814e835705dc2808487080a13da0d3ce2f119a54c205ec0bd0025065e2b285a10f0616120bec22d0b6104ce2ba854e81630dbc5ab409d850206b413e403f861619ba015ca9d152e2a04549401d89e613e4373840b1ee616b2009c013010600dc3314013805600dc18790eb26fe087c115801d007e004c099810724a606ec0d7927480271b74348937f0022004a01fc02b0d464e34187803726fe43ac115802b003a1344099810724a6497489e80c306d243c40b3821b045a08ec35180b107e61b4c08485f50aa207b200ec30f26fe454c875822b045a49740158037013a00fc099821b0476041c92981af053e0074170401380260e8a063c1d50cc9027626c803f861e497401b803f0056140c187925d006e1a8c04e83ef018d027601b8663076e4dfc8a990eb045a00dc0ea8d171b122c2442a8cc2805700444ac802b013a0c3c20d409d806e00ac0f3809d26fe073c8a980b3035605f40c3c29f007d05f601b81cf21d602cc0d582e9043e061c491827f0bb6136a063c035256502760158037061e43ac9bf81cf043e08ac09383a30166030c0638581013a05f42388013093e0ffc2144187832e1af426d410b8bb61b82015d0eb04560c3c196802b0266042c0838a05006e135492981bb06ca0a5a01fc411007d00ae0158605239500ae875821f0456061c2bc8581006e1a8c187869b005616040d384fd080a1114108853308ae4e820d3c02b02fa030c06281a70d7a19549d041a789b6004a058c0c301620c020bec17d24a505a60568a3e820b26f484e40ff880246fa07bc7d127bd03cea3b84f2815f105442f8b7d0a2238b2054ccfb0d99020e40b90d900860cc2030c401234100de43c8359006e018409491571156436201bc0f306b64dfc07994e900c202bc079835b006e135407b875d020a018405780f306b600dc26a80f7064e1d74286897d0106064c152408380c2020c05780f306b600dc26a80f70eba02a4286897d058e082c97e81df033a06d422f855d0a4a099c41b932101fe04860b289ba806f069c01b410584ce0d5207bc35b21d503ce057806106b2136c97e84d9006f00dc60d40bd8d46074a057c6a300c20d6441c81d281070b6c286806186b2020c03081ab05f203a41cf40618106397c8758011015e020c05e821f00c209fc116852101ee03cc0c382c500561a8c18683490a39018617c8253043e02f429080f3015e018404186a306f200440c3802b07560414187837f0d8e1472082c62d0b6d02f687580af00c2020c351822b043e041413f812103d6216c18680bd024e01fc0b440bd84fe06c403c80bc8363216c093830d0d4605a6241819506921a6a090c0af020a09fc10f822b00c2020c0088483030e10042b986a3077a0c3c2d54105843e08ac0308083020a01fc2008186820b0aa40308083017b182405e40f7844a1b0a057c0f70106041400880ae81ff295c5298a51119e296a07bd0eb00c203cc3ad8083045a177400880af0106087c1158011030e00ac241826700c21a8c26d8503244e07841cf80f7232a07641938211110a07fc1de85f706d103ce0418b5900c1019e119937c80c343ac04180610a061a8c0338379002208ac10f82fb0906061c07f80f304fe176c2e9866b02424ebc2ac832707621bdc36341218106041407f40f38242076417d821f0d460b44187846f01e503fe030808300ce0bec11581e1146e)) (q (ReplayFast.packedGroup 6 0x15e407f40ad872602b201cc07d007102c629a84c90489021e001818080f7182c41a890500f202543f784510d2e06540ba922480a31a8402840698c160a344c482f311320aaa02dc6ff157e0c5a028c60b24b500ae364802a809f01ec03f84f48087126475887630ece278a01fc60711f100ae25483ac803f4124829908104323cba009c5bf276a011a008c80b1089003e3248647019100162df8995008d000e002830f06960014009800306ba4efa001c00500261b0418780110d4600ac007881b02520e3c00f8003108a0e3410f80c7110d007e351800500261b04187802b0022003c40d869b024a04b401f848b134a0cf4021801f00a9010e18780050d4602c404390ea803f1a8c18780050d822694016838f00220e340218087003d010e1878005071a00441c790eb0162007e7f6819308be10a2007c01300220014028804f002600ac00780050d82010c02d8051003e0e3c187822500d216e402482070a4e121200fc0050ca21b04021801e80d3185c27f91d1056a10c41fd8bc480b703040024043861e00440028717024e1622007c02b000a004c360830f0d46003c10d90df00861a6a027c61114d5010e2b580d2803f0014360870a801f003c351800500220c3c009802b025e049c298821f018e007a015c00500261b0418780110d464dfc91a821f044a00ac135825521e2010c0ba87c90a3a0ed44d28132808700dc91a822500850016002835d061e43ac9bf805b009e0494034404f8166001402d835d009e43aa059c05b000a0d74059937e80b70014a74805a8167001435f830d06ba049c4ae835104b21ce2045c45f1f89001600281150f7a003c01b86a30166238c04540b3801e00143de801e8117008470c4005800a016e0698012800b08b48759395000a022c02d80eb00a9022e9ca8185001e063a002c22d21d600440458185061e1a8c0be93b50ada0f2c1e98261128e001407e82511026103c90e408b845a184c06a832e8107183c31a91b9086a0212034c6bf0db609644ae404f8d7e0c3402789fe80b74ed404580548087003c0214051801e007e01b8042801f007c00780370f7a00d43058013044a1a8c5fd863505e2152c33993890569007e01b800f0f7a04f400780370f7a00d430580b7044a05f49da83cb07a6139c92e82710496108c5b8400f806e003c02880b3003d01460078115001e08b436480370d4600d45b7817d0c0e4ed42b683cb07a6139c875923504c2251c017810904a21c942fd403f8762062a007c069007e0c3405e90eb043e01449bf90f1020e0044115802f001e0e2c351860f074a260c02d84ff07fe122404184f080d30d5c364800f074a02f4034803f002e135c9cd9089074a4dfc01b86a304da0e248b48be103ce061a07ac7f90bf9009e01383d711e5030e0618198818b00bc202882c80d302f4875400f817a00fc00789cd00d1003e00780370599003e01f830d017a00dc00780c50d8a093c00f85730221031605e800f21d6082c01f89cd002e00dc062400f807e0c3405e800f049e052c553400f807e0c3405e80f50656087c1058171022e00dc00881cb0716005c07d800f128203dc40387a5034d03ee00b81ab06061b2c40387a5034e1f442c292710cfe1e9424986b681ef4ce49a18e6a81eb00fc18680bd01ea093c0278aa681eb00dc01f8017017a43ac10580c5818a1aa40d440ed8aca168a062c0f70d95030e34a88d4807f00dc01f40bd806e0d3c01fc03f006902c60088129024a0654194830f0d461b0432080bd076a03d413085b2807f029c0588013071e00441c686350c0a43ac21a803e8163004c053838f071a004435183ef0c0a18d42a584350581021e2bc86c10c820ed407a82590b65000e436817700061a6a015c26b04aa286a009c0870026089401582f10f39004e043803700260d740b381b2810f01a44af802a80d300dc126405b9fda2214028c0c305260bca021c0ed06da01a2015c13b00260d7401b818d006a00ac6b38e871a063a044de8e7b23d215a440e87e3257652940db402b806e063401a801306ba370c009835d008604ec015822d105e004491a812510160c3c351928100a2021c0da800480a300dc009835d005608b40c68011035a010c4179235024a202c09d9281006a26f40d8822d105e004491a812510160c3c01b803505461abc37788210e1e20743f1822d06ba16fc13094b118020f2ca4082090009010e0d68037031a00d4009835d016206b4015822d246a0c3c01b818d00260d7409d804300a20f3c02d4087851606da02dc035040e0da4141805b265620743f194810241016e01a836f1695010e015822d030604ec015822d0246248c043802b045a48d4187818d006e1a8ca73852f0d2a1a3c30a92df040e010c02d4087805608b491a80130436063401b803506ba04ec4de864d035a0c3c0a785bf04e209d40de874104961a54024820724a603140dd81af09b2021c2d6909d09f2410c7a5901302b203ea0dec035137a06c499588210e1e52c45d741b1806a4b0209dc13b005506b601b818d006a004c1ae8d16831b00dc009835d02ce06c495e81b1005608b491a8117006e02cc67d8d15031a2a7c0de81ad290639348bc8e00837b0dbc5aa418d806e00ac0be822d246a15b4187818d036202cc67d93b50b7e1b3468a8805216a059c1b68051170647a41b786191572) (ReplayFast.packedGroup 6 0x5ec062414986e62c220a1c36b0006310a09dcc410b8230fa03cc68700f2149205ac4dd0b91022e9c8808b016904ce1b3819c82430db41b88ca3006e3032089c3af119d03ae6249331028d03560998dbf0276345401b80d50242029a06ac69f02863f5458340c7a81e00d2030c56d046a1a7c058828d1312180403087c316d6489407582f301aa044c063414386e6311401b864e826704cc58381430fc204ce0998dab0d3a0a820a1cd15006e1cca09ec5d90dc104ee0018bda8267295c099813b06f2188209dc143027a330409d8dc1028636846bb91090019050e0a18d77001a05242f48cc082930c14500877b25f1050e0a185d90f8d050e0018c4506be188209ec373160e2b9c0b1860700a904ee0018c450d76034c2ec93370c4104ce0018c4482430de45ee4101a57e36d2006c13d02ae0dac684800d1b020dc40908ba081a30e2c01a40bf871602ca033c35f00cd003614c800d1b0a0dac68480bf1b0a32d40968d8906be0342033c5db00cd034618282950266360c2bf80d31b16189415b8565125a24a43779421163a207440f87fd0efa0ea419d8339020208f411f82870ec21e4c38183df0426065c46785631b0d02fe099857f01a6362c15b8d83017e36242e194d70d9902fe099857f01a6362c15b8d8315be361c2e092571042185c464400d96ba15fc0698d8b0266360c497800d1b1202fc6c388cf0416083c5d0837901a24d6205fc35f0d3a181417d85db017e1ba2006c31f06f20032099c13b026504f60018c38826704f40698d8b0286361c6c081330c3220ec6c44143827a034c6c581330c3218cc09d8d89008e1dfa09ec6511742000c3824133826615cc0018c3913120a62099c003187204ec6c4813d026636043288298826736142bf856701a604cc6c5413d827636240238d85000630e4105813d1b02034c1078d8b174245d440686170286174c4648d86828736146c48047027a36040698d8b0c2e04b412786c50b6a16dc5da86890a5a23243378d86827b15ac2e7826e827734046848003170904ce02393fc825f1acc1b18338815b285405681c71a91018e0b581c700c63532096c033006904a60fe80030471049e91286970c01016e28086090806110456084610d161a542a3805a824b184417a82b10f4210342ff41098d1a0da2068c28d0c160b9417682ab0d2e0e4201ec4750d5e145425e8b5f01a21ec440e881f10461e943d987cb24de12d42a1803d02860f6c1e340b38d3e02c42b6853d051a08d405987c305aa48941798109022607e2091c3cf1519048617685ba822b115c8c34111802e1dfa083c69d019d041621a862a81f7034c68c40f5862a0bc43088bd5244a0a34047838901f603d207ec5c10fee4b6a07dc57902ea065410e80951069037e326810481a319c45af40c98a2a25da055c04b0ca500be3078435005e13846fb402f8c1e10d40648b1700990096012802e812319b4216406b802a009a015c00f0056026c07d8033006a0bc45ea402b805600cc01a8609146e00cc00186c9001e00d4015836100d618244b98190805703ec0158385001d022600195248057000c01580330d92000c1b084dd1d4a003c28688130069016e3048fc50bf646fc048884880af1824286942d088100ce001800d8066011c00685bf001e015c07d898d00b60df43fc405781f600cc02385c3016e222a019c0330d420a840074033801e14340bf8033052a026c06f81db07360e74997879d019e1cc41b38ea71d423a3c219819f1d2e09b412c80d100e202240a48e891d3a1c8474a80570572069405540df801e00cc04d850d0c2e03f2019c03301be0154007403381f6037c007860921fa066428683ef02fe1b2417d802b0c6e13747528ea91d4609ac13082751d363a7c74580331d2202443f740fd834250da06fc0fb001e077c4eb84690c1e4bf46fb868701221492041c12b0fdd016e308828d0255003e001800f0106016c325408380b600d404188010f19020e00785c300b6145a007c05b006a020c3c68137001e245428b400f8c120a3441a8099012602cc03c87c305e61b3c00783fd0bfd020e02d803501061db458d883b0f1a186431188410a2d020e02d8035020e037c14691bb071e0e341fe808281bf016c08880fd022a0dac08880fd00b60454090876d2106144c06f412180b62baa08ad3e10d9a201485a876d28265164613890b181503f602d8035020e03f4088c05b006a041c282828d20561b8c346839082130a341c841078f1a016e001805b008e06042df800d020e04242b980ea8213170c2e381ee820f1ffc232846d0fdd016e001805a81ff0dcc56e405b86fe03fc02d857f028d03fe02d901e81fb13fc09c80b081ef0dcc57040878c2e141498786e90d1203aa02dd175100e016c043880d0fa24c0410580fb0c2e4c2c17a87130d72024c30c87a108ca1fba02dc00300b6310c1b98b0500b7000c02d80fa80cb1864420405b8302019407b860905ea472c8ba8805216a1a9c02d837315fa2bfc28986f080b745d440290b50d92524c61d805b187903ee2bf80a68163100c3008695016103de30491cb261e14144098689030203ae1468451250a1fba032c0650d161a2436b92190c320b2a06ac28d108219141c840c78ae61252060c3bb000630fa05ec37313e102de30285d3126d01ae100837103850096012806a8167))) (q (q (ReplayFast.packedGroup 6 0x307c07b90d30dba1a4c08b832d224a307c34880cb0592335a01ec11d224a28b428a90990c4620743e8847b007902162e080d480db0094263800c80c318442ed848e805f1abc2e0814e804f005c3664025824601b452a8027015615b401280d5006e283c4d585ee804f04840138a33005e007452c402f804e28cc012806701a900960178024808b01841bf8084805f011452c802f01560dac00e8a32808b048c022837914450116091804506fe296a022c333024601b452a835f1a02294c02289f90c1602341768113015501b60018a0f023204240368003141e02342f7406d8212177c06980ab14b6048409183931a02019c529816501aa1abc2e0806c8247009c5194121800617bc5074109804a29642ef836b146600bc0558379025900be1b889f90b3200bc4ee41058d1616f2043c051010d039e2eb820c81c7097c1cf40498092038a072c2a11fca02aa06cc1dd0155035e06080ab063e3f94062c3790f31030e1b58d18818302ac05f859902422dd205fc37315b502b600b9174815702ac5d3845501562e9c01b8852815702fc0558d0f015a019c6d640ad817e02ac687893904c6030c02391750182031434680d70a1e02b46cd93c506f60df423740d7900a42d48958262818b2f8405f40c3851a200407385bf0efe186409240bf816632ec05586fa815b02b413140b38156343c01b8c3f077602ac6878333014e36b434e8037187e0dc40678ba6815b145400640ab800616ba04ccb6f03ba02ca046c2ed039208a445b408b883e2f52042c599017d01ae41b80ac80bb4e54069405b93de003c4f3404f921a52e2026c00100b901161b88024805f000c21d402786d600960018a0e803b0de4019401b8006311a00ac50527dd00462a985491ee10006012860f0022000427f804502ee016c0264001802213fc3079227004a000420180270a7204a400d81e90039000600884ff0c1e489c0128015003600040178b0d009b1ba434690f0805f009400a801109fe183c913801b23960076307801d28ba109a000c4ff0c1e489c0008a08803b183ca2e80ab085d005627f93ee802313fc00a869f123a10ac11786950d2e1a3c2b888d5002205ec27491d907f610240dd815e802b007400a80278c1e13fc20180c3118e15ec41f91bf0bfe03140bc86950c721fe421a84f1011a022a00ac01d004a183c27f804f013200bc026863f071e01ac21a801510d6009a035c60f17810136012860f003a026427f9227009e00bc23e81390f1a183c27f82fb08c219dc1bd8434805f183c012801d0132013c27f85d3009a397c17d846100d60dfc1bd802e809b0074027804d006a0212026c38b0ba6183c012809909fe0134234846508da04e41c3404d8c1e10b4049804c813305dc0848982812703943ed4085804a176c27f860f244e526a027c01d09fe183c913800109de146a00ec04f080613fc3078093285e0fec03e80250dd21a347f681bb051e10d400e86f90109007627f860f009e100c01280930dd250bc1fd801d0d1a3fb4147807d037610d430790370109024e27786e90d46000200ec60f004a013c2018091051e0ffc1fd807d09fe007404c80930a460bf449a40998c1e14a421a86f90cdd024e027840309fe183c1ff9547003b50b400e409185260b0c9f5404f8c1e13fc374868b06ce4762012c60f09fe0094027846127de2cc406c82f101220ad415780930512212421a86728123013c30784ff0dd21a2c44f93ef166203640588461004a493c0488289054e035a048c2f101b2183c15880930d0e19cc23283870fde00d446e404f804a183c27f84ef07f6013c374868d05e206ec1b4871f012611b40ac404f804a0ffc1fd84ef00fe13fc307831d03760da438f82e70512024c15a810509fe4fbc091402589fe013c0ab84ff09d2013c278868b090e024404c8024812313fc230860f272202440a5843482b3183c15882b50c560a2c33441578162000c000414f8c3a01b2099c1330561053617d8934805b184c0eb401b805a006c11c41239cbe517204ec501013904661b58a3281bf15fc06940d7886a4e42057c20b14f902b6326908e813b05dc5664063802e420a022c05700a9010e0a68a4915f2046461b401f8d3e1854114801f151a02bc1e98acb0d1e048c9da82230b320d043288003052a15fc37493950b72053c27f841908460acc141813521b2010c2f4939b09ba056405a825b02ad010e001813503ce248c04e8361015a010c02280d700c6290a056c13503ce0b6406b80ad02d1010e06f83bf0db212ec14194810fca1e9c02193f081bf04d40f3917d1516035e7d28faf1f4e086476140af85da053a00fc3410ca2185434f85d9003e15b406b815d0dd24e5490084ff06fe02bc9cd84d30a56037a0aec59901ae176433240d7882e176434f815d01ae134a0aec651003e15b42ec83410c2a1a7c0ae81630c9a1ba49ca84ff273614ac0f9909c82c7007c2b6816282bb007c2b6815d02c70e2c1bf803482bb194400f856d0682059200fc2290c2a1a7c3a0801f029d056602289ef05b22d0c8be41579f6a3f1c76482191f6d053e37484230569007e34f861504521d049ca89870dd2106412e8271045209cc2ec82950afe134c9cd801e80c3077403040e786fe0bd43ff898d08961fbc34280e717a9052e14482b080db495c410870f28422a14036815c818b) (ReplayFast.packedGroup 6 0x218c283806f00920dc4444920f0d120bc431b8bd5011e0e1a024c019002a244c29b8023122e47c43f28809015a012200cc02300c602cc057891300560064444806510c601bc07a40b3922e02d440387e323e202ea031c02300c6245c02380b30177244c03288630173166402a40b58046011c036c06d0da102ce980924923e1018e488806510c6008c059891300560064444838b013a2494487851300c502ce027806510c607749e9404b80062202011c0b30096008c001816e81670dcc011804b037d021e00188ca80cb0dcc027405980ca24fa025c04b00b2008c025836b1241012e025872a81070dac1b6888080ff0db448b406986da22d202dd1df12b5013e00188be8097000c02d40238096013c01b805b0096013c01b8069118a008c01b84bb00fd02061b9885680ff1a749e1865b00fe20a4397884280ff0474908807986e621c2034c04b009e008c2688037078a232a02dd3c30685013e03489b50d3e016c025807300ee196c4c9804f0f7e13ac23c8978809f012c03489b5002a273c02789c500ee01d43f4921f06fe2752034c05b009e271402591f10fd201a451b8964809f013c43d807906ea22c203cc087009501a6027887b009601cc03b87bf06e6477c47089930d46196a027c04b00de01a402789c503361a24228860b051a020a027c0690096141c0ef807700ea0dfc1be837906f6275447e86b32846273c815861105ea1a34099846f011e1ddc03c86728097012c03f804f10a201fc025804f1326000c47093c30102259405981c715ce21ea059c04b00fe013c4c9807702c225e2040c11d09964842027c0030102009405988c527860dcc05a8077009e0de447640b592ae2b9c43740b3a786008c25d92110166283c08d93c710b902ce03b807323be1eec3d380230976484434e949f023e074c414408191a61a741b981d310e101fe02589a913020dfc4d7837911ea25b401184bb00e6146446d88468097012c02d84ff22a901f603b80711f163dea02dc0032785012e02589c50006016c43d850106fe2754039807700aa05dc1bc837b063623f4359807d139e40ac2108e990376113c15d407d93aa01dc03a94228097000c470805b10f601bc0d5817706e222c4146807b244a130402587c280d3000c47083711161016e1b9805980062382029c00311890126492805d122100ee47790a302da0fc4093401980560de406f87df003a006400183710092171c01d847f1889012606f803b00920dc43b9908280931204aa4403b8006037c00e829522d600741ba8371187a0a541b6947b01ba21d200cc003052a1e32008c2fb0022006401d860f0ced00ee2ed80110032039c1bc803b1cbe012201dc5db0076074a00cc37d06f6483407881e502a210d2008c01908d2004200cc1e1241a0de417d85d10bb60fdc38a90db0032248a008c14d06f2220c90682fb0c1e005451b8673026a016c0088e93220d012609a805b016900ee350939b0075010e1b7885c807b01f403f80b901760162018c0d7188d00a60808dc280470d7c37085db0006008c8928c0d0046283c01190d3189200c4006814101aa008c8928043187a20e4034803d0dba1a44467820b0092498c0148fad24b204d47cc40438a2a010a024c839030100c637085d90155008e011810b01a900a69268617084650da011c069017e0efc01180290062196437085d9016500c601180bf077e01a406b80298b0610943e74023819200f48699125004600340128da50282131480191531f7d008e01180c9007a434c8928fbf22a6296c80181410019008e41c80bf063e1b7434886e121a6008c0298031159204c442c802913f9008e36e86910dc20c7c41c90dd21a64494018850301d62b24229813110b2012401180e31072455c065874904ba02f40408bb08197196407782768193434c8928cc4817f434c89280c9198a003489280c9019632e441c80be819700f436e8691224a499414d8cb2819301a406586e10bb21b7406786a5060a02ac0068565019252f440e881f0ffa1df4258833a81971b7434880cf0a6e434c892800d06e6032c58540cf8dba1a44892813d060a434c00680cf06e62bfc065d5492142032a067c00d063e01a436e86911072496438880ab063e11d41b9861f0346216455440698dc2176486e90d31b6e434c86e86dd0d261a3c35286e10b7e033c07b8a7506e201a406790dd224a32f400683050e1a0092034c393133a39445f18e5b06e62ce40a7815306f601a472c40f7819e1b7486e883906e60dc442c8ab481d744942ad40cf80064374620403d8dba1a4c08b832d007a43746208109007a1b743498117065a437434e82d9107206240678318807b00f436e8693022e0cb434880eb22b630da075c6e10bb229d401e81170dba1a44869915b1af603540558321119d032e295802503e64c7a021c4c5019500f6021811d007a434c52d4043807a1b743498117065a03aa01ec03d1072123436e8693022e0cb4021403d801a00f408e8024807b00f436e8693022e0cb48928c3d097a14545078141019706e4843403da24a00f407b80cb023e2b6a065c03d021203dc89280fe807b04248928cb31072042c08980f70196449408e8a27007a28a2089c10901ee43748928ccf023a28aa084c6dd0d22045c8ad40f7822e449436e8693065a3032065d0d30dba1a4c08b832d224a)) (q (ReplayFast.packedGroup 6 0xdcc5848025293e2b446d184bb08d22882006c00d000a02ac2b385651b7620046da4023801a18445738148801b2ebc00694f2800b0d04002800d806e1242002c3412565000600d937100360c7c36a86110002110c0a4400180021a6401181770a02227c1bd831b0ebe240a000c037188e0034287800100ba370c35883790de2330c40f83050efa4be452c4001800206ec01b8c47004605dc280837f244a00140794023806e12aa00cc0030da900166e18dbb01aa1874287800d0d621bb440f8473063e00142bf86511b6a15a46a18030800b370c6dd80d50c3a143c00686b10dda207c34a869108e602ac00285671a86330c1278a99022a0412002cdc30d6202ac06a89491b6a00a42f190990aca25dc40e881f10420f6c3e887fd0fa6350c38793df060e0c24076866104260ae40024015805602aa009c0030f310046069801f01a6000c04b400f81823032005c35f0021002600b806c800b09040028700800f001c931835526420bb402080091246080c12b82ac801303a438a400786aa4c8417681fa800b00141c58023001e201c00280270d5602b44bf4005801e201c00a8023000e002435686cd0b8a24fc01a8005026e223a002c951000a00240078013006a207400a91e90c3214f40054013806a001c0118009001e201c35686cd0b8a24fc2e3881d002a228c09b8841139626e2003c007001300140018012800f003c40e88070ef6005401180050d5a1b3401691e9223a1864003859b0032525c29e836d0095001e0078807000a008c85887850ef600542ef809f0012001c05280a1014618bc3f587810e6e1d643b78243066e12b40a2815b27260e5a00cc023001e201c35686cd0ef613942cd9497003100b6011800f100e00b449f84e50156001400a839301324f24029402d800a00541c9802d13a2000c09b8496805b00540118005001e201c35686cd0b7e01bc3028801021e01a2009c36b1171003e001800f002600b43dc8015000a008c0018033187a010c04e88d10076234a019c051002900b601680330f720054011807300ee01c403a91df009e01344c2800300920dcc146802b10e2005c04d932f1f0609c47be404f806601dc03987b923be1664026807900bd013600a806f016100ce019800506da012c03b80730f72477c450801506e6015c42b400b8006002a01ac36d000900ce44b8371010d00b6002836b010d005600a8023008e00cc01691f08067050c0024015800a0e4c00a89b100fe22a400185991ebd00560118047002a00b63f2880900d900560268023000a0e4c01a8033127e00b400a82f7136e26e2016c023000a0e4c01a804d006624fc362807300ee013c4d989d10ad602b440387b9062a00b44c784ed12e900b6011802d0cfa25d443b896300064884622404f804600141c98035009a00cc49f807700ea016433c8027100e1ee402d804f0c3217aa02fc00311a5016e0398077137200044c284ed12e1016603b80750bd9013e01180050726031a019c07700ea00ca026c023000a0e4c06840338ad217b2009c36b0009003e041800480170dac4404005801e008c00e80ab0006002c02c800f0046175c0738969002600cc0238017000a02dc2048447083a24fc169807c8067003c4b480e7089618342eb8221003e00cc03b807504620de4027840701224192009c5d7004601dc03880130856102420e8f8e8033000c46b400b8046002c00c80270cb2029c011800b00321b342e2893f0006231432893c88033008c35586ad003223c2019c023003200cc05380030d3e4f0c88b40338032003c019860d00ee01c403a85d7003e039c110804d009e02447c1840d20c9013e0058023001e0bec05b805f015101364b480e70046175c3068047002600142b680b705a605cc20e893f080601f2019c023001e00cc055400b801e013c005804d0002201c3dc802300e601dc72f83790066016c4c2404d804600744d9400b8006201c02c801f0f7222f4005800106ae4f3c024400b8d3e18343748023117a0dfc026800b008e01dc03880630bae3e3a031c60d083e108c17f82eb059d002e01180470c1a15fc04f800b00e601dc0388075203641947bf85cb01c2107c78d80010846024c086906123ee3fdc9c081551f710136372804c80b3237c45683730b3221da024c07300ee0122027c00f00320dfc403804f00b2008c0198805216a018c47b89b113721ab414686ef265618645ad893e80c7013c40380590cb201bc0018063008a310a031c04f100e01642cc93d10cb201bc0224059804600cc3f1807700ea487c2f6867f06fe26e400188e50c2a1a7c3dc807300ee13ac4cc83731e5a21f2027c0230066201c3f1807700ea016490f804f06fe26e2027c037009e22047f28080809f0dd41b8804e80b30164454800307e90166011803300b2228c40387b900e601dc29c88a123be480444b405986e2000c011803311ae0dd4027cfe510b9012646591df11a500661bc800f809e003c9e94015804601dc03a93f50159003e00780151236008c03b80750032201c40287e3216a0124492921f122e0444995805880930e2c00740198046003c00b86cd0d562422007c04f27a6008c01a800f122607741b98862801f008c47486ad006a005448d807300ee003c2e386cd100e1ee404e890f09d611e448440158046006400a89130056000c45f801900ca) (q (ReplayFast.packedGroup 5 0x14005800d00220e4c00780090002019c04680d5005e02aa008c013000b00149e38000801f002400781070001003e0088b0b06de0dcc68c80371891002e005801100063124061800b002200dc62480010312407a005c00b01aa4cac40e87d10c4600240088005001e02ac9ef82bf01f9003e01e804480170004004806105e20014000869d01161ba2004c08900020d7c00480ab0bb200dc00080050d3a06040c88ae701f100260448001006e1a741508180800b000c002800780021a740728798800b185c0028001006e1b9c003897d1885001e3738001000a25f49564005806e000400285bf1a020d7c00480d5000e184c055813b010a1502002c00501aa002601b800b0001001600286590bbe00dc00480d3028e0dc430b8bb0801300041af8d01295e176435d816500d5001632c85df0002187400280ab1a020d7c2ec806a800b0de400283930002340465e86b3029d00161c986af029d0006000800500060024302860b0c0e10f405340098002006400a8009100a42d440387d1001e007c375801b000a000406d828d03ba02ac00a801d106a236410580170b09005600d8005001e077400a8000803b023c04a8315070e4894228817503290066007801b00320074000400f8006000400f801b000a549400e80ab007e003c1b88ba500422e8c289870900360014001952500020074055803f0205008600d80032a4a000400e81d70155003e00d80032a4a000400e80ab0d3e3cb400f801b000654940028001003a02ac01f94712246201485a8c3d06f2003c4858c3a803f000c00d8005003e54940ee814706d603ea00fc01b000a00040088c4906e2007406c8bb08037000c00080050f320604146801d039202aa006cb35188500160008003001a0014062812c801b0004002812d0012201c3f187d1008e00342b3933f26020efc105813f004100360008005025a000c621836b06f2344a002c0ab0006001400f800c80331664055400d80aa0602002d3950155000600d9401006e311c0a4800101aa00146d1800d01a602ac6e180191b7601542b3865701360bb4a1b932f044e0a0c01c802306f20a7466140238a1e144c90a8d96803300340698dc30156000406a8037188e25349b8828d00f6182c095820b0c86233c6da400d806e311c0068dbb03ba4dc2006c0050bbe02e2002c037188e4dc41bc8cc306fe370c35983930002035406680ab000a0214467814f041601ec6dd4005852a0dfc6e186b3000200dc623830501aa25346da85a51b761874097942103ee0af43aa8286800300041bc80188003006c0068cc3000a034c6e186b30002365c1829401004635e423b87710f46) (ReplayFast.packedGroup 0 0x30002001c00480051a02162a004c011006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32463 : (runProg 6 (evenMask 217) (s32463,get4 s32463 0) p32463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,(R Z7252 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4777 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1903 102),Z5308,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2770 u125 125),Z5787,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z247,Z4191,(R Z7759 u28 28),Z247⟩,⟨(R u84 Z1022 84),(R Z4880 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2115 121),Z5401,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z5869,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4422 u36 36) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1232,(R (R Z4996 u36 36) u100 100),Z1232,Z1232⟩,⟨(R u126 Z2384 126),Z5505,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,Z6799,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4623,Z653,Z653⟩,⟨(R u95 Z1584 95),Z5218,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2576,(R (R (R Z5674 u36 36) u100 100) u107 107),Z2576,Z2576⟩,⟨Z3602,Z6978,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R Z7358 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4798 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1966 102),(R (R Z5340 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2829,(R Z5806 u107 107),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z308 7),Z4223,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 Z1087 30),(R Z4903 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2180,Z5417,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z460,Z4463,Z460,Z460⟩,⟨(R u30 Z1305 30),(R Z5023 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2430,Z5611,Z2430,Z2430⟩,⟨Z3372,Z6828,Z3372,Z3372⟩⟩,⟨⟨(R Z704 u94 94),Z4659,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,(R (R (R Z5249 u36 36) u100 100) u107 107),Z1659,Z1659⟩,⟨Z2634,(R (R Z5690 u36 36) u100 100),Z2634,Z2634⟩,⟨Z3691,Z7061,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4014 u76 76) u107 107),Z7484,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z4834 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z5358 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z5830,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z329 71),Z4264,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4939,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,(R (R Z5451 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u121 Z3055 121),Z6732,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z503,(R (R Z4496 u36 36) u100 100),Z503,Z503⟩,⟨(R u95 Z1373 95),Z5041,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5629,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨Z764,Z4711,Z764,Z764⟩,⟨Z1720,Z5275,Z1720,Z1720⟩,⟨Z2667,(R (R Z5706 u36 36) u100 100),Z2667,Z2667⟩,⟨Z3752,(R Z7134 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4070,Z7661,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),(R Z4861 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5385 u107 107),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5849,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4307,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z4965,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2306,(R Z5477 u107 107),Z2306,Z2306⟩,⟨(R Z3123 u128 128),Z6762,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z561,Z4578,Z561,Z561⟩,⟨(R Z1443 u76 76),(R Z5199 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2506 u128 128),Z5646,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3521,Z6917,Z3521,Z3521⟩⟩,⟨⟨Z804,(R (R Z4742 u76 76) u107 107),Z804,Z804⟩,⟨(R Z1788 u36 36),Z5292,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2731,Z5768,Z2731,Z2731⟩,⟨Z3801,Z7198,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7256 u28 28),(R u1 Z13 1)⟩,⟨Z859,(R Z4782 u76 76),Z859,Z859⟩,⟨(R u102 Z1951 102),Z5312,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5792 u107 107),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z271 u38 38),Z4203,(R Z7764 u28 28),(R Z271 u38 38)⟩,⟨(R u93 Z1051 93),(R Z4885 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2128 121),Z5405,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),(R Z5990 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R Z5000 u36 36) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩,⟨⟨(R u30 Z658 30),Z4634,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z5235 u36 36) u100 100),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R (R Z5678 u36 36) u100 100) u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3620,(R Z6997 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3975 u76 76),Z7419,(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z4806 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1972 102),Z5345,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2838,(R Z5814 u107 107),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),Z4239,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z4925 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2188,Z5435,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z6694,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R (R (R Z4477 u36 36) u100 100) u107 107),Z483,Z483⟩,⟨Z1328,(R Z5027 u107 107),Z1328,Z1328⟩,⟨Z2443,Z5615,Z2443,Z2443⟩,⟨Z3382,Z6835,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R (R Z5253 u36 36) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,(R (R Z5694 u36 36) u100 100),Z2647,Z2647⟩,⟨Z3712,(R Z7072 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u76 76),(R Z7527 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2012 71),(R (R Z5362 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2866,Z5834,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z333 71),Z4274,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z4944,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z5465,Z2254,Z2254⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4505 u36 36) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1385 95),Z5048,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2484,Z5633,Z2484,Z2484⟩,⟨Z3471,Z6879,Z3471,Z3471⟩⟩,⟨⟨Z773,Z4718,Z773,Z773⟩,⟨(R u102 Z1743 102),(R Z5279 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2688 u20 20),(R Z5755 u107 107),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3760,Z7164,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4083,Z7684,(R Z163 u36 36)⟩,⟨(R u84 Z1010 84),(R Z4865 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2070 102),(R Z5389 u107 107),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2910,Z5855,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z365 71),Z4319,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),Z4983,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5484,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6768,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4590 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5203,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z5651,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6925,Z3546,Z3546⟩⟩,⟨⟨Z808,(R Z4746 u76 76),Z808,Z808⟩,⟨(R Z1814 u100 100),Z5296,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5773,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3808,Z7203,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7288,(R u1 Z18 1)⟩,⟨Z883,(R (R Z4790 u76 76) u107 107),Z883,Z883⟩,⟨(R u102 Z1956 102),(R Z5318 u107 107),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2813 126),(R Z5796 u107 107),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4208 u36 36) u100 100),Z7809,(R u102 Z288 102)⟩,⟨(R u93 Z1067 93),(R Z4891 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5409,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6086,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4443,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5015,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R (R Z5593 u36 36) u100 100),Z2402,Z2402⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩,⟨⟨Z680,Z4642,Z680,Z680⟩,⟨(R u95 Z1604 95),Z5240,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2610,(R (R Z5682 u36 36) u100 100),Z2610,Z2610⟩,⟨Z3644,Z7031,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z3986 u76 76),(R Z7450 u28 28),Z35⟩,⟨Z907,(R Z4812 u76 76),Z907,Z907⟩,⟨(R u102 Z1976 102),Z5349,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2851,Z5819,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),Z4930,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2204,Z5441,Z2204,Z2204⟩,⟨(R u57 Z3030 57),Z6716,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4482 u36 36) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1340 u94 94),Z5033,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2451,(R Z5619 u107 107),Z2451,Z2451⟩,⟨Z3390,(R Z6845 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z4679,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R (R Z5257 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R (R Z5698 u36 36) u100 100),Z2659,Z2659⟩,⟨Z3718,Z7078,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4043 u76 76),Z7574,(R u65 Z70 65)⟩,⟨Z969,(R (R (R Z4843 u36 36) u76 76) u100 100),Z969,Z969⟩,⟨(R u71 Z2019 71),Z5377,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z5838,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),(R Z4279 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4948,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2280,Z5469,Z2280,Z2280⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6751,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4511 u36 36) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1424,Z5053,Z1424,Z1424⟩,⟨Z2491,Z5637,Z2491,Z2491⟩,⟨Z3493,Z6886,Z3493,Z3493⟩⟩,⟨⟨Z777,Z4727,Z777,Z777⟩,⟨(R u102 Z1756 102),(R Z5283 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2697,(R Z5759 u107 107),Z2697,Z2697⟩,⟨Z3776,Z7172,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,Z7714,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4870 u76 76) u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z2081 u100 100),Z5393,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2926 u128 128),Z5860,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4335 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),Z4987,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u125 125),Z5491,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6783 u28 28),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4599 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5207,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),(R (R Z5666 u36 36) u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3559,Z6930,Z3559,Z3559⟩⟩,⟨⟨(R u1 Z814 1),(R Z4750 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5300,Z1871,Z1871⟩,⟨Z2746,Z5777,Z2746,Z2746⟩,⟨Z3826,Z7223,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7303,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z4794 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1961 102),Z5323,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2825,(R Z5801 u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u102 Z292 102),(R Z4218 u107 107),Z7829,(R u102 Z292 102)⟩,⟨(R u30 Z1078 30),(R Z4899 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5413,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6270,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,Z4456,Z452,Z452⟩,⟨(R u121 Z1277 121),Z5019,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R (R Z5597 u36 36) u100 100),Z2413,Z2413⟩,⟨Z3352,Z6822,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),Z4647,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1637 95),Z5244,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2619,(R (R Z5686 u36 36) u100 100),Z2619,Z2619⟩,⟨Z3651,(R Z7043 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4002 u36 36) u76 76) u100 100),Z7465,(R u1 Z39 1)⟩,⟨Z915,(R Z4830 u76 76),Z915,Z915⟩,⟨(R u7 Z1990 7),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z5824,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),Z4255,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R (R Z5447 u36 36) u100 100),Z2213,Z2213⟩,⟨(R u57 Z3034 57),Z6720,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R (R Z4492 u36 36) u100 100),Z491,Z491⟩,⟨(R (R Z1363 u28 28) u31 31),Z5037,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2459,(R Z5623 u107 107),Z2459,Z2459⟩,⟨Z3427,Z6865,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z4691,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R (R Z5702 u36 36) u100 100),Z2663,Z2663⟩,⟨Z3735,Z7112,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z7628,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2024,Z5381,Z2024,Z2024⟩,⟨Z2878,Z5843,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4296,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,Z4953,Z1184,Z1184⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5473 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R Z3118 u128 128),Z6757,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z551,Z4563,Z551,Z551⟩,⟨(R u84 Z1431 84),Z5193,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2501 u128 128),Z5641,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3501,Z6903,Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4734 u76 76),Z794,Z794⟩,⟨Z1765,Z5288,Z1765,Z1765⟩,⟨(R u84 Z2707 84),Z5764,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3784,(R Z7192 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4112,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1018 84),(R (R Z4875 u76 76) u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2095 57),Z5397,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z5865,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4358,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R (R Z4992 u36 36) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2347 u125 125),Z5498,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u95 Z3257 95),Z6789,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4615 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5213 u107 107),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u121 Z2550 121),(R (R Z5670 u36 36) u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z6942,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4772 u36 36) u76 76) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1898 102),Z5304,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2761,Z5783,Z2761,Z2761⟩,⟨Z3830,Z7234,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7253 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4778 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1905 102),Z5309,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2771 u125 125),Z5788,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,Z4192,(R Z7760 u28 28),Z268⟩,⟨Z1023,(R Z4881 u76 76),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z5402,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z5870,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4424 u36 36) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,(R (R Z4997 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z5506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3321,Z6800,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4626,Z654,Z654⟩,⟨(R u95 Z1585 95),Z5219,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z5675 u36 36) u100 100) u107 107),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7360 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z4801 u36 36) u76 76) u100 100),Z897,Z897⟩,⟨(R u102 Z1968 102),Z5342,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2830,(R Z5810 u107 107),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z4921,Z1088,Z1088⟩,⟨Z2183,(R (R Z5431 u36 36) u100 100),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6518,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z461,Z4464,Z461,Z461⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5024 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,Z5612,Z2431,Z2431⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4662,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5250 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R Z5691 u36 36) u100 100),Z2635,Z2635⟩,⟨Z3707,Z7064,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4019 u76 76),Z7485,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4835 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5359 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z5831,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4266 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z4940 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,(R (R Z5452 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u121 Z3057 121),Z6733,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R (R Z4498 u36 36) u100 100),Z514,Z514⟩,⟨(R u95 Z1374 95),Z5043,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5630,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3445,Z6870,Z3445,Z3445⟩⟩,⟨⟨Z765,Z4714,Z765,Z765⟩,⟨Z1732,Z5276,Z1732,Z1732⟩,⟨Z2668,(R (R Z5707 u36 36) u100 100),Z2668,Z2668⟩,⟨Z3756,Z7154,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,Z7674,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4862 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z2058 102),(R Z5386 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5850,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4308,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R (R Z4979 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R Z5478 u107 107),Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6765,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z564,Z4579,Z564,Z564⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5200,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2507,Z5648,Z2507,Z2507⟩,⟨Z3522,Z6920,Z3522,Z3522⟩⟩,⟨⟨(R Z805 u76 76),(R Z4743 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1790 u36 36),Z5293,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,Z5770,Z2735,Z2735⟩,⟨Z3803,Z7199,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,Z7274,(R u1 Z14 1)⟩,⟨Z864,(R Z4783 u76 76),Z864,Z864⟩,⟨(R u102 Z1952 102),Z5314,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u126 Z2807 126),(R Z5793 u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z272 u38 38),Z4204,(R Z7765 u28 28),(R Z272 u38 38)⟩,⟨(R u93 Z1054 93),(R Z4886 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u107 107),Z5406,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2952 121),Z6014,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4437,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1256 u29 29),(R (R Z5001 u36 36) u100 100),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u126 Z2393 126),(R (R Z5590 u36 36) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,(R Z6808 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z663,Z4635,Z663,Z663⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5237,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2602,(R (R (R Z5679 u36 36) u100 100) u107 107),Z2602,Z2602⟩,⟨Z3633,Z7016,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),(R Z7446 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z4808 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1973 102),Z5346,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2839,(R Z5815 u107 107),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),Z4240,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z4927,Z1121,Z1121⟩,⟨Z2194,Z5436,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z6706,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R (R (R Z4478 u36 36) u100 100) u107 107),Z484,Z484⟩,⟨(R Z1336 u94 94),Z5029,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2448 u107 107),Z5616,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3384,(R Z6841 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),Z4668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R (R Z5254 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R (R Z5695 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3713,Z7075,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u76 76),Z7553,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R (R (R Z4840 u36 36) u76 76) u100 100) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2013 71),Z5374,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,Z5835,Z2868,Z2868⟩⟩,⟨⟨Z334,Z4275,Z334,Z334⟩,⟨(R u71 Z1167 71),Z4945,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z5466,Z2255,Z2255⟩,⟨(R (R Z3092 u58 58) u64 64),Z6748,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4506 u36 36) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨Z2485,Z5634,Z2485,Z2485⟩,⟨Z3488,Z6880,Z3488,Z3488⟩⟩,⟨⟨Z774,Z4719,Z774,Z774⟩,⟨(R u102 Z1744 102),(R Z5280 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2693,(R Z5756 u107 107),Z2693,Z2693⟩,⟨Z3762,Z7167,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4084,(R Z7692 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1011 84),(R Z4866 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z2071 102),Z5390,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2916,Z5856,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4322 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,Z4984,Z1217,Z1217⟩,⟨(R (R Z2320 u46 46) u61 61),Z5485,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3211,Z6772,Z3211,Z3211⟩⟩,⟨⟨(R Z572 u28 28),(R Z4594 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5204,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2535 121),Z5652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6927,Z3547,Z3547⟩⟩,⟨⟨(R Z809 u76 76),(R Z4747 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5297,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5774,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3821,Z7204,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7289,(R u65 Z19 65)⟩,⟨Z884,(R Z4791 u76 76),Z884,Z884⟩,⟨(R u102 Z1957 102),Z5319,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5798 u107 107),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4213,Z7812,(R u102 Z289 102)⟩,⟨Z1072,(R Z4892 u76 76),Z1072,Z1072⟩,⟨(R (R Z2159 u46 46) u58 58),Z5410,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z6130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4447,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5016,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R (R Z5594 u36 36) u100 100),Z2404,Z2404⟩,⟨Z3339,Z6815,Z3339,Z3339⟩⟩,⟨⟨Z683,Z4643,Z683,Z683⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨Z2611,(R (R Z5683 u36 36) u100 100),Z2611,Z2611⟩,⟨Z3645,Z7033,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u76 76),(R Z7452 u28 28),(R u1 Z36 1)⟩,⟨Z908,(R (R (R Z4826 u36 36) u76 76) u100 100),Z908,Z908⟩,⟨Z1977,Z5350,Z1977,Z1977⟩,⟨Z2852,Z5820,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),Z4931,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R (R Z5444 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z6717,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4484 u36 36) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,Z5034,Z1341,Z1341⟩,⟨(R Z2452 u107 107),(R Z5620 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3415,(R Z6847 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4683,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5268 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R (R Z5699 u36 36) u100 100),Z2660,Z2660⟩,⟨Z3719,Z7079,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u76 76),(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),Z5378,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,Z5840,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z338 7),Z4283,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z4949,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5470,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3105,Z6752,Z3105,Z3105⟩⟩,⟨⟨Z547,(R Z4553 u107 107),Z547,Z547⟩,⟨(R u84 Z1425 84),Z5054,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2493,Z5638,Z2493,Z2493⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩,⟨⟨Z779,Z4730,Z779,Z779⟩,⟨(R u102 Z1757 102),(R Z5284 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2699 84),(R Z5760 u107 107),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3778,Z7173,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4098,Z7719,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z4871 u76 76) u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2083,Z5394,Z2083,Z2083⟩,⟨(R Z2928 u128 128),Z5861,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4338,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z4988,Z1222,Z1222⟩,⟨(R Z2344 u125 125),Z5493,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6786,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4606 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5209,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2544 121),(R (R Z5667 u36 36) u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3560,Z6931,Z3560,Z3560⟩⟩,⟨⟨(R u1 Z817 1),(R Z4768 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5301,Z1885,Z1885⟩,⟨Z2751,Z5778,Z2751,Z2751⟩,⟨Z3827,Z7225,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7337,(R u65 Z23 65)⟩,⟨(R Z890 u20 20),(R Z4795 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1962 102),Z5324,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2826,(R Z5802 u107 107),Z2826,Z2826⟩⟩,⟨⟨(R u102 Z293 102),(R Z4220 u107 107),Z7843,(R u102 Z293 102)⟩,⟨Z1079,(R Z4900 u76 76),Z1079,Z1079⟩,⟨Z2166,Z5414,Z2166,Z2166⟩,⟨(R (R u121 Z2964 121) u125 125),Z6386,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z453,Z4459,Z453,Z453⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5020,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2415,(R Z5608 u107 107),Z2415,Z2415⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩,⟨⟨(R Z701 u94 94),Z4654,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u95 Z1638 95),Z5245,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2620,(R (R Z5687 u36 36) u100 100),Z2620,Z2620⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4004 u36 36) u76 76) u100 100),Z7470,(R u1 Z41 1)⟩,⟨Z917,(R Z4831 u76 76),Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R Z5355 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z5825,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),Z4261,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R (R Z5448 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u121 Z3045 121),Z6724,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4493 u36 36) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5038,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2461,Z5625,Z2461,Z2461⟩,⟨Z3437,Z6866,Z3437,Z3437⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4696,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1704 65),Z5272,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,(R (R Z5703 u36 36) u100 100),Z2664,Z2664⟩,⟨Z3737,Z7124,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,Z7629,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2030,(R Z5382 u107 107),Z2030,Z2030⟩,⟨Z2884,Z5844,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4299,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R (R Z4954 u36 36) u100 100),Z1191,Z1191⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5474 u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R Z3119 u128 128),Z6758,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z553,Z4567,Z553,Z553⟩,⟨Z1433,Z5195,Z1433,Z1433⟩,⟨(R Z2503 u128 128),Z5642,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩,⟨⟨Z798,(R Z4738 u76 76),Z798,Z798⟩,⟨Z1779,Z5289,Z1779,Z1779⟩,⟨(R u84 Z2710 84),Z5765,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3787,Z7195,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1019 84),(R Z4876 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u57 Z2099 57),Z5398,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),Z5866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4362,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1226 84),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 Z2377 126),Z5502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6790,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4616 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5214,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u121 Z2551 121),(R (R Z5671 u36 36) u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z6965,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z4774 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1899 102),Z5305,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2766 u125 125),Z5784,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3833,(R Z7238 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4780 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z5310,Z1914,Z1914⟩,⟨(R u126 Z2800 126),(R Z5789 u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4196,(R Z7761 u28 28),(R Z269 u38 38)⟩,⟨Z1027,(R Z4882 u76 76),Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z5403,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5871,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4430,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z4998 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5507,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3323,Z6803,Z3323,Z3323⟩⟩,⟨⟨(R u30 Z655 30),Z4627,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u95 Z1586 95),Z5220,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5676 u36 36) u100 100) u107 107),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3615,(R Z6982 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3927 u36 36) u100 100),Z7394,(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z4803 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1969 102),(R Z5343 u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2836,(R Z5812 u107 107),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z310 7),Z4232,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z4922,Z1103,Z1103⟩,⟨Z2185,Z5433,Z2185,Z2185⟩,⟨Z3018,(R Z6554 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4467,Z472,Z472⟩,⟨Z1317,(R Z5025 u107 107),Z1317,Z1317⟩,⟨Z2435,Z5613,Z2435,Z2435⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4663,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5251 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R (R Z5692 u36 36) u100 100),Z2640,Z2640⟩,⟨Z3708,Z7068,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4022 u76 76),Z7488,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R Z4836 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5360 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z5832,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4267 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z4942,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2249,(R (R Z5453 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u121 Z3059 121),(R Z6738 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R (R Z4502 u36 36) u100 100),Z515,Z515⟩,⟨(R u95 Z1378 95),Z5044,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5631,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩,⟨⟨Z770,Z4715,Z770,Z770⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5277 u107 107),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2671,(R Z5753 u107 107),Z2671,Z2671⟩,⟨Z3758,Z7155,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,Z7676,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4863 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z2059 102),(R Z5387 u107 107),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5851,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4311,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z4981,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5479 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z6766,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4583,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5201,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u57 Z2509 57),Z5649,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z6921,Z3524,Z3524⟩⟩,⟨⟨(R Z806 u76 76),(R Z4744 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,Z5294,Z1791,Z1791⟩,⟨Z2738,Z5771,Z2738,Z2738⟩,⟨Z3805,Z7200,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7283,(R u1 Z15 1)⟩,⟨Z871,(R Z4786 u76 76),Z871,Z871⟩,⟨(R u102 Z1954 102),(R (R Z5315 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2809 126),(R Z5794 u107 107),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4206 u36 36) u100 100),(R Z7767 u28 28),(R u102 Z286 102)⟩,⟨(R u93 Z1058 93),(R Z4888 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2136,Z5407,Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z6038,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4438,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5013,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z5591 u36 36) u100 100),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨(R u30 Z664 30),Z4638,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5238 u107 107),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2607,(R (R Z5680 u36 36) u100 100),Z2607,Z2607⟩,⟨Z3635,Z7023,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u76 76),(R Z7448 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z4810 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1974 102),Z5347,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2840,(R Z5816 u107 107),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z318 71),Z4243,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z4928 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z5437,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R (R (R Z4479 u36 36) u100 100) u107 107),Z485,Z485⟩,⟨(R Z1337 u94 94),Z5030,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2449 u107 107),(R Z5617 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3385,(R Z6843 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),Z4670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R Z5255 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R (R Z5696 u36 36) u100 100),Z2655,Z2655⟩,⟨Z3715,Z7076,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u76 76),Z7563,(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2016 71),Z5375,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z5836,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z335 7),Z4276,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4946,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2258,Z5467,Z2258,Z2258⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6749,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4508 u36 36) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1421,Z5051,Z1421,Z1421⟩,⟨Z2487,Z5635,Z2487,Z2487⟩,⟨Z3489,Z6883,Z3489,Z3489⟩⟩,⟨⟨Z775,Z4722,Z775,Z775⟩,⟨Z1746,(R Z5281 u107 107),Z1746,Z1746⟩,⟨Z2694,(R Z5757 u107 107),Z2694,Z2694⟩,⟨Z3763,Z7168,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4086 u107 107),(R Z7693 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1012 84),(R Z4867 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z2072 102),Z5391,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2920,Z5858,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4323 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),Z4985,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),Z5486,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6773,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4595 u107 107),Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5205,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2538 121),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z6928,Z3550,Z3550⟩⟩,⟨⟨(R Z810 u76 76),(R Z4748 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5298,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5775,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z7205 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7292,(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R Z4792 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1959 102),Z5320,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 Z2816 126),(R Z5799 u107 107),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,Z4214,Z7823,Z290⟩,⟨Z1076,(R Z4893 u76 76),Z1076,Z1076⟩,⟨(R Z2160 u58 58),Z5411,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2961 121),(R Z6194 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4452,Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5017,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2407,(R (R Z5595 u36 36) u100 100),Z2407,Z2407⟩,⟨Z3341,Z6817,Z3341,Z3341⟩⟩,⟨⟨Z685,Z4644,Z685,Z685⟩,⟨(R u30 Z1620 30),Z5242,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2612,(R (R Z5684 u36 36) u100 100),Z2612,Z2612⟩,⟨Z3647,Z7037,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u76 76),Z7463,(R u1 Z37 1)⟩,⟨Z909,(R Z4828 u76 76),Z909,Z909⟩,⟨(R u7 Z1981 7),Z5351,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,Z5821,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z322 71),Z4251,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),Z4932,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,(R (R (R Z5445 u36 36) u100 100) u107 107),Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6718,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4486 u36 36) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1355,Z5035,Z1355,Z1355⟩,⟨(R Z2453 u107 107),(R Z5621 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3424,Z6856,Z3424,Z3424⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4687,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1700 65),Z5269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R (R Z5700 u36 36) u100 100),Z2661,Z2661⟩,⟨Z3722,Z7091,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4054,(R Z7594 u28 28),Z88⟩,⟨(R u84 Z998 84),(R (R (R Z4845 u36 36) u76 76) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2022 71),Z5379,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z5841,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z339 7),Z4287,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4950,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5471,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3107,Z6753,Z3107,Z3107⟩⟩,⟨⟨Z548,(R Z4554 u107 107),Z548,Z548⟩,⟨Z1427,Z5055,Z1427,Z1427⟩,⟨Z2495,Z5639,Z2495,Z2495⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨Z780,Z4731,Z780,Z780⟩,⟨Z1758,Z5285,Z1758,Z1758⟩,⟨(R u84 Z2701 84),Z5761,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,Z7189,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,Z7727,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z4873 u76 76) u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2086 57),Z5395,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2929 u128 128),Z5862,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z386,Z4343,Z386,Z386⟩,⟨Z1223,Z4989,Z1223,Z1223⟩,⟨(R Z2345 u125 125),Z5495,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u95 Z3255 95),Z6787,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4611 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5210 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z5668 u36 36) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6939,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z819 1),(R Z4769 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,Z5302,Z1888,Z1888⟩,⟨Z2752,Z5779,Z2752,Z2752⟩,⟨Z3828,Z7227,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7339,(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z4796 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1963 102),Z5325,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2827,(R Z5803 u107 107),Z2827,Z2827⟩⟩,⟨⟨Z294,Z4221,Z7850,Z294⟩,⟨(R u30 Z1081 30),(R Z4901 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2175,Z5415,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z456,Z4461,Z456,Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5021 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2427,Z5609,Z2427,Z2427⟩,⟨Z3357,Z6825,Z3357,Z3357⟩⟩,⟨⟨(R Z702 u94 94),Z4656,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1640 95),Z5246,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2623,(R (R Z5688 u36 36) u100 100),Z2623,Z2623⟩,⟨Z3665,Z7050,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u76 76),Z7479,(R u1 Z44 1)⟩,⟨Z932,(R Z4832 u76 76),Z932,Z932⟩,⟨(R u7 Z1993 7),(R (R Z5356 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z5826,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z327 71),Z4262,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4936,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R (R Z5449 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z6725,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,(R (R Z4494 u36 36) u100 100),Z496,Z496⟩,⟨(R (R Z1366 u28 28) u31 31),Z5039,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2463,Z5626,Z2463,Z2463⟩,⟨Z3439,Z6867,Z3439,Z3439⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨Z1706,Z5273,Z1706,Z1706⟩,⟨Z2665,(R (R Z5704 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3738,(R Z7130 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,Z7639,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4859 u76 76) u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2038,(R Z5383 u107 107),Z2038,Z2038⟩,⟨Z2888,Z5846,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4301,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z4956,Z1197,Z1197⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5475 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3120 u128 128),Z6760,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨(R u84 Z1435 84),(R (R Z5196 u36 36) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u128 128),Z5644,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3505,Z6906,Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R (R Z4739 u36 36) u76 76) u100 100),Z799,Z799⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨(R Z2713 u100 100),Z5766,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3789,Z7196,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R Z7753 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1020 84),(R Z4877 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u57 Z2100 57),Z5399,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),Z5867,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R Z4994 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2380 126),Z5503,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,Z6794,Z3317,Z3317⟩⟩,⟨⟨Z647,(R Z4618 u107 107),Z647,Z647⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5215,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2556,(R (R (R Z5672 u36 36) u100 100) u107 107),Z2556,Z2556⟩,⟨Z3575,(R Z6972 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4775 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1900 102),Z5306,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2767 u125 125),Z5785,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3835,Z7244,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7255 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4781 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5311,Z1923,Z1923⟩,⟨(R u126 Z2803 126),(R Z5790 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4202,(R Z7763 u28 28),(R Z270 u38 38)⟩,⟨(R Z1044 u29 29),(R Z4884 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2126 121),Z5404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),Z5872,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z4999 u36 36) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2390 126),(R (R Z5588 u36 36) u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4630,Z657,Z657⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5221,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z5677 u36 36) u100 100) u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,(R Z6996 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z4804 u76 76) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1971 102),Z5344,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2837,(R Z5813 u107 107),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z312 7),Z4236,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,Z4924,Z1108,Z1108⟩,⟨Z2187,(R Z5434 u107 107),Z2187,Z2187⟩,⟨(R u57 Z3019 57),(R Z6562 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z476,(R (R Z4474 u36 36) u100 100),Z476,Z476⟩,⟨Z1322,(R Z5026 u107 107),Z1322,Z1322⟩,⟨Z2441,Z5614,Z2441,Z2441⟩,⟨Z3378,Z6834,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5252 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R (R Z5693 u36 36) u100 100),Z2644,Z2644⟩,⟨Z3710,Z7069,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u76 76),Z7508,(R u65 Z65 65)⟩,⟨(R u84 Z944 84),(R Z4837 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2010 71),(R (R Z5361 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2865,Z5833,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4268 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4943 u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2252,(R Z5464 u107 107),Z2252,Z2252⟩,⟨(R Z3069 u107 107),Z6741,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z519,(R (R Z4504 u36 36) u100 100),Z519,Z519⟩,⟨(R u95 Z1384 95),Z5046,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2482,Z5632,Z2482,Z2482⟩,⟨Z3447,Z6878,Z3447,Z3447⟩⟩,⟨⟨Z771,Z4716,Z771,Z771⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5278 u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2677,(R Z5754 u107 107),Z2677,Z2677⟩,⟨Z3759,Z7163,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4074 u36 36) u100 100),Z7678,Z141⟩,⟨(R u84 Z1009 84),(R Z4864 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2064,(R Z5388 u107 107),Z2064,Z2064⟩,⟨Z2905,Z5852,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,(R Z4982 u107 107),Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z5482,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z6767,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4587,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5202,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u57 Z2512 57),Z5650,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6924,Z3545,Z3545⟩⟩,⟨⟨(R Z807 u76 76),(R Z4745 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5295,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,Z7201,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7287,(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z4787 u36 36) u76 76) u100 100),Z882,Z882⟩,⟨(R u102 Z1955 102),Z5317,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z5795 u107 107),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z287,(R (R Z4207 u36 36) u100 100),(R Z7768 u28 28),Z287⟩,⟨(R u93 Z1060 93),(R Z4889 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2151,Z5408,Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z6062 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5014,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2401,(R (R Z5592 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨Z679,Z4639,Z679,Z679⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5239,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2608,(R (R Z5681 u36 36) u100 100),Z2608,Z2608⟩,⟨Z3642,Z7025,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u76 76),(R Z7449 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z4811 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1975 102),Z5348,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2848,Z5817,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z4929,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z5439,Z2198,Z2198⟩,⟨(R u57 Z3029 57),Z6715,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,(R (R (R Z4480 u36 36) u100 100) u107 107),Z486,Z486⟩,⟨(R Z1339 u94 94),Z5032,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2450 u107 107),(R Z5618 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3388,(R Z6844 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4671,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1694 65),(R (R Z5256 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R (R Z5697 u36 36) u100 100),Z2657,Z2657⟩,⟨Z3716,Z7077,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u76 76),Z7566,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),Z5376,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z5837,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z336 7),(R Z4278 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z4947,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,Z5468,Z2261,Z2261⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6750,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4510 u36 36) u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1422 84),Z5052,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2489,Z5636,Z2489,Z2489⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩,⟨⟨Z776,Z4723,Z776,Z776⟩,⟨(R u102 Z1755 102),(R Z5282 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u84 Z2696 84),(R Z5758 u107 107),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3775,Z7169,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,(R Z4087 u107 107),(R Z7695 u28 28),Z194⟩,⟨(R u84 Z1013 84),(R (R Z4868 u76 76) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2076,Z5392,Z2076,Z2076⟩,⟨(R Z2925 u128 128),Z5859,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z4986,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,Z5487,Z2336,Z2336⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6782,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4598 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5206,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2541 121),(R (R Z5665 u36 36) u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,Z6929,Z3551,Z3551⟩⟩,⟨⟨Z811,(R Z4749 u76 76),Z811,Z811⟩,⟨(R Z1817 u107 107),Z5299,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2745 u61 61),Z5776,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3825,Z7211,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7300,(R u65 Z21 65)⟩,⟨(R Z886 u20 20),(R Z4793 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1960 102),Z5321,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z5800 u107 107),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4215,Z7828,(R u102 Z291 102)⟩,⟨Z1077,(R Z4896 u76 76),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),Z5412,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R Z6254 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4455,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2409,(R (R Z5596 u36 36) u100 100),Z2409,Z2409⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5243,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2613,(R (R Z5685 u36 36) u100 100),Z2613,Z2613⟩,⟨Z3649,Z7038,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3998 u76 76),Z7464,(R u1 Z38 1)⟩,⟨Z910,(R (R Z4829 u76 76) u107 107),Z910,Z910⟩,⟨(R u7 Z1984 7),(R (R Z5353 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z5822,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z324 71),Z4254,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z4933,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R (R Z5446 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6719,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4490 u36 36) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5036,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2454,(R Z5622 u107 107),Z2454,Z2454⟩,⟨Z3425,Z6863,Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4688,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,(R (R Z5701 u36 36) u100 100),Z2662,Z2662⟩,⟨Z3733,Z7103,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,Z7623,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),Z5380,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z5842,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z4951,Z1182,Z1182⟩,⟨(R (R Z2291 u76 76) u107 107),Z5472,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3117,(R Z6754 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z550,(R Z4555 u107 107),Z550,Z550⟩,⟨(R u84 Z1429 84),Z5056,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2498,Z5640,Z2498,Z2498⟩,⟨Z3500,Z6897,Z3500,Z3500⟩⟩,⟨⟨Z788,Z4732,Z788,Z788⟩,⟨(R Z1762 u100 100),Z5286,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2705 84),Z5762,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3782,Z7191,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,Z7729,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z4874 u76 76) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),Z5396,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u128 128),Z5864,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4347,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z4990,Z1224,Z1224⟩,⟨(R Z2346 u125 125),Z5497,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u95 Z3256 95),Z6788,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4614 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u30 (R Z1521 u29 29) 30),Z5212,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R u121 Z2548 121),(R (R Z5669 u36 36) u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,Z6940,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z4771 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),Z5303,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,Z5780,Z2755,Z2755⟩,⟨Z3829,Z7232,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,Z7349,(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z4797 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1965 102),Z5326,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2828,(R Z5804 u107 107),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z302 7),Z4222,Z7851,(R u7 Z302 7)⟩,⟨Z1082,(R Z4902 u76 76),Z1082,Z1082⟩,⟨Z2177,Z5416,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6434,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨Z1288,(R Z5022 u107 107),Z1288,Z1288⟩,⟨Z2429,Z5610,Z2429,Z2429⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩,⟨⟨(R Z703 u94 94),Z4658,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5248 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,(R (R Z5689 u36 36) u100 100),Z2632,Z2632⟩,⟨Z3689,Z7053,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u76 76),Z7483,(R u1 Z45 1)⟩,⟨Z935,(R Z4833 u76 76),Z935,Z935⟩,⟨(R u7 Z1995 7),(R (R Z5357 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z5827,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z328 71),Z4263,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z4937,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R (R Z5450 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z6726,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z499,(R (R Z4495 u36 36) u100 100),Z499,Z499⟩,⟨(R u95 Z1372 95),Z5040,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2472,Z5628,Z2472,Z2472⟩,⟨Z3441,Z6868,Z3441,Z3441⟩⟩,⟨⟨Z762,Z4704,Z762,Z762⟩,⟨Z1712,Z5274,Z1712,Z1712⟩,⟨Z2666,(R (R Z5705 u36 36) u100 100),Z2666,Z2666⟩,⟨Z3739,(R Z7133 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R Z7648 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4860 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2050,(R Z5384 u107 107),Z2050,Z2050⟩,⟨(R (R Z2899 u54 54) u64 64),Z5848,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4303,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z4963,Z1202,Z1202⟩,⟨Z2295,(R Z5476 u107 107),Z2295,Z2295⟩,⟨Z3121,Z6761,Z3121,Z3121⟩⟩,⟨⟨Z557,Z4575,Z557,Z557⟩,⟨(R u84 Z1438 84),Z5198,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2505 u128 128),Z5645,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3519,Z6913,Z3519,Z3519⟩⟩,⟨⟨Z800,(R Z4741 u76 76),Z800,Z800⟩,⟨(R Z1787 u36 36),Z5291,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2719,Z5767,Z2719,Z2719⟩,⟨Z3795,Z7197,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4190,(R Z7755 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1021 84),(R Z4879 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u57 Z2102 57),Z5400,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z5868,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4366,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1228,(R (R Z4995 u36 36) u100 100),Z1228,Z1228⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5504,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3318,Z6795,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4619 u107 107),Z652,Z652⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5216,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2560,(R (R (R Z5673 u36 36) u100 100) u107 107),Z2560,Z2560⟩,⟨Z3579,Z6976,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R Z4776 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1902 102),Z5307,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2769 u125 125),Z5786,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3837,Z7246,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32463 ok32463)
