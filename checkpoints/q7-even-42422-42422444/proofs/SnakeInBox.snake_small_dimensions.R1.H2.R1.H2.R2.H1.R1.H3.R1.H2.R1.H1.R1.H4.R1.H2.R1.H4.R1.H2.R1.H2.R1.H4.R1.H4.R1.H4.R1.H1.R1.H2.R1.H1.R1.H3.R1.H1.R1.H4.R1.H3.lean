import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s15309 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8560145030894435418160) (lf 155653) (lf 155653)) (lf 12148170901) (lf 131407411765419) (lf 125356405981236)) (node (lf 117110136348821) (lf 15369609413) (lf 14020074998952721350716) (lf 130855843307630)) (node (lf 88521223397517) (lf 14027423888) (lf 3490145) (lf 8191020978444014092300)) (node (lf 3288670217) (lf 761933) (lf 7822239228152575868956) (lf 8560172038198548529174))) (node (node (node (lf 95118293082253) (lf 999913479236993086) (lf 95118293082253) (lf 95118293082253)) (lf 1107989974220161174) (lf 1957999) (lf 116561923440716)) (node (lf 117659959230615) (lf 5973254153) (lf 3227925) (lf 936836692550352904)) (node (lf 6375858207) (lf 118761551708356) (lf 3506547) (lf 8781442889593360089100)) (node (lf 128654538801323) (lf 1859683) (lf 8633895973994342301736) (lf 8191210137324945391642))) (node (node (node (lf 1695903) (lf 8560262136579375169606) (lf 1695903) (lf 1695903)) (lf 104466155389082) (lf 111830139851395718072385586) (lf 8486457149184428113996)) (node (lf 84122774184073) (lf 1679437) (lf 3178801) (lf 7969759126551875895304)) (node (lf 725166411895472272) (lf 122609976533143) (lf 6641602569237720039448) (lf 8560009907512451268628)) (node (lf 7449468971) (lf 15638241507) (lf 98967589650476) (lf 8191327234213792120864))) (node (node (lf 11879587985) (lf 1630405) (lf 16577781975) (lf 126458467762266)) (node (lf 102815008792731) (lf 7449862223) (lf 3457353) (lf 972891877848842248)) (node (lf 10846928735012546469922) (lf 14564384921) (lf 8043735262827291246616) (lf 7969741119849947774998)) (node (lf 97318390276241) (lf 8781695141208057757862) (lf 116559775957036) (lf 8560172046994641551398)))) (node (node (node (node (lf 1409392645) (lf 8781541988576371720240) (lf 1409392645) (lf 1409392645)) (lf 4228309015) (lf 129207784521898) (lf 7822338321638029361206)) (node (lf 116560313417877) (lf 1468229559387799623) (lf 3482023) (lf 5903588682303826657288)) (node (lf 87971467575436) (lf 6107619411) (lf 3457381) (lf 7969669056758351577100)) (node (lf 11342766217) (lf 1826911) (lf 125354795368476) (lf 972891878788366358))) (node (node (node (lf 112160656195725) (lf 8560181070686570725444) (lf 112160656195725) (lf 112160656195725)) (lf 3691421721) (lf 131407411994799) (lf 125358553464916)) (node (lf 1677910037) (lf 1477237858288304136) (lf 3293463) (lf 6272640657369000624136)) (node (lf 14966595743) (lf 118761551593620) (lf 3375485) (lf 1044949472155336716)) (node (lf 33538393350187) (lf 15504023779) (lf 116559507521576) (lf 7969741125347505913888))) (node (node (node (lf 2214731789) (lf 1044953874765250648) (lf 2214731789) (lf 2214731789)) (lf 4094124061) (lf 1859795) (lf 128656551526476)) (node (lf 119307280507017) (lf 114912724082885) (lf 3178809) (lf 936845488643506184)) (node (lf 88521156264080) (lf 9076798001593970114710) (lf 8412526029114077249560) (lf 8781415872393642328084)) (node (lf 11879702695) (lf 1892455) (lf 100067101294636) (lf 7010555472807673069606))) (node (node (lf 1543675923) (lf 1663175) (lf 2023641) (lf 128658296356966)) (node (lf 102265185861787) (lf 16040730831) (lf 3490125) (lf 5534689831825006821388)) (node (lf 127005338443943) (lf 104576584825608357357961290) (lf 119856968712216) (lf 7305676347593705472022)) (node (lf 97318457376912) (lf 1908841) (lf 102266661453876) (lf 7010555475006696325162)))) (node (node (node (node (lf 92369178460297) (lf 1071971072335527984) (lf 92369178460297) (lf 92369178460297)) (lf 105015642841239) (lf 7315742797) (lf 116560715481146)) (node (lf 10256777031044749778962) (lf 126458200178887) (lf 3293449) (lf 936830095480487944)) (node (lf 2214846491) (lf 14698602707) (lf 3441003) (lf 7969687071156861091852)) (node (lf 15637815465) (lf 122610177982670) (lf 8043699236229295472668) (lf 8191327228716233981974))) (node (node (node (lf 385055) (lf 1071971073677705284) (lf 385055) (lf 385055)) (lf 171527438237736) (lf 131407076245678) (lf 125358956118106)) (node (lf 1677910025) (lf 13893214411) (lf 3522845) (lf 7305658325498614562824)) (node (lf 12819095703) (lf 52232641372183) (lf 3473789) (lf 6125012668180596998164)) (node (lf 11879686285) (lf 1892579) (lf 7822338313941447966760) (lf 8781442900588476366880))) (node (node (node (lf 3288604689) (lf 1071984268622545000) (lf 3288604689) (lf 3288604689)) (lf 34638576148511) (lf 958565) (lf 119860995244116)) (node (lf 720660063086346376) (lf 112713499443340) (lf 3277119) (lf 7231979435594699227144)) (node (lf 15369412777) (lf 729175) (lf 7822239225953552613400) (lf 7969885233938512265236)) (node (lf 12819226795) (lf 128108608643239) (lf 116559775957036) (lf 8560081975002093977638))) (node (node (lf 29139004497941) (lf 1859787) (lf 1007723) (lf 891800695001890848)) (node (lf 1286173) (lf 14966972615) (lf 3473749) (lf 6272559594774731063308)) (node (lf 126455515512999) (lf 122610245001371) (lf 128653061865496) (lf 936845489583030294)) (node (lf 12282405043) (lf 860261) (lf 8043735278220454035508) (lf 8560172049193664806954)))) (node (node (node (node (lf 1155085) (lf 7969876249829001691198) (lf 1155085) (lf 1155085)) (lf 135802505322647) (lf 892973) (lf 1523770)) (node (lf 118209782161559) (lf 7047159879) (lf 3162383) (lf 8191029983444245594120)) (node (lf 2080595991) (lf 102762974726248130400632900) (lf 3441009) (lf 7969714092754625363980)) (node (lf 129204361732267) (lf 6376071201) (lf 116558702215196) (lf 7305631313796454940698))) (node (node (node (lf 1302673) (lf 972891882009591878) (lf 1302673) (lf 1302673)) (lf 105015911211163) (lf 202317388120112) (lf 128658296356966)) (node (lf 2214797321) (lf 15772262603) (lf 3162407) (lf 8560036922513145774088)) (node (lf 2214830105) (lf 135804250415303) (lf 6346382606463792283672) (lf 6125039689778361270292)) (node (lf 3288719399) (lf 13134604257418583777378) (lf 8043744278822639026216) (lf 7969885240535582031904))) (node (node (lf 14026940557) (lf 105015844192430) (lf 7986667575) (lf 119861129461846)) (node (lf 972865490711117960) (lf 6375989323) (lf 3162439) (lf 8560145008904202862600)) (node (lf 15302230184) (lf 5973385241) (lf 125354526933016) (lf 7969714098252183502870)) (node (lf 16040583343) (lf 128108608413863) (lf 1409068) (lf 8560145025396877279270))) (node (node (lf 83417800140907063963435012) (lf 6778626117) (lf 1007677) (lf 1071944680097038368)) (node (lf 18143888187405) (lf 114912791199888) (lf 3391835) (lf 7305577262904345001996)) (node (lf 3288670247) (lf 761947) (lf 98966515908636) (lf 7969849206241004863510)) (node (lf 1482805) (lf 15638241449) (lf 8412679166894570913844) (lf 8781541985277836836906))))) (node (node (node (node (node (lf 286725) (lf 936856486444302384) (lf 286725) (lf 286725)) (lf 12148162708) (lf 130857656139978) (lf 128654940913716)) (node (lf 98966516727957) (lf 15369674949) (lf 3187075) (lf 1044957167193227358)) (node (lf 86322065875085) (lf 1728595) (lf 3514795) (lf 8559955859918876213260)) (node (lf 7046832169) (lf 761885) (lf 102265050841116) (lf 936857584211116054))) (node (node (node (lf 112710479126669) (lf 1044949475510779966) (lf 112710479126669) (lf 112710479126669)) (lf 1107986125593821334) (lf 7449960551) (lf 126457528238156)) (node (lf 117659959279767) (lf 7046995977) (lf 3162391) (lf 7969714090555602108424)) (node (lf 10805829787) (lf 118761551708308) (lf 3252619) (lf 936857583540027404)) (node (lf 128655344107691) (lf 6913040483) (lf 102265856147496) (lf 7969885237237047148570))) (node (node (node (lf 1695919) (lf 8781695123058330501190) (lf 1695919) (lf 1695919)) (lf 102816283967642) (lf 2023651) (lf 8634031101774372962380)) (node (lf 119307280507029) (lf 42336231399437) (lf 3309873) (lf 8560054936911655288840)) (node (lf 88521290514584) (lf 9076798002144061571270) (lf 7822194189957278826520) (lf 8560036929110215540756)) (node (lf 4228243495) (lf 15369789637) (lf 7527082324569524437036) (lf 8560262115688654241824))) (node (node (lf 14027071633) (lf 1663173) (lf 16577781943) (lf 128657491050586)) (node (lf 120407194837147) (lf 14027448523) (lf 3490121) (lf 999913475613114376)) (node (lf 10847144907794660253730) (lf 14564368537) (lf 8412670144302153367576) (lf 8191102048734865047574)) (node (lf 797232803100295312) (lf 9076843046387410583718) (lf 8634103141776224976940) (lf 936857585284857894)))) (node (node (node (node (lf 4630618117) (lf 972891880533196848) (lf 4630618117) (lf 4630618117)) (lf 3691307031) (lf 1071985919098699946) (lf 8412670160794827784246)) (node (lf 954862087519273109) (lf 14430101703) (lf 3178761) (lf 5534689829625983565832)) (node (lf 86321998758028) (lf 14430150867) (lf 3506533) (lf 6125012663782550487052)) (node (lf 15637749927) (lf 6376087639) (lf 128653330300956) (lf 999913476552638486))) (node (node (node (lf 112161729937549) (lf 8560199085085080240196) (lf 112161729937549) (lf 112161729937549)) (lf 3691323417) (lf 131407344877774) (lf 1736788)) (node (lf 18143619768329) (lf 1663051) (lf 3326231) (lf 6494001586253917896712)) (node (lf 10671579287) (lf 1761367) (lf 3391869) (lf 1071971069919608844)) (node (lf 26941055131661) (lf 15772459235) (lf 117659019165736) (lf 8560036935707285307424))) (node (node (node (lf 3288473613) (lf 1071975472529522776) (lf 3288473613) (lf 3288473613)) (lf 4094074925) (lf 1859763) (lf 117661971955796)) (node (lf 119307817394325) (lf 114362968260804) (lf 3277113) (lf 7969786148149640167432)) (node (lf 2886000675) (lf 1777753) (lf 98966247473176) (lf 7969786154746709934100)) (node (lf 12819243183) (lf 57731273252903) (lf 7822239236948668891180) (lf 7231916401692590342182))) (node (node (lf 1812111379) (lf 1728711) (lf 16577798361) (lf 666609718516678668)) (node (lf 119857371906203) (lf 13893198023) (lf 3375445) (lf 5682263784414951669772)) (node (lf 127005875314855) (lf 104576584825608357357961242) (lf 8634103130781108699160) (lf 7969759134248457289750)) (node (lf 97318323159184) (lf 7047274597) (lf 125356405981236) (lf 7305703380186586021930)))) (node (node (node (node (lf 10201727113) (lf 8781623053369664536624) (lf 10201727113) (lf 10201727113)) (lf 100617327796375) (lf 7315742765) (lf 125356808634426)) (node (lf 10256777044239291973655) (lf 5973270597) (lf 3178765) (lf 5903633718300100444168)) (node (lf 2214846487) (lf 1761491) (lf 3285391) (lf 6125039685380314759180)) (node (lf 15637749897) (lf 122610177982622) (lf 112160655638556) (lf 8560262110191096102934))) (node (node (node (lf 647199) (lf 8781695121958818873412) (lf 647199) (lf 647199)) (lf 171527438139416) (lf 7449944113) (lf 1785946)) (node (lf 5972893719) (lf 120410416455883) (lf 3178785) (lf 7453232278088559411208)) (node (lf 14966579351) (lf 119311441748167) (lf 3506557) (lf 7231817312605183361044)) (node (lf 96768634470540) (lf 1925347) (lf 8633995053186144632872) (lf 936853186835628064))) (node (node (node (lf 9731940489) (lf 8560289168072744091736) (lf 9731940489) (lf 9731940489)) (lf 1432179319744348190) (lf 958549) (lf 8634112170965712289876)) (node (lf 972865490711134356) (lf 114362968211596) (lf 3309887) (lf 7305766411889671651336)) (node (lf 15369412781) (lf 5973401625) (lf 7896026202248525037592) (lf 972891878654148628)) (node (lf 16040452267) (lf 131407277777095) (lf 125355869110316) (lf 8781442903887011250214))) (node (node (lf 46731190542357) (lf 1017928978064261316) (lf 1007707) (lf 891800695404544032)) (node (lf 18143888236565) (lf 16040714439) (lf 3490133) (lf 6493920523659648335884)) (node (lf 126456052383911) (lf 122060489244874) (lf 6641602571436743295004) (lf 7969786155846221561878)) (node (lf 12550840499) (lf 860201) (lf 8412670159695316156468) (lf 936857585553293354)))) (node (node (node (node (lf 42334217805837) (lf 936857586895470654) (lf 42334217805837) (lf 42334217805837)) (lf 135801968320663) (lf 7315693645) (lf 119859250413626)) (node (lf 118209782210711) (lf 5973270537) (lf 3244303) (lf 8559964864919107715080)) (node (lf 4228112411) (lf 102762974726248130400632852) (lf 3457393) (lf 7969741114352389636108)) (node (lf 129205167038635) (lf 193520355475544) (lf 125354795368476) (lf 7969714100451206758426))) (node (node (node (lf 1433745) (lf 999913479773864006) (lf 1433745) (lf 1433745)) (lf 102816351084699) (lf 1007715) (lf 1884262)) (node (lf 5972959257) (lf 129207314784459) (lf 3227943) (lf 8781397851398063046664)) (node (lf 10625473221738958618640) (lf 119311441649815) (lf 8043483061248158040088) (lf 7231844334202947633172)) (node (lf 4228259887) (lf 13134604255219359170628) (lf 117659019165736) (lf 972891879459455008))) (node (node (lf 10805715081) (lf 105015844192414) (lf 2023655) (lf 125358687682646)) (node (lf 1269787) (lf 7449731147) (lf 3227975) (lf 936856483759947784)) (node (lf 15302295720) (lf 729113) (lf 128653061865496) (lf 8191075027137100775446)) (node (lf 3288703017) (lf 131407143297191) (lf 7896125292435443646508) (lf 7305793449980110340134))) (node (node (lf 99516339658901) (lf 6778691653) (lf 893021) (lf 1044943973456347206)) (node (lf 85837127663781805736280084) (lf 114912791199888) (lf 3490139) (lf 7453151215494289850380)) (node (lf 26940786663433) (lf 6241869909) (lf 8043591149838238384156) (lf 8191210135125922136086)) (node (lf 3557187605) (lf 128108541542568) (lf 117659824472116) (lf 1044949474168602666))))) (node (node (node (node (node (lf 286739) (lf 936857585955946544) (lf 286739) (lf 286739)) (lf 1499191) (lf 130857656139946) (lf 102266795671606)) (node (lf 116558702772373) (lf 125358554316997) (lf 3252619) (lf 5460866824533992112136)) (node (lf 720662262378037388) (lf 5839167571) (lf 3391845) (lf 8781316788803793485836)) (node (lf 7046766601) (lf 6241820749) (lf 116558702215196) (lf 7969885235038023893014))) (node (node (node (lf 112711552966797) (lf 1071971073275052094) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974220062870) (lf 7449927759) (lf 1671244)) (node (lf 1253401) (lf 7047159817) (lf 3227927) (lf 8191075019440519381000)) (node (lf 10805829783) (lf 972894631594852500) (lf 3449251) (lf 7969885229540465754124)) (node (lf 128655344124075) (lf 7181475939) (lf 8633913988392851816488) (lf 972891879056801818))) (node (node (node (lf 113261375897744) (lf 999913480042299466) (lf 113261375897744) (lf 113261375897744)) (lf 4094124085) (lf 2023635) (lf 116561923440716)) (node (lf 88520954929289) (lf 12249124504285601153092) (lf 3424565) (lf 7231916385199915925512)) (node (lf 88521290514576) (lf 9076798002144061571222) (lf 7822230218754297856024) (lf 6494019607249497178132)) (node (lf 7449600047) (lf 15638241477) (lf 7822230229749414133804) (lf 8781623044573571514400))) (node (node (lf 14027202705) (lf 1728709) (lf 16577650871) (lf 126459138850916)) (node (lf 120409073885339) (lf 14027448519) (lf 3244363) (lf 1044949471886901256)) (node (lf 10847144912193109426215) (lf 119311374647448) (lf 116558433779736) (lf 8560036930209727168534)) (node (lf 97318457409704) (lf 9076870068535266164902) (lf 126455380754476) (lf 7969885243834116915238)))) (node (node (node (node (lf 1122313) (lf 999913478297468976) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 893035) (lf 126456051843126)) (node (lf 30238650343447) (lf 15503843527) (lf 3227913) (lf 5682263782215928414216)) (node (lf 87971467526284) (lf 14698586323) (lf 3539301) (lf 7231817308207136849932)) (node (lf 128104447402121) (lf 122610245099727) (lf 1277980) (lf 1044949472826425366))) (node (node (node (lf 112161730035853) (lf 972891881875374148) (lf 112161730035853) (lf 112161730035853)) (lf 3557105689) (lf 131407344877742) (lf 119861129461846)) (node (lf 2214797335) (lf 58829979623499) (lf 3244315) (lf 7010510420318724866056)) (node (lf 12819095707) (lf 52232775721031) (lf 3416479) (lf 5903633724897170210836)) (node (lf 11879686315) (lf 1876195) (lf 125355600674856) (lf 6494019613846566944800))) (node (node (node (lf 2214731785) (lf 1044957173300133982) (lf 2214731785) (lf 2214731785)) (lf 4094074909) (lf 1728691) (lf 8412697198885266473044)) (node (lf 119307280490633) (lf 936861435992506508) (lf 3309881) (lf 8560081958509419560968)) (node (lf 12148121769) (lf 5973401685) (lf 100065759117336) (lf 8781442893991406600212)) (node (lf 16040468655) (lf 61029808136231) (lf 102266124582956) (lf 7453277330577507614758))) (node (node (lf 1812127763) (lf 1859783) (lf 1908953) (lf 666609718919331852)) (node (lf 119859250954395) (lf 14966972619) (lf 3391829) (lf 5903624713299868942348)) (node (lf 127005875364007) (lf 104576584816600607743361050) (lf 125354526933016) (lf 8781415873493153955862)) (node (lf 1466419) (lf 7047274597) (lf 1474612) (lf 936845490925207594)))) (node (node (node (node (lf 11275468937) (lf 7305793463174249873470) (lf 11275468937) (lf 11275468937)) (lf 105015642742935) (lf 893029) (lf 126456320278586)) (node (lf 100615985504407) (lf 7047012421) (lf 3244301) (lf 936831194992132104)) (node (lf 4228128799) (lf 1794259) (lf 3375473) (lf 7231844329804901122060)) (node (lf 1044931881915957384) (lf 122610177917086) (lf 8043735265026314502172) (lf 6125039693076896153626))) (node (node (node (lf 647215) (lf 936859786455629894) (lf 647215) (lf 647215)) (lf 1531963) (lf 202317522370664) (lf 128658162139236)) (node (lf 2214797333) (lf 129206509478091) (lf 3244321) (lf 936839991085285384)) (node (lf 14966841503) (lf 119311441748119) (lf 3539325) (lf 7305604288900155785236)) (node (lf 1433647) (lf 1876069) (lf 112161460944936) (lf 936856485370560544))) (node (node (lf 10805715085) (lf 11732412989545260630046) (lf 958517) (lf 126458065109076)) (node (lf 972861642219094152) (lf 1695823) (lf 3350935) (lf 936853185225015304)) (node (lf 12081004712) (lf 729173) (lf 8412535036313332006936) (lf 1071971070456479764)) (node (lf 12819226791) (lf 131407277777063) (lf 126455380754476) (lf 7969849215037097885734))) (node (node (lf 46732801155093) (lf 1613893) (lf 1007675) (lf 999887086058979360)) (node (lf 18143888236557) (lf 16040845519) (lf 3539285) (lf 7010429357724455305228)) (node (lf 126456052433063) (lf 122060489244826) (lf 94568469331996) (lf 8560081966206000955414)) (node (lf 12550856883) (lf 15638257893) (lf 8486457135990288580660) (lf 7969885246033140170794)))) (node (node (node (node (lf 9887652997286160605188) (lf 7969885257028256448574) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 855784546461073558) (lf 7315693613) (lf 125356808634426)) (node (lf 100066162573463) (lf 7047012361) (lf 3260687) (lf 5903651732698609958920)) (node (lf 4228112407) (lf 102762974726248130400518164) (lf 3482023) (lf 6494019602851450667020)) (node (lf 129205167055019) (lf 1585318752055656480) (lf 98967321215016) (lf 7969741122048971030554))) (node (node (node (lf 1695889) (lf 1044949476047650886) (lf 1695889) (lf 1695889)) (lf 104466155454634) (lf 1007699) (lf 1917034)) (node (lf 5972893705) (lf 15772377291) (lf 3309863) (lf 6494019600652427411464)) (node (lf 88521357631641) (lf 135804250415255) (lf 8412417942723020161048) (lf 7305631310497920057364)) (node (lf 7449485359) (lf 13134604257418382426180) (lf 119858042454056) (lf 1044949473497514016))) (node (node (lf 11879456905) (lf 105015844126878) (lf 2023639) (lf 126458199326806)) (node (lf 50031738724379) (lf 6375989319) (lf 3342663) (lf 936857583271591944)) (node (lf 15302295724) (lf 14564384981) (lf 1245208) (lf 8560009908611962896406)) (node (lf 11215841098488869093392) (lf 9076870068535266394310) (lf 8412634126500250615852) (lf 936856485773213734))) (node (node (lf 117108525703317) (lf 55531042086981) (lf 892989) (lf 118761215451224)) (node (lf 85837127663780156267462668) (lf 114912791199888) (lf 3318163) (lf 936830095748923404)) (node (lf 2751782921) (lf 6241869853) (lf 8412526031313100505116) (lf 8560145016600784257046)) (node (lf 4094074901) (lf 61030076604459) (lf 119858847760436) (lf 8781623050071129653290))))) (node (node (node (node (node (lf 4630585349) (lf 7969885249331675054128) (lf 4630585349) (lf 4630585349)) (lf 4228309031) (lf 130857655943338) (lf 1490998)) (node (lf 116560313385109) (lf 6912925767) (lf 3318163) (lf 5682227753418909384712)) (node (lf 87971467575444) (lf 6107603027) (lf 3424613) (lf 7305586270103599759372)) (node (lf 11879653543) (lf 6241820701) (lf 119857237147676) (lf 8781541974282720559126))) (node (node (node (lf 94568470151309) (lf 936857587298123844) (lf 94568470151309) (lf 94568470151309)) (lf 3691421737) (lf 131407411994831) (lf 117661971955796)) (node (lf 18143619768341) (lf 1477237858288320580) (lf 3277079) (lf 8560009900915381501960)) (node (lf 12819112095) (lf 117112082825364) (lf 3187075) (lf 972891878117277708)) (node (lf 1417261) (lf 7181492323) (lf 102265856147496) (lf 1044949473094860826))) (node (node (node (lf 1187857) (lf 999917878491463768) (lf 1187857) (lf 1187857)) (lf 4094124077) (lf 2023603) (lf 8634103159368411021388)) (node (lf 119307817394327) (lf 12249124504285601103884) (lf 3522869) (lf 7453277314084833198088)) (node (lf 88521290481808) (lf 9076770979996205891734) (lf 8043591147639215128600) (lf 7969759133148945661972)) (node (lf 11879702699) (lf 127558718603460) (lf 8633886968994110799916) (lf 6494019617145101828134))) (node (node (lf 7674638256168252833928) (lf 1859781) (lf 2023657) (lf 128658162139236)) (node (lf 120409073901723) (lf 14966989007) (lf 3457357) (lf 8781695088973470040072)) (node (lf 100617059377319) (lf 1794139) (lf 117657945423896) (lf 6494019608349008805910)) (node (lf 97318457409680) (lf 9076870067985174806694) (lf 128654404042796) (lf 972891879862108198)))) (node (node (node (node (lf 9740061028098951421956) (lf 1044949474571255856) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 105015642841255) (lf 7315742821) (lf 112162668904506)) (node (lf 10256632915856673923090) (lf 15503909063) (lf 3260681) (lf 5903624711100845686792)) (node (lf 1302559) (lf 1745107) (lf 3359079) (lf 7305604284502109274124)) (node (lf 11879653513) (lf 122610245099679) (lf 7822338307344378200092) (lf 1071971070590697494))) (node (node (node (lf 647185) (lf 1044949475913433156) (lf 647185) (lf 647185)) (lf 1405152774043533336) (lf 131407344681134) (lf 1753174)) (node (lf 48930482233367) (lf 1486246156383649867) (lf 3391773) (lf 7231871349203642138632)) (node (lf 14966579355) (lf 48934106488855) (lf 3441021) (lf 936831195797438484)) (node (lf 11611234445) (lf 15772475619) (lf 1376296) (lf 8781415878990712094752))) (node (node (node (lf 3288473609) (lf 1071978771064406110) (lf 3288473609) (lf 3288473609)) (lf 4094009373) (lf 135255098540210) (lf 8634058127770183745620)) (node (lf 119307817394313) (lf 114362968260748) (lf 3244351) (lf 8781442887394336833544)) (node (lf 15369347241) (lf 5973401685) (lf 7527091320773662916632) (lf 936857584076898324)) (node (lf 11745452199) (lf 108203214782563847118798918) (lf 112161729380396) (lf 7969786164642314584102))) (node (node (lf 1220629) (lf 1728715) (lf 16510681304) (lf 720657312494387220)) (node (lf 119859250970779) (lf 16040714443) (lf 3424597) (lf 6124985642184786214924)) (node (lf 100067236446375) (lf 122610245066907) (lf 8634112137980363456536) (lf 7305703369191469744150)) (node (lf 3691421747) (lf 860263) (lf 8633995059783214399540) (lf 7969786166841337839658)))) (node (node (node (node (lf 11275534473) (lf 936856487383826494) (lf 11275534473) (lf 11275534473)) (lf 135802505322663) (lf 893005) (lf 128655343566906)) (node (lf 118208171548823) (lf 4765294601) (lf 3260685) (lf 7969669054559328321544)) (node (lf 6375612447) (lf 46734814781461) (lf 3408241) (lf 7305631306099873546252)) (node (lf 102816082665643) (lf 122609909481630) (lf 8412670146501176623132) (lf 7231844337501482516506))) (node (node (node (lf 1216014783430770704) (lf 8560199086184591867974) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 34638576050203) (lf 1657385143260479536) (lf 1867876)) (node (lf 1677893641) (lf 14698520779) (lf 3277089) (lf 7969741112153366380552)) (node (lf 1318945) (lf 122610110881943) (lf 3383707) (lf 7969687075554907602964)) (node (lf 3288719403) (lf 107598678076773038304280644) (lf 116559507521576) (lf 936857584882204704))) (node (node (lf 11879456909) (lf 105015911309487) (lf 7986798679) (lf 128657088397396)) (node (lf 972865490711134344) (lf 5302214727) (lf 3547567) (lf 7969849198544423469064)) (node (lf 125356406571176) (lf 5973385241) (lf 8486322012608304431128) (lf 8781623037976501747732)) (node (lf 16040452263) (lf 135805324288167) (lf 128654404042796) (lf 8191210143922015158310))) (node (node (lf 46732801187861) (lf 5704884293) (lf 1007725) (lf 1044923082332766240)) (node (lf 15944730714125) (lf 14027440332) (lf 3359067) (lf 7231790286609372577804)) (node (lf 1384489) (lf 120410617757850) (lf 7822194192156302082076) (lf 8781442895090918227990)) (node (lf 102266796671155) (lf 15638257833) (lf 116560312827956) (lf 8560181056392919564330)))) (node (node (node (node (lf 9887797121270329483268) (lf 972891881472720958) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1107989974220161190) (lf 7315497005) (lf 128655343566906)) (node (lf 117658348617879) (lf 7047159877) (lf 3293455) (lf 7969687068957837836296)) (node (lf 6375596055) (lf 119311307415701) (lf 3359091) (lf 8781415867995595816972)) (node (lf 102266259734699) (lf 193520221224992) (lf 7822230227550390878248) (lf 8560036932408750424090))) (node (node (node (lf 1433759) (lf 1071971073811923014) (lf 1433759) (lf 1433759)) (lf 104466155454618) (lf 811091) (lf 8043735291414593568844)) (node (lf 88520954929301) (lf 1053962173398221003) (lf 3326247) (lf 936842190108573704)) (node (lf 88521223381137) (lf 122609976631447) (lf 85772107743256) (lf 7969714097152671875092)) (node (lf 3154468903) (lf 13134604257418583777348) (lf 125355600674856) (lf 1071971071261786144))) (node (node (lf 14026940553) (lf 105015575691422) (lf 2023607) (lf 125358956118106)) (node (lf 10404224882845128286226) (lf 7449731143) (lf 3408201) (lf 8560199052099731406856)) (node (lf 56628540153895) (lf 119311441764505) (lf 7896161310237346398232) (lf 6494001593950499291158)) (node (lf 97318524526761) (lf 9076870068535266394278) (lf 8633995055385167888428) (lf 7969876236634862157862))) (node (node (lf 117110136316053) (lf 14295867589) (lf 761917) (lf 127557308473448)) (node (lf 88521223397525) (lf 14027440272) (lf 3408225) (lf 7969660049559096819724)) (node (lf 7046766631) (lf 761941) (lf 98966515908636) (lf 936856484699471894)) (node (lf 11363716799950764785684) (lf 109412288176133265261609002) (lf 8486529193584326639668) (lf 936853187909369904))))))
set_option maxRecDepth 524288 in
private def p15309 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2f41cf47d7804a06ca28cc5030a311f4e1fe87d28ef71dec10587d6923f24041ce444188822476279831892370e941dc435786ae0c1c18d44f5898e13d212dc52f04b610d248cc52f0a120eda467c8cf0a41245e47283188e3303dc38c4915839e05c2489c1c9030e05c2488c09906160c841308346921f062c0b8490d825a08e4074490b85e60a42484c1c7035a067a3e8c8fd061e0212366c9090d9a05f43e84909830605e40c086b8920f0c444684905874a0ef2481c06300aa1bf21edc3db02e92406280853091ff074402248fd8762118c22748fb867623e609580a291ef0bc414848a58226229404941eb80ae00aa0f2c1eb0076079247ac02502191d86104876091e70e8c1dc48f180f6080a477c31106e912be25784fe91db074412f48eb861a0c82474c4510a5d1446281851091cf14bc12d843891cb13cc29848e386f20e72470c4ed0a0a0edc21f831891b307c446c48df88ca088246ec44904ca0f1a46dc30b0645236623280990441235e0cd824291ab0eac20142bb85760dca469c4ff073523460728374919f13bc18d48cd83a20972465c30d06e50db61bd836c904b066c2024811833608f2251c19b092707cc11e436d860e0db2161c4db093501a640881bb104900760048049003a01a42518492803b03e400e4255875e100a00fc1bb04a9002e02582c30016007a464c38d06220dca463c12b01d10dbe1b780ea811f082404748c583e603a2461c09d01460cdc06c4845908a0b7441a489b8396079a433c26d04d6113a29bc131008914d6099809c82370eac1e340df846e046c06f44b783ea090a24bc01d092e12dc09d4533886210bc1d7840889430864108844e892b0bc42994079803a01e425084948a670d0414842f985ca0be2296c1d9086114ae098809c8a4f076412e452580a60052291c26704ca113a28ec1d904bd144e2988501073504660558118844b027c232821e843b087422382248a1f014444d4161809a0582252c2d90949141e030886680d3044c03444bd822612f21ffc47107fd0eee22883ba877b11441de41ff88aa07fa18ec45306390c6e229831a86db11cc1b6431988a60c621dfc451077d0ede22883b6877311441dc45038a4a141a26bc52d0a5512be29684ae8943148c25044998a4e1262263c4d7098d12c626b84b08a03140c28044fb8a0613ea279c50309e513a628184e889c7140c27144e78a3a139a270c51d09c1142628e850889fb14dc28744cd89fa1332265c513099512de28984b6890314d424045318a661202295c52b090114be29884808a4314bc24044418a421102447c04d111d04660368118917b0b9445e436b88e60daa460c06310d122be02f88609157014c009488f915e003a363c3ab081112d609280c50139127625a813a84ab127412a44bb82f612ea269c395072e13461888376899f13f426944bb809e13420e1c1c30975029e0bc80a6800b082c00244bb823608dc44782550976148c26740a782fa1b1a034c069014e023a454c2e50089130e1738044803f22ac00f4161817205f4007800302c100de2618036912f06fc447489580ca071c0224091806e22540484891807a07a224cc499006d1376448816289a302c4002449d893a00da25ec0ab009a05ec0dc8004895300e401f81e8800b12a427e84bd02c2001400188968953124425488a88987130c0b2449d893a144c26844ad914612b226ac4d509b922ae4558036915f22bc09d436b86f20c241c5836a917f072c12e44b5914612d245ec3d9052122ee02b81b1004d004601c8010917307240b744f98a5a13e224fc49f006d13b629684ec916f0ba402248b580a6009a459c039004d22c629184ba915f12d4246c523091922b6055813a8a53018c0a3451f88821204294851e8987130c25d48ab8932149c249449b893600da26dc52309b512961988288890b01b42534483809e060405880370932126c241848509161294454c00f0002023a453c2e30089229644a8036894f129c01b48a38a461292450c0510981225625284c38a46126a253c49d094e023a243c4870985128e29384a2911b003c01b888d091512e644a84b882330464047489f8a4e12e226cc52709b122760db80511131226e0bc8161027612e429384b2913304ec01b888d0965225e047800f09462256293848a912709a41a44891897a00dc243849e911f052c0b044c183ba00dc260888d8a4e126228dc1d502dd12260ea817084b7122428d425984b600fc12c40fb8132088a06ec0dd01f5222e09f810c911301ec443c1f10405221609a825d00860e5a440c30b06ba2202441c07b10fd2206040832290ff07cc101487d873613b429684fe90f70c2c1af807d064513de0f9807f040513be29284ee89d713ac29b84f68483068412044c58a4a131243cc1cf03410c0615d82ca85ef0bdc01e830090ef114c1a78305063121d611f824303a20682439c05d031e0042253c513094d21c622883bf10df120428385250a5d21b622d846e90d7099413380890402113a0a0c05b024a03140a0414980b6033c0094143829200e40a1486985ce0bfa433c1e910cb00fc0a2486380ba063c00a4861832600521c9c1cd08610e461c980410721217e02f801490bb120427b85298a6e14a2282c52d0a09216e1ed8859839e05d21b4c37908e60e2c184836890af0d4442ac287054d) (q (ReplayFast.packedGroup 6 0xc444ee42b381ca2674159465181ca23441bb89c506f5193620785e28c9711c44378928856703941bb88d1056627141cb464786fe0de4326463f8a3210e2316c3bd12d517f61f688f28827104c32344d788a22632233c977077d0bc61a2834705e20e52208c1d702dd0bb601e8396855b135c2f682ad01ca104215fc2ed057d0b16189844e855b135c2f682c503e60ab4233820307820f1443a8103089e09bc16842ad904218ac20880db0c660ab4312441183e621d2162c2c506db0a044e642c58c4a0b0441084d7058a0db40f9887501b6220c20f85fd082218b21b6c1f306d918b62af84f90c95157e1a8835b0abd104641084d7058a07cc43a80db055a17f21b6c31308210ab613b835506da0ab431e45fd90421944160882109ae0b140f9887501c2220c13b835511ba0bdc208839106ca027c3168789105a211c19882611071104622e83ad089d0b162fe82c1083e17dc160841106aa0b12273c87d1285135e26b863f01ca139a31fc9d109ae20842f389cd04ea18cc1bc862b06aa268a26bc9d109ad180e12188ed047d145609389b689af18f41fa83f91042179c315847108aa0dfc26b85170b5e18ec211897e89fb13f428a45c783ea21d2273c99b124a23741bb441f86fe18fa162c3070c0609dc18c82c509ce13c2208c411083e171a301c2ad0c05277e083810b00aa00aa31fc38106f218fa331c4710cc50a2e14582fe93bb0adc1bb437b85da0e5a1b6c37b06d9276e1bf83790ca12086141882089f30dac1c584f893b30f8c1ee8169085d275e0f98081040517ee2fe838b0bf5208618783210bdf11b44e6441f883e17ba3d9c82107321eca4c1c269057e260c1a449d5820e042c02a814693a70a0c4e345e7881a179a4e8c24b0bb1177e20685de939f0fd423749cd875a0f1a4e5c45f06c611ba4e4c2e905fd271e185835d0641271601f813504810ca61b183288cc711cc33149c386c227061fb886c937f0fa423749bd87f211ba4d1c4731345193e1bf83790c9d179e20c85e68bbf105c20c85de8bc7106420a85e2937706f426049b9813a0d22194c07d065126de00a80d6936b097c120458786f2161a4d9c1f5125d26c614f8299104d26be225823c930b0c344c249ad88c2113a4d5c1f504ae08f22c9c3810706164a4d4c1f508be113a4cbc3790706165248ec27b125624742854579932e15e22e1c24d0b85269e1d083c6934b0d5413d831893470c1c48b499582d626524d0c24b1319267e22e844e8a9701cc2a549919322142a4cec44d10e9266e2258874933307d44c9c4630445245e22989168b87092c2ba459784de165a209c40f1325104620984110b85265e12785c0932b118c4a546478c8e107420d85de8c8f178c20f86469327104c20885dc8b0b0e0c2c2458f86fe0e0c1c0858e932313cc18e48e591ca0c721b4c63306d218ba4c7c243047a04b4075498d88e20e9420783b990de0ee24c5c30f0641262622d83e692b7256c2c449878082097a4c2c2630641260e020809c91a704b412e44f989f2234a4c0c2450c3125fe1f984348d1b098c346497d8476113a4bdc13d008925664aa895892f311841a144c58a4213140ff497789e6142a4afc95f0bd925d62248443068525ce09580ea92e3018c17f496f85de10ba4b6c3f5075214fa488c3f5122125ae28b843492d301940f44967835a065229fc45b07b913ae03b80750a7d0db6183836d09d60c624b2c0a301ad258e2118654879f0a1c1e7496184f621da288c5110771257e126858c92bb074c0d2495b827215624acc5e9049215e24abc3f112552556122824d0b05254e0e9842e918711c430147178266230a002c17d00090d7e1af8716897706e425d4719881e1c6206ec24901b91c3e14e870e86af0dec1ab492b881e24aa4a8c129072d023e08e808e929f06240aa4371825e0dc24a0c12f1281158e092856287b7075c1ed436f825e0dba4a6c1d30089252e0fa821e920b112c1f144b982ca12e400748b9889a088a3cdc1f3047d061e0c388b88e3309f44824711881a105c20a8646893b1c4438c879a80bb01740f44049815a01b407a804909392526186837486fb04bc07440dd86fa03724a3c0b9009a003a24ec113093a023a1b8c2ed06e20e5249ac3b30572100a216c263126207c449a442b8856010c216494588360eda4a1c37b060e0c62480c901073d25061b880ea892f012424b471181f203cc388493f904e0a8c41e491187520f1a048c04f02f606e424c80910916000400747998296137238bc46512211c3e14a86da8d3b1124221834687cb0e8c1db43e187ca110c1f0468f8d1e1e6407b87168d1f03e4079870e8d1b009416946898d0e1a3c34280f50d191a1e343868901ee1a72343c0f901e61a1a349c305063102ce05986928d1702b4345493d8d2602a4347472d817202dc058872c83c706b40f1493b87520f8a49cc3bd11a524de0dc84dc800b02c400249358642021a499c427075e0f7244cc115113124c6189859784e2113a2b1c0bf013d152607781088a7b15242b1853d00ea165a2b1c07100ee158a2a4c5490afa01cc2f9492f861624b6232844e925709ec494c3a5076d224e188889306e5249e09388fe877b10541bf835507e209ec4704317887e0c5c1de44e989d2142a492c263078d06661d581990809248e2328342856b0ad416749218172) (ReplayFast.packedGroup 6 0x52c37a82110432219c37c82df026a076438241c38bd21be20a5c14b00be03620a5c0d90dda026404a80a5040a00cc16a8a270df20b5c16e82df0df61c04382804503ae074c0e686ef0de21bcc0a581790a1e070c07889410dd5289e39c89c10029289600780070a461bda4c0c239067924f605186e8915b06240b8413585ba04d4380425384a61bd23dec3d5121d1dee087811702261c0437482e7066e0e5a3b1c8af0df904d609a86fc8eb309a437c45e984d21bea2e2c4bb0dd115de0c48158804300840864573905a0a5c3704543810a221a19cc9810bd90cce39682470bd102f619c8333089d02ce05986a301621d62059c0bd0165013602688ac8a8313ac2b245398a7215042bb80750ae5150603880730b8914e62a1853900ee1502396c24b048a1732394c113065e024a2bfc7630ef5152e121812d047913ae275854b0afd02d639680b5127901263d388230f1a1ef4024872894470d841c84a21924a0a1250fc381120107ee18281fa8e6f127439b493f888e112c1ee490587d20a7449f473188be11ba389c0f70e251a3e34787308d77111c48246a98d520ff435d4a1d82d60f8c225821e8b0f0c5450644e98706161a02bc0570051106e1f3826908050b1e20d82c709d20efa325c3a31231103e207864a94370ebc2024a198336056250bc30d141b0ddc1bec37d06e518fe20a81810c7e0efa4f4c12f13d10f3e1f783ce8f43119404c83468a8b114c22a85448223044408b81150f411c2e07c80f30e151e5e2308a0c8e7f062410a851a8e730b94148471584f22512386c70d01ee03cc38a470d8e1a03e43cb47318e621be234bc6970ddd1cde37f873701ea1cfa39ac73301ea1cea398c73d01ea1cd234bc73101ea1ce2345c1d9085d02ee05680b901761a5a05ac0b5026e1cb434541f783ee148a50ac3c702b51ece3d9881e9427073c0b74a1180220272448c55d027216321c9c1cd11220e4a1cdc2e10735283e04c80d691c70e2c4714a0d87620a3c1f14a0b83e226d2504c081110d1126224827106ed0d1622684470689254e15e83728b67105c2d9419d8b5e17b41138606832f06740cb80be826b017c09a84c2880310044a9462d882a18b2503c4ed09bd269e14b882e8ec708241038762870f0e1c18e4997910e056a25dc20b097521161c488449253009416845c386fe265a2bcc5c30af1147e2078928885b09bc216401f822a007a287c1b90a1d0c6e06189e083f71484277831b122e07ec13a89a70a3d281601d803d085d280e01f8041085d28060b388d280a7014c01549ff875a27f614183c693f7052408649f9875a27de13083c68a9300e409f8548892f002408a849693eb04d412e49f388c60f8a4f8c1710439048e09180ee93df07d416249ed862609ca162c465058923f60f888fc8c3f11d4238861e8c3711cc23a861a93d70c541b9488b80f6222a4f4c135047d279e173839693cb0dfc1cf492d862224b24f1c12b013d2786095809c93bb04b407749d58086067a422c2d9108927460408327138b113410149bf8446087c098809e84ef0eac13b49a38626268a4dbc44d089609ca4dac09901f6122446f49ad86f60dda4d1c1f112590896112821c871f1b2440182971009038e1c780e306e918661238618867b00ec01c825c866b0cf419a844e84ef09dc20249a183ae05c2080c10102060362094c12913a919161bf83810c89041e071813d020d2676086810b027a03ba4cdc025059d1b3604c821c8abf0d542af45698ad20e2c2b346ab81c60dda0c1c6cd030a060c0bf86aa931b00f4020814692f704fc4bd4127824e09724c1c10b0196021a4bfc22d0ab904a6094810681970424065810a85fb117c237821d0186031c08342778756102449283c512220eac20482ef08620eac20482ef007607343eb82fd078a0eac204826f08da0c84312862b04ee0d54416496b8572102249cc27f0641246e0d08492920f0d1c29a834291db03941bb487d807600e412f485d802606522dcc3050b7120860e5825e8e330c4c4988272879f108c1e741a987d6108c0d442bf857e260a331c02b021119461d8844e8c9b09fc19340fb88ca03ea2f1c313076226b2288c27d13221c6227cc31311f906a620e8451131a06a428b8505123510de1ae846e86af062c1b2846e86130d5449c42b386ba236a156c36108dd090613d8644817f02fc18441a9874a10dc0d48511056502fe22882ad06d6090422e80bf0bb218cc31e837906ae220c1b085ed137e26821abc0bf0c660de431e85d908a20ab41b5824106ae17b41f889a086af15740f988810c56080c037835709e214244ab436b881a178a120c2ad0c6e13e444184510482036c05f866306d5171e4e885ec89f3090406d80bf0cc613e21b5c5ed13a20daa27cc45109f20dae319862f06f221741b544f988fe18cc2ae862f06a613e2120c24106130ab431b4241855a19341208883017e0c242f644c580fa0ffe1b183228613171c4e884510cc6181c319862f0c7a07bc22c837906120e9428f4241855a18dc156864d10ea07cc120806f03da02fc33183ff0bd90906083824113a90ffe4e884510c660de42624241807e049c12042b3874a0ffa05fc0e50566194422e890706220e3c1bb887504d207cc0fa8263136a277c4e3803b010e00ac1b08109017e0d1a328c0e5133a1942159c0e50566))) (q (ReplayFast.packedGroup 6 0xdc374811d0066011c0c786850bd21bf448180650dda1bcc08c801f0dd608d402640378066289c01b80ab0df20cec37f818f149502ae0c786850de602ac37780370656045438083370a1d04560dc803305ba045408b8120822b00cc0238115058502ae37980370066011c0c786850bd2047c04e846504260604055848b144a02e4090c9030dd902ae09086f9031e1a1408f8a290bd20274109803708ca0cac09a83c907a202ac227833f0e0104d6019803b121d04862f4811f013a084c01b846510cd047e01b80330076026408f86f9051e05d208fc037013200cc01d818f0d0a28f40b740ab85ba13641444037831e1a142f480a3006e1be405586ef0436084c29182c8815700dc37c80ab022b086437e40ab811a1bcc0dc818f0d0a05ec01b86f90bd2028c04f8135040a00cc14b8165053a1bdc44f87031206122c49b86ec811b289c01940378bd200cc0c7803704a602345138066811b17a404f80a5014600cc023803d031e1a1403284b90de606fc0dd84910ddd00de2f4809f0066063c48180d880671bf401986f9031e1a1401b8a35029500de01986f905ca063c3428191039e1bbc0bd82990bd200dc08a88ff0de2098437b80070156139424688b1001e023444b40ab80661be417281c30df61c142f48037022a23fc37883fd023e0abc16082f8806f00cc37c82e5023e06440e786ef0372063c342817b053217a40558799006e290a055c191039e1bbc0dc8299031e1a1408f80330df205ec2f483c904c21ce451c86f70dfe001c19d888d0dd2029405585290dd900de08f8191039e1bbc0dc818f0d0a05ec14c85e909ba00dc0018205041a223433586e8822b1bd409081150e02230437641c380661d6208fc1c30e0a047c374818f005d047e01986f90bd2047c04f834105b21c0208fc0330df2063c34285e9026a028c19d83410dfe1c0417086fd0e0a0a940a540338bd2047c019821503c60cac04f81350145047e0c786850bd20a6c37f8251023e081416b86e90146027419b80c7045e1c0216bc11f039e2902046c2050bd202940468a2a823f073c37786fd0432063c342819102f606e40b284bf09aa094414d86ff0bd21dec14486ed0656094c374811f11821c02129c0c7013d09460e786ef0dfa08640c881b9031e1a140bd82990bd208540f1832b0146081401b4219879a08620f1c25105ae0b7437d81e30e01094637e8191039e1bbc0dc82990586291410cc3cb02961c120f1c6fd05ce063c0f18684842b06440e786ef031e17120e7c6fd039e12f438141cf842a075437a81d70e0a06d40c8818f0d0a073c37c83d9117a09a413686fb05b6062c0b98205058a084c374811d0905073e0c58219039e0f144cb81728433063c1648684839f08540eb81cf03aa1bd40da8191031e1a141eb83d102d205b410c86fb04c60b2210cc70505be1bc40c7868505560ff420582190b420a5c37b8299078a148c0ad815903e6069c2d28251098108660c781810d0908562f486fd114e1bec10c82150df1086637e85e91151085637e85e9042a130c38042158dfa06440c786850bd20a7414d870302961bfc38282150432045c08f86ed0dd2031c04e4215837a0b5c14c85e90936127c26d84cf05f6129414486e9127a0854102825285f70f24487419183221bca0f1c1e305930a5c37b41e385920bea0c8c6fd03220bfa0e3c1c703c51d8e0c78894832312f40c8804303d106460c887028cdb28b4376466b814a027225ec18f1465124651786f4890f22b401d8014831f1bf442f818f0dfa017c3b1870308662724382422f822e1bb210cc11f024228c20eec26d0805052e52486f30e060ba42f489c90076240c02f86ed0d0a1ef4377814b097a1ba452681dd022e1c0419b821883bb08140dc818101720a64210866b0cda293c37b8007128e223c24784910996121c11781dd0706093420c825a949f06e414c82050302098c37d82610df20b5c01b83c90861293637986ed0d0a1bbc25e86e90bd202741b080a2897b082c25e414b9392017c37f82e90d0a00ec21883d302951ef601d87bc94971a1451cc2a1053628e22e2c5c50d0929262f482a294671a145198a350d09291e1da815c916f22dc14b86f8916f07240b7820f02e2118c43342a380ca22da017c685005e0a8c377402f805e00cc01a8004948b0f34161c2c30511290e37a88ff0de1290610586ee912b05f434242a383ae0a8c44a48b7839a22da2f4ca3f0df90b6616c85e8947f010401c82fe8533014402786ed05321a1251ec18b14510a8e151829d147328e437b4a3b85221be2049c093095613541444a33853a1be214fc2130a45016e02d8014853328cc381829f02921bfc14c8a3984c21be214fca330e061bdc0a4829f0dfd063e0c786f2946f07340f44a358546098437b4a3380b621820e1c2df05b6070a518c6e9042a1bd2517c215014528b605280ab14570274374493d86560cc449e4a29853a1c0a11ac23501e203a2513c0650df924de3798181026e003403380d9008e00ec4a380030ef60f1449b86ef0316265c0b748958f7a1c0a0a5c29b0df104d637e81350d0a00bc01a82d50132025405284b902961be225cc20504c21ce437b83c908c6219c00382130dde05f425c4135819204d2287c29b0dfd06fe0dc81bf0de62254378421985d20e5a0a5c2dd072e1c0209ac0c50dfa) (q (ReplayFast.packedGroup 6 0x294066884b0f760b7c0898499090a229425987a5066204ec42380f112820dbc1394031878a0d040ad40098312005401d88ad002e03dc1c3800b001207140188189002a017c3c440318312005400b80a500be011c02d85250e7e030406487bb0ea61c9c07c884b05be226440f400990c6062400b80090ede032440340098312005401d88ad002e03dc1c383d108c602942928031034e253c01a81f903e222241eb8069018203244b987510e4a1fd400487a280d31c1c0d587688063062400a805f0f06062400b80a500b6149439f80c101921d44392881d0f7203e424b400b90c600c42168189002a00ec45680f7070e0f4401a805f00b6149403483f5085a069c231815b069e0f2c005883e80d300c40c48015007622b400b80f7070e218c1fa899701821e1c0de876e8063062400a803b115a005c07b838707a200c44a7805f10c600d42198069038206f43f6406980d203344434069902606dc3fe40358312005407b894f03e215dc01d88ad08c621e420788d48063062400a803b115a005c07b83c9040a017c02d8525034e01a4220803110961efc39580cd003a1d52018c0350062029404944418312005401d88ad01ee0e1c220846300be218c0de848d0526200c1e2834e891b06f40c4801500be218c4058189002a00ec456801701ee0e1c0e2c0cd090d01a603481bd0312005402f88630ee206f40e28189002a017c431873f0ffd01a60c4801500be218c246873f00d112360c4801500be1e3a220c1a7006a00c40c48015002e029407b82050072218c02d852508661244220848d0e7e03040648213047a1d5c01087c510261ff4074849d1139124624881c1037a1eb438e87ef003a03343a24491892206dc3fe871f0f5e033400e87488923204c39087b1019a00743a6448d90c6110424644338312005401d88ad01ee0f2400b80a510c610cc220848b091b1db40db87768917062400a803b115a03dc00b80c1090f0fd44cb444190c607140e081bd0ece1cfc3f44433806a00c4049c205065e024a216c42d101207043f5442d836e06f43fc440f84de113a16dc08d047a03ba005c827100a1c8c41a87b7037a0b6c089800a880311941a3869d089a0b12048c84d0122213a1eec46307b307c411043d7862a113a1e6c15b075228521e5c26f11f90e1e23183b107b900460608011013d0e1601982ef10490df60c683d9090d0dee41987f107fa20aa07bc015007605ba03cc20b0ef901ae000874703561d2a025c87f110e0962004c009009606ac03580f700f103b615680ec86b7080c0a68525002e005401c888b11890d3e0ad8a13068307c4291433f888e112c1ef4333804e0b3a195c34f10ee281c153430987da0e8c38a42fb88a2103a17cc3f10c590b9e27585410b3201c42fb407580ea158403b854685c3114c22a859e85bb0dfc2c242d980760cf44f842d7882a10342b542c989ea07fa116c5eb0ab208b42d642c3866e231c47742c186b615b2057c0af0e510abe1bf89a4855b0adc2c340b788c202da152c1a706650a660608a1084fb0bbc200412b825603ba129c465085909462298440846b0e14288422f88061024179894c8437111445c4219843215cc14d82930db5086641c882705421b7210bc4430896219a05dc55b0272162a026c3a3009a0fac4bb80ba842b1174237420d86fe0c220f1c453119d073e17a842e8387118c50e414b8296216411e41bf80ee0e1a06fc2b705020b42047c08f095a037a0c8c62b00ee16320c7c4090806074c218417b80c2051a0b2c45d0559058e2448222829707540ba4135825a097a06ec0dd095e238a026c34d009904861bc83510716144a08fc575048e160a08ec45311c90466290843b076d04561be84d081f7067c0d181d3126902ee13e8944816f0ec414783dc816707c407d407580e6165403885f080e701cc03a857a815702ac39780b70d2902ae05480b10d210246219880c811b07d4077406780ce1d6c05886a480cf02e4056869880cb0ecc1624059817602ca01bc1f5006d0136182827d070a0c6201bc8d111da27a41bd403383361022017c30f0c99007e13182ce801f0b2c003c2d100b2009a002c44b0886087a001c42b08620bbc2044001831e1a140028001006602343798067037a000c38286f9053a052a002c9030065000e00081bb0dea06dc37881bd0e0a06e4377885b041e085c43340018002000c37d80050eb1000e01b86e9031e0b6c0014005806e1ba40c782df000700bc3824001831e1a1400780030dde00040bb8005041e085c0c086f30a4622dc37b400582ee146a000c0370dd2063c34280b1000a000c37780370dd200cc023818f0d0a22340008007094e1bdc10280aa8007063c34280370dd202c40018005806600dc37481130241000e00286f30ec600dc3748033008e00f40c786850936223404888b100060cac0b18287079228ea002c0370dd200cc023818f0d0a018437681130009003e019800f144e1bca007c04d00ca00cc02380370dd21bd408e849b11461264259800f0dde083400f400f809a00dc37486f5023a00cc02384990916003c37b80ab806600ec0c7868502de09840c58a290df1003e0c78685000e003a032c0330076063c342817702f605bc377400f8066011c0c786850bd2003c481866c809b1bd410280370dd2047401980470932126c25988a3003f) (ReplayFast.packedGroup 6 0x64c004803b0a6a116c2e783e28a6b0ecc001413b8142050c09d852b816a157209dc0a10766050c10081ab089e1574033c45b0722019c02c84b308d604ea017c3b3061e054401781f3133d079e01f803903cd102e0758602822b2784295823e805f050c2e88203005e04542ae80b5002600ec01c803d033e0e542054115857a0452017c02f097200b417b811f061e02744f085350072004c2e9826106760c922e9c949053b050c1c282750c3618dc2c6829d09d221c21c2c3850b1917461d9830f0402267a14bc6d7052e2072219c0590ab9102e2258447086609a414784310815162e14889d50b15173e134801c83570af450b40a9889625aa001c19f000501ae03580a90e121dcc0d5876a8b9b108c33245c5935a0dd22c8c4750c3912e620c8417082a1772259c48b07d612ca058c57b037e02c4105855505f21542058c0b10b21029e05384b88667126450283328b6316c41a445c1850a00d22d9c68902fa133a2d8c0c30685101620287e68b5b16940bc84048b4b202c36482a11005168e40b86d5052e206a1c2c68f0d120a5c3868001070a03d439945a184c6063a1c2c73b052e1cf21a0c3850a590b961a0828480470bdc13482e505a2008c17f459f8f8602b43c9459d872215a4423458b84d2162a2ccc269121623522bdc77f0af61a522c8c6a1015a1a521c7c1bf02f20e3a204c44504e5074e1428263126a0ecc20481d30b21165635882930d5d16461e6819e8b17242c20544058d6a0a843ee4003800610122c1c4050766000a202c3b30809029e0bc817d014d12e625c81810b05161e35a829b0fc516162c2817902fa1b2a2c2c6b703021f3a2bbc5770d6d06260c4820b040e1de20c4c7610fa904ee09d8188837f06fc35a45778fbe0a5c3f2457586da0bda1fec57706f60a5c2ba40a7814e1b3c1fe86bc837f06fc3f145838f8e1f4c3e644b98d521aca01ac4b9006902c6058877f0af70a5c3c145778dbe1b0c1fe86e68aeb210c41b83fd0fed15ce17b82188ad709ec4c8892a8ac30bd41cb446784f6119c4b0455b88a614bc284827b076e10fc48b45599322024a122c2450b39151e1bf83810c85150632983090c85091e2e782470c1d14de1bc85908a5309ac19044dd89ba15e2049c415012504662288118824311cc090408f830a18fa036c06d011d06de22b81b68a3b174412386108a23175c123861689f309e4321446188c2112c27c450f8c6e10742ec44f9851e0f9a27ac1f109f113ae13f89d089cb23ac1318a1685630ac44ec44dd817e0a920e7ca03039e26e226dc0bf090913661bf83810b6113561d889ec83d706c40f5424d92ca04c406b4197881a16ca096c24d0b110386096851c808b1e6c24980e1032e0112073c0e706ed05d60ba8194899f1a5c38587130f29130e1bf862a8983113448344bf92861a4c32c42a58e5a0a942e0413583e6246c09a8874897b021410144b9920a1c3c36e44b38cbe0e2c32d411586160452257c03b02d22172256c3b107bd12ae01e81e6894f07340ca4245848a168a252c16b093b098449d449b88ca0fa41d5811b029e098c29181f50039126650289c8853b1a3c14e86870d2106660b889a10331125e093821c892300a40d9448d875a268a245c66107161972069c0d500b6034a243c03d00820512242c5d3048e184a220c37f07021902127c5d5048e1852124c065017d006600c81b2823f047c124824f0b9910ce185834881c70c44071442d807200f41ca42ed80720bb2097c397025e0dda208c5230595103e29b80d687bb105c50f424d849a17aa1eac31511f90f462388666879f1a344cd43cd810a21fa1e4c30f12710d06040834106450eee213842900890bae213893305d609521d3c45112310e6603f888683c3027c10e41df83be07840224387807621920e0c1c102150df64c288ca869f00944ce434181022712198c3b310490cbe0c086ae85bf0ecc00e42c9833626bc0194295862a254a144c3b3089d07160a289648383048c08641bf852e1f720dbc3a7079d062634d80b90eb904ee05880ad0d4d044e14b87b681f325dc1dd40f78412081c3b2407980f21f62057c40d084610d2049c3a307d60eda03bc315057a23b201ac6e5134e20f2010c44b088e0f8c208893e803b100c20481d3033d002e1b0845d137900260c4801501ee00ec456800906fa098423183cd03e2219a004c18901ee005401d88ad08c6005c02f800907aa007401081f1001600d443f8523019a01a64248047905a0a5441c4035802a0f7401c85268017062407b80210016005a010c01d10c6062400a803d001200ec45683d501ee118c01c805b002e14940aa815b079a09d414f828310da10bc06680210366066c466822103da17b42c689550c5606fc03b82c8806307d4291401d83120054004803b115a0f541a5886c801703044434009831203dc00a803b115a118c02f805b070e00c4004848b0016007414987b4803b0f24102801d065e02bc25584d5006a0b7c1444035852620c200ec2930efd002e0c480f7002a00241a5803b115a0e1c245840100be00f401c805b0f6e0e641cb883a8013002c0048189002a00ec456801701ee0e1c1e8820500be218c02d8525100a1c8c41c87b7019a1d3c00e81a7035600d43f9400b8312005401d88ad002e03dc1c3805b008e017c102846307a2002c0188009090e)))) (q (q (ReplayFast.packedGroup 6 0x11a41b8831b1125073e17b8263033f11b40c98218826b01241d9840300920ecc067801b04c6274415e814d02a212e4013c41f0c36176430c8026805f18dc315863b082a09ec4c8802e819f0fdc29f40498036012413480cf04c204d413084990595033e02483db00360bcc0cf842b085e0f4c4e081cd095e06540a6807b019d067e1368269033d039e297811d122e142418b40498036012407381d308560fdc22d822f138213ac0a8826504ce276424c804305ea0f3c1b9836b039e270c30f86370c5618bc11a89db12c108d622884f109e614244ab85110c9e14c20e7c1cf06c908be21582cb05d20ec44ec41d3826a099c0cfc14d003904d649480ac81cf012415c842b07ee116c073404982a2012400d813511e2113422584c5050a09ca09ac1510092006c0e98135050a0204187888104ce05344ef8123021a00ac00e8a04826b067c4e0846f026a10220cfc9d1033e13541b241d3829a0fdc0e281510092006c0e9828500560204187888113be048c08641d387ee071400982f70092006c0cf8218838b00ec01e843082472634091895106e5067e4e88365136e074c09ac3b30855033e02980cf0219030606081d7094d030621884ab02e9012600d82ef0092053403d81351382030209ac01b009223c403d814d05de09c41b0813513be23e40cf8431085600fc15e80ee833f111c4ec86bb057a002409180d0826b012400d814d00f60bbc1fb80c1886210ac01d82bd00560702024c14d0036098c4e8804906ca0302094c4db0a3a144411a8246809309c4024826303a50126024826301830bdc050c2190326007a024c04900360dc410081288093006c13189d106ca111c00d826f06922784024809d0072198a034c9630cad006e060801b01420534034819f03e6102c18a8373072e010c17a89350269067e05080c1029a00fc02081350766067c22d818e833f02840a6801b018207cc4598523147e0b32034c0a10036053422e80688183006c050814d03e60ae415b8135007e102a034c1f3008f165c291800e803f01a44d88241105d006e00f80a1029a21fc0a884f703e6067c0a581c5003609b4134886708ba0a44021803d008208bc09a401b85ee0a142e080cd0182006c17b804705ee0d54424401b85ee0a1400d80479362011a00dc84904821f843c0820b00350906149883c838b05440f981930482219c22e846b052200f402081c484830bdc27b828508da08620e9c45d0e31006e2e5858f0c12182c2c0801b058d067e00f80a102a213dc43f81f307ee116c4e0828505ee219c066803481430534050413b8312181a08fc8e10a2d02d61d7801c8153114429084d710e2140c13d85408143028405480b5055a170a05ac151016a18da076c5cd0ccd02d605a80a1015203b40a8836b023e187c22885210a0617f432a89570cd103b61fb845b0762039c0078261066614fa073c3b104d20ac2054c151016a104c050858f0c3e047c05489c1004d02a608f80a102a202d42c7834b0826187c31b80a9074a0fc4438855b09f102de31b863b08a221bc01740278c6e18ec0138385005d02d605680a10b1e054408f86370a1e114405a89c1070a18ec017850b0a1213cc297843d055e18aa05ac01f06c202842c781510a1e18dc14282f7016a0e1431d802f0a1613cc31589610c5d02d61d983f708b602d401a800907c502d61d985ce815b0ae416f40a1803e01ae03f8203089a0ffa033c59f09661f0405687908093049404e402f87460edc1848240804f1424474401f829a01241e68049005e007c0358203088e009c0c9846e804f11340a889c10aba0dac08f814300b2278438b83750b86019c31b401f809200bc1b281510142080c01380131156064c502805f0c6e02dc05a801f05a502d61b5811f0b1e019e30f84510a5e14242fe863a804f112c22681510286019c07682ad016a009c01c809d0a5502d60a1855d016a027451f836506760dac08f829c80cf05441b28285033e117403340a987e20a52050c049010901ae10084bc809300bc02481f3026a00fc021840b00d623ac1be852308ba0e5a035c06b08d2165a035c8cb06ba0e5a024c06b002600e4074802f00be00240c988ab02a200e404e8a050286028422d8259070a0122050c36b023e187c25680e680d70c3c0a1806b0152080c19284470aba098405a8907014102a61878143040210cc050845d10ce02a2035c14300d614ac234820102a20c3c017836b023e187c32880e78c6e163431d838507460e0c14a406b86ba0282033c2c306760afc139402f829a019c0358203005e0212054c45d120d01ae0f980fb0151019e01780e700d604ec2af802d00cd04ee01780e700d604ea073c151005a00bc0e9836501ce04ea1c2c63b07da18da14ac451077104ee042887f07660bdc0a881d30276067c009803b0005067e0a1852a82770fdc1478797001200d2073c3650286278425e833b0402027401c80130709019e0a1808500cd01ae25e8447089607cc05085cf0981019e025855d10fe02d40098863001200ec0c4819f00d61722017c3b3061e0544017813b03e6113c033801300720bb414a840a80cf0ecc1878067057a039c14a839705ea100a25dc1890a99019e05081430722102c01f8041021e28fc0f3806708b615a40a5829102ea11ac2ce85870dc61e2c25d880c82770ecc0a8813b0026) (q (ReplayFast.packedGroup 6 0x6c4ac81ab02960d8c4e583e9064209d420a861b10e107161b189c0837f0c342e241b586c60f220d4c30f0989068e00d8a4682970e0c0a54157876a055a0d0c5250219067e00a8a0e80bf149400a805f05a50656232831305e1064e27982ae831f00e404a851483172484154417384f609e43104169882a0efa0b0c4730c6503ae075840282a3280c151896f1335053613f830082970e0429b41498036005a03ac26313d501ce18e894300e601d429d414785060c8209ac08311b504ce0998948825318ec42a862e824f0aac46a412588ea169a074c0e90b89045631782870c75040e06c804d01a903ee0f88523079624a2066c01b141503061d683d6815b05c401f809e81530ebc20d40a18036286204dc3070b71012600d8172808f056400dc047009213d400d401f803e277a032c3f10ab50126023845b1382006c0f8816b1326221c06189be808f02a4023806503e60122032c0650152117400d81f101361cc40c58125058a219c10f8975067a21a204dc0a908ba011c032801b029a02b4215861f02a20dac443806f01f622240f8831311020d2c093852301360b14498886707420b44081837701420dac1f880c0814318c43148307014103061fe85110c9e0a5431a409b815211740238065003607c42918889024e053407d820502ee07e40c58223043e026c19d833d04ba051c02181b505fe03040df82310992132c44f848f02c2225c35f40a9808e006c0f88a0908be222406640a1890a191c0f1404780ca006c0a681f108be011a03fc315056e0ddc1b986ab0206279c167406580fe01940f989d7029a23c400d82490229019603f801b03e205444448a09022a019417282f7058a09b4050406580fe006c0a681f11112282408a845f024e0194188892d12620dcc224846d066e052c50088de80cb006c0f8807f1112221c22f814d02a2282408a812705ee0a14032806f069604a4209861f01520b141368034824f002409a80128153107c1f480a90c6d045622f80cd86ae26fa05bc8d3024e0422059c1d902290196032807f0166006c0a6815111120ecc14282f706ca162c05040b380fe27440a6826305bd01fe05981f310fe02dc18a801b00fe11944338149010a0d843d0406580ca006a05bc0b303e621fc00d845f016e0bdc433852301420bdc06680c30446062c01a40b7816607cc0a680b702d20c3c1d989a9003505d61ba81330b8902ce03f801b0166006c0a4854282d3150c00d414980fe006c0f8892f04ce271a03fc07f0036054422f81f1050a0bdc0a4846f0326059e43382188293006c0a4807f0a860bdc0a8828503e2117c06680c30446062c433803480ff006c22f814903e201fc4df800903161cc40a1831f10ce0bdc44880c08007000c02185a0829706540f388bf04490526443801a80031c3439a8000826b0cf410f412592621042059c0b302ce11940f888d9013227d4162831304da0d2208ac8d313ea0dd2089c523131503ae17a818e80cb07c403240b790ea02dc07540c18d42044c3da40b7807e06842a54077847a152c12f404d824a028a022c04d008a0a5a033c51f07ca15ba026c8150da20a6c40c404585420a4c369402f8c6e00ae13d862a803f0704015803901dd006e00d801f03e6053405f802f02a223c443f89d7008a02dc09a81490296030403b8391126a045411f804d01fe157c0334149938204d605b801f003607cc47889d706c901361c885690afe154c2a885570a9e01342aa40c190fa226c42e40b7803e07cc00d8049829a02fc1d98052808b007c00d81f3029a02fc0178935076621fc478815113ae064c0c58045050a0bdc02983650abe012404080b185220862040c043130d014e189899e8093045411f80ff00b212ea017c01b003e07cc0a688f113ae00bc02281c500260302022c9c10bc60d92017c01b003e07cc0a680bf10fe0fdc0e28049047e0114017810305d20ad2024c52d03b2261a017c01b003e275c17b8151050a0fdc0e2818b032610840f9887f11e2045411f804501fe0bcc058402380a627ea00fc049003e24d4011814d016e0db4017827504fe18ec31b83ed010100be00d89d10092007c49a814d016e0db4011863708a218ac31d836b0c3e09ec1c2883307ca00bc437812386fe01a205bc3e9003e012449a814d0046054405b827504fe020205bc01b0092007c49a81510c6e0fa40a6802313a218ac13d80818c5618dc31d861f0bb20dac1f2850906fe114429781a90a21008e024801f00360ec4067826904c2008c1654027888e23c200fc081003e09840a8801b13a202dc1c2814d004d02de00f826d04d201242014081803e020400d8049051a0a3c13089d104da116c4e083df06ca05a40a6807b12f6277c00488fb01a102060a68049003e09a413083f703ba006c0a889d107d2009e3228026805f1444211824e804f1c4430f85d90c3202da00fc1510036012400f8027005e099c0678265050a02040a689df11021314091810d00a600ac0f5803b02e900be013801f026a012400d89d1136e053410181a302a201bc0a4802f08de11142218272805f0d2c31b862b070a00bc13d837b0a8d05261d880ce804f006c0a8802708da0b92013c2f7033d007e0248271019e054400d826313a204d40e7814d05ee1c4401a86370c5618ec1c2827b10520a1c317801f00a6009c0a4810d0212) (ReplayFast.packedGroup 6 0x7200fc8f704d209ac1b9401384c6046a001c00302a9002e1aa83510c4d000e001801d07f2272c005836d0c89002e00e83f90006272c039800b0026106400f83ef0bc9007e20b8419003e17942f085e7050e046c13a832a803f0db42ed4013803a0fe400189cb015e000c00e800b07f2272c039845f08de0d2c009801f02ee029401183ef0c75008e31d8205004619fc39c867b050e18ba011c9010a26239c12d811700a206f42128233099a127a00fc2a50af2237401b40138722004c22984550bf617d41f786828027171c00f83ef0025007e33081210cb9004e0b0853104b613ec210842306d2049c31e4003815a004c22f801d07f201cc237834b00e201a400184dd017e187c1d683c7010e0a0401185df003e01d41c48337013e0bdc0458512813f0bdc215812308820fbc428408b81561512034c0e9003b007431b4013802601a40aa807388be0fd4252891080070eac4f7800280d302b4009806903ea04641d682c480d3004c1fc8731028604641ae808b00d2027c0398003081a02ea039c7410936179a034c89100260fe4398811906ba0b74045834b0af2050c22f80730586224c1c4839d0a0201a429882e70cdd01a633b849b00d101ce00983f90e6204641ae82dd069615e40a1861b000601a429883ad09e601cc1e340698856114c034867880e709d4039862a80070fe41d580030235046600980e987f21cc40388364813f106429c407187f227fa009c579003a256c287822d01d204644e0816b069601c40fa899900260f4404f81f513c621d2038c01d045a27041a580e912b61644038809f86ba027c4804071803a164411689c106960fdc074895b028605d41c880710cea247a08cc01d01d2143c4ad8579028604a40998131013e022c29e866f023104ce0fa801d01d2256c0a1845f10ce04cc09a801d023104d6339863b050e196a099c4550ce217fc14385f882630d7409a41298a1e00742c8895b0af2180422a80e902330b0448040e98706162206ec44d01d102be22980ae8167117c19a8220815f11542fb409f88a611542f940718bf615a42cd80710b36187432f856d0cb604e406e40678022087200ec01d015e027c033888905b9007605781f1003a0ed41cc80b3013e02bc50484e881670f54059409f80ce02bc1cc845f013e11bc1f4801d0c5616bc047c355011d027e057806706960d841cc801d082a18ac1f8808f013d03ee07380c307f611ba073c1f102c60f6205bc509023102be1da801d02b5019e05780b701ce0c4c47e83b5003a019c0a481f108be150c1fd852310ce165c49482f70069039e00e8067029207c422f8365009e150c29180fb01c7219c2b940bd922e10fc1d3408f84f60ef426f808f055102de0578a0903e2221c00e83b50fa202ce22f83fb086e013a057c01d015b16bc4bf85ec80cf019c1da8046813f16a423385aa812707c40274067803a055a027c04f091226fa027c221015a087a00ec01d00ce024c027801b0bd9013e00e804f015e05ac4e08999132a04c41a581fd08fe18f404f835d0c560fc42b540af88fa18f431d83f1015e1464479409380360ce2033c067009e024c0fa88110336095c2c1801382d627041fb8013075e02f44f9409380360ce400e4067803a006c2e3401d8252019c05980b70126007420a812900ce02cc228835d0616052c190827505f618e4133864b1366187a05bc129003a019c059804f076a0b5c05b863b07d6039c2b240b786ba052c4e3827505f615c2059c9c106960d74032c62b00ca09ec07c4067803a04a40598067012611ec1ae89c7029609d41e480b707ca141428b8381015e1922033c0b301c618ec1f5804f00ce09ec2b240e3809e0d744e3814b04ea019e23d80670a0a145c31d80af0ae102ce22f816b13820fdc1ae813313b60b7405980e30676064a099c16b03ea26544cc825706760f8424c868b12de2324208841e825304a4099814c82eb05ac05989e302ea117c22689be829b06a43154133809e04cc0c5801d0299062e1fb80b2829b0fc431e862f034618ea099c9e3026606fa059c16b1332264c10e821b01660cfa00ec01d009e06dc0a681ab012718ac13d83f10c76024c28584e30a020d641bf818a829b053400e41b7803a013c0a681ab0c76159420a83eb01cf09ec07341ab86ba0c2c19082b30766094c13080eb124505360b583f70f2d00760d4862b003a04a62288633082a0484317401d809e004c00e863b07da189418482790a16138c0a6812906a618ba0a6c8570acd02de1c08622803b0c3415d82ed10d20532009c45f13820fdc0b583af07be10a44df81f5089a27cc179826100360d941348327010600742998967035e004c05b803903c106a613d81aa8227107414a4065882a0192027c04f022600aa0d1c1a3015d013e0d481130036171c0d3862b08fa013a0d4c1ab035106d6182845704a106ae1bf83f1082a03e443841a9822618aa07cc43b087a0abc1f880f883270f8429381c281cf0d541bf80e707ca10f40c9850a81cf114407341a389fa06da027c17707e211fc10683bd05f20d5426f84ff0a2e0e6c154839f0872013c08b89ba82970fa43984113836a052c0fa836308be044a0a5c3b50352068c0e281ab0e22006c22889590c3e0d8c4e584e507d2052c2978509061e0c8413a816883570ecc0d581f510220d0419841ab861e))) (q (q (ReplayFast.packedGroup 6 0x18412683870051011602d8207008901b6113803680d30fcc047406787f60592031c26904e20f9a030c1d1124e103a008c19b05920044070840680bf00dc11485ec80bb271c43d8003061611741ae8261120d0156125805480b715dc2ca82a105361f6a02cc30b120d015e02b86c502fa1f2a02bc179065d01561d1811280a3000c0ce404f869616b200bc0170db205f43ec403d86de25f201bc0030c0d00162d78037009e161401e80570a0e01ec002403d806e00f402780550b0a014409b805b00f6157402c84a90139016e09b85850b1a016c35b80b90aba22ec06b871b118e03d43ce405b840e05f430289090d8208dc34f88c700b2035c2a6404f807a00dc02740578f5205f435140558faa05f436b4051807a124c02881ad03c9014643f803d006e16bc2c2804f853204ea023c867068500f601b887d04b2067400585af002a1612005c1c7001500de2d78187006e06040b7803b00860bfc4054037801205bc01d804305fe1b8201ac12f072100ce1008088806300c40e68150806325743eb402983e601da005c1f30015009607b807880470d9c1c8401f81d60dca00eca1b142602a200bc17f030a1ab2008c8d7089600ca005c0770396124a002c17b007e01840f440038016001427a80028017000c005848d0009002e0028003019a0014232800303e2006c443800b08de005c1ae85230022088c04283350676011c01a827112520bda008c465003607c42378523091205c4059803b008609b417f80348017000c00d83fa800b000c002801d08c607c42918910800b000c00d800b11120012005c0030016054c0058003003e006c22f81f1009e039c061801108de0f1443385970432001e00382f6803f221c001400b8006002c22f801b01f6221a005c01b000b117c049400380061194011800508de0d84056400580060074014802307ea01441b08099006226d40fa840104d2001426880ff141e00dc0cf4005813226d41a28195085a04f40cf4003803a00141d4846300a2000c014802312220fd44e7849d02da00241b689250a4623740fa8213041e09844b6801f001607a40d88548803f01d4355856080170d8c51181f505ee0294102800b035e032c077810f003e0fcc2d7401f909a1e34372880f104621140dd848280170bdc0788277140602bc16d801f07e609142de8197024216ea002c01d00162734005801d004623740028025039607a419e83ad1351009600280250006008c00e800b00a20db422f846f06c609d446e834b00520f0c4d484a1067a221400a80750306276c4ee861b048a01544c18137035e034413b806f032e04743154005804a000c011801d001601441b6845f08de0d8c1a5802905fa001410e894b0256249406480c7018601d4086838901d606c404f861f03060b8412281970a250096011801d001601441b6845f014a00a4078891502e212244d089130a4600fc02189ab04260e5c03a80ef05ee007c1f7848b0121007e3c687fb0f4e01b4411400b803e0074011846d078a002c0e581e912d2017401e80b08017008c00f8003003a00a423683c50016149402d801503662604084400b8046117c0288003003a00a40c7800b01b2035c012821101c5002e0c7848908be04dc00581af119a07d411c82230ac6042a005c3290fae06cc0058101096d007e0288003003a00a4011845f00ae017c236806301b2035c00f8095035a06c4012810905ee01a416d40638a4a0024033810c803f117c0118051000600740148329034e036406b8095004a0bdc031821f1296002c03888f70522007c16a808d022210142d281b902f22282038c0510052000c22f80d901ae0254012857280c7000c014845f00a2036406b8095004a0bdc1098166804b0094494807f021202342cb405f8652117c09b805b08da017c10e894b0ac6018c17b800b03620704034c01f0431002e00582f70b0a0494170824509b2240410c8599032d018e01280df069d017e0b88043052225c410c4057878a007202ac24505c20f742da403780120cf4366402980a2008c0148099006e0d7c04480d2806f00a41b08050805300740148463139e015400e80290752118c028834b12220fd413a849d0012015c46e80890a4628844d48213141a034409b858f073e13fc276803680af0a044884055803a01a4028402980a20074011806900520224018c09906c2034a014c05508be000c01180290062015c02f894b03ea095c433822300c614940a0801100ba06cc486800080c70154014845f0062017c0fa80e280bf0144011801d006201a404480d3003a008c028806900aa117c018802908de022417b88c700be14940a08861007a0a44000c58d00021cdc149868e80bf036424380b080af24540b8803b03921242018c0290bde0072014c45f003a00a41e2846e8053117c0188023003a0144034808900be00a406882d9002900a60288029012a117c00e80dd018100a646380510192008c02f89590696007403480550112163c22f807100c616340398057005200ec0b883c5030501ce14f85b280c7186c13a806280e3098c00e80030046066446a8393078a060c2d74063832e16dc04d891680bf0e1c0638171092d0156011801d00a20154236836c80ab0a04034808901a6017c04a80d9028a018c02a82d280d30c3c1b1814680a3008c0564037897e18aa011c003029e) (ReplayFast.packedGroup 6 0x18ec3178287001e28fc31789c10e72181c1a880a3003d0026004800b002200ba004c00d0032002c2618137001e2304171862b13ca13fc276894300120c62006c0250017000c01380190102008400d800500162634014800d01aa008c0c6862f03120cb42bf4029931a01f424340218006006c4e080050c5e0a1c306401b800a008400d80190082000c013801f0c0d009e002804c803f1e14104820b103a1f940ea825e803325c4007400b842a00444e0801906a2002c011838b070a214a005c46f088a085400889c1001618dc31d811507da2102005c26911ee002a00cc2150c5d00461fc821513820044315862f069a18ec4fc811507de2102008c3f908de110c4fe400f801e007401383610c5e004c00f8019003a003c01383610c5e007c1b1862b09860d2c31d828700220fbc41e8275042e0f1a007c01d004e0d8c315836109860d2c003c62f0006181c22c8305002601442f680070c7a11c4206800f0c6e00a448e400f87ee053c26e800e800f0fdc317802b084200b4488800704ea0e2c273402d8c6e00a413d8415023e10d2015c3af04aa09a4067402987e218da013c013004e270402840278002009c33e80130c7617b41f7884907f218dc014862f050e20e4130801b005620b2014c0050c5609ec20a83ef0986005c0fe80bc804f0084002802586aa18aa010c3510c5d007e1a583630c56130c31b827b0d2613c4270863b07da215200ec0150ab9006e130852880330fe4028401784f6156200ac05f0027006c00040118d26281c14383ef054d0026181800a800b0acc002801700ba020a002c005038a0002002c35d0792274c033800313a60c2c262835d08ba11bc1f489c704ea007400b81f704c6004413085b10b260d1c04b852303da05dc0378009002600540ef80db04760064388842b003e03b41e8812d000a120425884c701fa07fc2be401f82d21434263895f10e207fc46140098e2211cc1bc800912be21c2004c37908e61c4421580ed025a001424084c703fe002200ec01713a6057200bc35d00061174035805904c2271a006c00d064500561bb863280270e34319400f88a607ea006c30d0c65002e1b986328013180400d85be800f001c3194001800216ba003c0090756001c492845b075621b446e844f05d6046c1b9803504c20d84010848d015900261d58315029e001c22d801306e60ddc05a86c701ca00f2003c3ab062a249400f400585ee1a02000c005000205dc001816e800b00dc115855d0002000c00b8049008600fc01d845b02ee146c01b82ff000e00242f1852310ce028c00240078002075c00180170092112c003896d07ea27da003c01700d6003c31540058b4608242bd4001800a005c000800304b20204006800703b21a2c01483f50141001e00280170002000c12c83b103e6116c4338988800b005c000800304b20014441800d08da005c0008003010214b400a825910fa05dc00581f3000a018402d8243131e11741888289008e250400340158002000c43e8861001900060368005000201ac2f640018c560004007c0690c6d000603685ed001a0fd40a980370c76057c0008177006e07942ec81db0ebe08243e44005806e08ac2ae4001806e08ac2ae817700060004254800f014500060bb8001001a00141fd845b0049003e000845d0049000600b800102ee003c00680030406111c0a983fb003a109c01684b50192218c457835b002a149401c81b3020a09f42698026805b003c0068177002e00040a983fb0406111c001801d084e0f4c22684a3006e00b404b836112f20eec02280d9072a098c09f8a0c805b0034001846d0205003e0068177002e00040a983fb08b6003c012887e801f000c0bb8017000200340a983fb08b601ac0128203001e0a1417b802d00c61184051803f007212a40d2801500ae029c0b98634805b05dc1e98a05146e00541c7400f8002005c006817702a60fec22d8003004a080c016834f0062041c007402d8002005c006817702a60fec22d8003004a080c46382ad005a12d406488af002a14942168026805b18f4226845b02ee000c0168361014600fc2548a03034a018c053402d8006040c06c8097051e25e42438394804b005c035803702ee000c14c80c300f621ac10088670089003e23080a2800f029c31e400182ee0564001817703ca001400683f5078a00941b08001000e12d40d04007806e03642c28045027e0a2c027400182ee079400683f5078a00941b08017000a21fc463800104d21254003800f005a009c062804f0b09009e01b87b3040e133c2c64001802e21fc46380370006011425a88b5000100960bb8003014600e40208a3f002a0a441c74005801a0fd400b806b02ee00dc0018299018601ec0028033078a0f04022804f00a61ce200bc06d0bd9003603685ed006e0034105817902fe05dc001801700e2012c0c182990ee9005e01b800d040e05e40bf81770006009400b8801053221cc10180c9088e11ba006c027001a060c0bb800309522084013800d006e06140128177030612a41158072804f01b42f683f30d7200dc0bb800300ea009c00189e102ca23e2013c3f30d7200dc115817700061e7c03b84b505321eac3a180f30aba1634064802708dd01de1f986b9006e05dc0018075804a21f400a4073800615740b280a280e3096443e800a80b7000c12c887d0102)) (q (ReplayFast.packedGroup 2 0x130c315830504f60c640da84f109de11e423b80b6800f001c00484c3000a0d2c0328636801300141b1801c800f000423f80050696004c02f855d038a0d84003862a800b0004001800f001200444e080130016001410a862b09860bdc1f4863b0c6e17b41aa827b002e03e4037819100aa23d42ec400b9382) (ReplayFast.packedGroup 1 0x18001000a0fe42ba800e800b001c317800506c20072003c007000a0d2c00980150c0e18ec2f686370aba07bc1d1836307da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15309 : (runProg 6 (evenMask 217) (s15309,get4 s15309 0) p15309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u48 := (R (R (R (R (R Z5637 u32 32) u63 63) u96 96) u112 112) u127 127)
  have u56 := (R (R (R (R (R Z5651 u32 32) u63 63) u96 96) u120 120) u127 127)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have good : Claims4 f s15309 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7703,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u82 Z1322 82),Z2761,(R (R Z5407 u63 63) u127 127)⟩,⟨Z485,(R u97 Z1744 97),(R (R u62 Z3194 62) u64 64),(R Z6685 u40 40)⟩,⟨Z680,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3762,Z6898⟩,⟨(R u28 Z987 28),(R u62 (R u48 Z2362 48) 62),Z4956,Z7270⟩⟩,⟨⟨⟨Z287,(R Z7788 u40 40),Z287,Z287⟩,(R Z1390 u92 92),Z2825,(R (R Z5598 u32 32) u96 96)⟩,⟨(R (R Z543 u67 67) u73 73),(R u36 Z1833 36),Z3415,(R Z6788 u40 40)⟩,⟨(R u7 Z725 7),(R (R Z2183 u110 110) u122 122),Z3840,Z6991⟩,⟨(R (R Z1072 u69 69) u81 81),Z2507,Z5098,Z7367⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7828,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z2948 57),Z5712⟩,⟨Z574,Z1924,Z3545,Z6825⟩,⟨(R Z806 u112 112),Z2233,Z4768,Z7080⟩,⟨(R u7 Z1145 7),(R u82 Z2590 82),(R (R Z5195 u32 32) u96 96),Z7483⟩⟩,⟨⟨(R u71 Z368 71),(R u97 (R u65 Z1689 65) 97),(R u121 Z3058 121),(R (R Z5831 u63 63) u127 127)⟩,⟨Z628,(R u7 Z1997 7),Z3656,(R Z6874 u40 40)⟩,⟨(R Z938 u3 3),(R u124 Z2278 124),Z4860,Z7223⟩,⟨Z1220,Z2662,(R (R Z5276 u63 63) u127 127),Z7610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7717,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u28 Z1347 28),(R (R Z2770 u118 118) u125 125),Z5454⟩,⟨(R (R Z491 u66 66) u73 73),(R (R Z1791 u3 3) u33 33),Z3335,Z6716⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2095 57),Z3780,Z6913⟩,⟨(R u82 Z999 82),Z2401,(R (R Z4985 u32 32) u96 96),(R Z7283 u40 40)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7801,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u28 Z1397 28),Z2864,(R (R Z5611 u32 32) u96 96)⟩,⟨(R u28 Z549 28),(R (R u36 Z1844 36) u40 40),Z3428,Z6806⟩,⟨(R u71 Z740 71),(R (R Z2188 u110 110) u122 122),Z3873,(R Z7029 u40 40)⟩,⟨Z1078,(R u121 Z2535 121),(R (R Z5117 u32 32) u96 96),Z7419⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7844 u40 40),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u62 Z1510 62),(R u121 Z2961 121),(R (R Z5749 u63 63) u127 127)⟩,⟨Z581,Z1951,Z3581,(R Z6834 u40 40)⟩,⟨(R (R Z810 u96 96) u112 112),Z2241,Z4793,Z7117⟩,⟨(R u71 Z1161 71),Z2613,(R (R Z5209 u32 32) u96 96),Z7579⟩⟩,⟨⟨(R u1 Z389 1),(R u97 (R u65 Z1698 65) 97),(R u128 (R u124 Z3103 124) 128),(R (R Z5865 u63 63) u127 127)⟩,⟨(R (R Z646 u69 69) u73 73),(R u71 Z2013 71),Z3677,Z6884⟩,⟨Z950,Z2316,(R (R Z4882 u63 63) u127 127),Z7231⟩,⟨(R (R Z1233 u96 96) u120 120),Z2666,(R (R Z5327 u32 32) u96 96),Z7634⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7726 u40 40),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1379,(R u62 Z2780 62),(R (R Z5511 u32 32) u96 96)⟩,⟨(R Z515 u3 3),(R (R Z1816 u67 67) u100 100),Z3357,(R Z6743 u40 40)⟩,⟨(R u7 Z707 7),(R u121 Z2121 121),Z3805,Z6928⟩,⟨(R u82 Z1009 82),(R (R Z2448 u112 112) u127 127),Z5004,Z7287⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7811 u40 40),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R Z2876 u120 120) u127 127),(R (R Z5626 u32 32) u96 96)⟩,⟨(R u28 Z554 28),(R u97 Z1898 97),Z3458,Z6811⟩,⟨(R u71 Z748 71),Z2207,Z3877,Z7055⟩,⟨(R u82 Z1114 82),(R u121 (R u97 Z2547 97) 121),Z5138,Z7443⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7848 u40 40),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1565,(R u62 (R u57 Z2970 57) 62),(R (R Z5767 u63 63) u127 127)⟩,⟨(R Z593 u92 92),(R (R Z1975 u110 110) u118 118),Z3610,Z6848⟩,⟨(R u82 Z905 82),(R u48 (R u36 Z2247 36) 48),Z4803,Z7154⟩,⟨(R u71 Z1169 71),Z2643,(R (R Z5237 u32 32) u96 96),Z7586⟩⟩,⟨⟨Z452,(R u97 (R u65 Z1704 65) 97),(R u62 (R u57 Z3129 57) 62),Z6321⟩,⟨Z652,(R u71 Z2021 71),Z3712,Z6889⟩,⟨(R (R Z966 u67 67) u81 81),Z2336,(R (R Z4900 u63 63) u127 127),(R Z7243 u40 40)⟩,⟨(R u121 Z1265 121),(R u56 (R u36 Z2678 36) 56),Z5374,Z7665⟩⟩⟩,⟨⟨⟨⟨Z247,Z7772,Z247,Z247⟩,Z1386,(R u62 (R u56 Z2787 56) 62),(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z529,(R u36 Z1826 36),Z3382,Z6761⟩,⟨(R u7 Z716 7),Z2157,Z3828,Z6942⟩,⟨Z1053,(R u48 Z2461 48),(R (R Z5020 u63 63) u127 127),Z7300⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7823 u40 40),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1487,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z5643 u32 32) u96 96)⟩,⟨(R u28 Z563 28),(R u97 Z1903 97),Z3498,Z6816⟩,⟨(R u48 Z771 48),Z2223,Z4734,Z7069⟩,⟨(R u7 Z1135 7),(R Z2582 u18 18),Z5157,Z7470⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1601 u96 96) u127 127),(R u57 Z3034 57),(R (R Z5795 u63 63) u127 127)⟩,⟨(R Z598 u92 92),(R u7 Z1992 7),Z3642,Z6854⟩,⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R u36 Z2257 36),(R (R Z4832 u32 32) u96 96),Z7198⟩,⟨(R u71 Z1175 71),Z2649,(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),Z7603⟩⟩,⟨⟨Z461,(R u36 Z1724 36),(R u62 Z3183 62),Z6345⟩,⟨Z663,(R (R Z2078 u100 100) u112 112),Z3735,Z6894⟩,⟨(R u28 Z975 28),(R u62 (R u48 Z2351 48) 62),(R (R Z4939 u32 32) u96 96),Z7261⟩,⟨Z1288,(R u124 Z2707 124),Z5384,Z7672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7707 u40 40),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2766 u118 118) u125 125),(R (R Z5414 u63 63) u127 127)⟩,⟨(R (R Z487 u66 66) u73 73),(R u97 Z1746 97),Z3318,Z6701⟩,⟨Z683,Z2083,Z3763,Z6899⟩,⟨(R u28 Z988 28),(R u62 (R u48 Z2364 48) 62),(R (R Z4966 u32 32) u96 96),(R Z7273 u40 40)⟩⟩,⟨⟨⟨Z288,(R Z7789 u40 40),Z288,Z288⟩,(R Z1391 u92 92),(R u56 Z2826 56),(R (R Z5603 u32 32) u96 96)⟩,⟨(R (R Z545 u67 67) u73 73),(R u36 Z1834 36),Z3422,Z6789⟩,⟨(R u71 Z733 71),(R (R Z2185 u110 110) u122 122),Z3854,(R Z7017 u40 40)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u57 Z2509 57),(R (R Z5102 u32 32) u96 96),Z7379⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7832,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2955 121),Z5713⟩,⟨Z576,Z1931,Z3550,Z6827⟩,⟨(R (R Z807 u96 96) u112 112),Z2236,Z4774,Z7105⟩,⟨(R u7 Z1146 7),(R u82 Z2596 82),Z5197,Z7484⟩⟩,⟨⟨(R u71 Z369 71),(R u97 (R u65 Z1692 65) 97),(R u121 Z3059 121),(R (R Z5834 u63 63) u127 127)⟩,⟨Z629,(R u71 Z2007 71),Z3658,(R Z6875 u40 40)⟩,⟨(R Z940 u3 3),(R u124 Z2284 124),Z4862,Z7224⟩,⟨(R Z1229 u96 96),Z2663,Z5299,(R Z7613 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7723 u40 40),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u28 Z1349 28),(R Z2771 u125 125),Z5467⟩,⟨(R Z492 u66 66),(R u97 Z1802 97),Z3351,Z6731⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2112 121),Z3782,Z6919⟩,⟨(R u82 Z1000 82),(R u48 Z2402 48),(R (R Z4987 u32 32) u96 96),(R Z7284 u40 40)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7806,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u28 Z1402 28),(R (R Z2872 u120 120) u127 127),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z551,Z1871,Z3430,Z6807⟩,⟨(R u71 Z742 71),Z2189,Z3874,(R Z7030 u40 40)⟩,⟨Z1079,(R u121 Z2538 121),(R (R Z5118 u32 32) u96 96),Z7421⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7845 u40 40),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u62 Z1518 62),(R u121 Z2962 121),(R (R Z5760 u63 63) u127 127)⟩,⟨Z585,(R (R Z1971 u110 110) u118 118),Z3585,Z6835⟩,⟨(R u1 Z823 1),Z2242,(R (R Z4798 u63 63) u127 127),Z7124⟩,⟨(R u71 Z1163 71),Z2623,Z5212,Z7580⟩⟩,⟨⟨(R u1 Z392 1),(R u97 (R u65 Z1700 65) 97),(R u124 Z3105 124),Z6029⟩,⟨(R (R Z647 u69 69) u73 73),(R u71 Z2016 71),Z3707,Z6885⟩,⟨Z952,Z2318,Z4890,Z7234⟩,⟨(R (R Z1234 u96 96) u120 120),(R u56 Z2667 56),(R (R Z5346 u32 32) u96 96),Z7636⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z7729,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1381,(R u62 Z2781 62),(R (R Z5515 u32 32) u96 96)⟩,⟨(R Z518 u3 3),(R u36 Z1820 36),Z3372,Z6749⟩,⟨(R u7 Z710 7),(R u121 (R u97 Z2123 97) 121),Z3823,Z6933⟩,⟨(R u82 Z1012 82),(R (R Z2450 u112 112) u127 127),(R (R Z5011 u63 63) u127 127),Z7288⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7817,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),(R u56 Z2885 56),(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u28 Z556 28),Z1899,Z3469,Z6812⟩,⟨(R u71 Z749 71),Z2217,Z3878,Z7060⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 (R u97 Z2550 97) 121),Z5144,(R Z7456 u40 40)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7849,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1578 u32 32) u63 63),(R u62 (R u57 Z2971 57) 62),Z5779⟩,⟨(R Z595 u92 92),(R (R Z1976 u110 110) u118 118),Z3611,Z6849⟩,⟨(R u82 Z908 82),(R u48 Z2249 48),Z4804,(R Z7163 u40 40)⟩,⟨(R u71 Z1171 71),Z2645,(R (R Z5241 u32 32) u96 96),Z7587⟩⟩,⟨⟨Z453,(R u97 Z1706 97),(R u62 (R u57 Z3130 57) 62),Z6323⟩,⟨Z653,(R u71 Z2022 71),Z3713,Z6890⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2342 u110 110) u125 125),Z4921,Z7244⟩,⟨(R u121 Z1268 121),(R u56 (R u36 Z2685 36) 56),Z5376,(R Z7668 u40 40)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z7777 u40 40),Z267,Z267⟩,Z1387,(R u62 Z2789 62),(R (R Z5565 u63 63) u127 127)⟩,⟨Z538,(R u36 Z1827 36),Z3385,Z6762⟩,⟨(R u7 Z719 7),Z2159,Z3829,Z6967⟩,⟨Z1058,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R Z5046 u63 63) u127 127),Z7303⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7824 u40 40),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1490,(R u57 Z2942 57),(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u28 Z565 28),Z1905,Z3501,Z6817⟩,⟨(R Z779 u32 32),Z2224,Z4743,Z7074⟩,⟨(R u7 Z1137 7),(R Z2584 u18 18),(R (R Z5164 u63 63) u127 127),(R Z7479 u40 40)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1602 u96 96) u127 127),(R u124 (R u121 Z3046 121) 124),(R (R Z5806 u63 63) u127 127)⟩,⟨Z599,(R u7 Z1993 7),Z3645,(R Z6858 u40 40)⟩,⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R u48 (R u36 Z2260 36) 48),(R (R Z4834 u32 32) u96 96),Z7199⟩,⟨(R u56 Z1195 56),Z2658,Z5259,Z7605⟩⟩,⟨⟨Z478,(R u36 Z1726 36),(R u62 Z3191 62),Z6647⟩,⟨Z675,(R (R Z2079 u100 100) u120 120),Z3739,Z6895⟩,⟨Z976,(R u62 Z2354 62),Z4944,Z7262⟩,⟨(R u28 Z1291 28),(R (R Z2715 u100 100) u120 120),(R (R Z5389 u63 63) u127 127),(R Z7680 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7713 u40 40),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1341,(R (R Z2767 u118 118) u125 125),(R (R Z5418 u32 32) u96 96)⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1764 u66 66) u100 100),Z3322,Z6713⟩,⟨(R Z699 u94 94),(R u57 Z2086 57),Z3776,Z6900⟩,⟨(R u28 Z990 28),(R u62 Z2365 62),(R (R Z4981 u32 32) u96 96),Z7274⟩⟩,⟨⟨⟨Z293,(R Z7790 u40 40),Z293,Z293⟩,(R Z1392 u92 92),(R u56 Z2831 56),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z546,(R u36 Z1838 36),Z3425,Z6790⟩,⟨(R u71 Z736 71),(R Z2186 u122 122),Z3861,Z7018⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2512 57),Z5111,(R Z7388 u40 40)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7834 u40 40),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u62 Z1507 62),(R u121 Z2956 121),(R (R Z5716 u63 63) u127 127)⟩,⟨Z577,(R Z1945 u40 40),Z3566,Z6831⟩,⟨(R (R Z808 u96 96) u112 112),Z2238,Z4789,Z7107⟩,⟨(R u7 Z1149 7),(R u82 Z2602 82),Z5198,Z7485⟩⟩,⟨⟨(R u71 Z370 71),(R u97 (R u65 Z1694 65) 97),(R u121 Z3060 121),(R (R Z5856 u63 63) u127 127)⟩,⟨Z635,(R u71 Z2010 71),Z3665,(R Z6876 u40 40)⟩,⟨(R Z942 u3 3),(R (R Z2290 u100 100) u112 112),(R (R Z4867 u63 63) u127 127),Z7225⟩,⟨(R (R Z1230 u96 96) u120 120),Z2664,(R (R Z5306 u63 63) u127 127),Z7614⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7724 u40 40),Z141,Z141⟩,Z1358,(R u62 (R u56 Z2774 56) 62),(R (R Z5502 u63 63) u127 127)⟩,⟨Z499,(R u97 Z1803 97),Z3353,Z6732⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2115 121),Z3783,Z6924⟩,⟨Z1006,Z2438,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),(R Z7285 u40 40)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7808 u40 40),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u28 Z1408 28),(R (R Z2873 u120 120) u127 127),(R (R Z5617 u32 32) u96 96)⟩,⟨(R u28 Z552 28),Z1879,Z3445,Z6809⟩,⟨(R u71 Z745 71),Z2194,Z3875,Z7038⟩,⟨(R u82 Z1103 82),(R u121 (R u97 Z2541 97) 121),(R (R Z5121 u32 32) u96 96),Z7423⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7846 u40 40),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 Z1519 62),(R u121 Z2963 121),Z5762⟩,⟨Z587,(R Z1973 u118 118),Z3586,Z6837⟩,⟨(R u82 Z901 82),(R u48 Z2243 48),(R (R Z4800 u32 32) u96 96),Z7127⟩,⟨(R u71 Z1165 71),Z2632,(R (R Z5222 u32 32) u96 96),Z7582⟩⟩,⟨⟨(R u1 Z398 1),(R u97 (R u65 Z1701 65) 97),(R u128 (R u124 Z3114 124) 128),Z6031⟩,⟨(R (R Z650 u69 69) u73 73),(R u71 Z2018 71),Z3708,Z6886⟩,⟨Z961,Z2320,(R (R Z4893 u63 63) u127 127),Z7237⟩,⟨Z1235,(R u36 Z2669 36),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127),(R Z7638 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z7769,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1384,(R u62 (R u56 Z2783 56) 62),(R (R Z5516 u32 32) u96 96)⟩,⟨Z525,(R u36 Z1821 36),Z3375,(R Z6759 u40 40)⟩,⟨(R u7 Z713 7),(R u121 (R u97 Z2126 97) 121),Z3826,Z6938⟩,⟨(R Z1021 u92 92),(R (R Z2451 u112 112) u127 127),Z5013,Z7294⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7818 u40 40),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1447,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z5639 u32 32) u96 96)⟩,⟨(R u28 Z558 28),Z1900,Z3471,(R Z6813 u40 40)⟩,⟨(R u71 Z751 71),Z2219,Z3879,Z7061⟩,⟨Z1129,Z2560,(R (R Z5147 u63 63) u127 127),(R Z7463 u40 40)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1579 u63 63),(R u62 (R u57 Z2972 57) 62),(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z596 u92 92),Z1977,Z3613,(R Z6851 u40 40)⟩,⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R u48 (R u36 Z2253 36) 48),Z4807,(R Z7166 u40 40)⟩,⟨(R u71 Z1172 71),Z2646,(R (R Z5242 u32 32) u96 96),Z7601⟩⟩,⟨⟨Z456,Z1712,(R u62 (R u57 Z3131 57) 62),Z6337⟩,⟨Z654,(R u71 Z2023 71),Z3715,Z6892⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2344 u110 110) u125 125),(R (R Z4924 u32 32) u96 96),Z7246⟩,⟨(R u121 Z1274 121),(R u124 Z2694 124),Z5377,Z7669⟩⟩⟩,⟨⟨⟨⟨(R Z268 u5 5),Z7778,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1388 u92 92),(R u62 Z2790 62),(R (R Z5576 u63 63) u127 127)⟩,⟨(R (R Z540 u67 67) u73 73),(R u36 Z1828 36),Z3386,Z6764⟩,⟨(R u7 Z722 7),Z2162,Z3830,Z6971⟩,⟨Z1064,(R (R u48 Z2477 48) u64 64),(R (R Z5075 u32 32) u96 96),Z7328⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7825 u40 40),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2943 57),(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u28 Z566 28),(R u97 Z1914 97),Z3505,Z6818⟩,⟨Z785,Z2225,Z4745,Z7075⟩,⟨(R u7 Z1139 7),(R Z2585 u18 18),(R (R Z5171 u63 63) u127 127),(R Z7481 u40 40)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1603 u96 96) u127 127),(R u124 (R u121 Z3047 121) 124),(R (R Z5810 u63 63) u127 127)⟩,⟨Z609,(R u7 Z1995 7),Z3651,(R Z6864 u40 40)⟩,⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R u124 Z2271 124),(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),Z7200⟩,⟨(R Z1203 u32 32),Z2660,Z5262,(R Z7607 u40 40)⟩⟩,⟨⟨Z479,Z1729,(R u62 Z3192 62),(R Z6675 u40 40)⟩,⟨Z677,(R (R Z2080 u112 112) u120 120),Z3756,(R Z6896 u40 40)⟩,⟨(R u28 Z978 28),(R u62 Z2358 62),Z4946,Z7263⟩,⟨(R u28 Z1300 28),Z2735,(R (R Z5396 u63 63) u127 127),Z7684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z7714,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1346 28),(R (R Z2769 u118 118) u125 125),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R (R Z490 u66 66) u73 73),(R u36 Z1773 36),Z3326,Z6715⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 Z2089 57),Z3778,Z6910⟩,⟨(R u82 Z997 82),(R u62 Z2367 62),(R (R Z4983 u32 32) u96 96),Z7277⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7798 u40 40),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u28 Z1396 28),Z2863,(R (R Z5608 u32 32) u96 96)⟩,⟨Z547,(R (R u36 Z1839 36) u40 40),Z3427,Z6791⟩,⟨(R u71 Z739 71),(R (R Z2187 u110 110) u122 122),Z3866,(R Z7027 u40 40)⟩,⟨Z1076,(R u57 Z2518 57),(R (R Z5114 u63 63) u127 127),(R Z7390 u40 40)⟩⟩,⟨⟨⟨Z334,(R Z7843 u40 40),Z334,Z334⟩,(R u62 Z1509 62),(R u121 Z2957 121),Z5739⟩,⟨Z579,(R Z1950 u40 40),Z3570,Z6833⟩,⟨(R (R Z809 u96 96) u112 112),Z2239,Z4791,Z7114⟩,⟨(R u71 Z1158 71),(R (R Z2607 u118 118) u122 122),Z5204,Z7567⟩⟩,⟨⟨Z386,(R u97 (R u65 Z1695 65) 97),(R u128 (R u124 Z3102 124) 128),(R (R Z5859 u63 63) u127 127)⟩,⟨Z641,(R u71 Z2012 71),Z3675,Z6883⟩,⟨Z948,Z2295,(R (R Z4875 u63 63) u127 127),Z7227⟩,⟨(R (R Z1232 u96 96) u120 120),Z2665,(R (R Z5309 u63 63) u127 127),(R Z7623 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R Z7725 u40 40),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1378,(R u62 Z2777 62),(R (R Z5510 u32 32) u96 96)⟩,⟨(R Z514 u3 3),(R u97 Z1805 97),Z3355,Z6733⟩,⟨Z705,(R u121 (R u97 Z2117 97) 121),Z3784,Z6925⟩,⟨(R u82 Z1008 82),Z2440,Z5002,(R Z7286 u40 40)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7810 u40 40),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u28 Z1415 28) u32 32),(R (R Z2875 u120 120) u127 127),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127)⟩,⟨Z553,(R (R Z1894 u5 5) u33 33),Z3452,Z6810⟩,⟨(R u71 Z746 71),Z2198,Z3876,(R Z7048 u40 40)⟩,⟨(R u82 Z1108 82),(R u121 Z2544 121),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),Z7433⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7847 u40 40),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 Z1520 62),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5764⟩,⟨Z590,(R (R Z1974 u110 110) u118 118),Z3609,Z6838⟩,⟨(R u82 Z903 82),(R u36 Z2244 36),Z4802,(R Z7153 u40 40)⟩,⟨(R u71 Z1167 71),Z2634,(R (R Z5236 u32 32) u96 96),Z7584⟩⟩,⟨⟨Z440,(R u97 (R u65 Z1703 65) 97),(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6111⟩,⟨(R (R Z651 u69 69) u73 73),(R u71 Z2019 71),Z3710,Z6888⟩,⟨(R (R Z964 u67 67) u81 81),Z2334,Z4894,Z7241⟩,⟨(R u57 Z1239 57),(R u56 (R u36 Z2672 36) 56),Z5369,Z7639⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z7771 u40 40),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1385,(R u62 (R u56 Z2786 56) 62),(R (R Z5517 u32 32) u96 96)⟩,⟨Z526,(R u36 Z1822 36),Z3376,Z6760⟩,⟨(R u7 Z714 7),Z2145,Z3827,Z6939⟩,⟨Z1051,(R (R Z2452 u112 112) u127 127),Z5015,Z7299⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7821,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1461,(R (R u56 Z2900 56) u64 64),(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127)⟩,⟨(R u28 Z560 28),(R u97 Z1902 97),Z3472,Z6814⟩,⟨Z758,Z2222,Z3881,Z7064⟩,⟨(R u7 Z1132 7),Z2581,(R (R Z5156 u63 63) u127 127),(R Z7469 u40 40)⟩⟩,⟨⟨(R u71 Z363 71),Z1590,(R u57 Z3032 57),(R (R Z5785 u63 63) u127 127)⟩,⟨(R Z597 u92 92),(R u7 Z1990 7),Z3620,Z6852⟩,⟨(R u82 (R Z912 u81 81) 82),(R u48 Z2255 48),Z4808,Z7169⟩,⟨(R u71 Z1174 71),Z2648,(R (R Z5243 u32 32) u96 96),Z7602⟩⟩,⟨⟨Z459,(R u36 Z1723 36),(R u62 Z3181 62),Z6341⟩,⟨Z657,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3733,Z6893⟩,⟨Z970,(R (R Z2346 u110 110) u125 125),Z4927,Z7247⟩,⟨(R (R Z1282 u73 73) u81 81),(R u124 Z2701 124),(R (R Z5381 u63 63) u127 127),Z7671⟩⟩⟩,⟨⟨⟨⟨(R Z270 u5 5),(R Z7787 u40 40),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1389 u92 92),(R u62 Z2792 62),(R (R Z5583 u63 63) u127 127)⟩,⟨(R (R Z541 u67 67) u73 73),(R u36 Z1832 36),Z3388,Z6775⟩,⟨(R u7 Z723 7),Z2177,Z3833,Z6981⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R u48 (R Z2480 u40 40) 48) u64 64),Z5078,Z7330⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7826 u40 40),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z2945 57),Z5709⟩,⟨Z573,(R Z1921 u69 69),Z3506,(R Z6824 u40 40)⟩,⟨Z795,Z2228,(R (R Z4750 u63 63) u127 127),Z7078⟩,⟨(R u7 Z1141 7),(R Z2586 u18 18),(R (R Z5182 u63 63) u127 127),(R Z7482 u40 40)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1604 u96 96) u127 127),(R u124 (R u121 Z3048 121) 124),(R (R Z5827 u63 63) u127 127)⟩,⟨(R Z620 u5 5),(R u7 Z1996 7),Z3653,Z6872⟩,⟨Z926,Z2272,Z4859,Z7216⟩,⟨Z1209,Z2661,Z5264,Z7608⟩⟩,⟨⟨Z482,(R u97 Z1743 97),(R u62 Z3193 62),(R Z6683 u40 40)⟩,⟨Z679,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3759,Z6897⟩,⟨(R u28 Z979 28),(R u62 (R u48 Z2360 48) 62),(R (R Z4951 u63 63) u127 127),(R Z7267 u40 40)⟩,⟨(R Z1313 u18 18),Z2741,Z5403,(R Z7700 u40 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15309 ok15309)
