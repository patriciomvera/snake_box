import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s23618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682920984) (lf 57349) (lf 57349)) (node (lf 6862972516324592599178) (lf 1035930175722389562) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 7453277320681902964756) (lf 62127843418185) (lf 62127843418185)) (lf 3391789)) (node (node (lf 109960827576454) (lf 109956800512028) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550856883) (lf 1117024657037197388) (lf 12550856883) (lf 12550856883)) (node (lf 1603338648727093284) (lf 7453223280784909303834) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277151)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 693629111553441800) (lf 105015911276715) (lf 105015911276715)) (node (lf 13503521126143398363182) (lf 7453376409769309945894) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 117657073008668)) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 693631313797922828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16510730430) (lf 109960491597896))) (node (node (node (lf 1335429) (lf 128649974726680) (lf 1335429) (lf 1335429)) (node (lf 96768634470564) (lf 1035937872303718472) (lf 96768634470564) (lf 96768634470564)) (node (lf 186922681647124) (lf 81370840547348) (lf 186922681647124) (lf 186922681647124)) (lf 3359035)) (node (node (lf 81000834017453136398098442) (lf 1080981565829988380) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101167217918100) (lf 1117021358502264916) (lf 101167217918100) (lf 101167217918100)) (node (lf 131407143526599) (lf 909820588183601184) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)) (node (node (lf 10000416900) (lf 15435874380) (lf 10000416900) (lf 10000416900)) (node (lf 1564847) (lf 7453313342881852227592) (lf 1564847) (lf 1564847)) (node (lf 62129856913489) (lf 7453367408067613327408) (lf 62129856913489) (lf 62129856913489)) (lf 1106004)) (node (node (lf 1335331) (lf 8412679166894570913844) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 7453277316283856453644) (lf 40136939708425) (lf 40136939708425)) (lf 3227913) (lf 136348770959450))) (node (node (node (lf 4630585349) (lf 622620) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 1080973869248626760) (lf 11879702699) (lf 11879702699)) (node (lf 1761481) (lf 7453250300183650320406) (lf 1761481) (lf 1761481)) (lf 3162439)) (node (node (lf 1695889) (lf 102266124582956) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 9150621013826612281444) (lf 105015777091735) (lf 105015777091735)) (node (lf 66528037642343) (lf 6789149506826970382372) (lf 66528037642343) (lf 66528037642343)) (lf 3375481)) (node (node (lf 7896026205551422750854) (lf 136353804124246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 7453376422963449479230) (lf 679987) (lf 679987)) (lf 16644137080)) (node (node (lf 10773132750418740527108) (lf 1116992771199696950) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 6272568606372032331796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195157) (lf 13422362648))) (node (node (node (lf 73735) (lf 900818886352863260) (lf 73735) (lf 73735)) (node (lf 132503030849709) (lf 131948912214092) (lf 132503030849709) (lf 132503030849709)) (node (lf 7181492323) (lf 909809595080851478) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 3288473609) (lf 125356405981236) (lf 3288473609) (lf 3288473609)) (node (lf 31339772813337) (lf 7231790284410349322248) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630361895557480490) (lf 909817291662245924) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9328754712)) (node (node (lf 85232590957989897477251082) (lf 8486340038001930223660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926090784102505085681668) (lf 675616912067182604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2040055) (lf 837769595577647158)) (node (node (lf 10847144912193109417990) (lf 8855473083357955145782) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 765693303332274196) (lf 5436465227) (lf 5436465227)) (lf 3211553) (lf 1116991671687872536)))) (node (node (node (node (lf 548869) (lf 6040485912) (lf 548869) (lf 548869)) (node (lf 8633913991695749628042) (lf 1080966172667232314) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540187664) (lf 828743702276407316) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211569)) (node (node (lf 352267) (lf 1080973869248479260) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 1117010363385823316) (lf 12550824083) (lf 12550824083)) (node (lf 125909249589412) (lf 7453277323980437848090) (lf 125909249589412) (lf 125909249589412)) (lf 3375461)) (node (node (lf 12013756563) (lf 13422461000) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 891787497707929608) (lf 104466155454618) (lf 104466155454618)) (node (lf 16175194343) (lf 7453277332776530870314) (lf 16175194343) (lf 16175194343)) (lf 128652189450268)) (node (node (lf 6375596055) (lf 8412553066105004310580) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 855760899175350284) (lf 127007486189767) (lf 127007486189767)) (lf 25770786928) (lf 1035937874518523976))) (node (node (node (lf 1597575) (lf 1053967664244621336) (lf 1597575) (lf 1597575)) (node (lf 96768634421388) (lf 963880277192114248) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641470535) (lf 7453178242589612261398) (lf 52232641470535) (lf 52232641470535)) (lf 3522875)) (node (node (lf 94567463469188) (lf 131948912263196) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499191) (lf 1117010363385856086) (lf 1499191) (lf 1499191)) (node (lf 135805726941351) (lf 909831583300042784) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 1237015) (lf 14362001492) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 7305793433487435923464) (lf 12819325087) (lf 12819325087)) (node (lf 7584161873) (lf 909823888060923952) (lf 7584161873) (lf 7584161873)) (lf 1138778)) (node (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 7453340366678639755276) (lf 57729796874309) (lf 57729796874309)) (lf 3178765) (lf 229400))) (node (node (node (lf 2483200005) (lf 15435874332) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 8855464086054305038408) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905947) (lf 828744801788035094) (lf 52232909905947) (lf 52232909905947)) (lf 3293511)) (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 9150666050922397696102) (lf 105015642841239) (lf 105015642841239)) (node (lf 62129454227529) (lf 7453277329477995986980) (lf 62129454227529) (lf 62129454227529)) (lf 3539321)) (node (node (lf 18143619768329) (lf 16107044954) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 6272559594774731063308) (lf 14161600707) (lf 14161600707)) (node (lf 2023603) (lf 891820485338775620) (lf 2023603) (lf 2023603)) (lf 94567328858156)) (node (node (lf 125906229502117) (lf 1116992771199762486) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263322349706) (lf 7453160227091591118868) (lf 113263322349706) (lf 113263322349706)) (lf 3227927) (lf 15301640216))) (node (node (node (lf 1122439) (lf 1116991671687872540) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 1080981565829988428) (lf 132503030833297) (lf 132503030833297)) (node (lf 15369789635) (lf 765696601867157530) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (node (lf 1405154423445291032) (lf 666607517949919240) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 129207851638955) (lf 6789194543922755797030) (lf 129207851638955) (lf 129207851638955)) (lf 126453166161944)) (node (node (lf 102264984453258) (lf 1116987273641558060) (lf 102264984453258) (lf 102264984453258)) (node (lf 125357748953282) (lf 7453160222693544607756) (lf 125357748953282) (lf 125357748953282)) (lf 2023639) (lf 100064886997046)) (node (node (lf 1035923583015338118) (lf 900822185156345914) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 891794094777696276) (lf 5302214727) (lf 5302214727)) (lf 3227941) (lf 1026922976333217816)))) (node (node (node (node (lf 548875) (lf 131948912214040) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 8855473085556978401338) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 882786897804951572) (lf 5704933443) (lf 5704933443)) (lf 3375413)) (node (node (lf 1400971) (lf 128649974611996) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869924) (lf 131948912263252) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 61029942616135) (lf 909811792493494298) (lf 61029942616135) (lf 61029942616135)) (lf 3506533)) (node (node (lf 29139004497941) (lf 126457259802696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 7305649318299359805448) (lf 1564735) (lf 1564735)) (node (lf 16040943847) (lf 7453340383171314171946) (lf 16040943847) (lf 16040943847)) (lf 12214919222)) (node (node (lf 12819095703) (lf 8855337974269622157364) (lf 12819095703) (lf 12819095703)) (node (lf 7896134315035445444742) (lf 76971182915596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3227907) (lf 128652189450316))) (node (node (node (lf 1335443) (lf 1080990361923141656) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1053952271081701448) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 909809593067241494) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277119)) (node (node (lf 385055) (lf 1080989262411497500) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 9150639020528540401750) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108016365720846502) (lf 108857020432416) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703)) (node (node (lf 84023517546408279848181766) (lf 15704342612) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1556656) (lf 891787498379329544) (lf 1556656) (lf 1556656)) (node (lf 16175186096) (lf 882806687403638840) (lf 16175186096) (lf 16175186096)) (lf 15436177510)) (node (node (lf 11476983971) (lf 900819986669961270) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077023300) (lf 7453376395475658784780) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3293453) (lf 125351036682264))) (node (node (node (lf 11074084997) (lf 819749693805658140) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9150620998433449492552) (lf 16040452263) (lf 16040452263)) (node (lf 52232909938767) (lf 882787995705966614) (lf 52232909938767) (lf 52232909938767)) (lf 3195211)) (node (node (lf 1695919) (lf 128654404042796) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 630578716770140168) (lf 135802505322647) (lf 135802505322647)) (node (lf 13282196226605860044900) (lf 7453340379872779288612) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3383707)) (node (node (lf 31338296188949) (lf 131956697071716) (lf 31338296188949) (lf 31338296188949)) (node (lf 1613893) (lf 7231790286609372577804) (lf 1613893) (lf 1613893)) (node (lf 135255098540210) (lf 107759119614020) (lf 135255098540210) (lf 135255098540210)) (lf 900818890580885556)) (node (node (lf 1026919682631049378) (lf 9150548930943806783542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 6272586620770541846548) (lf 44535388921925) (lf 44535388921925)) (lf 3522841) (lf 16643981336))) (node (node (node (lf 1122313) (lf 1026920777309929500) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 136347495645260) (lf 3691421747) (lf 3691421747)) (node (lf 15504007331) (lf 891797393312579610) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 96766755176584) (lf 131953610063926) (lf 96766755176584) (lf 96766755176584)) (node (lf 136351858475188) (lf 6272568599774962565128) (lf 136351858475188) (lf 136351858475188)) (node (lf 129207784521898) (lf 7305739406784581795878) (lf 129207784521898) (lf 129207784521898)) (lf 1138716)) (node (node (lf 15944730714125) (lf 1116987273641623596) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 6125012663782550487052) (lf 125357547602052) (lf 125357547602052)) (lf 16577650871) (lf 900822189115768890)) (node (node (lf 1400875) (lf 8412616119798322495546) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 6272631656766815633428) (lf 7449731143) (lf 7449731143)) (lf 3260711) (lf 109956800512024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981565829988376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 109956800544840) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 909808493958610964) (lf 14430134419) (lf 14430134419)) (lf 3522869)) (node (node (lf 42334217805837) (lf 126450682986524) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 1053968763756265556) (lf 101716973740197) (lf 101716973740197)) (node (lf 56631493189671) (lf 909817289648668704) (lf 56631493189671) (lf 56631493189671)) (lf 3178857)) (node (node (lf 83417800140907063963435012) (lf 688204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1432179319744348190) (lf 7305676339897124077576) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16040943791) (lf 909820589526040618) (lf 16040943791) (lf 16040943791)) (lf 13422878792)) (node (node (lf 10625473221738958618640) (lf 1026919677798547508) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489704943750) (lf 6789149493632830849036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3326211) (lf 131950724382804))) (node (node (node (lf 1089541) (lf 1117024657037197336) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 8634040106774604464200) (lf 7449468971) (lf 7449468971)) (node (lf 14430036119) (lf 738672809240461334) (lf 14430036119) (lf 14430036119)) (lf 3547567)) (node (node (lf 1187979) (lf 1080992560946429980) (lf 1187979) (lf 1187979)) (node (lf 93696104703966975552176150) (lf 1080992560946430042) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076870067985174806694) (lf 111056983244832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)) (node (node (lf 819742003734659206) (lf 125358687682646) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 8781559980984648679432) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 909828286778523704) (lf 974931) (lf 974931)) (lf 16107233392)) (node (node (lf 15235113123) (lf 8633977046484216512566) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 909804097522712588) (lf 13490495625) (lf 13490495625)) (lf 3244303) (lf 11543085080))) (node (node (node (lf 13221601413) (lf 1026915279751708700) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795126800) (lf 6040485964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12913148743045081579550) (lf 891795195900248086) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178833)) (node (node (lf 2214731789) (lf 109963242962996) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 5682263782215928414216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030076604459) (lf 7453376408669798318116) (lf 61030076604459) (lf 61030076604459)) (lf 1105944)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 666609716973174796) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121147447) (lf 909835983359918150) (lf 8121147447) (lf 8121147447)) (lf 98965375369268)) (node (node (lf 1368103) (lf 1116992771199811638) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7305604288900155785236) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293467) (lf 900818886352863256))) (node (node (node (lf 9740205143287027277830) (lf 1026922976333217820) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282405043) (lf 1080990361923141708) (lf 12282405043) (lf 12282405043)) (node (lf 57731139018789) (lf 6125057707475405668378) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 1812127763) (lf 12482936890) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 7453160220494521352200) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129856897071) (lf 828753597881057318) (lf 62129856897071) (lf 62129856897071)) (lf 102263909990428)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 7010456379322219577356) (lf 56630151028807) (lf 56630151028807)) (lf 1693419988264484920) (lf 1080966174479351866)) (node (node (lf 90068884532267570048622602) (lf 9150485882748046737466) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 7453232284685629177876) (lf 16040714439) (lf 16040714439)) (lf 3195179) (lf 1117002666804314136))))) (node (node (node (node (node (lf 90117) (lf 128649974611992) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 1080966172667183162) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396576851988690042896) (lf 7453313349478921994260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3440941)) (node (node (lf 109960827576452) (lf 109957203165212) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388643) (lf 1026938369496236116) (lf 12282388643) (lf 12282388643)) (node (lf 125909316706469) (lf 6789149501329412243482) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 7453178234893030866952) (lf 105015911276699) (lf 105015911276699)) (node (lf 13503516619794991923246) (lf 909818389563260966) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9328869404)) (node (node (lf 4228112411) (lf 8412535051706494795828) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 693631315408535564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2015422) (lf 963880277192015879))) (node (node (node (lf 1597573) (lf 131948912263192) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 1053952271081635912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 693636808134836246) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440955)) (node (node (lf 774698310208405636) (lf 125351037190172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 828761849185206420) (lf 1026938369496268886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 131407143526567) (lf 909823886718533664) (lf 131407143526567) (lf 131407143526567)) (lf 3441003)) (node (node (lf 12080816274) (lf 15704342604) (lf 12080816274) (lf 12080816274)) (node (lf 1564831) (lf 828737103596027912) (lf 1564831) (lf 1564831)) (node (lf 62129856913457) (lf 882802290967740464) (lf 62129856913457) (lf 62129856913457)) (lf 1138772)) (node (node (lf 2617548835) (lf 1026919677798596660) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 792710507210866700) (lf 57729796874311) (lf 57729796874311)) (lf 3260681) (lf 1080989264223535204))) (node (node (node (lf 1409392645) (lf 688156) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1117002666804461640) (lf 11879702695) (lf 11879702695)) (node (lf 2040023) (lf 7453277321781414592534) (lf 2040023) (lf 2040023)) (lf 3211591)) (node (node (lf 1302667) (lf 109962706092076) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 8855491123045232099428) (lf 101717107859607) (lf 101717107859607)) (node (lf 62129454243913) (lf 7453232293481722200100) (lf 62129454243913) (lf 62129454243913)) (lf 3408249)) (node (node (lf 18143619768341) (lf 15301640282) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 666609712812425228) (lf 14161584323) (lf 14161584323)) (node (lf 1666396739890462770) (lf 909831583702794302) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819749699509993516)) (node (node (lf 10773348927598900822020) (lf 1026920777310175286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 6789077440436839301140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227925) (lf 622616))) (node (node (node (lf 188423) (lf 1026919677798285340) (lf 188423) (lf 188423)) (node (lf 16174686383) (lf 136347495596108) (lf 16174686383) (lf 16174686383)) (node (lf 6913024067) (lf 82470352060438) (lf 6913024067) (lf 6913024067)) (lf 3342673)) (node (node (lf 5435957257) (lf 128654940913716) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136309) (lf 7305577260705321746440) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407411962059) (lf 90166933569572) (lf 131407411962059) (lf 131407411962059)) (lf 9328820248)) (node (node (lf 85232590957989897410068490) (lf 900814488574951468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 6789077436038792790028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712130791) (lf 900819990092513334)) (node (node (lf 88859811120685952352403462) (lf 9150620988537844842550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 828743699054985236) (lf 5436465223) (lf 5436465223)) (lf 3244321) (lf 1026920777309929496)))) (node (node (node (node (lf 548871) (lf 125351037141016) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 1116994970223067194) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7453340371076686266388) (lf 1728595) (lf 1728595)) (lf 3244337)) (node (node (lf 614411) (lf 1117002666804314140) (lf 614411) (lf 614411)) (node (lf 6863008549520194945170) (lf 125351037190228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 125909249589412) (lf 7453313352777456877594) (lf 125909249589412) (lf 125909249589412)) (lf 3391845)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 909801896485847048) (lf 104466155389082) (lf 104466155389082)) (node (lf 132507192058063) (lf 792726999885283370) (lf 132507192058063) (lf 132507192058063)) (lf 131950724382748)) (node (node (lf 6375858207) (lf 900818886621462580) (lf 6375858207) (lf 6375858207)) (node (lf 127008023060679) (lf 882782497342226444) (lf 127008023060679) (lf 127008023060679)) (lf 3162371) (lf 1053952273028038728))) (node (node (node (lf 1204363) (lf 1080989262411497496) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 109957203263560) (lf 1433647) (lf 1433647)) (node (lf 65427317907527) (lf 693636812966674454) (lf 65427317907527) (lf 65427317907527)) (lf 3162431)) (node (node (lf 253969) (lf 136347495645212) (lf 253969) (lf 253969)) (node (lf 34638441930791) (lf 9150611998930776129622) (lf 34638441930791) (lf 34638441930791)) (node (lf 131407143297191) (lf 909834881834975264) (lf 131407143297191) (lf 131407143297191)) (lf 3260783)) (node (node (lf 47832447000599) (lf 737364) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 882780299124572168) (lf 12819292319) (lf 12819292319)) (node (lf 62129454063665) (lf 909823888732012592) (lf 62129454063665) (lf 62129454063665)) (lf 15301959780)) (node (node (lf 11476967587) (lf 8855274924974350483510) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 855760901994168332) (lf 44535120437257) (lf 44535120437257)) (lf 3195149) (lf 94560953008152))) (node (node (node (lf 4630814725) (lf 15704342556) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 9150611991234194735176) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 1695879) (lf 11543461932) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 9150666053121420951658) (lf 100617327796375) (lf 100617327796375)) (node (lf 66527500738633) (lf 792723701350400036) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 31338296188951) (lf 16643981402) (lf 31338296188951) (lf 31338296188951)) (node (lf 15235342531) (lf 6493920523659648335884) (lf 15235342531) (lf 15235342531)) (node (lf 1859795) (lf 909834882237677636) (lf 1859795) (lf 1859795)) (lf 1053936880133685292)) (node (node (lf 125905692565637) (lf 963870381855916086) (lf 125905692565637) (lf 125905692565637)) (node (lf 128656686538890) (lf 675621313334919188) (lf 128656686538890) (lf 128656686538890)) (lf 3277079) (lf 15435874328))) (node (node (node (lf 1237127) (lf 837769590141796380) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 1117010363385823308) (lf 16174686353) (lf 16174686353)) (node (lf 15369789603) (lf 828746997589868570) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 666607518621007880) (lf 12416639157) (lf 12416639157)) (node (lf 130857656139978) (lf 7453277330577507614758) (lf 130857656139978) (lf 130857656139978)) (lf 128652189450264)) (node (node (lf 837756402512576650) (lf 963864884029325356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 109964384813188) (lf 675616915288408076) (lf 109964384813188) (lf 109964384813188)) (lf 2023607) (lf 1026920779927552054)) (node (node (lf 1035927981061849222) (lf 900822185693216826) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 909808493555613716) (lf 6375989323) (lf 6375989323)) (lf 3162407) (lf 1080966172666970136)))) (node (node (node (node (lf 286739) (lf 136347495596056) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 8855491099955487916090) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 7453376399873705295892) (lf 6107619411) (lf 6107619411)) (lf 3391797)) (node (node (lf 1663115) (lf 131948912148508) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869908) (lf 136347495645268) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 61029942616103) (lf 909811793433018394) (lf 61029942616103) (lf 61029942616103)) (lf 3539301)) (node (node (lf 46731190542357) (lf 128656283091016) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576148511) (lf 7453223270889304653832) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407411994831) (lf 7453367404769078444074) (lf 131407411994831) (lf 131407411994831)) (lf 12214255627)) (node (node (lf 104464276209814) (lf 9150485879449511854132) (lf 104464276209814) (lf 104464276209814)) (node (lf 8486430125394151096454) (lf 76972122439692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3252619) (lf 131950724382796))) (node (node (node (lf 1597587) (lf 1117019159478976536) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1080973869248577608) (lf 7449485359) (lf 7449485359)) (node (lf 14430134471) (lf 82468741054486) (lf 14430134471) (lf 14430134471)) (lf 3309887)) (node (node (lf 647199) (lf 1117018059967332380) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 9150666042126304673878) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071983720075411622) (lf 108857959956512) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 16107044948) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752191664) (lf 891787499989942280) (lf 12752191664) (lf 12752191664)) (node (lf 16175186096) (lf 882806689014251576) (lf 16175186096) (lf 16175186096)) (lf 15704580202)) (node (node (lf 12013854883) (lf 7896107283534492270646) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 891789699013197836) (lf 13490512069) (lf 13490512069)) (lf 3326221) (lf 126450682527768))) (node (node (node (lf 13221568645) (lf 94563100622876) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 8855491107652069310536) (lf 16040583343) (lf 16040583343)) (node (lf 12913148743045081579550) (lf 882787997316579350) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342667)) (node (node (lf 7600842271574581133446) (lf 131952938975276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135801968320663) (lf 7305541231908302716936) (lf 135801968320663) (lf 135801968320663)) (node (lf 13282160193960349040712) (lf 855774096133701668) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244417)) (node (node (lf 31337759285257) (lf 136354743648356) (lf 31337759285257) (lf 31337759285257)) (node (lf 55530505150531) (lf 7305577262904345001996) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023543) (lf 1071964470836527172) (lf 2023543) (lf 2023543)) (lf 98965375254580)) (node (node (lf 1026915284114751620) (lf 1026920777310224438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 6789095454835348815892) (lf 44535388921869) (lf 44535388921869)) (lf 3195163) (lf 94563637493784))) (node (node (node (lf 9739988966106397196292) (lf 1080963973643681820) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 1080989262411497548) (lf 3959857203) (lf 3959857203)) (node (lf 15772442819) (lf 909811792090497050) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 6789077433839769534472) (lf 1531963) (lf 1531963)) (node (lf 1071985919098699946) (lf 7453313359374526644262) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94567328481308)) (node (node (lf 18143888187405) (lf 8855401020266358947884) (lf 18143888187405) (lf 18143888187405)) (node (lf 125357748953220) (lf 6272586616372495335436) (lf 125357748953220) (lf 125357748953220)) (lf 2039929) (lf 102263910137914)) (node (node (lf 58827831877675) (lf 8486403096093294919738) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 6493992585651732906004) (lf 7449862223) (lf 7449862223)) (lf 3309863) (lf 109957203165208)))) (node (node (node (node (lf 1106053) (lf 1117010363385823256) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 963880277192048712) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661905731730) (lf 909808494898135060) (lf 117661905731730) (lf 117661905731730)) (lf 3359031)) (node (node (lf 80999653353768227677749252) (lf 128649974677532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 1080990361923141716) (lf 99517816152213) (lf 99517816152213)) (node (lf 61029808136231) (lf 828753594659684384) (lf 61029808136231) (lf 61029808136231)) (lf 3228009)) (node (node (lf 83418980732527781374738436) (lf 14362001484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732412989545260630046) (lf 7453250292487068925960) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911055) (lf 909820590197129258) (lf 16040911055) (lf 16040911055)) (lf 13422911560)) (node (node (lf 1297054836638056472) (lf 1035926877187506228) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1646665) (lf 7453232280287582666764) (lf 1646665) (lf 1646665)) (lf 3350935) (lf 117657073041494))) (node (node (node (lf 872488965) (lf 11543085084) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 8855401035659521736776) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 6789149499130388987926) (lf 118211661586583) (lf 118211661586583)) (lf 3195205)) (node (node (lf 1187975) (lf 1117021358502264860) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407757334) (lf 1117021358502264922) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62129454243941) (lf 111057654333472) (lf 62129454243941) (lf 62129454243941)) (lf 3473779)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 74773770665992) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 101162049732664) (lf 974899) (lf 974899)) (lf 16107044875)) (node (node (lf 1351717) (lf 8855337975369133785142) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 76972794036236) (lf 110514207752328) (lf 110514207752328)) (lf 3260687) (lf 12080021528))) (node (node (node (lf 11074183301) (lf 1035922479140667420) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126800) (lf 125351037141068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1859683) (lf 891795196571336726) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 3288473613) (lf 12080218164) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 666607513789169672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 58830516477995) (lf 891802893152731172) (lf 58830516477995) (lf 58830516477995)) (lf 94567328481304)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 666609717644263436) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986798679) (lf 108858631127110) (lf 7986798679) (lf 7986798679)) (lf 1026919680415924276)) (node (node (lf 56628540203047) (lf 8486529194683838267446) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 7453178241490100633620) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3326235) (lf 1026919677798285336))) (node (node (node (lf 79174032212100) (lf 1035930175722176540) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550840499) (lf 1117019159478976588) (lf 12550840499) (lf 12550840499)) (node (lf 1603338648727339076) (lf 6272631660065350516762) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 675614716265152520) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61030076833839) (lf 8781478932684030279718) (lf 61030076833839) (lf 61030076833839)) (lf 109960491499548)) (node (node (lf 2214846487) (lf 8634112148975479734316) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7231817308207136849932) (lf 56630687899719) (lf 56630687899719)) (lf 16712122552) (lf 109956800512007)) (node (node (lf 90068884532267569981440010) (lf 1035930175722324026) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523156041) (lf 6494019607249497178132) (lf 44535523156041) (lf 44535523156041)) (lf 3244331) (lf 117653516156952))))) (node (node (node (node (node (lf 155653) (lf 131948912148504) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 1116994970223018042) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901283135817486237712) (lf 828743700665794580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3457325)) (node (node (lf 106507) (lf 1026930672914726940) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 1053959967663112276) (lf 12282388627) (lf 12282388627)) (node (lf 15369781444) (lf 7453232287984164061210) (lf 15369781444) (lf 15369781444)) (lf 3342687)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 747672307484590088) (lf 105015911211163) (lf 105015911211163)) (node (lf 132507192090855) (lf 909818390502785062) (lf 132507192090855) (lf 132507192090855)) (lf 125353654517788)) (node (node (lf 6375596059) (lf 8855256909476329340980) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 747674506507845644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1949886) (lf 963880280480464968))) (node (node (node (lf 1204359) (lf 136347495645208) (lf 1204359) (lf 1204359)) (node (lf 96768634470540) (lf 1080973869248512072) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922681532436) (lf 6051225692985136201750) (lf 186922681532436) (lf 186922681532436)) (lf 3473723)) (node (node (lf 79174300680324) (lf 126450683035676) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517749035156) (lf 1035945568885227606) (lf 99517749035156) (lf 99517749035156)) (node (lf 127008828350631) (lf 909828284765110304) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)) (node (node (lf 98966046916740) (lf 16107044940) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911309471) (lf 828737105206640648) (lf 105015911309471) (lf 105015911309471)) (node (lf 7584211025) (lf 7453376415266868084784) (lf 7584211025) (lf 7584211025)) (lf 14362402902)) (node (node (lf 2885984291) (lf 1080962874132348980) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 7453313345080875483148) (lf 44535120453641) (lf 44535120453641)) (lf 3293449) (lf 1080992562758418538))) (node (node (node (lf 2483134469) (lf 14362001436) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 8486529204579442917448) (lf 12819243183) (lf 12819243183)) (node (lf 2040009) (lf 7231952421693516349462) (lf 2040009) (lf 2040009)) (lf 3227975)) (node (node (lf 1433739) (lf 11543347244) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 9150639028225121796196) (lf 135802102669479) (lf 135802102669479)) (node (lf 66527500755017) (lf 7453250307880231714852) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 13745439023113) (lf 15435874394) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 6051198665889813790732) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 909831584642318398) (lf 2023651) (lf 2023651)) (lf 94567328809004)) (node (node (lf 125905692565667) (lf 1035927976699134006) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 7231799298206673846292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3162391) (lf 688152))) (node (node (node (lf 319495) (lf 1035926877187244060) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 117653784674380) (lf 11879686289) (lf 11879686289)) (node (lf 15504023779) (lf 82470352175126) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136281) (lf 7453151213295266594824) (lf 66524279136281) (lf 66524279136281)) (node (lf 131407411962027) (lf 6789167522324991524902) (lf 131407411962027) (lf 131407411962027)) (lf 9328869400)) (node (node (lf 86871821664394) (lf 900814489111822380) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907571876035) (lf 7231799293808627335180) (lf 125907571876035) (lf 125907571876035)) (lf 16712130743) (lf 100064886882358)) (node (node (lf 127005875298467) (lf 8855491097756464660534) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 855765297221861396) (lf 6376005711) (lf 6376005711)) (lf 3277089) (lf 1116992771199516696)))) (node (node (node (node (lf 155659) (lf 126450682986520) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 8855464078357723643962) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7453367392674450538516) (lf 5839167571) (lf 5839167571)) (lf 3309873)) (node (node (lf 1155211) (lf 6040420380) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 126450683035732) (lf 1482805) (lf 1482805)) (node (lf 15369535652) (lf 7453340374375221149722) (lf 15369535652) (lf 15369535652)) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 13422510152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 74772159660040) (lf 102816283967642) (lf 102816283967642)) (node (lf 16175194319) (lf 7453313361573549899818) (lf 16175194319) (lf 16175194319)) (lf 136348770959388)) (node (node (lf 10671579287) (lf 900818887158333492) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 891789696731185164) (lf 127007486173379) (lf 127007486173379)) (lf 3187075) (lf 1080973870792310856))) (node (node (node (lf 1335435) (lf 1117018059967332376) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 1026930672914825288) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 828744798566613014) (lf 52232641372183) (lf 52232641372183)) (lf 3211583)) (node (node (lf 385041) (lf 1035953265466703900) (lf 385041) (lf 385041)) (node (lf 34638441930775) (lf 8634112172065223917654) (lf 34638441930775) (lf 34638441930775)) (node (lf 135805189808295) (lf 107759119400992) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 15301640276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819308721) (lf 882780300735184904) (lf 12819308721) (lf 12819308721)) (node (lf 7583965233) (lf 7453340390867895566392) (lf 7583965233) (lf 7583965233)) (lf 15436144742)) (node (node (lf 12013838499) (lf 9150422830154240180278) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 7453367388276404027404) (lf 57729259970569) (lf 57729259970569)) (lf 3244301) (lf 100059182235672))) (node (node (node (lf 9463472261) (lf 16107044892) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 8634112164368642523208) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 7305793441184017317910) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408201)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 5460866824533992112136) (lf 105015642742935) (lf 105015642742935)) (node (lf 66528037642313) (lf 7453313358275015016484) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 31337759301641) (lf 126459138850916) (lf 31337759301641) (lf 31337759301641)) (node (lf 14161633475) (lf 6789068428839538032652) (lf 14161633475) (lf 14161633475)) (node (lf 1859763) (lf 909834883848290372) (lf 1859763) (lf 1859763)) (lf 1116987274916986924)) (node (node (lf 125906229436549) (lf 8486466144289054965814) (lf 125906229436549) (lf 125906229436549)) (node (lf 128656485138570) (lf 675621314945531924) (lf 128656485138570) (lf 128656485138570)) (lf 3293463) (lf 15704342552))) (node (node (node (lf 1368199) (lf 100061195714588) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328720) (lf 126450683035724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15772475619) (lf 855768595756744730) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 11879456909) (lf 12214550582) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 675614713043927048) (lf 16711622839) (lf 16711622839)) (node (lf 130857656139946) (lf 7010591501604692099110) (lf 130857656139946) (lf 130857656139946)) (lf 131950724382744)) (node (node (lf 18143888236565) (lf 1035922479140995116) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 675616916899020812) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781975) (lf 1053942377691824182)) (node (node (lf 1035927981531652230) (lf 7896107285733515526202) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 81369229426708) (lf 7449731147) (lf 7449731147)) (lf 3211559) (lf 1116994970222805016)))) (node (node (node (node (lf 548883) (lf 117653784674328) (lf 548883) (lf 548883)) (node (lf 1351106279510458404) (lf 9150639005135377612858) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107586579) (lf 891794095449096212) (lf 6107586579) (lf 6107586579)) (lf 3473717)) (node (node (lf 1155085) (lf 136347495530524) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1080989262411497556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 57731273252903) (lf 909811794104107034) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 46732801155093) (lf 131954818023496) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 6789149491433807593480) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407411994799) (lf 7453376411968333201450) (lf 131407411994799) (lf 131407411994799)) (lf 12214951990)) (node (node (lf 18143888220177) (lf 1080962874132234292) (lf 18143888220177) (lf 18143888220177)) (node (lf 8486466154191170060422) (lf 7453223273088327909388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3293443) (lf 136348770959436))) (node (node (node (lf 1597603) (lf 1080992560946429976) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 1117002666804412488) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 82470351667222) (lf 14430134423) (lf 14430134423)) (lf 3326271)) (node (node (lf 647215) (lf 1053968763756265500) (lf 647215) (lf 647215)) (node (lf 93694038668630720082395158) (lf 1080989262411497562) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108012517094375590) (lf 108858631045152) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)) (node (node (lf 100615985488019) (lf 16643981396) (lf 100615985488019) (lf 100615985488019)) (node (lf 1507504) (lf 909801896888844296) (lf 1507504) (lf 1507504)) (node (lf 16175186096) (lf 909828285167910968) (lf 16175186096) (lf 16175186096)) (lf 15704612970)) (node (node (lf 15235080355) (lf 8412616117599299239990) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 909804095912099852) (lf 110514274869385) (lf 110514274869385)) (lf 3162383) (lf 131948911755288))) (node (node (node (lf 10000375941) (lf 94563637493788) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 9150639012831959007304) (lf 1450033) (lf 1450033)) (node (lf 1576312102422429726) (lf 7453376400973216923670) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3457357)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 7453115184498247565320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282196226605860028488) (lf 7453367401470543560740) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342721)) (node (node (lf 31338296188937) (lf 128658296356966) (lf 31338296188937) (lf 31338296188937)) (node (lf 55531042021443) (lf 7453151215494289850380) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121147495) (lf 909835981749305414) (lf 8121147495) (lf 8121147495)) (lf 98965375320116)) (node (node (lf 1026919682161262724) (lf 1035927976699183158) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 7010456383720266088468) (lf 42336231399437) (lf 42336231399437)) (lf 3244315) (lf 1026915279751708696))) (node (node (node (lf 79791760533807327459983364) (lf 1116992771199516700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187619) (lf 1117018059967332428) (lf 3557187619) (lf 3557187619)) (node (lf 8634112179769926238370) (lf 84667764310042) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 7231799291609604079624) (lf 34638576115755) (lf 34638576115755)) (node (lf 1957999) (lf 828753596270444582) (lf 1957999) (lf 1957999)) (lf 98965375057948)) (node (node (lf 1279038238836817932) (lf 1035922479141044268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 6493947545257412608012) (lf 1630279) (lf 1630279)) (lf 8121147497) (lf 102263910252602)) (node (node (lf 90067113590792198824411146) (lf 8633977048683239768122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 7453223277486374420500) (lf 13893198023) (lf 13893198023)) (lf 3326247) (lf 1026930672914726936)))) (node (node (node (node (lf 1138821) (lf 125351037190168) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 109957203198024) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 909808495569223700) (lf 46734814781461) (lf 46734814781461)) (lf 3408183)) (node (node (lf 81000833945388945089052676) (lf 131948912214044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 1117019159478976596) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563847118798918) (lf 891803990382395424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309929)) (node (node (lf 83418980840614172431630340) (lf 737356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 7453277314084833198088) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 7453313364872084783152) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1105996)) (node (node (lf 1297054836638056464) (lf 1080962874132299828) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453701) (lf 7453250294686092181516) (lf 44535120453701) (lf 44535120453701)) (lf 3178761) (lf 128652189450330))) (node (node (node (lf 1409359877) (lf 12080021532) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 1026930672914874440) (lf 7449468967) (lf 7449468967)) (node (lf 135804116066455) (lf 7453232285785140805654) (lf 135804116066455) (lf 135804116066455)) (lf 3227973)) (node (node (lf 1302673) (lf 1117024657037197340) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 1117024657037197402) (lf 101717107957927) (lf 101717107957927)) (node (lf 66527500755045) (lf 6979977248) (lf 66527500755045) (lf 66527500755045)) (lf 3506547)) (node (node (lf 963870385950048390) (lf 128657222615126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033746499) (lf 74773770780680) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 101162049847352) (lf 811091) (lf 811091)) (lf 16107266160)) (node (node (lf 55528894275619) (lf 9150485880549023481910) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 5682272796012252938260) (lf 1663051) (lf 1663051)) (lf 3293455) (lf 12214255640))) (node (node (node (lf 13221666949) (lf 1080958476085461020) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862660497424) (lf 126450682986572) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6913040483) (lf 909809593470238742) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 5435957261) (lf 12080283700) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 6124985639985762959368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630363545429098570) (lf 909817290051633188) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965375057944)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798647) (lf 111056983294026) (lf 7986798647) (lf 7986798647)) (lf 1035926879670681652)) (node (node (lf 10846928735012479320070) (lf 8855464076158700388406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 693635711844433940) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3440925) (lf 1035926877187244056))) (node (node (node (lf 900799099506311300) (lf 1080966172666970140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170915) (lf 1080992560946430028) (lf 12148170915) (lf 12148170915)) (node (lf 1603338648727339044) (lf 6493992588950267789338) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539291)) (node (node (lf 10403094675) (lf 12482986042) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 675614717875765256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 110620845065368920025317422) (lf 7453340380972290916390) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328754716)) (node (node (lf 4228128799) (lf 8855491092258906521644) (lf 4228128799) (lf 4228128799)) (node (lf 56630151012419) (lf 7305604284502109274124) (lf 56630151012419) (lf 56630151012419)) (lf 16577847487) (lf 109960223162440)) (node (node (lf 102816082665643) (lf 1116994970222952506) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434573) (lf 7453250299084138692628) (lf 62127843434573) (lf 62127843434573)) (lf 3260715) (lf 6040420376))))) (node (node (node (node (node (lf 286725) (lf 136347495530520) (lf 286725) (lf 286725)) (node (lf 8633913990596238000266) (lf 1026922976333479994) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716465226540220432) (lf 828743701605318676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178801)) (node (node (lf 221195) (lf 1035937872303685660) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 1080981565829988436) (lf 12550824099) (lf 12550824099)) (node (lf 15369781412) (lf 7453250302382673575962) (lf 15369781412) (lf 15369781412)) (lf 3514795)) (node (node (lf 14161207443) (lf 13422395464) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 828737101985218568) (lf 104466155454634) (lf 104466155454634)) (node (lf 16175194347) (lf 909818391173873702) (lf 16175194347) (lf 16175194347)) (lf 126453166161948)) (node (node (lf 4228112407) (lf 9150404814656219037748) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 765688905285763084) (lf 127007083520195) (lf 127007083520195)) (lf 991345) (lf 109960223211592))) (node (node (node (lf 1335431) (lf 1035953265466703896) (lf 1335431) (lf 1335431)) (node (lf 95119165653132) (lf 1117002666804346952) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 6272586621870053474326) (lf 1761367) (lf 1761367)) (lf 3506491)) (node (node (lf 94567664820362) (lf 128649974726684) (lf 94567664820362) (lf 94567664820362)) (node (lf 101167217803412) (lf 1080981565830021206) (lf 101167217803412) (lf 101167217803412)) (node (lf 135805726941383) (lf 101162049536032) (lf 135805726941383) (lf 135805726941383)) (lf 3506539)) (node (node (lf 12080816260) (lf 16643981388) (lf 12080816260) (lf 12080816260)) (node (lf 12819325111) (lf 7453340364479616499720) (lf 12819325111) (lf 12819325111)) (node (lf 62129856716849) (lf 909823887121399856) (lf 62129856716849) (lf 62129856716849)) (lf 1106010)) (node (node (lf 2886000675) (lf 1116991671688183860) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 828739304229896204) (lf 57729259986953) (lf 57729259986953)) (lf 3326217) (lf 1117021359777448042))) (node (node (node (lf 4630618117) (lf 15301640220) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 8634103157169387765832) (lf 16040468655) (lf 16040468655)) (node (lf 16644751560) (lf 7453313350578433622038) (lf 16644751560) (lf 16644751560)) (lf 3260743)) (node (node (lf 1695883) (lf 11543412780) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 9150666049822886068324) (lf 105015642841255) (lf 105015642841255)) (node (lf 66528037642341) (lf 765702103586127908) (lf 66528037642341) (lf 66528037642341)) (lf 3506553)) (node (node (lf 31337759301653) (lf 15704342618) (lf 31337759301653) (lf 31337759301653)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (node (lf 2023635) (lf 891820483728162884) (lf 2023635) (lf 2023635)) (lf 963864887586111532)) (node (node (lf 125906229436579) (lf 1080963973643927606) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 7305586274501646270484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3211543) (lf 14362001432))) (node (node (node (lf 581639) (lf 1080962874132037660) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 1035945568885194828) (lf 16174686381) (lf 16174686381)) (node (lf 15772459235) (lf 747682203089240090) (lf 15772459235) (lf 15772459235)) (lf 3391829)) (node (node (lf 5436088337) (lf 136351522422836) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119897) (lf 666607517010395144) (lf 66524279119897) (lf 66524279119897)) (node (lf 131407411765419) (lf 7453250308979743342630) (lf 131407411765419) (lf 131407411765419)) (lf 125353654517784)) (node (node (lf 102265185853578) (lf 8486403088396713525292) (lf 102265185853578) (lf 102265185853578)) (node (lf 125907571875973) (lf 7305586270103599759372) (lf 125907571875973) (lf 125907571875973)) (lf 2023655) (lf 100064886947894)) (node (node (lf 819750800901554310) (lf 9150666024534118629430) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 882786895388737556) (lf 7449747535) (lf 7449747535)) (lf 3195173) (lf 102260219002904)))) (node (node (node (node (lf 286731) (lf 128649974677528) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 882786896194338836) (lf 6107603027) (lf 6107603027)) (lf 3326257)) (node (node (lf 1269899) (lf 125351037075484) (lf 1269899) (lf 1269899)) (node (lf 31339638464533) (lf 128649974726740) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892455) (lf 882790196339834906) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 74773770272776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175194287) (lf 828755796904312874) (lf 16175194287) (lf 16175194287)) (lf 11543863340)) (node (node (lf 12819095707) (lf 8412616116499787612212) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 909804095509102604) (lf 127008023044291) (lf 127008023044291)) (lf 3195139) (lf 9328869452))) (node (node (node (lf 1597579) (lf 1053968763756265496) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 1035937872303784008) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 891795194289324054) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244351)) (node (node (lf 647185) (lf 1053967664244621340) (lf 647185) (lf 647185)) (node (lf 31339772698647) (lf 9150621006130030886998) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108016365720846534) (lf 909835981346619424) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935)) (node (node (lf 84023517438318590189256710) (lf 15435874388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1556664) (lf 7453376393276635529224) (lf 1556664) (lf 1556664)) (node (lf 1974510) (lf 855785091249979448) (lf 1974510) (lf 1974510)) (lf 15435874315)) (node (node (lf 15235063971) (lf 900819986133090358) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 882782499758440460) (lf 57729796874249) (lf 57729796874249)) (lf 3260685) (lf 109955994845208))) (node (node (node (lf 10000343173) (lf 16643981340) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 8855473093253559795784) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 7453367393773962166294) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 5682227753418909384712) (lf 135802505322663) (lf 135802505322663)) (node (lf 108807751488355205487820872) (lf 828752498369429540) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3416479)) (node (node (lf 18143619751945) (lf 128658162139236) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 7010429357724455305228) (lf 15235375299) (lf 15235375299)) (node (lf 1728691) (lf 107759119499332) (lf 1728691) (lf 1728691)) (lf 819754097556504628)) (node (node (lf 810742502000967812) (lf 8855401025763917086774) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053955576127045770) (lf 6125012668180596998164) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3326231) (lf 16107044888))) (node (node (node (lf 1630343) (lf 963870381587218460) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 131948912263244) (lf 1466419) (lf 1466419)) (node (lf 15504007363) (lf 882790193923620890) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 11879456905) (lf 128655075131446) (lf 11879456905) (lf 11879456905)) (node (lf 16711622837) (lf 6124994647185017716744) (lf 16711622837) (lf 16711622837)) (node (lf 130857655943338) (lf 7231952430489609371686) (lf 130857655943338) (lf 130857655943338)) (lf 1105948)) (node (node (lf 18143888236557) (lf 1080958476085788716) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 6051225687487578062860) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781943) (lf 1080963975456096310)) (node (node (lf 8486322024707295297670) (lf 900822186095870010) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 81370840039444) (lf 6375989319) (lf 6375989319)) (lf 3227943) (lf 109956263641112)))) (node (node (node (node (lf 548899) (lf 1053959967663112216) (lf 548899) (lf 548899)) (node (lf 1351106279510409228) (lf 9150666026733141884986) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 891794097059708948) (lf 14430134467) (lf 14430134467)) (lf 3506485)) (node (node (lf 24740957921293) (lf 125351037141020) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387139475112755220) (lf 1117018059967332436) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 61029808365607) (lf 891802890870751264) (lf 61029808365607) (lf 61029808365607)) (lf 3424615)) (node (node (lf 46732801187861) (lf 136352864600136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432179320012783646) (lf 7453232278088559411208) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 16040943823) (lf 909820588586516522) (lf 16040943823) (lf 16040943823)) (lf 12483387450)) (node (node (lf 10625473221738958618640) (lf 1116991671688069172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489772093574) (lf 738667311682322444) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3318163) (lf 128652189450324))) (node (node (node (lf 7158066364012550996100) (lf 1117021358502264856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 963880277460566088) (lf 4228243499) (lf 4228243499)) (node (lf 16577650887) (lf 7453223278585886048278) (lf 16577650887) (lf 16577650887)) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 1080990361923141660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104730989123407855638) (lf 1117018059967332442) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108016365720617126) (lf 111056043720736) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859)) (node (node (lf 118209782145171) (lf 14362034262) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 909801897828368392) (lf 1597507) (lf 1597507)) (node (lf 1974448) (lf 909828286107435064) (lf 1974448) (lf 1974448)) (lf 16107044871)) (node (node (lf 12013887651) (lf 8486403093894271664182) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 909804096851623948) (lf 13490512009) (lf 13490512009)) (lf 3211535) (lf 136347495137304))) (node (node (node (lf 11074117765) (lf 963864884028997660) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 9150666034429723279432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1576312102153994270) (lf 891795194960723990) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490125)) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 5534689829625983565832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925227) (lf 882795693897973796) (lf 1925227) (lf 1925227)) (lf 9328361496)) (node (node (lf 10330428900450345598996) (lf 131956831289446) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 46734412161093) (lf 666609716033650700) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121147479) (lf 909835982688829510) (lf 8121147479) (lf 8121147479)) (lf 963869285632622644)) (node (node (lf 1026919682631049348) (lf 1080963973643976758) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388872717) (lf 7231817312605183361044) (lf 44535388872717) (lf 44535388872717)) (lf 3277083) (lf 1116987273641295896))) (node (node (node (lf 9740205138888510980100) (lf 102260621656092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 1053968763756265548) (lf 3959873587) (lf 3959873587)) (node (lf 1876069) (lf 84669374922778) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 1812111379) (lf 12482871354) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 7305586267904576503816) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129856929895) (lf 828753597209968678) (lf 62129856929895) (lf 62129856929895)) (lf 100064886702108)) (node (node (lf 1302559) (lf 1116987273641672748) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 6789095450437302304780) (lf 56629748359235) (lf 56629748359235)) (lf 8121032761) (lf 1053944576715079738)) (node (node (lf 90068884478223274941366282) (lf 8855337977568157040698) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 6789149498030877360148) (lf 16040714443) (lf 16040714443)) (lf 3162411) (lf 1053952271081603096)))) (node (node (node (node (lf 1204357) (lf 126450683035672) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1026930672914759752) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 81370840432660) (lf 186922681647172) (lf 186922681647172)) (lf 3277113)) (node (node (lf 81000834017446539126980612) (lf 136347495596060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101167217918116) (lf 1080992560946430036) (lf 101167217918116) (lf 101167217918116)) (node (lf 108203214782563847118798886) (lf 909818389160312864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342697)) (node (node (lf 98966046916740) (lf 15301640268) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 7231952413996934955016) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 7453340386469849055280) (lf 1974385) (lf 1974385)) (lf 1138764)) (node (node (lf 1297054836638023696) (lf 1116991671688134708) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 57729259987013) (lf 765688909446594572) (lf 57729259987013) (lf 57729259987013)) (lf 3211529) (lf 131950724382810))) (node (node (node (lf 2483101701) (lf 13422362652) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 1035937872303833160) (lf 7449600047) (lf 7449600047)) (node (lf 1108003719927611542) (lf 6789167513528898502678) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3342661)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 8855473108646722584676) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731273498697) (lf 6980091936) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 963870386419851398) (lf 131955757547606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (node (lf 811059) (lf 7453367415764194721854) (lf 811059) (lf 811059)) (lf 16644104312)) (node (node (lf 55528894341157) (lf 1080963973643862070) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 675621310113693716) (lf 58829979623499) (lf 58829979623499)) (lf 3326223) (lf 12482723864))) (node (node (node (lf 13221798021) (lf 1116987273641295900) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 128649974677580) (lf 11879702701) (lf 11879702701)) (node (lf 7181475939) (lf 909809594409762838) (lf 7181475939) (lf 7181475939)) (lf 3260753)) (node (node (lf 2214731785) (lf 12080332852) (lf 2214731785) (lf 2214731785)) (node (lf 1515577) (lf 6789068426640514777096) (lf 1515577) (lf 1515577)) (node (lf 1630363545429098538) (lf 909817290991157284) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 109960223064088)) (node (node (lf 85231410240267290920763402) (lf 136355548954736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150469) (lf 5682272791614206427148) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986667575) (lf 111057654497354) (lf 7986667575) (lf 7986667575)) (lf 1053941278180196404)) (node (node (lf 10847144907794593103878) (lf 9150611981338590085174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 747678904554356756) (lf 1695823) (lf 1695823)) (lf 3178785) (lf 1080962874132037656))) (node (node (node (lf 109960357789828) (lf 1116994970222805020) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 1117021358502264908) (lf 12148170899) (lf 12148170899)) (node (lf 1603336999258325028) (lf 7010501423015074758682) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162463)) (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 8781325793804024987656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13503521126143666798638) (lf 882796793409601574) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9328820252)) (node (node (lf 6375612447) (lf 9150638997438796218412) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 7453178237092054122508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2015470) (lf 109956800512011)) (node (node (lf 129205167038635) (lf 1026922976333430842) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 765693307493105684) (lf 62127843434569) (lf 62127843434569)) (lf 3309867) (lf 125351037075480))))))
set_option maxRecDepth 524288 in
private def p23618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2141078e229c433a9404381831d46060c043823b1c42342462182f7034e03e40b18e519ca207ea710c23b0306397474d8e211cd3399c6504e5d8306021c58d8af905ee39a407c8e5d02c5388611d8065010e31045b482f71b92083c71081f89d4f141c2c24ea59d4a32141588c289d4b021c0c18ea11d4733ac6738c3d173608c417b80f9041e058c0fc8e519ca2175a750c08704760ac46218af918822da407082f7034e083c2fb81fa9c03380474fc6830c653a6e11d80651d353a760c08ddb855e376a74dc18305ee372418d85ef0d7e18ba156ce9b187a0ab46794e9b85620aac62346538c6e194a2cac0190b2a17ca6e8c0ef1ba138d671a81fa9ad302446b44e4588aa02dc72286809d3303a41f280b69d2f16ec05b4e95809a01a46ef4d9580a23652731c04d1b2901ee0328e62804f009c010807a8107014c0414e93884e115a748c3bf12193a3e320859c9d1b37c432146958d6e1a520f0c1e1016d3a2e11a8dc88ca31b343284e898122090406943cb81260f2a743c061016e16d4365859d00ee001c6e64e8584d2034a701c0b71c0604ba1e7c093079d3a0e036824301a53a061d584029cff0ac46ed4e7d83f6004c0af4e7b8076027a73cce2d0bf539d61f08061067a39d273bc0611ceb0e941c0459381c20fbc24a85928b7302dc2dc8e2d00ed16fe2df80b69ce701840a4812e9ce338b432e4593874e01842c94e6f8b6a02da6e6cdcd03bd399673280b68d6f1b3c35b85429cdb168435f85e3033d39ae030803f00e539a617b83149ccf052406f822f1bb5383635685e50331376e0308e010d0617cc0ee8013000e376a700c0610b4a173470641e19c020782732c5bb0c631ab43184de59bca067a731c0f90302022417b82b102be395470285d49bd3006405b8de90b1d398634185fe8c7b1afc31e4e5f81f6373a325c6370c95397631986830bb1386670c80b69cb706ac0e74e598b6e02da6f5c2f7016e37ac0af4d6f816e10246b785b49c5f38bc0cb4df9835237e26dec0fb00d636f272bce2d0b59395607c812c83eb0bdc0fa4dbf80da36fa729c08903e9394635685fc9b1301a46c44e4f8cc618dc2d94e4d8136392e2ff86830b61392604680ed043e38922cdc59b0cc5165634185949c8f090c0f34e458d5a16ea721c0bd0192381a6dfc2431b7d19d636786749c8338142fd4e3f8b7a02da333c6cf0ccd38f613982929b1303bc70345f78bee362412b4e23834e388c6e44e3b84e60a426fec0eb1bf9370e05e80c31b85373e03581911b9d38e614e81ce9c6f07dc71ac0b71bd217e2719c6cb0bed38c635f85ee9c5f178c716c6bf0b4138a60328e288b1b02dc2da858d0bbe0672715c063016e380c09946218da21882704c5f91c120962714c03d00e516ae36685aa9c4f11f46eac5431baa1a22712c057014538560448065034e3854711c1f71c4317b470fc6cd0bf1380670085ee9c3b019470a4e1b82f205bc05b809d1c3316d436585a89bfb023402680a28b3702dc2cd85be8b2f17ac2f9858d0b2e16743248dfc8c8b16e405b4593816e16d42dc858d0b2616743228dfd9bfa01da70bc6bf0c8938560d381de9c270cf421683849c23256c0f989029c1f018c070814d016e16d42dc858d0b2616742e48e0d80e60014096425b84b602da705c09b04ae16ac704c6cd0c11381e027807a9bff37fc05b4e058d7e1722701c5c91c031afc2dc4dff8b76360c096425b8b7a096c306c5970c1937f600483808b8b1b2c2e24dfb80c600fc06f81491b8b01cc05b8dc50b3937e6127806d057e079a6fbc6ad0bad375e6eb85ea9beb06040964df38d9617aa6f0cde10b8937c636685d28c831b2c3204def8cb2100a6f6c0b71bd7174c6f4c6cd0b6d379e0cb85eb0d96177a6f2cdc50bbd059e04781669bc702dc2da8de18b1a177c0cc4ddf81d601ea6eec0fb0271172e2e586ad0be1376e09680731bb317146ebc6cb0b39170636685c09bab1b4435a41d78122075a6e9c5970be53746026807a8d431b3c3504dcf858204e26e6c5f3016e165c2de41d7849608120e8c1d10042075a6e5c3b91b7505ae047816a9b93069c0ee416b820605aa6e3c0b70c0e371636585b49b8701540514dc180da093c6dfc1a903cd36f60c881389b7701a403f4db9804600d40e74db7811e05aa6dac5090b0136ce0d981b50aa1184e36786129b6309e41504daf835a00da30dc6d10c3536b620784209b5704ac15b46b98d72150a2eec5dd0cd31b143344da98ac216026d3c5610af5189e33d86870c4d369633286738da219ca6d1c6650ce31b443384da186120c2c143820284c709ac13180d29b3f092c1004d9d881a107a6cdc01f00660daa6ccc309061a02440d5824b0405365e18e83089b2b01a4077807a9b270a6c07f811e9b230d1c6b64d8f81260fd41a383ce94f7363c25d84c714f5363e54084bd14f1363612c8d8b8bd6362636586068c571b2c3154d8780de0e4c2b683909b0b191c6c1c6ad0b95360613d829e8197031c0658036835b06b40d785509aff01bc1fa83909afb0a7408f4d7b8202106a6bcc06900f519fe365867e9aef03ec0904d7580d203bc03e4d73880635c63208d6f8d9619626b6c09307ea0f226b5c1cd038e00da6b4c24d04091a2e367868a9acf0efc2274d65895635826b1c54b0a8e12d4257825103cd35860d8824903dd) (q (ReplayFast.packedGroup 6 0x57c67e8d1f191a3444032822f010e069c654817901ca0c6c5d4820f02de07dc2fc85ff0d9a1a0c2db85b1016e026c01c803b008e01fc593431b9a3e32a464681791a22021c2f58b2707f6302c11780651a8a0c6c1068cd10bae05542da8d2c8637069c117806506350fee0bc8e2882bf0ab42f985bb07f6322458e8ceb1a122e84043818304760bdc0d380d703f617ec2ff86bf0d0617bc2ec8dc91a3a328c0b7815f1c42300410885b519910fee11883fb190a2dfc6438c73010a083c0d3860887f708c4043818307fa01941fd8b1b173a3284070803b02de38a47058bfd042633142d081551a1a16d614e805b01f604922d0ce2f00e50fee0328183010e08c403582f7034e38e40fd813d0bf617e42ff86bf0d9a1a0c2d085b70b62345407080b707f616d472643fb81c201940438e4d0076083c0b780771cf60fec65b4e4d976e0fbc6eec439176134561188b0b1c9a2b522dac20f1c410ff6043823119ce2c5c64f8b9b05ee03840b7803b041e0ff21bbc3ef016e37342da85b70d961b342ce858f00ee0ddc00c45d580d637722ddc2ad0b7632246758d09010e060c17b823b034e07ec2ff86830bb2328c0af8c0101f601ac734415f810e03dc0b6815e8b7717cc15685d5190e339c58d8087030601946508e2917fa03ec02a823100d604f42dd81551a1a345401f8d7d198916ee68c80e1033e08c42f286ad0b763a6468b4e2981c2388e0a7816d1c5e38a268ac0e10872345468c83ef016e16d4365859d00ee0e9468b46058d6618122eac5f3055a01ac2ea8e23160631cc6808bdb01f639a609c80bd1ccb0154052c08d014934060be80e1029e39b471445d5811208c40358b17190a327c070818305ee39445fc80fb027204f405e8d051a021b342fc85d49a0301842db80b707de10e46804e51829e05b42e9c5d3032d372603282ab1b91390e0708e288be70ab403585f3191233ac684808703060bdc11d81a703f617fc34185d90bd62e847288ca302de34fc07b8e431801394604380f301f6057c0b88c008be70ab411885f31ca2321c0438ca101ca17ac5ce816f1cbb397401c8051198a084c7054e439c8604e272ec065173a328464380e50b7939561f28d169ca308c404481a70bd6388c5bf8c73041e18260fb85f90d9a18246f24e4d81b6083c0b78e209c7303cc07d8d3f1c4b38940b7816d16a938965c7817117d5388e1188089034e0bdc0fd85f90d9a18b40c183169c43022417b81fb0bfe1a0c2d88d3f000a026a6f2c23101ca095a2fbc5f703ed377e107820d172934fe044818305ee39440af45f38462339c642808903060bdc64f80e50bd62e6c107816f03f217fc34185b10bb238922e9c0890bca178435686cd0bfa174c73e45eb809a01ac6ef43fd9c9a07e2156c2ad07fa33f468f8c8d1a22312c032822f010e06040d38ca901ca3a545d4820f02de07dc2fc85ff0d9a1a0c2db85b1016e026c01c804700ff34fc034807f076a350c1f18d4087fb0ff46448ceb1a12310c043818305ee08ec0d382b11d350ff61188e951bca01947108c8718822e7404381830562036c1fe8cc500a232842dec08700d201fc1dc83b71a2e344c68a83d7008e0f8c70d43fd81b601940d18213008a07742f985eb0d061b2c2de85b10c0e02dc04f825907fa345a710c2310112069c7108c2916d20bdc0fd85f90d9a18247114e25813600140af4e23841e036c12b4e21834e02241188187056238845bf820f03ee17e4366862d063138861588187034e022411882f71d3537961188ce7190a30f45cd808903060bdc07c820f03f217fc34185d902be317e0b78c9e8c5f060c03282b11ca90ab61568cfd1a3e3234593862f1895175e07085d68c5f06040438ca90292038411780650baf350c6a285c99bca3a6218dc1f70bf21b342db8e991a850ab63178c5f19d6339c58b8c85187a022417b80e1030603e418d82ad0b92057c64f814902da2fe42eb85f90d9a17840cf45d780aa022411881fb03f206840d2820b1c72330a2eac089011a07ec0fc81a50416389466145c98306038417b80890462174c2eb86cd0d5a17842fe81fb03f206840d2820b1986015c64f8149032e05b471c8bf8863703e40c180e100c20bdc04482310b92058c68284510266173474f831a88a31144732831a8b9301842ea86bf0b9239540a48c9e98bf019411d8e21056230a46218c41010e060c17b81a703f617e436685b718be3a6462e4e219c422c0c6448c29030e399c6394e218476021c0c18ea3030634246208e69163518be72e862f1c4233ac6738b17190a2e6c118808905ee060c10781f90bf21b342db8d0500c208c474c8d029c430ac47508c288c5f39747118e5d1c42021c0c1862f19d6339c5cd823105ee083c31981f88c5f060c0438065047618bc58e8d0918862e8417b81a701f2035c01d81fb0bf617e435f86cd0b2217242f785b7003204cc0f180b706fb0cdc1be8427091e0f7c752cd25073301bc1cc462f8476060c043862f1d470bdc0d38e9b83f618ce2fc86cd0c5a0c6a317cc411636038468c80f9047601940c18087063218bc31986bf0d0617242de813308a202da72eccfd1a3e32346888b2718962ea4032822f010e069c07081810076083c0fb85fb0bf21afc36685a10b6e182403b80b704b20ffc6a14e219d4a3884711cc8519122dfc64380650476) (ReplayFast.packedGroup 6 0x64409f8439195e32e40c2837682b73724683807f02b639346528d3f186203ec70d8c9901c206440358057011a04e409d82a905a20b242eb8dd30b4a01cc03c804119560d1465b8037074a06b42198cae9ca3109c24783989c9b386c6bf8c9882b7372470d8c9900ae038468381a700ca08b4044807f17d603dc721803d0b3a167c6f98e330b1617040ee8e1d03ee07ec23182a90aba082c17c815b023210441468d3f1862064409c8031039d056e0ad86871c8f32dc71cc3e5197138a6716807698370f9460d4e21867e0e4a208c1190822046a296c5a50c1a14b412e4e1b81c208b41068d7c9c2b069c032822d011238541068bf501ee390c01e859d0b3e37cc719858b0b82077470e81fb08c6046408d855d05f2104671d84110b32184270ac0e1034e08b46be81f717ea17ec7168e429b93341c0d380891b922e3c10780db0bed384e12980d307be38fc0c28b368b2b125419c85951c39383624a83e30d95382e24a8e0986720e02703cb8f041e17da6fdc5f10bfe0ba26facba51a7e2da26f2c3f901a537366528d3f1861372674a8b0a9b8708b470481f6835f073c0d784f09ac30fbc71f4d3f855e175c2e585ba9a5b17142dd45af813638342d74d07993e039403f8d61162e34fc07281791a5a33cc0aa8d031a0e367e73680789b2738b403c4d759cda01ca6b2c17902da3592696cd7517f2397c61e8d2d041a330c6bfc29d1afd341e1d78d069aff01540934d2d81ca05240448d7f1a5a01ca6bfc22d01ca095e2d2860d04ad35f60d2803f03ee39e40394d7582f205b40a78d65807a17aa6b0cc9f01ca3a5469fcb9b02de1b36107822d01121b34696c0070bed347e02281a51a3b026c72581f6868b0d141a185508da3061434345e980e637642dd42d78ad215fa0fcc1a5051e07dc0e085e90bf501fe03f82a903f20b5c36846d3809e35e2199c17105b90b5e16b81f900fe1b4c1998b9d1942321c0b78d15198a0aa468e8b1b0d5e0fec62085b517f934765ce8ca1190e05bc06d8087045e397268ac22f01b6011410986cc9a03167436ac62b06311b4e0fc822f05ae01fc15481a70da62dfc10786cf8d9e07da369c1a7045e1b3c0fd81f705ee083c5d442d783f201fc15482d70da3347c6448d09046e0bdc0d381fb0d9f17ec71881dc87fb05242dd42d79d2a07e403f83fd190e344458d8087030632841fd8bfd05521abc620805501c208bc03282d702aa343468c86d103ba068c3678cc48da3374c72a8e3e85af0aa43578c411a22038411786d103ba001c0d18073198a169416b860d04163792368c2a90d5e310468880e11ba637cc2d286071cd637943688cc487fb07e41178e9500fe0aa40d383fd164e323465486af07f6175c6258c0b0bda387c0fb820d19a21b4610582d68d9f03ec6be43fd834e08bc15485d70bda387c0fd81f705ee082c1068b0318e6320468086af17b630a416bc0fb00ae370c1fe811f02760a742b882d68c6718cc0fd42dd81ee1af216ac2d50a920b720fcc07f0552321467e8ce719d60bdc11b81830d9e2e6c107863303f11b3e6428cfd0306339c11b82f719d601fc1548e95162e038464f83150d9e18b45fc8e1f00aa07e410580a88b9303a42e446cf82f239422fbc22d0bed1b360428e0a8d9701946e641e180ca0782362c0d91c35164e11785928b2f019c2cb46bf82f637ea35ec2371a7d07d604481f48d77038c74046b987ca102235ac23104b91ace1f58e128d6305ec73946af82f6399a356c3e31ced1aa60428e7a8d4b08d470a407780c201da039c06100e501d6030807480f3018403c41dd80ca077204fc085013d07de04481f682c7021c0b1438180ce0e0204dc08501350f0e04583c286ff019c1bf438580ce0e121c1c06707050586043816083c701940f141df80ca077a099c063026504be031812e8263018c098412d80c604b21e0c08b07810f1604583c4813b021404e40a1810a02820fdc08903f50f1e04583c683f302240fc469f80d6381a34ec6c50d711a5e36286968d1b1b1434646018d9e18022c8c6bf0b211a6e35f869a8bd31afc2f445c38d7e170a343c6cb1cdd162e365858a8c9f1b2c35446398d96193a314c6390c51186631c86188ba318e42e8467b8d0e19ea336c6870cd9195e34386568d1f1acc35246558d66195231bc6b30d1d166636885988b1318dc2c446858c6e1ac2341c6370d3d1a0631b86848cc718dc331463f8c6e18fa31dc6830d5d187e341869c8c131ab434045ff8d5a187a2f2c6ad0bc9163e366858e8bf31b3431d45e78d9a179a2c4c6d50b1117ce36985888a871af42a145ef8d76150a2ccc6b50a8500662cc80188b23164400c458f8b1e00622c5c58b003117ae06f85a180c216822ecc2f7030608dc18a45d780ca3a2a2ddc0f900c637d22dbc06d1c8d16c60488d9e87fb016c6c943c981260f22054c08d01510f360368d6483cf01b40f3439781260f320f7c06d03dd07ae03681ea83d301b40f441ed80da07b2104c09104110806048820084070244101420581220812103c091040d0e4e0378392827301ac09c413f80d604fa0a0c06b0281020603480808147023405140a7811a029a09ec06b027904ee035813a80fb01a403e4165811e05920b4c08f02d10e560378394872301bc1cb431b80de0e42156c3471afd057e0288d74816f01b46b0407f855a))) (q (ReplayFast.packedGroup 6 0x381431745919bfa028c585805502da2b92111cc8504462c5c2c88b9b193e05e462f803b0bd517de17b85f68b2301fc1118b17190a327c58e8591007e39246614b1d81da05b47328bf89627048409380ff053d17de0bc85d28b930ce41bf41f9808607e2111c07f190a327c7318223173516ee09d8033063507e610881f8851f012414781188b1f00ec0b785ea8a5b0abc2dd435583be005c1c041c388ce13c208ec08700ca00e402a805700b201cc5fe8cc51a26167c07b81a3051e17042f3858f023a0d540e143ff82de06621bec17f192501fe03f8334835f0154051415b81f604e408f82a9051a37ec2eb407f80fe0ffc0ad8ceb191234245d08087194605e406c852d163a172401d81af1802397c1be8c42835f17240d7452d974233ac11a8c89194605bc06c84631992021c03280511b76349c1dc83b71a42349402383d707c61b12231c2111a3d104674b83fb8c12115a0d7c2df02e203dc01d80d7034e021c11a806500e616742cf8df31c66162c2e085d71c3a07dc0fd855d08c6084417c841082b70ffc03f852d02b606bc6438b7f034e083c04480e50bed06be0d783fb173a1f340a7814917fa397c62047cd807605bc2c8c1790bd50fee11781a707f600ec58943fb87f62d5472f8b690292386c5ca829d16d20fec5aa81491c3616445ca45bd875e2ed22c8c05b024d06be072822f00ca06bc5ce8b1b0b221f346208dcf003e16f23e6c14317fa013c2de46cd87ae02722c8c1af173a088e0b787a8835f06bc11181a702f2021c072822f00ca164456a820f03ee165670f8e071cb1164601c859102de03943664591834e05e404380e5045e36ec5dc83b7176a38345d84223834e05e404380e5045e01945898ad504462da416081911b9e04fc00f80f308722edc5d883ef0c8a164419c8dcb1759088e11781a71626050c5aa804f01f2021c0328dbb17720ee41db8bad0b2a2ec20d7c7cd0072069c04380e5167206bc1118ddf0f711f360d3808701ca08bc5898ad51672069c0278c95172a06be14e87cd0bee082c0d74c958376083411187b8962703940b78b12967338943d44b13841e34720adcc7302b63282352c6870b3a163403b452d990a341c67343ff80fe3a541ff8ceb1912342458e8ca30b9214b4693437d81f208d40d3806500e616742e28df30d0e162c097837d1c3917260a781491802397c621452d81be05e42e48c431cbe300401e8179010e14b22e4c0f9010e17240208d210d4a167403c83af1a551a9611a80650b8a37cc343812f1c3a0f7c1f18427091e358469245c9846a069c03280730b3a17146f986870b1604bc70e83df07c60cdc213848f1d4914b6071823500ca01cc2ce8ddd0d0d0ffe74a807f07fe339c58d8065045e03842968bfd1942345c72f8c41190e06040438b1302921a1c2ce80790b1b0ebc68d452d81c2321c65081791c450ffe3528e551d2a01fc72e83ff160632442968bdb1cbe30a40a48d93192914b606a822d029e14b472143ff8d4a397472a807f0b1a05e406a81a700ca2ce472f85c9029231741ff8d7f186d172659c8e1b0b92337266fc33f06d517260bc8065045a02242e48d7f19bd337670d8d7f19b92ce60bc80d5017a019411680891672384c0a7814917920b0409f8439084e304c1f183a50d0e16fc2ce864b19c1384e6c987a902da30726c9c0d5045a0ebc29580791b26169259cc3fb18311a9672a81a700ca3a5403f8e5d01ca1a945818c9116722f6c02a8e5f185205240bd8e131c292ce60d3822d029e390c70d859d190238cc02b8e388d4b397472a82df00fe1634352801f00aa015c6e78b39029e05245e443ff845a0224106803f03ee370c2fd8e1f1c5a39641ff80769c2b08b404481f71b8617ec70f8e2d1cb20ffc03c4ce180ee00241bf4b399c3638540b68bf48d4b2ce472f86a518c2052470d8d7f19c11a9672f80e5034e1a940a48c5d0a56384c6e14b3996720fec60e4b3982f203940d3822d01121a940a7814917920b040c8813f167210e4365849518251a9670986a49cbb056c6394d8d845e124c2918d8d03bd39566838c849bbb0f946944c1b885a04ca589c3e51a3116360ad8d0700fe163460d80eb166a03940bc81a700ca08b40448ddd1c7e39840fb820d1afe2c4a60dc07f1a0e056c2c68c1b01ca05e459a8055034e019411680891bba393671f8e611c7307dc709c20b0145381e6ee8b34983701546bc4b39983630622c6c0e502f201941168089167202f40758ae5166a05b4703814315f20b0409f8439165e2cdc1f7858c9c0f03940bc8065045a02240cbc1970bbe1a1c6eec3e5166d364e306825c9673069c1168d931bba0234072817900ca08b40448e1f1cc2396474a8ae502862be403581911c262cdc1f98b389b27069c1168d931bbb07dc106820b1d2a2c4c02b80a29b9306bc3e64d9381ca05e42fe85e51d2a2b940b681989ac30cfc1cc415b9a0e069c0448dc901c2056c7034cab80e601e401d8df5176a03ec1d28ddd02751a9607081a7045a1a940fb8dc30bf6130c6c942d187ca2eda0adcdc901c2341c0d3822d011201fc0ad82d117d60ddc6528cb71cbe30c40c08065045a022471c8e3f0c1a09742958cba86ef02240d382d117d601940a68c31032203ec09c813b055210e465c85d7195e06146e98d6085a3019407b803d028a054c6188ca50582) (q (ReplayFast.packedGroup 6 0x3bc6428bf901ee327c0a8814302da33cc61e86bd18be33f203dc07b015607e458d80e31a2d088e6eb81de83f302ac03d807f194203647318b9c83370d141b540ab80f602ac0adc0e301be32da055c07b00fe02ac5818e6316fe037464840ab80f601fc11180ab05560c4a055c2ab05a202ac056832d1c4a0ba46ca81f901b22e945ca815b0b8217840cd41f9971e32940fc8c9886fb0df406c80e717690df65c780dd196d0aae74a8b0b01ce2cd2111c07b00fe0aac11183139b120b4656a80d91615088e155822300f602bc05580ad00fe398c0d38b2705ee07ec2fe86090c620b4407d85d9055204f47498b368557088c0d3807b00fe0aac16e8e6305d203dc35e8ba901b232a2174cbeb01b22d5216ecb2705ba2b92168c1a7164e2be417b862f1c8207ea155ce251cc60706572816d161504763028214812b14342bf407b80f601fc11180950382321c08e8b9d007601cc15585a30bca32840bc81988557321c08e82d1173904761968d0d190e03b408e80a48383025403d8c87044601fc688823b038234341558313198a163c5fe805b06fa2e7401d82d100e616742cf85a31be616ac2ff81dd0136068410581cf051a0ba22c7c23b0556060c01e8d0100e50df611d82ab0626392466241c180f6088c04a807f190e34440c181c1173a163c65042d182de32820e0cd110476321c0c18e7f188207041684313834639ac6eb81dc85a332842f58d65007200fc5fe8cc5053a087c6e441c181da39246628ca1034600fc735816d0b3e2ff42f3805501f6028c08f820b051a0702147c279053d025603d807f012a2c6a0cbc69f17f9056e07b828e812b321c6c48bfd1cc62e740b887a880f7088c03f807b012a056c0cb8b7f18e60df401d8d74832f056c1968c8b0b2203b40468245032e16747358e491901065e11a808900ca37cc34385d707be0abc1898c2882b7056c0c281791971056e0ad8235011201941968197017a0b4401d803d176a2d546558bb70b3a0ffe1f2868685a308d4044806500e616743438e470b1e0b445da4197865a08d4122808900ca065c2ce8df30d0e175c1ef82a907fe064418985b5805604e21ffc235032e168c2f28df507fe16d20cbc07300f200ec2de8bb882b7091404680ed046a0194044815b0b3a1a1c1ef8313034e38cc0fb820b0b8a0cb42da81af032e2c720d7c0ed035d16d66188e9d19490c4e035819101a5056e73580ed048a01cc01c832d1c92023411a81a7011201945e4806b0322034c1ef8e4c812b01ec111807f012a323464a815b0b6a0c4c2ce45b596fe00ec039415b80f6025403f8223192a32345bf803b046a069c0ad8e7f00e607dc614859d042237cc64085d70556322c63985eb02e616d45ed4313846a069c6f98e330bae0c4c0fd4c9581da08d47248c811afa082c0534c898ad2160a04ac07b044601fc04a80ed173617dc5d4858f1951300601d83ab07ae01d45d6ce57013917de5cd85f68bf738942fd8b6902de30c259cc5a70d9f198c20445fb8bf616d45d2816f194917ee5ca816f19310cce5ca833317e917de11a81a706f30bdc0fd85fd0c620bdc18b40959736088c03d8235034e02540ad81fb05ee2ea401d80730b4617941ff8ca882b708d404480650bf6387c7168e311cb201cc03c8e1d07be010401d839b06f2123c5d68e211761025603f822300f6056c11a8095195235940d78c0a8ba738bc7354197807a05b42d0415b846a069c044806505ee07ec2fd8e1f1c9238b47188e591cd601cc03c8e1d07be01041cd8379091e33547108cd8812b082c10f8d7d19a101ee111807f00f60254581815b185216440cb45958a2e15fa2c8c37d18e5065e0c880ef00d2091411a81a700ca31cc34f8bdb032e1b3c0b985f716fd065e5ed8c73011a2dfc0b986f082b7056c5bf832d19160abc2ca415b846a069c6fe820b03ee17ec71885d7055e0cb46454095812a03bc0768ad516162cd40b78179046a02240328196812b0254585817902b62be40c8806b048a164456a816f180116460bc8235034e0224032808d0d9e034c2e9859082b70cb469f8b20812b08d40ad8b39012a118c6ca8c9902f2064403482451802326204ac0950d3e389262fcdcf186f007c6bc4b39846a0cb459c8463186d310e2338484986f36545e4cc371a7e333259cc16f1b992c765e4852d1805056e58e8e63171e05e40c88069048a2ce45d2815b18031b3c015819102720aa46f385d69743141c277415b83223894027815a9673397c59c4b1d9cc60cb46fa46cf846a022403280d307be378a2fbc069011202346fe80d30ba7082c1ef8e3680f7088c11a807f00f603bc0768b03164e2c2c56a8b9b05ee05bc2e9407b844608d403f807b191a2c0c6398e6316fe1b3c61485f702e61a7c5ed46cf8562398c5bf85958b2a08d40d382110d9d17de23185959b2a320203dc223046a01fc2ca8b1d00f62c9c2fb8b0a80f708d4231807b1b2a334203dc23508c6069c199807b17421a7c6ca8bf49743365461b4b1d812a08d40d3816f1c4a2c2c65482f703f617ec702862f0d3e30c22cac223046a16545cd8b1d164e2c2c17b85d2963b088c0d38e9517521af403d80f716d21a7c5aa459580fe088c11a81a7011201945cd8b1d164e0bdc2ca81fa963b08d40d38e63163a2ea25cdc18302f232a258ece2505ee1a7c0fd8b690bf6) (ReplayFast.packedGroup 6 0x2f440468091169205b45c347578e521d5c2c3870a8eaf0234048808f02ba02645b78b75041a2dca3aac5870e791d3e63687088dc70efc26e461185de0b7c36e86110ec21d3c3b382730526185c3368421081e1da236ec7570eaa1b7408b86e28eab044c08887548eaf1b5c37a81150dfd1846378871700560074177811f0c2118865de8b3f02de2efa308c5b505be0bbc062802d03ce325422182770122023c3ab82930c22188464f812b05621e6c0ae8bce993f2f0417b8bbc8eaf023c3ac875702ba04ac5de462184ee186c31082fd02ba1e6c64cc55f1b55325613b808f0dba1b94149815d0c222ef45e7862105620bf2649c40d084110be2af812b022610bc648cda308413236015801d024131060f983bf1a2231041588ce69917117c0f983bf09c131f62108c7b852631e630c866e96df0234048808f16de31ec1078c7c984b31e41588c24990f32141588bbd184605cc5af45b5818616d2642c08d011e319c5e7817316e132060f982ff09be1a3c3124c698c6e11ea5e8c08d0122023c5b98c6902e62f42199c3e9066531b60ae879c9743024c0488ba097cb131c39e4bd5811a023c5c4cbd519022f940b88b8897ab2f546364c6b811a023c6358b7702e62f4a5c0c17302da2e025eacbd502e62de2640c16d02de2d3a62fc249036207a2625cdd90259311e1218c30837324b448c8359121106de0db81b90aa130f6044822d1c7d30c60d481e881f303e458e4c0b81160fac3434bf98476062c3224bf5831e0c146db4beb87f20e425e4c24104322ede0d58200976b2e9c0218c089753132c2638a4e974b130426284bd149111fe22f847e97370f4c1e88b50838307041bf42d187f215fa15dc3e3074a0b441c142b5856a14ec15d434b869615fc250839280f7136403d4b95874a0e0a5c7c44b07812cd61df8b7e964f024412580d2964303d407c8b40963b018c7014b1780be00da0fbc22d034a08340fb4b0387e212441c046c581a203040f4802100f91af6293825c8d4b063408181408c3b0fd430e4695860a16c2319c44106d518be22e847c8bbb1174713412781fa36da091c127003e048a0bac5dd02e918761a3839286e711ec34686a2838b11ac0e2848686d30da401183728bff186414845fd8a9a122a2fdc27b061917de333868b08f614f420f43438a96121c242805f06860daa151c279054517ae33486228bcf119c27545e188d611a401b426184c23a12287c50f01a5175e129851c8b83099c19845bd83fe13b22c8c1ab0405163e18e85828b1b117c27044a7881e113a231c0650c92385c6e98645001e077a224c08b07da1a1a1bec33f07660c6a1bcc695093d0dde02c80a486670cf41d382e987020b467478076856f010407083ad00ed087e23684ea83833a3c03a4197832e2c2c06b8b8e832f037c06c8ad482d706340b5415b8a42124427e41298ad21602055c18d027101fe0c382b1025901ee10681a51b85012603f807b0156339c0248b1b194205540a781491a1a2ff46208e5f1a2208ec06f8c8702f2021c0328129173a00ec68b8d1907ca1a92094ce5f1a2208ec6438179010e019468b805501da346406f83e50d0e16742c68077007e331410f80a28093321c0778ca1009234340a58151032e3102024cd95198a03bc034808700ca36246e88bfd1af202045ce81430092007c0298c411b9e344c1db8d1108c6345c11d83d70d8902ae055815b015601fc09480e706fa398c59a412981562c2c74a837c815702ac03d81c1025231cc64881551916053c5ed81491852397c646817d01f6324c11a806501120f9471f8e971ba618242eb82a91d2604f2094c07f00f602ac0e08129056e0b440c882e885a304a415b82d1046a0194044833301f6397c09d8d37194a34d4213817f06f10cce15b82e985d205241968c4685d30cb465242b7846a05541bb412985a208d40d3806501122e6c174812901f60ccc6a18ca91a8a05541f28e3f1d2e374c730860903f60be42eb8e1d0552157415b813d0c3a109c21c84531a82112424c86b68667069c03281f906660aa409e843908c7118c1f283ef1aa9118e6ae83e31aad0ba6168819305d1104625084a70aa10ba65cd823500ca022417480fb027204ec15484270666350c6a2837987ca1042199c235034e0bdc31942e98bee32a40a48c4a85a3069c11a82e9065a0b42174c2e902a6053c65242e997d6055460142d197360de416842dd8c620c5a168cc0b029e32a20e0c0ab034e01ec03f82e916062c2c0e08179046a069c0328089166a0b4459382dd1642052c57c80fb032204ec59b842707ca39643438e971c3e177c30481fb08a605740ce42dd966a0b441968b2685a305e40d3806505a107065858ae5038205442c782dc85d301fc07780ab00f61b4c11a82e91b2a31cc5ed8c811cc62dfc0b9846285d3365411a81a705d23a54712833308c62fd464c815119990cce5aa8ba502a22e3a174cd9500d2374471282e9065a0cca2c7c32d16410d262b5857e85a30b4459b43339752118c66842e98d7a0ccc07b846316a902ae03d807f190a02ac58b8061193e055406f814f029233cc5fc8c3d1cbe33f468282e907ca340a189c34b06921542174cc9f02f207e400981a50556330c72485fa85a30f940fc42ab811208dc6f541f9811208dc17b8e34815701fc07786d300fe01ec6ca8cc3034a)))) (q (q (ReplayFast.packedGroup 6 0x337607286b48d67019c35943c187c20f02598c04316611e8608187a08157040c05546a981ae1aa266cc27b060d3356101824d048214d2669c1a903cd334608a8c92999b090c0f64cc9835207aa662c68700220dfa661c467090d32e66ec80748b2f09ec18442e985d2165a3a3c1a70e8d32462068c91197111fe1ae847e997310342184cb7905620141ae8810993f132464f4ac18992130c2668ac099570e945df4ca9922e13044884ca5861a08646cc4ca3921e327e2668952974b0d741ad890690b312ec26484c714a121565258ba51489214e429885906ba2152238c471006d0f0619d83d10781325627383ce8097012c1d4847906c532360818dce990f090c0f44c85846203a42958d6e98ff02046dd80c118fb008c18d479589361e52638c40f083d16be7298e611879036606c85ae87430e846a74c6d831210b40974c3f831204b25dfcbbf07560eb46ad4bc181be067a598c17301b20272014cc3f005201bc0348bc116522cc41d48b32978301a45e08b2b16592f061cf839d178131161d48b3096570e8c59545a18292168261fcc45075a0eac61f806f1ab531ae109809e988b30fc014806f177f2efc6a34c3f874e0e941d080291a9d30b60a48c5287f70fec323459b8b36101a014c39b005130963378619052d308e29c857897c703841178687163a167400280729797069c3654bab975612025e2c2351c392f0e0bd819e978301a459d4bbf875e3522014c02900360daa5bec5790b321b02595c39f16552dbe2328486896f08ec73f44b3896e15142594b01960231c40b88b8c960305cc0b68b7c95b3159c5b740f9830203e2567cacf15b62b340b78ad8959f2b3c568817116012b3e0b9816d159d0ba600b800705d12ef622e847a9743099c19a45658aca0bb42bd4b779cd616740ed86868b6b16d43174afb82962b5a579c14315e5054e0a981550292053c5e1415382a62f8c0a68bbe82a705140a98c2c8b97078c2e5813295cf2bec0a18ae696e705240a78bca96df01bc0368509096d2dae18e833096cb045471e8b5f8c2e19b46494af198f238f24f0c267039d225e0e485fd8bfa0a7a431c46509690b56036806b063e0b523edcd790042079a3d8c5a30c8e0e941bf800900e91e9e27384e9095d1e960a68dda8b2f165c0ef47a384120a0418447a1831a10e409d479b83461e5611e81de8cf3100c714865c809b013433c479380a6372a3c7c3f907251db61a083c88ed336cc0f341638896058a3a6c34f0aa11d1e11a81e28cf303ac03e461187ee138c1a783ce8a771a3c33c45398aaa155c2ac853b0a72161c3088701139d184664482d70e9a1c044398701063a26ac18887470c2219f23a6cc89063e275a3a3c701063a27844d5851102ba27946b389be8e8b1d143a387b1022a225a3a3c111022e202a3a2c7db10c6044c4cc473d80da07a401680d28e6b1424394c5670afd013e0278dba8e2f0d6c38ac45f08f51c1629c853b18f91c062b5831f0b051bee232848487b30f6432b869086e7117c1b984dc8def13dc23084dc8db70d941b380368d2701640544621962a33bc1d08cf08bff13bc2ff857b0ac217fe1b782250e7a161c3a0447d88be11f42dac5ff0d2513ce04680910392089a111c22300ed0dbe38b85b50dee13cc221836f0e8e1bcc046802b003a023c09087450db6044c095862086df13bc22185b50e2a1c041b7870903e602e4015801d0122111409086d700fa04ac5e08c3f02a62bc21b7c4430e0202e4049802f0056007404881c30e0a111437f81210dae1bec03e836f02560d6c5e28af502a6311238ac4ef0e5216d438a815d0056007409087688e2b1ca422180930122023c38a81f300921e7422280930122070c2da808d005e00741b7879b0f1e1b9409587668e1b15842c1470b8226324a279c6f70e1613bc3a6870d0b6a0314049808d012200b4047879501321db40f987a70f42057439a81ef08da1444279476d811a02440478b7302ba1e823b5c5671b691da6047808d0e6a321463582af16de2ef23b3c76716d60f445b2476787a60f546284765846a1a1a3a1c33d1bd11ca6062802d03cd1bde3b486f702ba1d0c049808d005e0074048808f0ece1d9404c8b7303e61db40e1876b06e22e82387c4f50b091c2e387870b0de207cc38f8093011a024404c8b9d077e1ca2385c70b0e1d1cd65bb8b5f055e2dc2385c093011a00bc00e8091011e161c39a870b0f4a1e643cf87930386057404c83710f462e861ae8b7a8e6b2e8439a4be186ba2f562a18bd18cda107a308c62902ba0bf2277c6110e8213bc38782250ea92eae31b8614844b0234048826704492de6138811105251d5e138829289df13bc38b474f87da140431d8e3e89df13bc3788715991a1d82277c5b50c221d04062802d03ce082c05c8093011a007404881f30eae0cb4136874f038613bc0e985050e2a0bdc5bc872b097a1cc25bccbab0422334a38ac20b005a00740e980c503ce0234047871516ea08446128c7e96eb2d7c5b882b116f11d3e3b687090e9e3234046808f190e2f525b7c17318451d5e0f986110e8200b41058093003a02443ab8b7516de074c0e187348eaf07cc1058be10e9e2e843ab8bd097c3024c00e8091005a074c0e1874e97a31bf40ae878e96eb02340478211041a2dd25c3c45f08f91d860488bd10ec205bc0b88be08ec3) (q (ReplayFast.packedGroup 6 0x3c3676e8ccd0a6112e625c8f0d058e15426e0c24f1b82079c0d9829e9e1b093c3b44f0b9b66093c16381e69e1301540544f0783922dba782c5111a8d3c0e21a876884af095c7354f01898e22b2757c46d1d5d2dc60b9816d16e13bfe12781e698df035c03b4b8b849a08225bdcb7b02e205b45c54b7b96f605cc6374bd997b22d4a5e7cbcf168d2f7e011807c97af2f5c0b78be697b32fa40b78bd8979f2f3c0b78bde9def3bdc77f4c7782e605c463b4eff92a6257c25d89589cdf254c73788e69dfb161c4a84ef79dee2544260894c9df7161c4784ef98b0e240a77bc4bd098e255a610c03f00e92f360a48bcc982f305c5e645a182f6168260bcc21085a305a77ac1b70b613bce01d807495f709dc17e415182a2054c57d8af29b8f08cc6e386bc9de300d4019828b06893bbe0a1814b16993bb6116825c8c7f18fc2d94eeb836209240f34ea982063aa2774c3f5068e0e62773c27905d6016c1504ee588c60e04771c011002e1b2a770c3f30a053b7e07d813c9dbb09440f64edb832204fa76cc1170ead3b5e13882e31a9d3b561f084049da70bac6d8428f85d60a3a6c4c05f1d3916e603085b898d7139c6c48c6a839f073c75185b080970f440254ed187d20cf41bf4c1b8312306a767c46709d93b3628384ec8c9b199c3264ecb81c201da764c5a300e93b1e0a28143161d3a6612681b70f4534462558e768d7b08cc35e47b182861ec2635c4e71a21036e06d8c6a96ef01945bb474f81161d3a6ffc0631bfd174e06f85d28d6b08c471f860d0d691ec60bd8e988d630eac02080748be317c42d18073000e077a0e0c1490f620e946c186b1002a00140e04ec580ba366c0904ec38ac215fc129870c9d83045c71e4ebf80ba0daa287c50d0a1d3af62c18ebb86460c84069425f8452089c12f82089d73151c2a4810c9d173a2c2464eb79be2167a75ac4a90aa13ace02e81249c1b15c47064b0783e60852579c153160e2bcc56f4eb18c321b242bc4eaf8a0a13b2682c56d1a093a760498e9c9d5b09041004eab80a636ea754c18d02751b3602386cc9d4b06ac1034ea384f60a82750c05f09093a761a080369d370e5c234834109153a6607a812e9d270bc45d04e8b86d611a4243434d869a0f2207cc42d01f12aa67268aa915253a162b78e7b0aa13a0608385509cff15c46824e7d84fa09fc01b4e7b85060a1401b4e7995fa10b4599471980521c6273bc25103d12f8e0328be281ff03fc080855083f3069c0fc4bab97560a4272ace550d1139ce17087d09cdf06fc46a4e6d867e0e52734c45f09b92b2625f8ac89ccf132c26389149cc71b0c2bc4e5d881e10345534e59881a24da729c35d1ca5395e18e870c9cab104c2cc4e5386b6289a4b5c40f12d539362078413151114ee29d8d669c8f098c19a444d89ba14ec22644718a56096a237c56d0aa211bc2384e439c9e100a720c6390b5116be11685ae9c4f1a2c3338b871c4e108271ccc79084538de13882e11a9d38d6348866d18e138ce74b8e2f8c12114a714c2710abe1a72713c10f03760a9226fc45f09bd37960df847c894f129c29d84dc9a3301bc6f24a83806a106a4e1c4231a321c52405c9c3101604ac5414e2386260e62710c35d18e234642404bd186ba2f4270ec2510ed1386e08a8c7a9c2b156c2068bd49c270bbc6d34e0d882e1542703c4dd1c0713d46a3478b80521e2a244c3670911353e08a8d4e9b430c746d04dfb89ea15fa6fac50d0a5d37260d58dc89bd711942444de98ad2163a69fcd3f089d379e32a866a9bc7103c6b34ddf804200d41b54ddd925e131448446df80521b7a3a8c0290ea1376e14383069a7f056469f4dd788c213dc26f4dd191ca133446c4289811e02441854287850e0a2401b4da186160c2404885491b41373606880c104d934fe69f858e902f0c7419747fb902e0efc3fd4dcb8622160a6e4c2410405368618e8da1061609342c04dc386820e5a6dacdb5098e13345234db59586132c5294dab848614c26d2c0330046047a6d1c30d0612092c101496b882625aa187c281061d362618e8d890b092f465e887149b330d6c38b8bd197a21a426c9c40f155310345544d8987ee0f2a6bfc35d1a0517de1ae85f69afb2d4c6bac42d16b131ee63d84249acb187c3244d419a821a426b0c1bb06a233aa6aec2710aba16626abc53f09b91df6014877c9aab09c414847af822a1eba6a7cc7b19a1351e2b0857e9a8b0b7c6d3405780ae02a26a1c27105c60a423a6c34d0e99350633684249a7f15246cb4d37864e15ac2c14d3586ba3672695c56d095d349e1868307031e0592692c5690aa134862b184b89a3f13144a64d1d85c623c2313c4c70992295217fc62705fd1636347858c9a37008c0ea4d198cda1a42688c3f7049a3442689c15d094d34461048035079d343636186130cce0a4c2a0c541084134262328563095d341e6bd85509a0b10642a84d03881e129c6d2841e9a031a7435184e099fb0b8c17387bc99d730942124ce78362092410445a181be168233cc0e30cf10d2e21b834a8557060c15541f9830607e2648c557192132561fb8c948f63038c3d846bd81d21af25fcc06517f133861f284568577038c15d415b87e2056a635c04518d52cae1d38b2a82c706140b14ba9897a2ea2366c0dd0d9910be206842e9803037460041f5846e07d235cc0e70d71) (ReplayFast.packedGroup 6 0x35e42b78b3f168605f45ad80230072014402984791bd63abc15f8b4f16a22d6c5ab83a91686039c03180ef01020edc5a983e306721e443218e170bf21ecc1b18b490dea1e9c1cb4eaf80a6014423c8b3f16863bbc3e44e8f83ce00c409e4e818a421022712c3e3007e0ebc3ad85a70cc6038c29484089b6f038c0aa8f189b6314845ad4ce199c22d5a6c6c39b075a0e4c19f8b509adf123c1248b4904862d2c1288b5d00c608ac61e863b0a021aae2918b5a871f2d7429380d107160e3a009c18700c60ac42e586451c5638c400981e28b97003400785ca871f0e3c3554d6596ba32861f98b5882fb05ec0be875d967e1d261668b4e857702242558b5300ce2d6c06a80c1017a02fc05c82bb159a2bb45ab8b4316960f8c295822d041a1d2412d42bb89562d4c5ad80d5007e0e9c03b82bb0b391afe2958b5685772d5c15d83e307ce2d4c2558b5c85772d0c5ab80d5017a00fc247808919422d4c15d84270d7e08dc11c8b4f16ba128c254875d1ac30b340a08d57820a3a0235fc0610d7e1a1c59f817902fa2d045a782cd0d4932865a180d500c202242558b5d04721d243434c738f522d5a610cb570f5203bc5668b57168631cc5a380bf19422d4c61081e899432d0c0778acd16ae03546ba81c0984303540778acd168600d40a4817b01820e4c1cc839b084e30845ac859d0cfe115a639c089046a1ea435f4c0f82922ff609c8b3e8ee7109c216877297b705fc5a14bcb849e00c40848bcb0aa239fc2b681ee979700c412784a303d12dfe32085c516fe0aa416682bf167e2d340a6813096ff0f3405b8b53091e0e0c1d38b5a96370f946b74b1789ae0822581c49316b52bce0638b4a95db01a407780d295b705f4118868690cb0e9c1c08e8f00f118c60be8089046e3a5c31885d9062a2d041798db68f67022411b86448f530f945ac479f868a2c5a3ccc06d1cd601cc5a280390352010401b834516a11e5e5a682c3167d1e461c08b03091e12545ae8b47004e39da3bcc2cd168d1d4e1ce8b5100a61d4a3bbc49516b51dd601f875a8ee7050459f476f87ce2d720d9c021006a06d40d983b7086e0c6c060807c8ec30fbc5ac475f83122d623aecd75167d1d6e07180768eb31d641c040e981d214ac20447599aca134a365c3b50105005e03285bf0d96194c00b83c68eab02245e54753873636ea3a5c0e502fe0812342c02f16b508162918493045e1a540448087001e2d245a08d8d03be0c14125820b0bea081434284d709f91a5611780650d9638fc12d81a1034e18ec1058b4909fa1a542d884d70602368a371c49304461b8a3a4c17f16b11d060c58b588e632d04395c18516b1088e001800f04451c8e04583e11d0d1c7e7758b488e371af45ad46cf98be2d2235ec6bd0746149c07483e30d9e183a355c23f07ce0c6c1c98427091e2d640c5850119c2182435547098a422d5a383c29f1b621c0e02d8120886f10dc21985508dff008405e8d788dfb10f42a846f99736303a37ac6f518320f545ab46f587ae0f445aa46f3829204c2378c3f91a2212ac01a83988ddb008c1c946eb80be0dc2374c3d10dca1364373c65b0ca20f0a372c3d11da91b8e11e8e868dc31eec3e281170f511b7673880748daf393c202469987e61afa319c01506fd0a363d98899022a21920a9c3a717b105460848db6828f054c579815115b6051c5764225874a0e7459640c781de0202062c4610dc500be0178754811f103c0898420805f023c0178225003a00b439581d3051d00be047802f0e8200ac00e8091023e1d6c14684bd1d5e1d72047cf1b005e00ac00e8121051a17ec279808f0e061d243ba8760811f00bc00e802b02420a342fd80b90126024404786d70df21bf438486f3077e07cc5fe8ca1029e35e458d408f8bf602340478761018e031431987970f221ddc3a58113013205745a046338bf61dcc1df88c4851b1d6437a87530ebe0efc06340c58e82024437286e1077e1bac78d80c4818f024c046808f1c4a1bb4639817316fd00be01786f0818b1b9c75784bd0dd100be062828d003a00ac092808d0dba1bb40178371018e2e6c38f40c7811a023c5f68bdd02de2d5a062c01d0e8215cc01780c50736131422386330df61cc2062c699091e0a34046808f003a00ac09286dd018e0314017802d0de21c6c0f48bcf092a2c0422083988ddb024c046808f1c4a2f6a34cc4770dda147c3a084d30d3237cc2bb828d011a023c00e802b024a1b7437f8761178a2f3c39180c5005a1dbc0f446ff8e0e1bfc3b7c6fb1ac22dba376c7410b0e1d0437682e70f3204543cf840f084219bc30c8e3d0eae1de478f876e97cb1a3c6ab47558eaa1d02395c5fb06de0894279872b17ca1d025f9c211041e2fca790c5490a9a12ba5ecc03b09aa31bc341c6830b4d2efe2098d5c8f3b0e9c5df47418e8215943ce85fe8e870fa43a1479d863a0a223bac77503e61e723b9c1f30eea0efc3b94b8582e22e12580cb0117b111e65a2847916a13c7e048808f064e0c3a746ce17070117ee048808f0bf51ace3598e8d02c50a2e01a8033051516f6233803303fe16f478ec1c307ee0f2278dc0910126070a6fec35d0e29086e10d8dfc9e3305fc0cf4f1781ea06240974f15835234426eacdd508f53c4e519858714693c4607186b090d3227c08a88689b8f03a46e3444d877e1132787c5071a8d))) (q (ReplayFast.packedGroup 6 0xdf45a94455968e08bc5a58013005608ac160823b169e00940698235169200c413285b085832d1c11e8b5d07ee2d545ac8235169208ec5a780b5016208ac07980310a2e082417983051682112c0b185db0d02115212bc3e5002632341608b41027e109c21c8b53074a095c5aa844b1da238bc32342579b9e00cc12b86ff865a2d2a379c3f709c7138c1e74257846608b412b8b5c8dcf004c09d41ed87ce2d5437a81ed09b20cec37345f582fe2c6a27ec493047a077c2fa86631e3d078e018801317fa0f9c05b848f00c61d7c0f18b4703622d245ad80890472148471f863b09fa1364378cd9116a9078e3af80b7034200b4009823d03c602240458b4916aa09040d583f5168a2bb45668b4303be05246f9859d1cd5078e11e806307ce02dc0d086451c62078c371c2af05622d34367c32d169d1ab603180650ef22cfa342c237169117e60c38063016e052434286d50b3a38b432085c50de604b4213800d002a17e45ae86f116a60f8c35687b3091e1b3a36ac0b70d33012c03a4685830e018c05b80030012001401f812d168a173c7028c470c96123c3568b5309562d742fcc3e7047e19121fdcb5307f612445ad43fb96a60ce41f1839b0702385c32e8db10d710c961cd8b5907ca096e0748b5a83db02dc5aa86f507c2100a0edc3f90026091c3428aec80ff0224106825a804f004c115823315da2d2a009c013004e2d5c025c3af16b5009e5ab87a9004e004e566801316a60edc192402796862d5c05b8027168e012c0438003001a2d040c6818f167e2d3c0a48cb900fd012e5a18b57016e012c0138b4702ee3a1c11d8b4f03da367a063c663080502de0738b428097123c0098b53016e2b340ed83b516b62d44063801316a636440254257992a2d22025cb57004e2d1c0328177019a2d5437a833b0806197432d86590c7a1944343804b078608d41178b4509ae2d245a581ab0432080a0edc01316a6033c05e8bdf072502de247801316a605dc06780b707f60e4c30e833f16aa2d4404580410b7102de0138b470476076c5a781ed04ae02da1fdc48f00262d4c0bb83b316a201042dc80c78116021c5aa8b411dd2063c6444013804e2d1c0098b3f03222d3c11d8b571686039c0638acd074a0f8c2fc82e8818f031c19241c1873a1722063cb5707c6004c59f818d1682021c0bb8027168e01945a180e703222d3c11d86451c2e031a009cd750025031e1cd83b916b6382c5a8401396ae2d0c07383e3004e2d1c0328177017a07045668013169e063c5a080870bf2031c3228e1707060e6c04040c78bf22d5c5ac83e3004e2d1c0bb822f1696031c1cd83fb0705031e5ab8b4307c6039c0e080c7159917e60138777168d004e5ab8b4307c6039c0138b4704761ddc0094325817a020212bcdd900f107b60c881b59686052459f4135847a1b8a098c1b7041103260728b42816f06440c78b4304ae2cfa013c027159a1c0434c4027804e2d0c06680b7036a05545ae8b4d058607b474784a91e0502de05b8b4301be01cc2d185e5168605dc0cf40b7804e033406480c3007e01045a28b51035207a40f3856f059604d43cf4027804e1a6405b8b5d017a2d6c0988b5309221bfc192413196b61a641548b43016e2d7459f817703661e445a580e50466148c2fc8eef0fb604c412e860d0b9917e65ae823316860aa40bb82bf169e337436a8606816f2cfc05e80cd016e07a40f385f91a22123c5a983250eb3167c566432596b635e43c8808100a2014c5a5839b16a211e419c8b570a560f8c3ac40b7817a00846bc802796862cfc56680df0292009c5ae85f903522d1401f80730b3a171405b8177031e3c64590812e804f2b340a480df02ee32840138c7d0006001401f8dff168a08cc11c80b716960c945a44c7d8292009c06f817718fa01cc0068c4a98fb06d4030817701be009c2f48dc5168208fc0c78b4e8fb7109c6be80cf017a1c3e1db8c7d00f91a6605e80cd0fb517e606681e916b634445a981e70552123c0bb80bd0bf22b341d38b5907de1a6459f842d07fa3614098469985862d0c5a680df00f2168c2f28db716ad17e65ad8d790f2601446f584790f9106d65ad8b4302aa2d3465084f5019a17e45a3859f167e0b0c0f381ed1d1e06d421c8d2a8bf308f40bb8b4301be1b8c1d78b568b3f05245a143fd885a0e0a013c2a9017a03340f38eeb03522d245a2808904721a640138acc863300445a48385091e317a05bcb5b016e1c3c5ae8acd01be2d3c0bb806106320aa46df8b45007e3b74775807309562d247168b530ec21eca18cc70f16ba2b3406f8177019e0c645a2803f00e616742cf85c50bf22d64379812d084e10b400a8b5309560df47748b5116aa012c5ab43198e1e2d745668f1516a63c9c5ac425787fa2d0205bc70f16ba2b345a78177019a2d2c11880b705520c6205bcacd169e08c406f8cd3168a00fc12b820b041a2d240d883cd016e080c5a9848f09ce0ccc5aa4e019dd602245a4431981be380418c4f2781be10b41f781c116ad3c9610c826c9e470aa40f343259b7e0c945e44f1f87be2d5c1d780e308111a665a1869916b13c6678c84ab1af93c6621380351d5e35f276ac1b11692109c01a823916ba2d642168b5309563abe1fc839890cb08e45ae822d16960aec6104141832205023d3c2cd057e2cfc5a6814d10c91e46077824303d2) (q (ReplayFast.packedGroup 6 0x94c5a780d102062d040838105091e104421e8b528253005c09b8b4b0482090c5a48b47050a17b4094848f178904a614285ed002e04dc5a58243168e09045a481a702521e545a94129802e04dc5a5824509ea0344019812907310a160818b41002e04dc5a58245169e09045a482f704862d1c0d380d1001200cc70f81fb09ae1364102c3cf16a904de00b80d1020e04140198031040a2d1c1428b5308a60e6409b81ea850b040c5a08017040a2d1c1278b4f04922d2417b813f0192021c0048285159a01841f882dd1d2d0a1600b80bf186d081609f801702062d04043800916b20fcc5818b4300ca032471f860d0eaa2d241258205169d098638d8b56826b04d45ad42058d5633720fcc20516b504fe0818730802f2d0c00b8b5d1942040c5a0817904c207e45aa801716ba00ac0128013027e034c06a8287168e01940438009006638fc31d850309ae0f3a130c01716ba0a1c5818b4683f3005c5ae802b004a004c09f80d301aa0a1c5a3806502062d04043800901e600c41f681f916a6126c5a181791d2e38fc3aa8df70c762d645a4816304c2140a0fcc01716ba00ac0128013027e034c06a8287168e01940818b41001200cc0fc8399091e2d6c384872b0e9d07e600b8b5d07da00ac0128013027e034c06a8287168e01940818b41010e00242138b59030a112c719401780560094009813f01a6035400b8b4f050e2d1c03281031682021c0838105001203cc01980310afa15445ac818509c62d541f58c0b08963a5c2df86071bee1824329816308b20bcc21381f904122d243aa848f0a3a147c131825d169507e626b846d078e3abc19e8b5282b70cb45a6413f850e2d1c256813f1692040c5a0815b16a60fd41fc8b5916aa2d740c2844b09b207e44a3415b850e2d1c256813f16920f7c03281031682021c004815b16ba0fdc5ac8b55030a112c722415b87be040c5a0800916b2126c0c28754827f040c5a0872b07be0a1c5a3806502062d0404380091d2e38fc2df8df70c76194c09f8b5d050a0fd45a98b570582135c0ad8b5a858300cc1cb428582062d04043800907be0a1c5a380651d2e37dc2df8653027e03cc0188b5503f20824179816316b107e65aa83df010e002403285bf0ca6135c2f381f908962d620fcc3df0066007c1e3833d06762d4c5a883b306d904fe1ef80f300620fe41fb8b5316b22d542258163067a0a1200bc287168e01940818b41010e041400480f300620c440c1813f095a0c246fb801707be0fe41fb85bf16a62d645aa86530896058c19e82f705a60f1a00bc13f095a040c5a0818306220a1c5a38087020e0414004803103f2123c2088b53087a2d2416084d709ce2d645aa83ef0896005a21ec183001200cc0d382f70eaa2f141f485ed16aa387c1e784d703f507e609f84ad02062d04043800903060a1c5a380650066041408384550b7e194c1848df7062203cc0188b5903f22d54225816305ee2d2416084e509ae15441e3833d16a610f475741f996820f3c03284d709ce07e45a4445596b20fbc1f58b5316aa0f1675786f30df90c2625681031682060c1438b4700ca021c0048c731d2d04fe256813e85a7135c1608b48827f2d740818b4103060a1c5a38065010e00246508e970c1204fc21381031682060c6708b58827f040c5a080870012060c1438b4700ca328471f863b1ba62d645818311050e2d1c0828103001200c40098ee109ae0b045a48747055204fa160c30904110a1e0818b41010e041c082800905820aa416982cd0aa22d3c0c1845516a6019c1e2830f08da2d741438ce707e22d242568e3f1d3e1762256c0b716ad11561608105020e0b4c2a88031094a07a2229c4a5095a1542142c3c704c30bcc58b4009850a2d74004851104c208ac1e2c03103d10a160048261045600c427a85db04c208ac01881e7001208e45a484e9047e2d3c27a828504c208ac01882cf095e07a2142c6f1001209841158031077a0f141428453169e0b3422a85db843e07a222ac03309563abc20c8bcb0219114e142800904c200cc11f823716ba2d2425584e51cfe3aba1e2c26104560b0601881e680130984115803103ce09840048b5d04722d24673823f064e2d3a056c3c502650026130822b01e600c400483f907ee2d5c5a98b5916aa02b40f782a905760b0459f842d18360f166c28ed0858300c4130822b015a07bc081810705a60b345a78e990d090aee1d2875315990a1e1428103059a0c22056c51b0013098405a80ad045600cc00f8025005600c400980d3050e08245a4822d046e2d2c5a78aed159a2d0c0f4848f094612ac15d8b5b16a62d146fc8dbf169a0aa474282cd0f4e05540858b3f001217a45a04287805608ac01282610066007c0188287058207a4187c4a31d690b0601982f304c208ac0798031020e042c59f83cf16822d54160848f09562d4c3598b58858307bc19387a3061d0986056822b01e600cc00f8025005600c40098b47047a08ec117823516ba2d3c5a58b4905822bb45a18acd08aa0bcc143830516820f141018ca504c22d1428e803f16b215f42298107167e0f3c0a48b551cd63adc0b14453891e02b42a8841116a62d6c199861116a90f165ac8b47046a2d2411e8b5d09ce2d5426b823b169e11541828b4105e60b045ab80b5016203cc22581630bb6194c34083c7078a114c19e8b9b084e) (ReplayFast.packedGroup 6 0x1d2c5a5824515d901960328b5b005e01a4004860b0c0e38c422481df0f362d540d08b45068e014401b41fb819209720fcc22f07c60e8c24a80e90cba385c718835483ef0fdc1238aec83d7002437341b580a236ea0c0c3e3073a38220b1c3e30ea6096a09fcb53168e08bc05b83df16b20aec5ed87771dc901fe5ae83f716aa2d6415d833d0116068403380b707be002400981d9035206c45a28b49045a08345ed807f1c7e19142d7852b1cc2385c0fb837f0702136c3b9842b085210b41bc8b3f05ea1d2203dcb4b0a5603241fc83f516ba2d540f481a903622d1403d8b48826f06240c5875c82672d641f280b7188e2d1401f813307f22d745ad83af0a4204d659c807682670424009873c821b037c15480610012004c6398630821705240aa8796821300240098b571686042c607815502122d32085cccd188e2d1401f8b4316ae018406a817d00e638b462f87a916921ecc610875c82130aa416182bf167e17e45a740af88ce122a015c24303ce00ac5a981e90672123c5ad8b57016e0f8c3d3402b8486079c1668b3f057e2d3416381e90ade123c03680091a220c4c5ae8b5b0f2232840178709159a00dc0a68b57007202dc1d786d50b4a169c30f866309a6101423b802b16a235b437a402b87660da200bc17f181500260578b530ec22d64018810d168e04cc1278f23021a2d1c099824f002e2cfc0c480af16a610b40158b410216042400480f30062306c2e7864b095a38ac044808b00222d245aa8385060a123c67381ef09d20b3c2a84133969e02bc5a980f3002e2cfc0998c1b0b9e192c702810d168e06242168063001212b471587b3063104ce0868b4702c62d2c06482a9002e2cfc0c4803103d635bc0f3410d802e2cfc09982b1021a2d3a099c0af16a604cc5ae849b002e2cfc0c4842d001203cc25685cb1c5504360868b4b002e2cfc157815a826704d40998b42826b00cc044808b169232545aa4133821a2d2c2568017167e06240578b53085a00240798b1d1c5604d4777412f89ce2e2a086c0c9002e2cfc0c480af16a610b400480f98eee118c7718384805704bc0868b5d002e2cfc04380af16a600240158013048e12b40998aed159a2d0c5ab814907c603e45ac4133821a2d7400b8b3f0302021c0578b5300c600241ef83f70b7e2d545ac8b570c960cf421682bb06fd04be5a580c9002e2cfc0c08009010e018c09985bf0d022d640578b53002e2cfc216818108ad043625680af16a604341308b4a821b005c59f810d168e1b8c097413585621b3a097c0af16a60fc400b8b3f03020024043810d168e126c0f0410d8062043409780c9190e2d2a097c10d026600c409b812e826702bc3b08b52825f02bc5a98017167e021c0c080f3001235d4715410d815e2d4c3b08017015e05640868251095a2cfc0c0808716a6018c00480f31d2e360c09f8c1b16b1043675c8f21095e152c08640af802e2cfc3af81b5168e005c59f80af05622d3c1578b4d0dfe005c59f8135159a31cc099848f001203cc01980c903f20fe45a181490be2360c097842706360e6c1118e8683f303246398017167e02bc1588b4f03f22d720dacc73026602bc1548017167e018c01884ab0b6e3bac0f38b5d16b62d2c5a4824f0a4603245a78187187a18347764135876e007c6dd413396ae2d6405b803302660e4c00b8b3f03120f9409a83b7159904d6019813307260e6c1cc8427002e2cfc00480f3026a04bc58e8d8300063b2209ac017036904ce05782a9002e2cfc00480f3003e00c406880c107be0fd41fc81ef16b22d545ab8b5d168e062404580b702662c7409a807d0eb104d61cd83b7026a2b32099cb57016e005c59f806307be2d640c4800907ea2d5404586870b3a02bc019842702560e541d983b716a21ac456640af802e2cfc031800901e600cc05783df07ea0fe45ac8b5516ae2d740c4808b016e16fc7158663084e04cc1ca839b07662d445ad85210dc904ce0578b59002e2cfc1ef818916ae02dc00483f516aa022c03185bf0cc60fe45ae80c1003e0e2403e8acd16b60ebc74040af96ae2d6405b8033015e0e4c247831b0832109c00b8b3f001203cc0c483e51c56021c2e58b41168e042422940af840a360c2d182b7159a02bc5a3813316960ecc094c12916a104ce0188133048607ea057c2b7159a08146c185a30b9a374c1cd8009050e0a145a580af02650ade10285cf0cc62d5c1928b4b0266076c3b74285873600241428076850f3b2c142c00703b9081600b8b3f0ebe005c59f80f3025a0edc3ac4133802e2cfc031800901e600cc1028243048a09045a38b4f1692061c0448133095a1912102c017167e002407980250056004c0698aed01aa2d5c5668b43029205ec0968dff1b06000c2d1869883f732845ae84ab03d1058e121813f80623c8a099ce051c6204cc7288746826f0aa40f54129856e2d6a081c2511ac9005e00480f30066040c08281071682021c00b813f02522d741238253049a09445a58b4f16922d1c06482f700ca04dc0fd8b5316b20f145aa816307d637b20fdc01702522d741288b4703f609345a481a700121ddc0ef41fb802e04a45ae8251168e01940818b4104a62d3c1268b4905ee069c1238b4b019204fc0688087001200cc2f68e311c3e19140fd83e909ae081209bc01702522d741288b47049a2d241238b4b0192))))) (q (q (q (ReplayFast.packedGroup 6 0x2d541fa8b2701a62d3c1268b5d00fe123c1c7822307360ab203fc06d168e2c0c397407b815a2d240488b5700ca2d4c0378051002601fc03d8393164e034c18d8b4f049a0e3a03dc07f16ae31cc0328b5300a201b45a380c907f20fd45ae8b550a4e022c0598395091e01ec34a8b4e8167109c028806d168e08bc0648027159a0184639806516a60fd45aa808b0b7e1a0422b8b58815b2d5c639806516a601440368b47045e009c56680c900c202243aa8c3d0c8a123c31d8e2d00fa2d4419f807f0c3a1e3c5aa8b5d09b2149c27f407f804e2b345ab8e2d00fa2d4403283b316a501f602083ab0eb501ee639805100da2d1c11780c90012004c0f082a9027d019603280b300f501960138acd00a203240368b47045e1ddc0328b5a80f701440368b47045e009c56680c900f6123c03e8b5a80f701440368b47004e2b345ad84950e5e164c5ac406d80da01441288b5d0d5608ac1248b49049e2d3c064810300f6181c776407b811203240138acd00c21d04343406d96ae01b402880c904aa009c566806100262d6c017852b075e034c1ef818b00f62d4c35e8b5d00fe0fdc0f78b5916aa0aa409b808b015a2cfc16686b5169d02b621680ad1da2001432585a70265062e0138acd16b60ebc028852b04aa062c5a984ab071214d448a418b891e0f7c0138acd075e014435e8b5d07ee2d5473a8e170cba03a2028cb4b00a22d6a0b1cb4f027f0ac45fe413584823c92099c3a50eb5032e6078b4280a3009c5668051091e04cc028802f0026124c24a8b5d16a602de1238d1880a301440358b3f004e2b342cf86d880fb1d84032405180a22d740178013016e2d1c03e8e8901a62d24256824501122f145a78e3119422fe45ac40b7827e01445ae802f00263a0c05b8b531e422d5c0138acd074e00bc0048163168a36fc0d4856f0f3e2d440c080410c96169c3ad40b787be00241c68b57016e00e406581e503c502de0138acd16ae0ebc29080b7026904fe0138acd027e04ce5a38243188e2d140b18b5302662d5a0c2cdb303d1058e0138acd1c4a2d5a09fc05116ba009c5668013047a01f47448b49095a2f146f9859d027e2d4c1f88064827f009c5668d8d004e2b3403b804116a20cfc1d9839280fb08f40138acd07be12b40328b5307ea2d5c5ac8b550a420ebc39184fd030a062c0d38b41169e2d241828bc903462d12032c3a705d101460178027159a004c1238b5701a602dc1ef83f907ee2d4c5aa8b591cea022c3248e171ba6146c199803f168a311c5a38bf9178a2d3c5a4851717920c141808ca4804f019424781a1004e01f45a5402796ae0684032848f00a22d4c0138b5d16b600bc034801307c60e8c295813f04a2034c1fb816316aa197419e8e8c834301940138b5d03422d1c25484a316b603bc5a58b570a5601445a983a307c6123c5a1801303662cfc074865d0cc2385c306838319ba109c6b08b4e836706845a38b5b01de2d2c5ab805116a60e8c1f180d500ca123c0338b4300d200240bd80e90cba196470b838103020e0c008833d16a21a1c5aa80531daa3a720d0c05116a606cc5ad406580a22d4c5ad8065168e06840d9c0ef169607e45ab41a180a22d4c5ad8065168e12540138b5d005e2d0c00981a1027e2d2c0fb8b5716aa0f8c1d1833d16b20e046b886b8827f2d1c0288b5b005e01a400981b301a604fc5ab41b396b601445a98495004e2d745a1824d04a62d245a78bc51b1633720d0c05116a62d6c0328b47092a01f435f8b4a80fb01445a9802716ba2d6c017801303ee2d5c5aa80b707c60e8c19e83811c2e19742018b9b00a635e2032c02716ba2d0c1288edd18be39dc618817d169200845a28d79011201445a9806716b603540778b4b16ae08b410683e308e101460138b5d00a201945a381b31ced01965ad802716ba076c5a58b570a5608bc03286610c1a07ea032c05116b6009c5ae81db16962d5c29580c907f22d0c03e839307361ae45ac405196b6009c5ae81db16962d5c29580c9005e01a4004848f09562d1c11780650c16183c718866303be06840d18b4500a200dc03ec33f068e2d445aa83a90dc901960138b5d03b62d2c5ad84ab168e08bc5ab852b03f5009e5ad802f00d20024013848f092612445a38b5318be2d245ab80b707ce148403e8b4500a206a46188037017e0cdc19f834700ca2d445aa839b0dd101f65ad802709222d4c2498b47091e01f405f81b303d101f65ad8027091e12445a98b570a420f9c05b8493168e317c5a48239005e004c032839b076a2d4420481ed0cc20fd43068e831696083412c406580fa1b14376402796ae009c5a98065040a0ee45a84205804e2d4c0328b4307f62d62032cb5b0d7a2bca013c4f5004e2d6c5ab852100ca2d2c102852f12ad08161fa8b5516ae03045ad838902be020c23c8b9b1bd6247a032c02707ea2d540458b4316b205fc5ab8b5b0a4202dc1ef80c109ea0954119853512ae1cdc1c4859b01062e6a013cb5b005e004c0328b47004e2d2c0778e82804f01945a381b316b22d6c2918255005e009c27a8b4307e605fc1028b4f049e079c3568b570a6a1cec6e3420587e63374280864f0c0d01965ad802f004e2d0c5ac817f040a2d3c12d8b4b0192148c0328cdc84b72d645a1817f07e62d6c017802700d2004c0778e89169212b43aa420587e62d6c0178b430026) (q (ReplayFast.packedGroup 6 0x2e2c258422587de0ff2070c3a3044901e60708078847b0ebc3ba41c187c607020fbc09303ed08e606b8ef2846b099c110422f807631ba111c5690129087e1718e72841b132c68f420580b636ba028c06b012206ac07d805b006e092c2d881910b220c042ea8051027504262a2854d0211079e22e84bd03cd07ee135853683f3158c684886316de094466941e783ce36720f6c26f0d6d07ae13b8c9883cf31a433541e5822e10920f1c511043d07861398294830b0b6416d824f0309077e64d8c3b02922c520eec3bf0a76137203fc31f00fd076e13b86b6808f011c1b0863f0139073e1ae81b984e62eaa0d9cebb191106c62b3851b0afd06a625e85b4830f1d9c627417d82fa061c48f41a186260c6a0c5c021006204820c3c1b902fa0d5c487417d974a06e20b1c28d02c6044c08b87dc82c72034088899a82b7045c675413f8a0e0d2209bc5670b0504b61f58b8e8253022c3a1410d86ba270a085c1ff0b7a349a084c3130729040e08184bb0986243a081c91109922532004c0091582040c26584c5157d040e5608ac708ee2b0456440f98062007c0e940cb869e0e5a036c06d0af1032628385808177099c29b40b586ba11ea059c465091102c6773828e815b07c417d406d80da155c2ac855305ae160418f89ca80db01b4284853880ff0bac197407d863e3222036c5550ab21c044ea406580ca044c08a886680cb2274088899c801f003c5d18b97041a2e7a028c4731c19012e11a87548057045c5788424804f09c46a7401381fa0592007c00f1a160844665400f8426083c663400d81ce0ffa004c8551752216452b400580120aa40258b4700a22cfc002800f001a36fc5a288650e3d003601380128013014459f8027159a2d0c0a48005001e0354004800d169608b4118802b16922d3c5a98b5b074e01e45fa859d1a5a2d02006c04b168e00140288b3f001e02ec05c8027159a00240848065169e01b45a4886504722d145ae8dbf035212a4163800c80db01945a7804b168e014459f8027159a2d0c0a4800f01aa00240d88bf5168217a401c803f168a37e410c81ce80cb2d5c0258b4700a22cfc013807d1599012e0028009047608d45a78b4900da014459f8065169a003c5ab8027159a2d0c0a480d50a5a360c2d1804b00f10196002823b169e08bc37f402b800a08c45a7822d169208cc5ae822f168e02d40588051167e003c06a80c10172009c566800909560f3415f82c7059e2d34711814d084e1e645bf859c802703c4007400598e60012006c0ad00562d42002c051167e009c566859f0009001e13d82a4800b004c0068007168e01fc0288b3f001e03540138acd00c23714002803f1bfe2d14154806480ff00240448087169201b65fa8b40800f009c5668051167e167c0288b3f001e035400385a30bca2f0c5a14007801e03540138acd00e6004c001800680270144036400780262d2c0288b3f001e03540608027159a018434386451b8a2f8c2ce8e31000e109c03c81df07360dec247839116a5004e0068051167e003c06a8027159a2d0c0bd87a502b500360288b3f001e03540138acd169e061c5a18149001a12dc5a3400d801a009c5668013007e2d14032c1a9001e02fc0f34013801a014459f8b4f030e009c5668061001e035403280090026032c6e24065801a014459f8b4f00ca2d1c158871280cb3804006c051167e2d3c0c3800f01aa02ec0138acd00120aa40328b4700fe0224045800d16922d540d880b316a236245a28b43029204b46ec8e6a816701fc00680030552014459f8187001e03540138acd16ae2d0c1d58149189601d203fc051167e061c00780d5004e2b3403086870b3a2d5c03f80b302522d2a059c051167e061c0138acd001e035415480bb0172002403f8b4b1c1e2d3415e82c5015a2d1401f804b0b7102b60d4879e80ff009c5668051167e0aa403ec5f9168501960288b3f169e061c00780d5004e2b3425b8051167e009c3ac405180ca01445a3406583d601fc154807d0c56003c0328b43004e2b3408482cd059605f45a780ad05e60c5411f8b5d086a0c3a056c027159a003c0328b4300fe0b345a7810d169204240f282651d5901fe03281eb001e009c5668051168e04242b6807e80a307ac028807d0c822d5c0f58427004e2b341d283e30eee0e0a03fc07d0c82003c0328b5703d6109c05f8027159a0424247876908762d4c6398b9480fb003c03281eb004e2b3403e8b47021215b421a8db30b6e003c5a1807d168e177c06a8027159a042c0be819e80fb16740078b4316ae07ac21380d5004e2b3421c8b5316b20e941f1817f00f201f40aa823b169a095c5a7406583d601445a58065168e07ac2138b59045e0fbc5ed807d801e035407c406583d6003c06a80b9004e2b340048013027215c416580650b3a1e640858b4280cb01945a98027159a2d2c009800902720b345a7823103d6109c00780d500c219045ad83a716b20fbc09b8cc480cb10e40f5400f801e01b403281ea80f70cfc18d4065801e0194036c75f167d0196032805188722d4a007cb5718e601945a9806f00a201b45a3822f004e2b340648009002602b45a4807b16a201041d5807d0b721674045800f1be62d540ee83f505522c9c0b1407b815a2d240488b5718e601945a9806f00a201b45a3822f004e2b34064806100260cfc03d86450116) (ReplayFast.packedGroup 6 0x1f4486835d05a602b42b289b8815b103c056813e834728f44f88a47081e0efc39a8701148a26d423082770aba1a743518e06827f1cd452640ad88ba09dc2ae8bd480fb27bc16989f48033040c00c8a1d13d2286439a813f081e287c5138a2108ba12f42aa807d1446150c2cc80ad0cda1b0427a8349135e15fc2a485691436324c2bc810f05be0b8c150898a827f09dc38089ae815b1a742cc86a30d12137c5c381f103e606ec11a896280fb289c5108555143e1174207813f135e09dc34e8623027e26bc13b85071d4e15fc1888545015a3b3200cc10303ba1cd448780191456290c51f845d097a220c01387f28033243c158807d146228d451784bd0aaa00641a489b104ee0bd422f83bf0d3a17bc351863709c2322c31781f112ca06ec11a4019803628c422f83bf0ef61e043bf84f50a1a078c73483cb06a60d7c35186a70d1a1a5c32b862f093a127c0d182ed0826105451480190366192c135837f05d20fbc1ed844d02ba3454694407d881e01f452a8a5105f213d429742f988be0efc73486a30e0226f413b855d0d3901f6160840f17a20d74526845d0aaa079c6ea8a3904ee01f44dc42b18562242217ac41305ae28a2158c13f06ba103c1588a51137a117413b855d059e3752158c13f0a0e0ac4160c4bd12210ac6207835d056226dc13b85591baa116c27583bd1afe057444342b186ba11742aa81e71baa09dc16b89b2849f117c1df840f06ba0ac469a8bd50cd60be42c641e3877e0dca0eec10313e227ac4f789f906ba078c4fa81dd06ba079c25e89ed0ad2093a0f1c9eb0a0e0b5c4f681e703bb1cd44f94103920e243416081e311ea040c22f82d3110205740ee8413088628a20eec1dd1ace13d433e8da9069218a41888afb13610bb634e82770e0226c2169c3bf06ba31c4335868f1c0639a2081c10312250b0608181e311ea28f45168a470582378c33e862905a613d46d4834906222bec4da42d39bc619f43148561081e077429f8dcb05f90b060ae888483c70c54789810303c6159c17682c11482294c15f824f877e0d7412742c18612040c1b481e305da0d7416982c1077e06c41e585291a950b4e1ae82d3077e1c541b9852507b10b4e2c38a54849f37ec1b941e380120bb41ae81e31482294c52b8a4f077e079c1b98a3b09ea0b5a081c103049e1c340c78166849f053418a8f1300120bb40f1835d1482293c71a8bbc83c70db41ae82d31c6a0c22081c103034a078c48389090206093c17a840b066624541ae841f0cd618dc1698910806300c454142f593e20d544f5424f829a0c54789810300120da4176835d034a0c6417a8a40834b151c2ca834c82070c3c081846d03c636441bc4103861e15840818a1d13d228646d382ef0fde093c4c5410392120d841ae8103034a2902081c30f06c20d74081834f147d040e081836106aa0d741b48c8f02ba31c4335863705a6221a1aac35d13de0d544fb4361861e27c4199ca3d0ac20cca187c30f0ace11b428881e30b02364425c430f862a3c4c004836905da0d74647830f07060e041b0438393ee0574444431986320c221c0c15d0b0e222a1bcc5610aa214446908f0b1b5106965278c710cd618dc0d28bbc86db161c528436186ba0d564f98e3505a50d3e16986910cda110c6ce8a368667384c4c787f5049f045412743258a2e351a18cc35d05e90c56513858714490c3e52083098b0e290a181c58714650bd66a88d4d0896323a176ca4b0b0e292216aca351ca6292a0fac5190b0106960818914829b1444394414b860a059a022c0450422069404d8e4b03e901be07d813a80d7355c09d406995fa055461a4029829a052c5874027822602d200dc01b05be0b546d3873f0e220b9436c40258132085a00dc719004a006c39f85870e71009601287250e4e2b64396806900de0eec1a887211b3a19ac38e852f0d1e13d428380c50e650096220801b0e7e161c014878d0e6a37a464482d70f121e1c3b8831f0a0e1df42aa86df081e1d8c3c5827708c21664332808f0ddd006e2228027004a006c090806a804f00a417682ef088611143c2877d0ec61d4401386de85e709ec14642e987c60dfa16ec17f033101ae0358069028e1b7a16cc35d03cd0b4e22e84bb08f50b3e48b8953097e2562070c0e116760e846ad42cb8a9a15242a784b51c3a3c82070ccab01c22cca163cedb0e190b161e986a882e30b140b8816f17d90b16002816d17210b0e6568c8f02da3042160cdb5158a189c56542bf857e399c6518950857f257c64f8916857b264c2c3899083cb079408b8240813f027c20342bb87e20e0a15bcac3156a2a546f18a7285630efc6bf418387c20f4c201809f9c9e027a0b0c1830bb20bdc3168df102c10abe3b3818716d20f5c62e42959cf22cf203bc077045e00f4002428f810e1b4200bc3e101ce005c6f74151831e0c0c0a8428d863a0c1a143c17f031230d2142c0650f6a045c3ef426181322db212ecbf30009096e01e80df029e01ca128c0df01ae2e320e2c251038a1b6a05ac35d1a8202d212cc41302ba077212bcd9d0c9a0ec2127c24f0af5094e7588e3c84a312142f081cb0919093e16f824d95e236b2125c24b10d2044c088899e8497204c3db81170fc109265f78ec71869090e11d823719c9090663c8294828315242a78130820b04140a041b78a9a15242a781b719ce))) (q (ReplayFast.packedGroup 6 0x151449f8c9302561994648861b03d50a76024892507da044c1f3811d039202a44698441013224fc002812b02420a7407d8b6283d704ac2c78583062207ac15a8495142107661b381cd0919040602581950aea15dc1f38049023a1c042328f0701660b2c05481d9153e25f453e8567022602642a88005020204820ecc0b31e0e0b2c0ab81c7015211942b383850aa2102c169837507160e1c6bd81d914c225bc5018a9105fe2a1a0ecc113000a1084332861b0ce2076404c8973025610c20cac0490f9d055e23285670aa211041a2404b809204742bb84170ae63bdc24787cf12660fcc0f2844112a224fc2b38113192604ac217866b0cca19bc64883ef0d1e186c2e887290b06055c27a831102fe065426f804b05690fce1f988b0859700bc16540b3839a02ca20bc04912b50b2e165838706110f9e02483e7080b161c47243f5909a130442443bb8776130478043f3898e21321f3c58707ce012408e870107ea0fb468e83f303c90fd63808049023a2274202887287cf161c3808cfd023a01241f383f5113a10163da8ed7088222821fac04912661c0408e804919fa0f9c1f9c2851db2185c3368c931b5a0fa62208aa687cf271c43984410ace163c4e7840713550eee45b84bd11610e2608b8c928707397420f43559912175c16b431384e226aa160c5590aaa276a024c0bb0091029e2308c80809304741608df50e021cd4786853704aa14bc27a8441005e07ec1aa838904c60c5405383e919b20c9c1e58545090e12140dd829d06a2012418983f51086246449888f912560f9c49443138cd6199433983131076230446288cb11a225ac1c143138d1e181410b821506260eec23083f309b90eee1dd884a87e707cc1df88f6862723f4583894680930c4c0b58049113229745008a9912da2a341edc09902ba2cd2024c3db082e31c433586050092216c0ae89608093085c10a83f3080a026402481f310f50c4e0c98159082e0c4c4e2441787b631c4681866b0c0a101446283bf12f5101610b83f3077e026445a43f393f62c1c53b43db903e2294536815b12e90eee04c8922871b2f3c5b88b8518cd0bce23083bf07190b0639a83db07d20bcc01785370a5e09ac27a81b305820eec48f43e999aa06ac09f43db9bea0e26380857305e20d56017853704d60c5419742f986460be2181c55506050c4e52e8a01151a25b46208a9884fb153413e827f05ea1212093c151031e049c15042fb99fa235c17287ba857b0a7c15080f90e050776284876b064614d419682631b820e2209fc27d06a9047608e83e905f6047405d883f057a241c48985590626118446180991bba24340ee840f071a23d46d083db02b204fa1c6c27707190c4e17d811d120e20fc05d89670132377451f83db027e05640ae8da113e50bee05d82fa8607155c2ac89cc82b702640ad42fb898a04746ee88cf109224844aa8357013225141df8c711bce0f72176c11718f50af638088ea83b3159c5348a6f0256104c21883750b06218c18881d90569079638088f083431e745958c451651047620284650e6a04747838dd10342242420284650e6a04747838dd103421c0420b41a1899a24cc24381bb090a0d4438088f104e20794426411d8e6a0474181811d0e6a1334499411d8b0e047439a891482b7044c002411d82b6101439a84cd08ca1c0401782bd0376071c47885670362047414c855105a60684189841905d9047646985830b1e0c4448183f3066a09dc17d8255023a189215ecb6f0809056e39a815b080a1c042b982bd082f11942c389bb11120b8c138811718f60d44242415b8e6a056c6e844159de20daa1fdc1230009056e2028735099a15dc5b781bb082a056c1fd87b4882b0d5c49244079d82045c5af44058e6a15cc15f43ff9e3a3b3a1fec0ff02410fee173811519d50d166f582a5068a35ea1facc711b3a24da1f9ce1111a50fc66128cd087db24bc260893287d30fa42b98ca912290fa626684c512ad0f9e2308258866700bc17a8333090907a60f48e771b550f6e3e084c50f950cae2b5832b0b050f663338d9c877723fc4a68847129e250c4968461077e057425342c1897a0b04490890112aa25141dd892e83a700d401181d2858312f449d420d841a0b04106890e879b141429743c586a236721ddc557049d0e262858389096503f607e8168876303ec16d4241881a045c12084208693105c1a443a181fa04821ccc5130a2a034a1c7c03f0b410bfe13b81f305fd0e360f98d0085ff0efc209815d05fe113a1c2c5670b1d0e0e0ae8d6687030c7c1b7831486f3033c1b9c51d0b090db618f82f086c324542c38916869f0a2c0d0401980320c74386834e86bf078c3d7435583160a921a9c26b06a5088e0b2801301f2001a0d9c22303650d4e1878584869f00646f48446840b03b4053401b803608120e2c01b03890d2600d846e8367006c0d9433380361782193c01b1d790c6600d8dda862b006c75d430f8036143a184c01b1cf90bf600d8e7a85f3006c72342f580361b6a131c01b04c50bb600d8d6a81a7006c0694037803600da169c01b1ac50ac6283857e846b0c9c64441e3822e044c3ec41dd9d22244a0d1c5f71cc505d60d58ecc819315242a6827d019216c4766413f811e044c0ba41038a0e14ba056c15d011e17ac57d407d8b0e245200cc907121200640818f0f0346) (q (ReplayFast.packedGroup 6 0x1f5a199c0cd019e0c8c1b9424580920c0c2bc86c30cce19d42c38245056610a441183bf10090ace1ad82b3011e22e41df889285672a7c1df8a6083870a8416f82a5039a071c02782b10a322edc1ff81c300660ef43a6813d02d20ccc2be805719920d841b888070f6e1fb43f2882505661f5a1b8c15b109d0d8618185790d86199c33a8587048b091440888230fd6344c3da424586b60914543808f114109162098245089e0574426435b954e2a4438588a885633b3c2d8858482eb0ac4124854502e9093e2af824e86b3165c1bc801284b3008c0c58258814f09dc0ae80a686ab364c21142d59d8614720aac15505a906160c28ac4824f2a742308126869b13c42758519176d0d261ff834103850d0e454889d1126388445842038316080a18ccb7b17ae0012186c7e50fda09dc183c7e5100e20cc40d88130aba11742068be085df2dcc57342eb800a2b440a28b6085b70dd455542c395962a044f38ab3130222f455e82ff142d0afe04c8b8283af35a40eb858083eb08042d881f4831f059c0c7858285670264159413382862bd201fc03f02650ace0ae8b74854f0ffc2d882010a32161214cc25d17e1096623a8d068493141c15885330a8a3ab47664245940606cc21042039b46004c0f2c0cd040607920f3ca55144e0efc52141e5860e063c18640d181a207ba0d9c87d1406044c3f54147828e20e20d7c24908b62baa0c3cbeb0a5d057e0af8536830b283c0f9897882ab055454b835706b629d20aac35906b6298a0a3c9e702562aca09fc13f0b0e051c54d8a87138e2a545018a9108ba18bc13b8e54828f3974210866b0cda18dc3638c23028e0b944ee4147890218bc1ae8a78827f161c09cccb7103220c440881e71055049e44f8a93140a298c12c8a88805300a45928ca702923122034c5490b29013e1b88069009a0e1c0da804f1b763aac04082eb05de001c152801f017a03bc2a785490a9a04e419882291dea10fc6c884f1091614dc00c82bf069902c6629839d18b5029e27b80a680d304fc1b880691da602c42b8827903ca0d2c20c843f05b60612034c13f066a01a41b8826704d6114c0d94069827e0dc42218069024e072415f836900320d0c18c8439005210ea093c13f066a049c09f82a104fe0dc42218299048a09b405e8139028e10ea093c06908a604fc1b8829b00b6373415e82c31d8a310c1aa4069827e0cd40d7813f054e36041b8844304ca39941a48127030e04fc15f836902fa34cc656806902aa2cb20d7c13f066a04fc14f854d0a920a9c6c08371088606bc1a48245024e09b405e85d5085617f415f82b2869304fc19742db84f20ff41a582da86870da41f942cb8b0e234a0adc93511aa056c49342b382fa118c034413f827e0cb414ccc8906e10a2665e83a519690926124814f179904fe1b882ef066214dc09f8dcf1b3610e40708360827f0b2c29b8371027e0a640e6838b038e0acc1a4856906aa0a241a1843e8693119c1a18d24859704fc1b883690532006407082cb086d0a163e482850fa10b0e0e382b388ca34141a4803682a31bd437c8c0c827f04fc0a882a50a9a121a0a8c13f1d8a123209fc2ef0a6e0afc09f82a504fe0da41988dcf02a205f45968cd718a632b4161838e827f04fc1778537057e0bac1b482df066210bc72f817d165a348c6298cff195a052435787c90fa20acc142434d801e0d32231ccad185a2cb222dcec715f90d9e1b387d088b3161c4ab443d887a2c5222bc2af112a27f44b48a7108ab07cc0ae8c2688a717ec1b7444d8b0e012a224cd3b1a660f5c5d3443d99e20e9467a443b88161f421a6c34d0f7110be2db8eff066110ae02e83fc823b04744688461119d047646a88c9118222fc463830302390d3646688d110760d344634069995a323c5d787cd165900a60148068815b20d445c89e5153e284c0568ab88853161c41a441b901e20a44108e211005105e2c3895a804700cc01181208817161c3e743f58b0e26fa1f9c0e100310f9e10c8dc8834300f401d800481c30684070438b85d617ec277431986320e2c1d783a9163d0e2e59283ab1a650e1e02781b5054d0e065f58d4686eb04ac4ef43719c26111a1b3c8f3025625021b2cedb0b050d7e49383bf12950d36089835b1a821c5a1a5c29f0542016c6bb42db894a0b6a1a2ce1312b90c6669d8b23075a34c20c3c8970392061c153425786ae095a113c113016b12ec22e80b4812322c40ae8ab4811b0244046822683db15e4361845f03da389a169c1c909e6225c14f836506ce0c22168c45f1ba90a163e281a30f850196142806510210b3e0f1835f10c10b2e144834a856b0c741c0420d841a0b3a0ecc3e503b10676073819c853b0b845bc414b831e052a144c56905a10416164810483d701846e2412980ce04a20f2c2790e0d03960728ada801b05fc00641d982fe115a0cec17f033906561448318830f0174589415780ba0dc208ec40d04ee2df2083ca850256203a080c329026d02ce46984c1119d01262c380488153071c09f404b91e20b943e7404980960f9c024811d0e0204043da887311720fd42328f0701660b2c2b381b1112602a41c2885d02ae154443e8ea5038e0b4c0f988a9069a0e2c1c383bf1142106c5ce8d170256041c1d983d7030d040602481e5009606542bb8101023a0f9c02483ed0226076414e84870882) (ReplayFast.packedGroup 6 0x271c4c28873013f045c29c85790d86184c333809e8193161c49980970b0e23942c3884d0ab201fc7588ed8814f161c05340b3822e38e476c40ad92663b6442640a9812e0bea053cd1d11c9027e3ab82930a82271a04cc0dd013d025e2b9800680ff330c024405b94c602644b8402593fa0efc505402383ea081a003c07f004a008c13d828d063a016c00382190661001e02d8023063a1704011800700b609ec14681fd03fe0c746cb801302020d6202dc02304f6365c04b80a700b60e82053c02304f60a3404b80a71b920c74753802304f60a3404b80a71b923654751825505be0c7409b8d970d4a07c409a80bd0446310c02b81bb06a202a4427815b0fa102a605480b3042a180c334858707060fb2054c1af1846161c361881907b22042053cb6b0045025e011827b012e001a051c84f124e026446a4097863a365c00980cd017a0cc42c2826d0a0e080a04aca75156e0efc56240918a32145c069406982060122011c023004b1104027402380461cd4011814d00d22414012895d11e6250449a894b049e249a012c0230ace063c012814d03620f2c7838069158a22cc55b8a7502ba0efc1b2882d05b630a2012c023009e0dbc0ee80230ace00940eb8365031e01a446a895d120a213c1b38455129501a6011856700d202442c08311004a01242c38539009602b44998951014e07b2048c02500d2008c27a8049026e0c442268c230d86161c34586670cea1a8405680910e2a39a41598cb68123283404882b680d3008c09b84650362159c05484851dfe0df44314025829a008e01180bb0049009e498894f1246255416c893c804b01a4013802512ba25644798905128224d4427846104ee10342cc86650e161f42013cefb004601a420b80490606013c06480971dfa117c04a80a31092248401387ca8147028c2068587127d028e13b82d101460d7417287c2812f025c47f40c9882e012416982df1df2025405380a308b1029e2078e58814711840ed86c3184502562c3893280d301a4051810312a60c3404a895e814701a408180a3014e161c49240a78b0e24cc49f82d912ad028e0818efc812f23e448088fb05b223da034c0230392330a012c02513a2156c4f140258aba157c557402380d2028c0348023004a032477b827f02d209bc09e80a7027e0c1c04ac92712b224d4113884e80d3008c1b780250a9201a404b809501e60be42c140f385be012418182850af2047436186670d4203cc07c81a3123a023c42040f99262049c48c40f3925a250c0478846812f03e4034c30306de008c012854901923bdc03480970b060c841918105066a2bb4014840a812f3bdc16f8587124a24cc0d18950804b0dbc011827d009d008e01180970579008e01280fd06de025c14f81c71dbe008c079810703f614dc6fa83150326098a083c0a301f3113412240f388ce0ac41a68c9507fd029e079882c812f025c0128edf05be043c0538f0901fa008c0c58157049209641cb8553014601242bc86c30cce1a8408e80f9192624b448c8107024f23e4645892a81f324dc422893d12360f6c47d40a7804a025c77b8edf1e12029c1818025012e3bdc16f810f18461b0c33382850b0e0d6c6d6893281e722cc55b8a0f05b604e2053c367124e2354130884e812f009476f838b014e03cc0fd80fd0a6e37d404b832d032503ce16f82450145029e0c58023054d028e46a894b12ba213c4a088f3120a0bfc49340258bfe009204bc30f04c614c2012c2a1054a029c04b802501f205a409e81d300ae05d43758ea5072e25741b38456804b025c66481bb03f6071c0e680a31af2013c0fd8df5062a11dc28f839b0a5e14dc08184f517160c3c12a83cb0b0605dc2a28553090a0d4417a80f3024e364c20f866b0be61814347869b099e04a4012846117aa13741df89c104ee27f2012c97f1176009453f4129941625dc5838aba824f252c7268c710cd619942c486050ce616cc31a8127015625740d0838d171204a411d8317160e1f5a0d0c85f160e21fa094c113071a2e24567800517fe307c60e823b062e07cc16241279d7206bc0ac88071ace20da079c1271541025e16f809701f2074c09e81bb00ae05d41cb86eb00920c0c2bc86c30d16199c0798129081e0684047841b170e1ffc41387e30faa0bcc3f441a1881e01242bc86c30cce31c4345885303422e1c43c888f115a0bcc43841a1809222bc0d188908253041c5c3880b055e296a083c8ef14be041c15740f3809215e4361868b01e604a420d881d1bfa1ff2094c0490af21b0c333868b01e60684089842506a204a20d0c8a303462232094c151036503ce5478b871515025e66481bb03f6071c0e68d790146013c0fd8df5062a0c0c16f8537020609541a98049079605dc2c185790a8a1b0c24286010cce0d4417a83b301e6025c0948c71101e1f9c58387d2825320546ce8808812f06bc055811d0cce180404b812918e2210a094c8a7160e21da04bc601071a2c045c48acf0476068410b8215012e31dc0d38129183906ce52c8c9314c9051e6218048827f285c55e88bd028e04e60ae8c2a814f0a8416f82a50376029c77b80f902d2015c09c813f061a20b209fc05706e104e618185790b0e04fc3618139068606cc333835b0226057453082bf12dd029e15082a505be015c0e18245068a0b0c1b887b710661fb43f28825014e)))) (q (q (ReplayFast.packedGroup 6 0xfe3b68cee806f06dc05e8e171c5a0aec1128239084e30ec0a781cc8023326c67d808519ea06dc059852119f1002e042806719ea06dc11985270166326a001c00119e2019c67b81b719ea03b46748c9b000633cc045800b19f608cc29380b2801733cc0758b1519ea33dc0db8011001633ba008c3e500820f4433c400b99e6022c64d80ed19d2019c67a81b70016339411680b3001b14ac67c400b99e6326c0768ce901d62c5467a800b001a0874349400d962a00fc660400b867a022c0338cf507ca06dc06a80c1017a02fc2ce85a70c8203943318e7506fe33b4204848f084e10b428f851d187615f4272806a800703b46748cf507ca06dc0058c9b01d62c540338cf507ca06dc06a865d0cb2385c01b800d00060a3c00881df19060dfc2138ea8806f03b467480c1046208cc1168ced19f6339427383cf0afa1d32000ccf7000200dc0ed405182de320a01bccf507ca06dc05e80750cba196c71686510b5600dc67480ed01de2e6464d8b1507a62cc411c8bf703be10e40374037836e33d41188233045a33b467d8ce500a22e641e980db198206ac03c8cef00be08bc58a8037038e326a03cc3c10896052c6414037818202e419f83b5006e0e4c6c384a101fd014667281b719ea03ac58a8c9b19f201e411e825b03be33045fb821d00a101d60db8cf501aa100c1e98b9901da002c674400199ea33dc1f281b700022e6407580ed19d2002c58a8061193633d41f281b701aa1964001828f03be1e84641400380c2197432c8e2d001a000c03a4063836e002c67a400199ea33dc1f281b701aa02140008c3b00c606240ee40018002326a005c0e919f100060428cf519ee0f940db80bf03a6109c0f18639001a0184000800b162a03bc67481ed19e60f4c07c83c30416084c10784d71982164467241ed80c22c540f2c3b70559078e0db8cf501aa030432c840307ae0df467741d399ee05fc0428cf507ca06dc06a81d303bb1a1c32c81dd0805074e0db8061162a0edc21c8782836f0e6c67a80c103a633e41d783a9162a33bc07780eb067e0df46748b9919360e4c21c843319ee14ac0bf8c3b00c6078c1188233045a33b467d8ce508220c040db41e399ea0f9404280d50b3607761e981db9b2233ca0dbc22d19ca14440db41d782e637843d841d3873633d421e8cf1073a3aac67741cf875a33e20e6c06f17ed07260bf8cf6838f2cc45fb41c399362c540ef814f0baa2fda04fc701013d06fe42188dd02221f120dcc5450afd06ce5d38d3b164a34f4224803b07ca02620d4c3f70c220f2424280ac834f069c43081e31319069e167888102221fc20d1c875022e27220d0cd3b176a34e407c8ba683270cec1ea812d1c820272058c193034202c463141a1873e0e8c628419398b6315c1d48c4c823b047414c418b8e0201a20b8c17103160e9c1d18b0c831732c41d78b08830713ec1e14177809e23643e0870105c223aa0bac0f5187d05c61448b0e81930324759413d887204f20b4c05f00b2097a0b2c78f0a5d05761a7831a82b70f5c6b9818082af0f841e886ba829b02243b241458b8a190421683ef0c6631b209fc1e502ca368a09ccbed161a0514619411f9b4a047c17e83b0826f2fac2bf412999e20fbc67b412785aa351a090c31916020e740b88c7502e22e045ee411d800a09741098bfa820f1f0c1ae87c481a710346cc40c982420a8a056c0351a35009e0e8802680d311dc04b8068814f00cc0b24069814e012403481010ae602b40a68a7a815b02ec0e840a7815a01a405380c901a604040dd83f504e2161c23e8a7c8193053405380ad00d20324069c2e307e9032608081bb07ea09c40d4858714f102b603480d3014f04042b980c903a101a60568069013f04042b981d10192029a034c069013e041a087c2730625027e08081bb0b0e07440878539013e3ac46aa409f813e271a083c10103a2161c2b980c911c901a6083804900d205341dd4107907a041c17182e70f59041e08081bb024e04741388d5508fa185444d8637020d049e08081bb023a09c40d48d550b0e185431b848106ba22641e6889c823b21b41ae81b9090221ac3488de90cda34d443741018e0202a401340b381ce17d2013c07f004e02b62b980490206053477b40278e02009c03f8efd0202161c4788925109a24cc056835d0c2a02cc31b853d08f5009e3808027021f15cc064c0071d25009e38080c9021e009c08e82cb037e161c4998903039e249208ec027020315cc0038404804f1cd40878127026e032403f8573020204a40df8de5023a009a09bc27104e623a2094c8c1119204a441d4101800e0402094c407118d049e0648573000e236c2b9800711ae15640d188dc823b3a9c29b832d199d043e2b9810e819301fc77e87010e6a15cc03f810f0582032447f8573000e1d1412940c980fe15cc064810f000e26244c1827711c626a423082c1133204744d0810188820bc41b48100823b10345be410f800e0c7438082f1065d032603f8efd0a0e0b5c087811d00fe03244238939080e24b2064c879019227fa08ec57300fe001c470410f863a3a9a083c35d09010416145874c820308340be8d3281fb161c03240f981ba060a079c145185d01fe380807e81a7161c4ca407f815201fa064c1170e0a34342bc407f80fe121c0fd80bb0a8a37d415a858280ff025c03f85870192) (q (ReplayFast.packedGroup 6 0x4e00a801305be369c3e8400d8ae6004c006401784960fea00ac7010151004e0098d450e02005417d88f2802b351400340139a8a0b841728011800e239a006c70105f61f8410f87e480171194242837d03f1000e37d8b6f03f2017c66f4001993600040088b9900060ddc6774003801a00445cc8cf5000633cc0058051002d003667a800319e6002c0068cf1002633bc02883b71629004e00683b319e100361cd800d002633ba006c00319e60cf467b8cf501ce0fac00583d100a2100c58a865d001a385c1744013802200545cc400d99ee0034020842d0025005e0268b148007326c67a80e7001633dc0bf819f000633bc00585e30bbe38b400b8f11162a006c0f28cf08037177c00b801b0016000c67785e31c5a3c4458a8e1719ee326c00681c100820514009c0131875006e0018cef07360e741568cf0802f109c0018cef0c8217140e08cf100aa33da001c00d17ee00545cc800302e6326a00ac05900020292008c00d17ee05cc001ccf5001a2fdc021800b00361e4c67a800b19de300458a8003073a005a001ccf519de1b342d685c31c2e002c6008b15001a2fdc0218011083a000c08c8015002f33c4022803c802b1b342d6863d1c2e16a41eb808500ce005c19c81c103020d8c2c5855b037a12ec13a85dc800700345fb80f501ee30ec64187a11d52000c67840118d9a16b42e180dd0086004400a811a802f0f8c00b4045876e33dc02a85c70b561b34677805319bd005e1eb839d002d006e58a8c0119de006c02283d3008e33ca00dccf500362c5202ac00d17ee002c21384391e2e30ea023c05507360ee40238b1480ab364402a805d1629015602a8047993600345fb8173008d0176000808280ab1e4c21e4041884e10b47548c3a807b000402086cb00820cfc67a800d17ee002c58a803d01c60ecc18d80cf07be33e41d786dd005e000420480e90a4233a405b8cfa808333bc0208055001633d458a805103b5015606780010e1d01066778cf5000233dc1f28041162a0edc0404041801600041d58f1101c601442d38cf30cc6024c774840919f201046c740519e2239c40ab40418a420e6467d403f8082168a006c05500a20034677833f1d7d003667a80010da62c54006803e80ab00043698b1519e2014467a843d07c600fc67780e3001600041bb8ebf17320d0411c8cf30b4e0f4c0634051888a001c091403f801600fc7888e710d75011e06b800b0472168c2f281c90331011611c80d7175901062f28bc0807f00041eb8e65173100de3fd881480370ebc67c401781ba1b5c04e400b8016326a006c3e519ed002e000800b162a003461d81430da62fda008c3d7008d003667c800d00162c5467a80e71d52109c0c687a10f2633c46778cf702520e7c0e08e170cba03a435c840319d214841e88cfb03ee33ca006c00b162a0004008800c80270004006cc370f2633bc6418bf701ee05b40bc808719ee004c1cd83b719ea33e4678812901ce019c0068b99002e04ec0c88ced190a0aac674821b19c9005e0b684270382191c2f2819c80270004040401180162c54000869e8017002c038814f17ee077c1a58122801701c467b817f029e2fdc0ef80fb01be01842a785490a9a00445cc80850076005c15482c905020a0c13c8ced1d6633bc01b801b19e204a4009800b02d6320a005c03b19ee05fc06f816f0326002c6794013819a08ac0358645084e385c2e4400b81260564676803b19ee0184009803f19ca090c005403f810a0804097820b19f6026c11f8e18803703ec21c813b1d52030c641816f032633cc1a38ee9003612c4660812f008a339201bc0fb1d66073c677401780222e640388cf702fe053c5fb81df01f6037c0e18dbd01563b7c09e80c3019a320c2138cf1025205bc009839b0c42017402781248027320c6768cf7002633bc02e8125053609ec1848cc1066e0d04022837f19e63394321844b0282194426b83c68027320c676803b010a33dc03081930b9233cc70b87b30c8a339411f8c6b19f500460a78bf700023992005c2f7010e11440b04001817202f400085491936002c5cc80eb162a00440a781c317ee09e402a811e8023002c5cc80eb162a33dc64d817f036e03546cf400b99ee326c67a83e5036e035400884030cbe17940ce801317ee326c05e816f0015004667a83d7002233ba009ccf519ee326c1f281b701aa010c0b9800d19de0044721809c802333d406083d30eda33ca006c3d71c861b32005c0131905000e21381c0800333dc0008cf100062e6464d808500ce33d41f281b701aa05fc00580b30c8a004458a80ef001a33a2005c00b19ea0f940db8017162a03bc6748231045a33b467280630cba196c70b86510b5600dc679833d07a63b44096842d190630ec182816a806f33d406a80bf09ce00dc06d8cc103561644097820b060a0144050403787ae32541a08cee802f33d41f281b701aa0304008865d08060f4c1eb803f19e5004603881b719ea02f405c8e171c5a08e40ef814f03862fdc07d806f084e15c421a81c105d233bc19b805d00360322005c06719ea0f940db80d519f6002c67480ef19362c540088cf3067a0f4c20180170cba196c01b86510305004667d800b19d203bc58a8c9b00ce06dc67a80bd0022010435c865d0cb238b433f823903b2077c0a784270399010667a83e5036e035406084f902b6) (ReplayFast.packedGroup 6 0x1c6dc802700fe1514003801f0026396c03f81bb0002001c1ff804901fa00f2013c70100d23bf405d803b000e009a018c00718461b0c2c38613006100ee003809e806300ec472402d800a006c01681af02e20ebc1d1804115c5009609880310411007600e8025007e2af42228914807f00740128001003211144a54025804a000400c81010882062c0dd803f0002001c50389a311462a8c1398241151500fe00080071bd21c0403489d31346228c5518d430c2e19b41c48a8a804b001c4d28915004a0c74380806913ae2ad403f81bb19122a9c4548d430c2e19b41c48a90804b001c4d280250e020b8c4eb40258e0201a455a807f07d2282400389a5037638ec30c86c90c2e19b40368147078a2a4200ec0250b0e252a00bc323000e099400e8091037213b200acd55002a005a01dc10f007500f62c388e50a723ac414b402d85de04e200ec01d005900e60ca80a7061500b60168f1b007100ee14888e48073075404640379c6e001201ac1f1051900ce1ca8391006a0342003ce13000d00be0d7800480570bbc1d783a902662b82001c5650005002e0df8113022a20f2002c00500161b82002c013000a1f2408387c5084a19bc30c800b0f7638f43ab87bf1a6e1ef2005ce1300150096222801a8017025c3e8400580020014012844500161f2c3e18001000a00ac3e3801b08020dec26182570f89002e005802b8002001422180258b0e1f42005c001000a161c3e881b10aca002a002c005004a257a002c573000a1f3a012c0250f9d0016499884d000e2394088895f000a00ac6f48903049a2522015c007127e257c38088f111ca3b5c4994025804a15944784025909a110c0128e1311c9009649f829d0c2e19b43858932803720fc48681770f822424089801b0ac2013c2c788d9049a23d200dc91700fa000400c400f801e04743a284c900c9005e0f0870113590016380804a800300040158ddf000a121c00f801b0a6d00160158025000215142bd8d9b007600bc01580250a9a00042a2819b00b211a475f846508860424241846b0ae6005c0818033006e001401c803d15d22b5c2168043092a00fa021caad154a0efc533403f83d22b7201ec4770a3e054a01ccae317d22f1c0a48043075e305201bc103002e0094221846b08ca00ac2418001021215142348ebf0a9a066c01c8059005e00cc2b98477006e00f401f8b090083050c57b403f829e03ca01ec4770206000400b80250ae6110c23584650056120c08484691d7e15342a2819b007201640178033006e147c01e814f074e2f64175403d805e11dc0818001002e00942b9844308d611940158483021211a475f854d0a8a066c01c8059006600dc01e8495092200fc0a181e9160900fe57f8e7715dd00f6000804f08ca058a01bc037008600f401f837b105e207c1df8800807f2b4c5848af7162205cc0bd80d90416084466a8b18807b147c020803d074e01140bd803f04b501165b3817304b638b462c85e305b9010e3f987f7077e1fba01ec041007a01140218153185d01160a98cb28087022c1f5842d0312325c0f58073045616742d285c50c3e05d426882a916ee07bc64e403d972600f45c6404184a2037c06b8b93007b10b45b04033835e00dc14a8c17006632fc5dd8c6519c605cc0bd85d280670a1c019842d176632d466d8173071d00ce5b68c35187205cc2e9402f804a110c00085450af6013c015854d0336016401c8d9b08d23afc23281090206370c2b9801708ee065c01d802f183a357c65d8d59177206bc6308287006500ee6e7870c805f065c28f803b007a00bc1d38caf182605cc5d8403d807a0e9c03b868309a900f665785a118a900ee0cb8b0b166e2b945978ad515f205fc0a18033885a075a017c123034e00145ec8ae4805700942218001090a013c08180cb0df6061c24681bb0026005c29b80e11c92048c0d3890b02a21fbc4c583f11431009600b8001020600bc01d81e7004a1bec24280e108d20592012c103005e00ec019800704960004223853700260d446cd8ddf008200ac4cb8a7114c60934176803d0049010612588e315762a8412682ed142a00f61378267027d00ae1df89a715260bb40158271141608d44ec403b8206001c2978537008a00bc125812309ea00042238013002e00f40218a431116289c4c9804106a200ec52a40459d36370c0d44043983a30641d78ae4808312340d48e4902a100ee12580130076010414986150caa0f74133805a808309c413989c9046a281201dc03b011d00f612587f9106e201c41287b70fc2204c6d68357007719ac5f282ec806722ec45583bf112900be0178007007a2e82017cdf5002e01fc02b802f00020ad46448446805f09ac078402984e2385200fcea1090d005e000815f090e1234234805306d5000628f8103073614dc297824700260104222801f040a00040148007002d00a628f8103073614dc297824700260104222801f040a028c000c07f00920f9c6ca8d3b164a343c6538ba71a7a039c35c806101120f940bf865d0cb21a1c716814d046e08e40008d2f00520b34669401f8736147c105826905a6048c00f807f009239246ca81a11b8606ca00fc2d30246082c28f824b180e301460483e5005e071400f8033014a35e41cb801715be300c01d83d3013101062228007007b1c04178401b809e278200ac1a3130d))) (q (ReplayFast.packedGroup 5 0x63c29b800f01c236ec00580210045003e1fc815c8017048c0e8801b009a31fc090800f01621eac42b812b10a100160028445036a110c222800b070206c403d86fb000a1114221800b070206c400380ad0635002e222801b00160da4070400b800e048c002844500360384241802d08861584163832b00d5001600282650ac2111400d8d4700160c941fc80810e02038472b80171bbe05a2005c08d0ac20c9a002c229000a111400d84431d2a158409b80e100b23a2c1b440059d8615842c18443088a3a5411081b116de3c141b480250652006c07085bb000e048c00d8561002a2dbc017817d000a002c0158be6802b006c09b80e0801b001449580150026247400d8357001a005402788de801b003470d827111d900362b2800c802b1114006c00d12950046006824a80130034003856111ce00342b08011001215a4018856b0a8a15240038c431986007c1a883490376396c0858013002a185c3368355022e213a004c0110206009c2b0856712b200c42b58569003a0064004837b02aa0da46ce8d490cd62fac01986371aa633fc5de8497005100761cd801d004e15842b48aa90ace2564018856b0aa60014009811519a2199401a89df13ce02d44e040358ce2186c1388bbf02560ae424c8430804f15842b489408023159c2b0800d006e00e477b8031007200442b0856b001a159c4ac8037004e15a45548549000a00d408a8ab1155604345354035801a00140098cd116ca19ac332868f1aba23bc4f389ad006a375a01cc03b0ad6003401b8019002215842b38959004e15a455480310aa6055401c802993be00a4555403b802215842b5800d0ace256401b80270ad22aa42a9839b003a00ec01e8ac513be2aac04a82711c52340433b8d3f030900f62b0856b001a00dc0088569155200c4479803b0ace15840068959004e001c6ae86891cde257423f8926807714bc133857d066100462b0800d002100e625f8dd504e223bc06989d0806f00dc2b0800112bd00de2b0856900722ac4018856b11de001c01b88e2807315842b48aa90ace2564003856b0aa6239c230803904e217bc347835f0ded00e64ec89c109ee118406283bf0d461a9c34e867b04e634fc4d640318ac2003449a402788ba11845624017800e1052006c031004e04040e58001002e1c04006831d070a0cc41998265026a00e2006c0170092009c0068100802f1c042b9800705e2009c018810100020cbc19a8265026a005a018c03b004e001c03f803d007e00c4233834d034a04140d6802307fd0036000800c8063009c000803d009200fc03f800d8376001c0068030807f0c7c01d8582807b163c01dc02700fe) (q (ReplayFast.packedGroup 2 0x42007c04f00020042005c10507910016003836c80070bc440b4001800211141b480010f26110c2b282c7088a001c0018e6d024600b2001c44500050006222801b08861584002800101c2000c09b4001800202040da80c11bd602bc0934005800e110c2b282c71a8e15842c18445003600146d3858f065a) (ReplayFast.packedGroup 1 0x1000e1c04001800f000e003438080090afe160c1918167002600140918bd3180e112c60183f70015003e0078445000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23618 : (runProg 6 (evenMask 217) (s23618,get4 s23618 0) p23618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h104 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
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
  have u110 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u44 := (R u108 Z2242 108)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s23618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4854 u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1070,(R Z5546 u106 106),Z1070,Z1070⟩,⟨Z2042,Z7122,Z2042,Z2042⟩,Z3528⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4992 u78 78) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R Z5750 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7314,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u65 Z422 65),(R (R Z5110 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,(R Z6764 u80 80),Z1484,Z1484⟩,⟨(R Z2850 u63 63),Z7612,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4088 u78 78)⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z6927 u104 104),Z1788,Z1788⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4879 u76 76) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5658 u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7170 u111 111) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3589⟩,⟨⟨Z271,(R Z5026 u78 78),Z271,Z271⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5784 u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2651,(R Z7428 u80 80),Z2651,Z2651⟩,Z3803⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z5143 u20 20) u84 84) u102 102),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z6842,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2884,Z7706,Z2884,Z2884⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z811,Z5384,Z811,Z811⟩,⟨Z1822,Z6986,Z1822,Z1822⟩,Z3353,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),(R Z5684 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z7232,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3642⟩,⟨⟨(R u71 Z322 71),(R (R Z5059 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,Z5855,Z1373,Z1373⟩,⟨Z2671,Z7491,Z2671,Z2671⟩,Z3858⟩,⟨⟨Z545,(R (R Z5163 u20 20) u84 84),Z545,Z545⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2947 57),Z7776,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5462 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z7041,Z1893,Z1893⟩,Z3413,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4940 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1212,(R (R Z5714 u102 102) u106 106),Z1212,Z1212⟩,⟨(R u57 Z2518 57),(R Z7281 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨(R u7 Z340 7),(R (R Z5082 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1397,Z6740,Z1397,Z1397⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7555 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨Z623,Z5230,Z623,Z623⟩,⟨Z1734,(R Z6902 u80 80),Z1734,Z1734⟩,(R u127 (R u121 Z3045 121) 127),Z4316⟩,⟨⟨(R Z942 u20 20),Z5500,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7070 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3470,(R Z4797 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1075,(R Z5563 u109 109),Z1075,Z1075⟩,⟨(R Z2055 u48 48),(R Z7135 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3546⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4999 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5759 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7347,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3775⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6786 u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2856 127),Z7637,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4108 u78 78)⟩,⟨⟨(R u7 Z723 7),Z5334,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,(R Z6937 u80 80),Z1797,Z1797⟩,(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),Z4494⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4890 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5663 u106 106),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2200,Z7182,Z2200,Z2200⟩,Z3596⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5033 u78 78) u109 109),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1341,(R Z5794 u109 109),Z1341,Z1341⟩,⟨Z2657,(R Z7455 u80 80),Z2657,Z2657⟩,Z3818⟩,⟨⟨Z493,(R (R (R Z5148 u20 20) u84 84) u106 106),Z493,Z493⟩,⟨(R u127 Z1595 127),Z6856,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u64 Z2895 64),(R Z7720 u111 111),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z7003,Z1830,Z1830⟩,Z3372,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),Z5695,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2308,(R Z7255 u116 116),Z2308,Z2308⟩,Z3649⟩,⟨⟨(R u71 Z327 71),(R (R Z5064 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,Z5866,Z1379,Z1379⟩,⟨Z2678,Z7516,Z2678,Z2678⟩,Z3864⟩,⟨⟨Z551,(R (R (R Z5169 u20 20) u84 84) u109 109),Z551,Z551⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2957 121),(R Z7801 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4224 u109 109)⟩,⟨⟨Z908,(R Z5471 u106 106),Z908,Z908⟩,⟨(R (R Z1919 u102 102) u109 109),Z7047,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3425,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4950 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,(R Z5722 u102 102),Z1224,Z1224⟩,⟨(R u121 Z2541 121),(R Z7295 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u7 Z344 7),(R (R Z5088 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z6745 u111 111),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2764,Z7578,Z2764,Z2764⟩,(R Z4032 u76 76)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5266 u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6911,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4340 u109 109)⟩,⟨⟨(R Z966 u84 84),(R Z5521 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z7075 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3491,(R Z4820 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4865 u76 76) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,Z5578,Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z7150 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3563⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5008 u78 78) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5765 u106 106) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2619,(R Z7383 u104 104),Z2619,Z2619⟩,Z3782⟩,⟨⟨Z452,(R (R Z5133 u20 20) u84 84),Z452,Z452⟩,⟨Z1553,Z6799,Z1553,Z1553⟩,⟨(R u127 Z2862 127),Z7654,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5360,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1813,(R (R Z6941 u80 80) u104 104),Z1813,Z1813⟩,Z3321,(R Z4540 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4895 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R Z5668 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),(R Z7196 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3610⟩,⟨⟨(R u7 Z314 7),(R Z5044 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z5812,Z1358,Z1358⟩,⟨(R Z2661 u116 116),(R (R Z7469 u80 80) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩,⟨⟨Z518,(R (R (R Z5153 u20 20) u84 84) u106 106),Z518,Z518⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6864 u104 104),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7743 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5444 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u44 44),Z7016,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3378,(R (R Z4745 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4922 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),Z5700,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2412,(R Z7267 u104 104),Z2412,Z2412⟩,Z3663⟩,⟨⟨(R u71 Z332 71),(R (R Z5069 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,(R Z6716 u80 80),Z1386,Z1386⟩,⟨(R Z2688 u20 20),Z7533,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3881⟩,⟨⟨Z558,(R (R Z5180 u20 20) u84 84),Z558,Z558⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7815 u111 111) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4266⟩,⟨⟨(R Z912 u84 84),Z5479,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1925,Z7056,Z1925,Z1925⟩,Z3439,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4960 u78 78),Z141,Z141⟩,⟨(R u57 Z1239 57),(R (R Z5730 u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2548 121),(R Z7300 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5099 u20 20) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6752,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7590,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨Z657,(R Z5275 u106 106),Z657,Z657⟩,⟨(R (R Z1763 u102 102) u106 106),Z6919,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u121 Z3060 121),Z4374⟩,⟨⟨Z1023,Z5526,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7083,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3503,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4873 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5653 u102 102) u106 106),Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z7158 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3570⟩,⟨⟨Z267,(R (R Z5016 u78 78) u106 106),Z267,Z267⟩,⟨Z1316,(R Z5779 u106 106),Z1316,Z1316⟩,⟨Z2629,(R Z7405 u80 80),Z2629,Z2629⟩,Z3793⟩,⟨⟨Z461,(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),Z461,Z461⟩,⟨(R (R Z1578 u32 32) u63 63),Z6822,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u127 Z2866 127),(R Z7675 u111 111),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R Z780 u48 48),(R Z5376 u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1817,Z6961,Z1817,Z1817⟩,Z3327,(R Z4580 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4901 u76 76),Z35,Z35⟩,⟨(R u7 Z1145 7),Z5676,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2224 108),(R Z7213 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3620⟩,⟨⟨(R u71 Z318 71),(R Z5051 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1365,(R Z5832 u109 109),Z1365,Z1365⟩,⟨Z2665,(R (R Z7476 u80 80) u111 111),Z2665,Z2665⟩,Z3837⟩,⟨⟨(R Z540 u76 76),(R (R Z5159 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),Z6873,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),(R Z7757 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5450,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),(R Z7025 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3385,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4931 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5709 u102 102) u106 106) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2427 u63 63),(R Z7275 u111 111),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3689⟩,⟨⟨(R u7 Z336 7),(R (R Z5076 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,Z6732,Z1390,Z1390⟩,⟨Z2735,Z7546,Z2735,Z2735⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z599,(R (R Z5185 u20 20) u84 84),Z599,Z599⟩,⟨Z1724,(R Z6898 u111 111),Z1724,Z1724⟩,⟨(R u57 Z3022 57),(R Z7821 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4284 u109 109)⟩,⟨⟨Z917,(R Z5486 u109 109),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7061,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3447,(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4973 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1265 121),(R Z5744 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2576,Z7307,Z2576,Z2576⟩,Z3738⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z6758,Z1464,Z1464⟩,⟨Z2832,(R Z7595 u116 116),Z2832,Z2832⟩,(R Z4068 u78 78)⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z6923,Z1771,Z1771⟩,(R (R Z3095 u44 44) u58 58),Z4412⟩,⟨⟨Z1047,Z5530,Z1047,Z1047⟩,⟨(R u71 Z2022 71),Z7101,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3519,(R Z4847 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4855 u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,(R Z5548 u106 106),Z1072,Z1072⟩,⟨(R Z2052 u48 48),Z7131,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3530⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4994 u78 78) u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5755 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2596,Z7322,Z2596,Z2596⟩,Z3756⟩,⟨⟨(R u65 Z424 65),(R (R Z5112 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z6773,Z1485,Z1485⟩,⟨(R Z2851 u63 63),(R Z7618 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R u7 Z719 7),Z5321,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z6930 u116 116),Z1790,Z1790⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z4477⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4880 u76 76) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1125 u118 118),(R Z5659 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7173 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3593⟩,⟨⟨(R Z294 u78 78),(R (R Z5030 u78 78) u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1338 u122 122),(R Z5790 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2652,(R Z7438 u80 80),Z2652,Z2652⟩,Z3805⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z5144 u20 20) u84 84) u102 102),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z6843 u104 104),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2885,(R Z7710 u116 116),Z2885,Z2885⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z5391 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z6990 u116 116),Z1824,Z1824⟩,Z3355,Z4684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4911 u20 20) u78 78) u84 84) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5685 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7242,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3644⟩,⟨⟨(R u71 Z324 71),(R (R Z5061 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,Z5857,Z1375,Z1375⟩,⟨Z2672,Z7495,Z2672,Z2672⟩,Z3859⟩,⟨⟨Z547,(R (R (R Z5166 u20 20) u84 84) u109 109),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z6886 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7782 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4196⟩,⟨⟨(R Z888 u20 20),(R Z5467 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z7043,Z1894,Z1894⟩,Z3415,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1217 96),(R (R Z5715 u102 102) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2521 57),(R (R Z7285 u104 104) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩,⟨⟨(R u7 Z341 7),(R (R Z5084 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1398,Z6741,Z1398,Z1398⟩,⟨Z2757,(R (R Z7564 u111 111) u116 116),Z2757,Z2757⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z625,(R Z5247 u102 102),Z625,Z625⟩,⟨Z1735,Z6907,Z1735,Z1735⟩,(R u121 Z3046 121),Z4322⟩,⟨⟨Z943,Z5501,Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z7072 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3471,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4862 u76 76) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1076,(R Z5564 u109 109),Z1076,Z1076⟩,⟨Z2083,Z7139,Z2083,Z2083⟩,Z3547⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5000 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1282,(R (R Z5762 u106 106) u109 109),Z1282,Z1282⟩,⟨(R (R Z2611 u118 118) u122 122),Z7356,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3776⟩,⟨⟨(R u65 Z431 65),(R (R Z5129 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6787 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2857,(R Z7641 u116 116),Z2857,Z2857⟩,(R Z4112 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5352 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1799,(R Z6938 u80 80),Z1799,Z1799⟩,Z3317,Z4498⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4891 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z5664 u106 106) u109 109),Z1129,Z1129⟩,⟨Z2206,(R Z7186 u116 116),Z2206,Z2206⟩,Z3606⟩,⟨⟨(R u7 Z304 7),(R (R Z5034 u78 78) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1346,Z5805,Z1346,Z1346⟩,⟨Z2658,(R Z7462 u80 80),Z2658,Z2658⟩,Z3822⟩,⟨⟨Z503,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z503,Z503⟩,⟨(R u127 Z1598 127),(R Z6858 u104 104),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2897,(R Z7721 u116 116),Z2897,Z2897⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z5428,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z7007 u116 116),Z1831,Z1831⟩,Z3373,(R (R Z4734 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z5696,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7259,Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,Z5869,Z1381,Z1381⟩,⟨Z2680,(R Z7520 u116 116),Z2680,Z2680⟩,Z3866⟩,⟨⟨Z552,(R (R (R Z5170 u20 20) u84 84) u109 109),Z552,Z552⟩,⟨(R u65 Z1701 65),Z6890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2961 121),(R Z7803 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4240⟩,⟨⟨Z909,(R Z5473 u109 109),Z909,Z909⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z7048 u104 104),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,Z3427,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4952 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1228 96),(R Z5723 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2542 121),(R Z7297 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R u71 Z361 71),(R (R Z5090 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1421 96),(R Z6746 u116 116),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7582,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4036 u76 76)⟩,⟨⟨(R Z651 u109 109),(R Z5268 u106 106),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6912 u104 104),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u127 (R u121 Z3057 121) 127),Z4348⟩,⟨⟨(R Z967 u84 84),(R Z5522 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7076 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3498,(R Z4823 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4866 u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5581,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7152,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5009 u78 78) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5766 u106 106) u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2620,(R Z7385 u111 111),Z2620,Z2620⟩,Z3783⟩,⟨⟨Z453,(R (R Z5134 u20 20) u84 84),Z453,Z453⟩,⟨Z1565,Z6800,Z1565,Z1565⟩,⟨Z2863,Z7661,Z2863,Z2863⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5361,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1814,(R (R Z6943 u80 80) u111 111),Z1814,Z1814⟩,Z3322,(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4896 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R Z5669 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2217 108),(R (R Z7197 u80 80) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3611⟩,⟨⟨(R u7 Z315 7),(R Z5045 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z5814,Z1361,Z1361⟩,⟨(R Z2662 u116 116),(R (R Z7471 u80 80) u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩,⟨⟨Z519,(R (R (R Z5154 u20 20) u84 84) u106 106),Z519,Z519⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6867 u116 116),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7746 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5445,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),(R Z7020 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3380,(R (R Z4746 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4926 u78 78) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z5702,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2423 u48 48),(R Z7270 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3670⟩,⟨⟨(R u71 Z333 71),(R (R Z5070 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1387,Z6724,Z1387,Z1387⟩,⟨(R Z2689 u20 20),(R Z7537 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3889⟩,⟨⟨Z560,(R (R Z5181 u20 20) u84 84),Z560,Z560⟩,⟨Z1718,Z6894,Z1718,Z1718⟩,⟨Z3018,(R Z7817 u116 116),Z3018,Z3018⟩,(R Z4272 u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z5482 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z7058,Z1928,Z1928⟩,Z3443,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4963 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1242 57),(R Z5740 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2550 121),(R Z7301 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨Z387,(R (R Z5100 u20 20) u84 84),Z387,Z387⟩,⟨Z1447,Z6754,Z1447,Z1447⟩,⟨(R Z2771 u125 125),Z7591,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4056 u78 78)⟩,⟨⟨Z663,Z5282,Z663,Z663⟩,⟨(R (R Z1764 u102 102) u106 106),Z6920,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z3071,(R Z4380 u102 102)⟩,⟨⟨Z1032,Z5527,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z7084,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3505,(R (R Z4841 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4874 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z5654 u102 102),Z1105,Z1105⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7160 u111 111),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3572⟩,⟨⟨Z268,(R (R Z5017 u78 78) u106 106),Z268,Z268⟩,⟨Z1322,(R Z5780 u106 106),Z1322,Z1322⟩,⟨Z2632,(R Z7413 u80 80),Z2632,Z2632⟩,Z3795⟩,⟨⟨Z462,(R (R (R Z5139 u20 20) u84 84) u102 102),Z462,Z462⟩,⟨(R Z1579 u63 63),Z6823,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2868 127),(R Z7676 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z5377 u106 106),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1818,Z6965,Z1818,Z1818⟩,Z3328,(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z5677,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z7217,Z2230,Z2230⟩,Z3633⟩,⟨⟨(R u71 Z319 71),(R Z5052 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1366,(R Z5833 u109 109),Z1366,Z1366⟩,⟨Z2667,(R (R Z7477 u80 80) u116 116),Z2667,Z2667⟩,Z3839⟩,⟨⟨(R Z541 u76 76),(R (R Z5160 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z6876 u104 104) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),(R (R Z7761 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨Z864,Z5451,Z864,Z864⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7034 u111 111) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3386,(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4932 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1206 u32 32),(R (R Z5711 u102 102) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2507,(R Z7276 u116 116),Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5077 u20 20) u84 84) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z6733 u80 80),Z1391,Z1391⟩,⟨Z2738,(R Z7550 u116 116),Z2738,Z2738⟩,(R Z3984 u76 76)⟩,⟨⟨Z602,(R (R Z5187 u20 20) u84 84),Z602,Z602⟩,⟨Z1726,(R Z6899 u116 116),Z1726,Z1726⟩,⟨(R u57 Z3032 57),(R (R Z7825 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4292⟩,⟨⟨Z935,Z5494,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z7062,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3449,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4974 u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1268 121),(R Z5745 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7308,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u65 Z415 65),(R (R Z5106 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6759 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2838,Z7596,Z2838,Z2838⟩,(R Z4076 u78 78)⟩,⟨⟨(R u7 Z710 7),Z5303,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6924,Z1773,Z1773⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4473 u106 106)⟩,⟨⟨Z1049,(R Z5537 u102 102),Z1049,Z1049⟩,⟨Z2031,Z7107,Z2031,Z2031⟩,Z3521,(R (R Z4850 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4856 u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,(R Z5549 u106 106),Z1073,Z1073⟩,⟨Z2053,(R Z7132 u104 104),Z2053,Z2053⟩,Z3531⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4996 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5757 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7326,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3757⟩,⟨⟨(R u65 Z427 65),(R (R Z5113 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z6780 u80 80),Z1487,Z1487⟩,⟨Z2852,(R Z7620 u111 111),Z2852,Z2852⟩,(R Z4100 u78 78)⟩,⟨⟨(R u7 Z720 7),Z5324,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z6933 u80 80),Z1791,Z1791⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4478⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4881 u76 76) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5660 u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7174,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3594⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5031 u78 78) u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5791 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2655,(R Z7447 u80 80),Z2655,Z2655⟩,Z3806⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R (R Z5145 u20 20) u84 84) u102 102),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1591,(R Z6846 u116 116),Z1591,Z1591⟩,⟨(R u64 Z2886 64),Z7712,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5394 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z6995,Z1825,Z1825⟩,Z3357,Z4712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),Z5693,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7249,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3645⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,Z5858,Z1376,Z1376⟩,⟨Z2674,Z7506,Z2674,Z2674⟩,Z3861⟩,⟨⟨Z548,(R (R (R Z5167 u20 20) u84 84) u109 109),Z548,Z548⟩,⟨(R u65 Z1695 65),Z6887,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),(R Z7784 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4216 u106 106)⟩,⟨⟨Z897,(R Z5468 u106 106),Z897,Z897⟩,⟨Z1895,Z7045,Z1895,Z1895⟩,Z3422,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4947 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1222 96),(R (R Z5717 u102 102) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2535 121),(R (R Z7290 u111 111) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u7 Z342 7),(R (R Z5085 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1404,Z6742,Z1404,Z1404⟩,⟨Z2758,Z7568,Z2758,Z2758⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5248 u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1741,Z6909,Z1741,Z1741⟩,(R u121 Z3048 121),(R Z4328 u102 102)⟩,⟨⟨Z958,Z5503,Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z7073 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3472,(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4863 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,Z5574,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z7146,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5004 u78 78) u102 102) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,(R (R Z5763 u106 106) u109 109),Z1288,Z1288⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7364,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3778⟩,⟨⟨Z436,(R (R (R Z5130 u20 20) u84 84) u109 109),Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6788 u80 80) u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2859 127),Z7646,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5353 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,(R Z6939 u80 80),Z1803,Z1803⟩,Z3318,Z4502⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4892 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R Z5666 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z7192 u80 80),Z2207,Z2207⟩,Z3608⟩,⟨⟨(R u7 Z305 7),(R Z5042 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1347,Z5807,Z1347,Z1347⟩,⟨Z2659,(R (R Z7466 u80 80) u116 116),Z2659,Z2659⟩,Z3823⟩,⟨⟨Z514,(R (R (R Z5151 u20 20) u84 84) u106 106),Z514,Z514⟩,⟨(R u96 Z1637 96),(R Z6861 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2898 64),Z7735,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z5429,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z7010,Z1834,Z1834⟩,Z3375,(R (R Z4736 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z5698,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7265,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R u71 Z330 71),(R (R Z5067 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z6713,Z1384,Z1384⟩,⟨Z2683,Z7525,Z2683,Z2683⟩,Z3868⟩,⟨⟨Z554,(R (R Z5178 u20 20) u84 84),Z554,Z554⟩,⟨(R u65 Z1703 65),Z6891,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2962 121),(R Z7806 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4248⟩,⟨⟨Z910,Z5476,Z910,Z910⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z7051 u116 116),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,Z3428,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4956 u78 78) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1231 u84 84),(R (R Z5727 u102 102) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2544 121),(R Z7298 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1427 96),(R Z6749 u80 80),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7588,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4040 u76 76)⟩,⟨⟨Z653,(R Z5272 u106 106),Z653,Z653⟩,⟨(R Z1761 u102 102),(R Z6915 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z3058 121),Z4356⟩,⟨⟨(R Z968 u84 84),Z5523,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z7077 u80 80) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3500,(R Z4824 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4868 u76 76) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5582,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2102 57),(R Z7153 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3568⟩,⟨⟨Z247,(R (R Z5010 u78 78) u102 102),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5776 u106 106),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2623,(R Z7386 u116 116),Z2623,Z2623⟩,Z3786⟩,⟨⟨Z456,(R (R Z5135 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1574 u32 32),Z6808,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2864,Z7667,Z2864,Z2864⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z769,(R Z5370 u102 102),Z769,Z769⟩,⟨Z1815,Z6953,Z1815,Z1815⟩,Z3325,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4898 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z5670 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2219 108),(R (R Z7200 u80 80) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3612⟩,⟨⟨(R u7 Z316 7),(R Z5047 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1362,(R Z5825 u109 109),Z1362,Z1362⟩,⟨(R Z2663 u116 116),(R (R Z7472 u80 80) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩,⟨⟨Z531,(R (R (R Z5155 u20 20) u84 84) u106 106),Z531,Z531⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z6869 u104 104),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7754 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5448,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z7022 u104 104),Z1848,Z1848⟩,Z3382,(R (R Z4748 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4927 u78 78) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5703,Z1182,Z1182⟩,⟨(R (R Z2425 u48 48) u63 63),Z7272,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3675⟩,⟨⟨Z334,(R (R Z5071 u20 20) u84 84),Z334,Z334⟩,⟨Z1388,Z6725,Z1388,Z1388⟩,⟨(R Z2692 u20 20),Z7540,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3892⟩,⟨⟨Z563,(R (R Z5183 u20 20) u84 84),Z563,Z563⟩,⟨Z1720,Z6895,Z1720,Z1720⟩,⟨(R u57 Z3020 57),(R Z7818 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4276 u106 106)⟩,⟨⟨(R Z914 u84 84),(R Z5483 u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1931,Z7059,Z1931,Z1931⟩,Z3445,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4964 u78 78),Z163,Z163⟩,⟨(R u57 Z1244 57),(R Z5741 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2556,(R (R Z7302 u80 80) u104 104),Z2556,Z2556⟩,Z3735⟩,⟨⟨(R u1 Z389 1),(R (R Z5103 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1458,Z6756,Z1458,Z1458⟩,⟨Z2825,(R Z7592 u104 104),Z2825,Z2825⟩,(R Z4060 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5287 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,Z6921,Z1765,Z1765⟩,(R u64 Z3076 64),(R Z4392 u109 109)⟩,⟨⟨Z1044,Z5528,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z7089,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3506,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4877 u76 76) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z5655 u102 102) u109 109),Z1108,Z1108⟩,⟨Z2145,(R Z7161 u116 116),Z2145,Z2145⟩,Z3574⟩,⟨⟨Z269,(R (R Z5018 u78 78) u106 106),Z269,Z269⟩,⟨Z1328,(R Z5781 u106 106),Z1328,Z1328⟩,⟨Z2634,(R Z7416 u80 80),Z2634,Z2634⟩,Z3799⟩,⟨⟨Z464,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z464,Z464⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6833,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2874,Z7691,Z2874,Z2874⟩,(R (R (R Z4146 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5379 u106 106),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1819,Z6976,Z1819,Z1819⟩,Z3351,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z5681 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2235,Z7221,Z2235,Z2235⟩,Z3635⟩,⟨⟨(R u71 Z320 71),(R Z5054 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z5835 u109 109),Z1369,Z1369⟩,⟨Z2668,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2668,Z2668⟩,Z3840⟩,⟨⟨(R Z543 u76 76),(R (R Z5161 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z6881 u111 111) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R (R Z7766 u111 111) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z873,Z5452,Z873,Z873⟩,⟨Z1871,Z7037,Z1871,Z1871⟩,Z3388,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4934 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5712 u102 102) u106 106),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2509 57),(R Z7278 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5078 u20 20) u84 84) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,Z6735,Z1392,Z1392⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7552 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3988 u76 76)⟩,⟨⟨Z609,(R (R Z5188 u20 20) u84 84),Z609,Z609⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,⟨(R u57 Z3033 57),(R (R Z7834 u104 104) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4296⟩,⟨⟨(R Z938 u20 20),Z5496,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7063 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3454,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4976 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1270 121),(R Z5747 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7309,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3741⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6762 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2848,Z7599,Z2848,Z2848⟩,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨(R u7 Z713 7),Z5307,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1777,Z6925,Z1777,Z1777⟩,(R u127 Z3255 127),(R Z4474 u106 106)⟩,⟨⟨Z1051,(R Z5540 u102 102),Z1051,Z1051⟩,⟨Z2033,Z7112,Z2033,Z2033⟩,Z3522,(R (R (R Z4851 u76 76) u102 102) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4857 u76 76) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1074,(R Z5560 u109 109),Z1074,Z1074⟩,⟨(R Z2054 u48 48),(R Z7134 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3545⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4997 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5758 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7337,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3763⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6783 u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2853 127),(R Z7621 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4104 u78 78)⟩,⟨⟨(R u7 Z722 7),Z5325,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R Z6934 u80 80),Z1794,Z1794⟩,(R u64 (R u62 Z3275 62) 64),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4889 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5661 u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2189,Z7176,Z2189,Z2189⟩,Z3595⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5032 u78 78) u109 109),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5793 u109 109),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2656,(R (R Z7451 u80 80) u116 116),Z2656,Z2656⟩,Z3808⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z5146 u20 20) u84 84) u102 102),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R u127 Z1592 127),Z6850,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2888,(R Z7718 u104 104),Z2888,Z2888⟩,(R (R (R Z4158 u20 20) u84 84) u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z5395 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R Z6999 u116 116),Z1828,Z1828⟩,Z3359,Z4716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),Z5694,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z7251,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,Z3647⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z5860,Z1378,Z1378⟩,⟨Z2677,(R Z7510 u116 116),Z2677,Z2677⟩,Z3863⟩,⟨⟨Z549,(R (R (R Z5168 u20 20) u84 84) u109 109),Z549,Z549⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2956 121),(R Z7798 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4220⟩,⟨⟨Z899,(R Z5470 u106 106),Z899,Z899⟩,⟨Z1897,Z7046,Z1897,Z1897⟩,Z3424,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4949 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1223 96),(R Z5720 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2538 121),(R Z7294 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3708⟩,⟨⟨(R u7 Z343 7),(R (R Z5086 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1410,(R Z6743 u104 104),Z1410,Z1410⟩,⟨Z2761,Z7572,Z2761,Z2761⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5253,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1754,Z6910,Z1754,Z1754⟩,(R u127 (R u121 Z3055 121) 127),(R Z4332 u106 106)⟩,⟨⟨(R Z964 u84 84),Z5506,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z7074 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3489,(R (R Z4816 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4864 u76 76) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z7147 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3551⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5006 u78 78) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1302,(R (R Z5764 u106 106) u109 109),Z1302,Z1302⟩,⟨Z2613,(R Z7375 u116 116),Z2613,Z2613⟩,Z3780⟩,⟨⟨Z440,(R (R Z5132 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1499 u125 125),(R (R Z6791 u80 80) u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2860 127),(R Z7650 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z5357,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R Z6940 u80 80),Z1805,Z1805⟩,Z3319,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4894 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R Z5667 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),(R Z7195 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3609⟩,⟨⟨(R u7 Z306 7),(R Z5043 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1349,Z5809,Z1349,Z1349⟩,⟨(R Z2660 u116 116),(R Z7468 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩,⟨⟨Z515,(R (R (R Z5152 u20 20) u84 84) u106 106),Z515,Z515⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6863,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7739 u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5443 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z7014 u116 116),Z1837,Z1837⟩,Z3376,(R (R Z4739 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),Z5699,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7266,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u71 Z331 71),(R (R Z5068 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,Z6715,Z1385,Z1385⟩,⟨Z2687,(R Z7529 u116 116),Z2687,Z2687⟩,Z3875⟩,⟨⟨Z557,(R (R Z5179 u20 20) u84 84),Z557,Z557⟩,⟨(R u65 Z1704 65),Z6892,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2963 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4256⟩,⟨⟨(R Z911 u84 84),Z5478,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1923 u109 109),Z7055,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3430,(R (R (R Z4765 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4957 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R (R Z5729 u102 102) u109 109),Z1235,Z1235⟩,⟨(R u121 Z2547 121),(R Z7299 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R u71 Z366 71),(R (R Z5098 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1433 96),Z6751,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7589,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩,⟨⟨Z654,(R Z5274 u106 106),Z654,Z654⟩,⟨(R Z1762 u106 106),Z6918,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z3059 121),Z4360⟩,⟨⟨Z969,(R Z5524 u109 109),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z7080 u80 80) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3501,(R (R Z4838 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4872 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5584,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z7156 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3569⟩,⟨⟨Z261,(R (R Z5015 u78 78) u106 106),Z261,Z261⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5777 u106 106),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2626,(R Z7404 u80 80),Z2626,Z2626⟩,Z3787⟩,⟨⟨Z459,(R (R Z5136 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1577 u32 32) u63 63),Z6812,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u127 Z2865 127),(R Z7673 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z779 u32 32),(R Z5371 u102 102),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1816,(R Z6957 u116 116),Z1816,Z1816⟩,Z3326,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4899 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R Z5672 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2223 108),Z7209,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3613⟩,⟨⟨(R u7 Z317 7),(R Z5048 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1364,(R Z5826 u109 109),Z1364,Z1364⟩,⟨(R Z2664 u116 116),(R (R Z7474 u80 80) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩,⟨⟨Z535,(R (R (R Z5157 u20 20) u84 84) u109 109),Z535,Z535⟩,⟨Z1659,(R Z6871 u111 111),Z1659,Z1659⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7756 u111 111),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5449,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),(R Z7024 u111 111),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3384,(R (R Z4749 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4928 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5705,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7273 u104 104),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3677⟩,⟨⟨(R u7 Z335 7),(R (R Z5073 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z6731,Z1389,Z1389⟩,⟨Z2719,(R Z7544 u116 116),Z2719,Z2719⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨(R Z569 u44 44),(R (R Z5184 u20 20) u84 84),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1723,(R Z6896 u104 104),Z1723,Z1723⟩,⟨(R u57 Z3021 57),(R Z7820 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4280⟩,⟨⟨(R Z916 u84 84),(R Z5485 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1937,Z7060,Z1937,Z1937⟩,Z3446,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4971 u78 78) u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R Z5743 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2560,(R (R Z7305 u80 80) u116 116),Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6757,Z1461,Z1461⟩,⟨Z2826,(R Z7594 u111 111),Z2826,Z2826⟩,(R Z4064 u78 78)⟩,⟨⟨Z705,(R Z5290 u109 109),Z705,Z705⟩,⟨Z1768,Z6922,Z1768,Z1768⟩,(R u64 Z3089 64),Z4408⟩,⟨⟨Z1046,Z5529,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z7097,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3517,(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4878 u76 76) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5657 u102 102),Z1114,Z1114⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7165 u104 104) u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3585⟩,⟨⟨Z270,(R (R Z5019 u78 78) u106 106),Z270,Z270⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5783 u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2635,(R Z7417 u80 80),Z2635,Z2635⟩,Z3800⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R (R Z5142 u20 20) u84 84) u102 102),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z6840,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2878,Z7699,Z2878,Z2878⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5380 u106 106),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1821,(R Z6980 u116 116),Z1821,Z1821⟩,Z3352,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R Z5682 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2241 u111 111),Z7228,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3641⟩,⟨⟨(R u71 Z321 71),(R (R Z5058 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,Z5854,Z1372,Z1372⟩,⟨Z2669,(R (R (R Z7486 u80 80) u111 111) u116 116),Z2669,Z2669⟩,Z3854⟩,⟨⟨(R Z544 u76 76),(R (R Z5162 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2946 57),Z7770,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5461 u102 102),Z882,Z882⟩,⟨Z1879,(R Z7038 u80 80),Z1879,Z1879⟩,Z3390,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4935 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1210 96),(R (R Z5713 u102 102) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2512 57),(R Z7280 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1394,Z6738,Z1394,Z1394⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7554 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4002 u76 76)⟩,⟨⟨Z620,(R (R Z5190 u20 20) u84 84),Z620,Z620⟩,⟨Z1731,Z6901,Z1731,Z1731⟩,⟨(R u57 Z3034 57),(R (R Z7840 u111 111) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4300⟩,⟨⟨(R Z940 u20 20),Z5497,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z7069 u80 80),Z1977,Z1977⟩,Z3469,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4977 u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1271 121),(R Z5748 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7311,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3750⟩,⟨⟨(R u65 Z421 65),(R (R Z5109 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6763,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2849 u63 63),(R Z7610 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨(R u7 Z714 7),Z5308,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,Z6926,Z1787,Z1787⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4475 u106 106)⟩,⟨⟨Z1058,(R Z5545 u106 106),Z1058,Z1058⟩,⟨Z2036,(R Z7116 u116 116),Z2036,Z2036⟩,Z3524,(R (R Z4853 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23618 ok23618)
