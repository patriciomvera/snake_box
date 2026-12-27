import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s41748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8781559994178788212768) (lf 57349)) (node (lf 11611185285) (lf 8486322014807327686684) (lf 11611185285) (lf 11611185285)) (node (lf 126458200178888) (lf 8634103163766457532500) (lf 126458200178888) (lf 126458200178888)) (node (lf 16577798375) (lf 6124994647185017716744) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740152582149) (lf 918820090991050763) (lf 909834881834975288) (lf 24740152582149)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 909361) (lf 6493920523659648335884) (lf 909361) (lf 909361))) (node (node (lf 117108525670547) (lf 1053952271081603083) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 109963377180726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 186922681647124) (lf 1130534358689366042) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 7453205263087864905748) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 981886979388424216) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550638) (lf 136354073149530) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 1103503966308384816) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 909809593067438102) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7010528451209908797478) (lf 1204363)) (node (lf 15503646887) (lf 8412670146501176623132) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 16644751446) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 6125039683181291503624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385041) (lf 918828891312324652) (lf 8191237178713918963774) (lf 385041)) (node (lf 3288719399) (lf 981890283963367476) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1130485979774369812) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 6125012663782550487052) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 981902372551442443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 8634058111277509328950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 1130500274499485732) (lf 1827031) (lf 1827031)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 136352864206872) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 8634031099575349706824) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1130511271360757822) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 6051252716781923729434) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 7674755353052736733222) (lf 4630683653)) (node (lf 127554490237064) (lf 864791195556429868) (lf 127554490237064) (lf 127554490237064)) (node (lf 58829979623499) (lf 126459138850916) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8781415865796572561416) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 963869282075574283) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7453277316283856453644) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759285257) (lf 136355146186763) (lf 31337759285257) (lf 31337759285257)) (node (lf 171527639580696) (lf 12886425658) (lf 171527639580696) (lf 171527639580696)) (node (lf 16711868617) (lf 1130507971215212582) (lf 16711868617) (lf 16711868617)) (node (lf 3162395) (lf 8781559987581718446100) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454621) (lf 1053959967663112216) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342723) (lf 128656283091016) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1103509465611436106) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 936833390257569818) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9739988966106397196292) (lf 117653515730955) (lf 8781559999676346351658) (lf 9739988966106397196292)) (node (lf 129204361715875) (lf 1008918478260371500) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 134699301666824) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 7674728314962298044424) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013723795) (lf 954865381221548043) (lf 12013723795) (lf 12013723795)) (node (lf 3959840803) (lf 16644472884) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 5903633724897170210836) (lf 2056413) (lf 2056413))) (node (node (lf 102814874558611) (lf 1053936877918584856) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 119859250413626) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245001371) (lf 1103492970789290026) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 7674566193072293806102) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 136355146186776) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1117018065604477004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 6124949611188743929864) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293515) (lf 7453232291282698944544) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 7453250307880231714852) (lf 548869)) (node (lf 15369281669) (lf 7896044218846057807900) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 126458065109076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 7231799291609604079624) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 963856091493089308) (lf 1071964470836232248) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 7822239241346715402292) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 7453151215494289850380) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136348821) (lf 963882479772155980) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751396) (lf 8486421108292781178934) (lf 134152566751396) (lf 134152566751396)) (node (lf 14295916741) (lf 1130500274231050272) (lf 14295916741) (lf 14295916741)) (node (lf 3227913) (lf 738671706507608084) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 109964048269336) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567392) (lf 1835200) (lf 12953567392) (lf 12953567392)) (node (lf 1576312102422429726) (lf 1130534360165761072) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178801) (lf 1071939182068695062) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8781442903887011250214) (lf 1597587)) (node (lf 11208532105) (lf 8486466129995403804700) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 8634112174264247173210) (lf 14027399365) (lf 14027399365)) (node (lf 16712016101) (lf 7674566185375712411656) (lf 16712016101) (lf 16712016101))) (node (node (lf 253959) (lf 963864887586111532) (lf 8781560010671462629438) (lf 253959)) (node (lf 4228243499) (lf 7822320306140008218676) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419))) (node (node (lf 12215050386) (lf 14630871130) (lf 12215050386) (lf 12215050386)) (node (lf 105015642742935) (lf 1053965470321688630) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761431) (lf 1103489671851704356) (lf 1761431) (lf 1761431)) (node (lf 3178773) (lf 909808493555810324) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 123158993141784) (lf 4228112411) (lf 4228112411)) (node (lf 42336097181763) (lf 1008926176720928840) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101304993) (lf 1130525565012131902) (lf 15101304993) (lf 15101304993)) (node (lf 3211577) (lf 7453205266386399789082) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7453277332776530870314) (lf 11074084997)) (node (lf 32438747504683) (lf 864793394579718188) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 128658296356966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498218) (lf 8560081958509419560968) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288604689) (lf 837769595577647158) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1130494776001740822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 1044912086343680012) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 2031627) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1117002671233499194) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950537) (lf 1130517866820010022) (lf 16711950537) (lf 16711950537)) (node (lf 3293467) (lf 5903651740395191353366) (lf 3293467) (lf 3293467))) (node (node (lf 15033958561) (lf 1053962166686400536) (lf 15033958561) (lf 15033958561)) (node (lf 125908377182403) (lf 1117009269511323724) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 1103509466014089296) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 128649974185991) (lf 1044931877552980016) (lf 9740205143287027277830)) (node (lf 8633913991695816810634) (lf 1008922876306948140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 1103492968507588616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 8560199052099731406856) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 123157785698362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8043618185729653817398) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130496975293464602) (lf 14430150867) (lf 14430150867)) (node (lf 137455329968348) (lf 7231799298206673846292) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 981870491076804746) (lf 900818886352863256) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576148511) (lf 128655343566906) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 1130525563669954602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309861) (lf 738672806019235862) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 7895981168451274506268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430052547) (lf 1117021364139409484) (lf 14430052547) (lf 14430052547)) (node (lf 9003074085041039229124) (lf 8190984947447971807240) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490125) (lf 882793492458700832) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 1044925280483213348) (lf 286739)) (node (lf 1368103) (lf 1053947876390813724) (lf 1368103) (lf 1368103)) (node (lf 1477237857281671176) (lf 1117012568717344854) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1908841) (lf 8559964864919107715080) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 1053928084040663068) (lf 1071967769371164728) (lf 112711552966797)) (node (lf 130303739076749) (lf 8486322028001467220020) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 954862087519248530) (lf 1053954470104891403) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 8634031089679745056822) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 1103492970118201376) (lf 14295802005) (lf 14295802005)) (node (lf 3178765) (lf 747678905762365460) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 128655746220056) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 15436611686) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 134703730999352) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 8781505945485701529622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3309935) (lf 936839987327336486) (lf 872488965)) (node (lf 15637733513) (lf 15033663516) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 16644784218) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 136350984929291) (lf 8560226106682844512324) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 7896125296833490157620) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 134700106973204) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7453205258689818394636) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 16644833419) (lf 18143619768341) (lf 18143619768341)) (node (lf 855784546461073558) (lf 125356540198966) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14430134423) (lf 1130525563267301412) (lf 14430134423) (lf 14430134423)) (node (lf 3293461) (lf 7453340371076686266388) (lf 3293461) (lf 3293461))) (node (node (lf 6375858207) (lf 13690830872) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 15034024008) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1103503967650562116) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7453232287984164061210) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 94567328481304) (lf 1044928579018096682) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1116994973712465964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1130484879457419272) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 936823494652919816) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1053965470187470900) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 137998776074262) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437673615379) (lf 918820090991050776) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414162721943142426) (lf 1117004870256787514) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136353804878024) (lf 1130531060959739942) (lf 136353804878024) (lf 136353804878024)) (node (lf 3490077) (lf 7231817313704694988822) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 1835032) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1008926176989364300) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 1130531064717836382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 7674755346455666966554) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 774704907143184412) (lf 7674755358550294872112) (lf 221195)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103509461182251016) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 8560289124092278980616) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 128655746220039) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 918839889314283574) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1053941275965161496) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 954875284074168396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 134701986021424) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 7453232285785140805654) (lf 3260711) (lf 3260711))) (node (node (lf 10773348923200854310916) (lf 7527082315773431414812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909065) (lf 1117010369559838804) (lf 15503909065) (lf 15503909065)) (node (lf 9003074085041038983332) (lf 666607515399782408) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342673) (lf 1044923081459957792) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7674728330355460833316) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7822338307344378200092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 1117018066275565654) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 7231817306008113594376) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828892453707914) (lf 837764092583575559) (lf 1044957166320730168) (lf 918828892453707914)) (node (lf 1062944631225090188) (lf 8633913994989921583156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1103503963892465676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 123159530078219) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 1117010367546572854) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540295949585891350) (lf 1103509462792863776) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 981894675969933336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 1008918480139419720) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373654) (lf 138003608223800) (lf 123160269373654) (lf 123160269373654)) (node (lf 3473717) (lf 7674755344256643710998) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 7231979452087373643814) (lf 1409392645)) (node (lf 15637815433) (lf 16644276252) (lf 15637815433) (lf 15637815433)) (node (lf 15638012041) (lf 15705309290) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545428901930) (lf 8560036922513145774088) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13825851530) (lf 11543863340) (lf 8560289163674697580624) (lf 13825851530)) (node (lf 16040468655) (lf 7896161325630509187124) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7453232280287582666764) (lf 2007269) (lf 2007269))) (node (node (lf 31338296188951) (lf 136354743804004) (lf 31338296188951) (lf 31338296188951)) (node (lf 1107989974220062870) (lf 16644489270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14430150857) (lf 1130496976098770982) (lf 14430150857) (lf 14430150857)) (node (lf 3277079) (lf 8560172037099036901396) (lf 3277079) (lf 3277079))) (node (node (lf 1297054836638056472) (lf 1053958868151468056) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 55531042086981) (lf 8634112164368642523208) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 1103496271471706186) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 8781415875692177211418) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 112155286503435) (lf 7453367404769078444074) (lf 73735)) (node (lf 90068884532267569981440010) (lf 12886310956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1130493675550572552) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676909) (lf 7231979435594699227144) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 136351656796214) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 1130514567211335702) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056427) (lf 8560199054298754662412) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 136349911056408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 116560715481146) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 134701583368234) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 6272613643467817746454) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 15301640216) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 136354475901004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727093284) (lf 1130534363923857512) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162443) (lf 8560226083593100328986) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1269899) (lf 837755296490422283) (lf 882809985133166648) (lf 1269899)) (node (lf 1351106279510458404) (lf 1035951071141085228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 1130484879725854732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 909417) (lf 5903624713299868942348) (lf 909417) (lf 909417))) (node (node (lf 83418980732527781374738436) (lf 918844284475113544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 12886392886) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 1130517866014703642) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 8781343814799604269076) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 981884780365135896) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 14228652116) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1103492971191943216) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 792716001547780118) (lf 3244331) (lf 3244331))) (node (node (lf 15369281699) (lf 98966515908636) (lf 15369281699) (lf 15369281699)) (node (lf 15503909071) (lf 119860995244116) (lf 15503909071) (lf 15503909071)) (node (lf 13208400242012188368994) (lf 7674512142180183867400) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3473749) (lf 7674728328156437577760) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 747687701855387684) (lf 90117)) (node (lf 15369347237) (lf 864793393505976348) (lf 15369347237) (lf 15369347237)) (node (lf 126458200178882) (lf 1117018066141347924) (lf 126458200178882) (lf 126458200178882)) (node (lf 15638257831) (lf 6272568599774962565128) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 954848888546885643) (lf 936856480001851448) (lf 42334217805837)) (node (lf 97318390292621) (lf 128654404042796) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1103472078054785036) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449747505) (lf 666609714423037964) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283283) (lf 136352864206859) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 8043699250522946633782) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 1130493677161185312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 123157785034776) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192430) (lf 14631305306) (lf 105015844192430) (lf 105015844192430)) (node (lf 52232909938767) (lf 1130525564072607792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 936831191234314262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3359083) (lf 7453250308979743342630) (lf 1335435)) (node (lf 127005875364007) (lf 8634031075386093895708) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908937) (lf 1053965472737607770) (lf 1908937) (lf 1908937)) (node (lf 16712016103) (lf 720650710928326664) (lf 16712016103) (lf 16712016103))) (node (node (lf 647185) (lf 954857684640038923) (lf 7674755366246876266558) (lf 647185)) (node (lf 4228259887) (lf 1026926280237154356) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1130488178797658132) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 1026938369496236043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 1117012566569861174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577716439) (lf 134701180715044) (lf 16577716439) (lf 16577716439)) (node (lf 3260687) (lf 8781442893991406600212) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 13422362648) (lf 4228128799) (lf 4228128799)) (node (lf 1859779) (lf 1117009269242888264) (lf 1859779) (lf 1859779)) (node (lf 15101321377) (lf 1103492972131467326) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 6125039693076896153626) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8191264187117543702566) (lf 4630814725)) (node (lf 127555161342088) (lf 7822239236948668891180) (lf 127555161342088) (lf 127555161342088)) (node (lf 58829979639883) (lf 1117021365750022244) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 792708304966385672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 136351522578484) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8043744285419708792884) (lf 16040452263) (lf 16040452263)) (node (lf 5436465229) (lf 1130491477466808342) (lf 5436465229) (lf 5436465229)) (node (lf 7986798647) (lf 882782497342423052) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338296188937) (lf 136355146457194) (lf 31338296188937) (lf 31338296188937)) (node (lf 171527639564312) (lf 7527172404258653405242) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101239497) (lf 1103489671985922086) (lf 15101239497) (lf 15101239497)) (node (lf 3195163) (lf 8560226080294565445652) (lf 3195163) (lf 3195163))) (node (node (lf 12886220956) (lf 136353803845656) (lf 12886220956) (lf 12886220956)) (node (lf 125907571876035) (lf 16644636744) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 1130531063375659082) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 999883785980280858) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 119852807421963) (lf 882802288551723056) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 8633995055385167888428) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 137997836550152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960495) (lf 8191237149027105013768) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 954865384912748602) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 864793395250806838) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 1130491477735243802) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 6272568606372032331796) (lf 2007277) (lf 2007277))) (node (node (lf 120407060603027) (lf 136350984929304) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227823600260169882) (lf 15033909306) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1130514568553513002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 15704342552) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 125358016593996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 7231754255613330292744) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342667) (lf 7231889376796291186720) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286727) (lf 3277151) (lf 7453277329477995986980) (lf 286727)) (node (lf 125905692565637) (lf 8043618171436002656284) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1117021364676280404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7453160220494521352200) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 936859778536783928) (lf 95118293049477)) (node (lf 97318390243469) (lf 7896026217641687826484) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1130500272888872972) (lf 121510062301325) (lf 121510062301325)) (node (lf 663601) (lf 7674512144379207122956) (lf 663601) (lf 663601))) (node (node (lf 117110136283269) (lf 981896878281670732) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 1117004869988352054) (lf 134152566751380) (lf 134152566751380)) (node (lf 14295916693) (lf 134700912279584) (lf 14295916693) (lf 14295916693)) (node (lf 3260681) (lf 7010501419716539875348) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 119859653066776) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624206496) (lf 1053967670016032868) (lf 106115624206496) (lf 106115624206496)) (node (lf 1576312102153994270) (lf 138001460478008) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211569) (lf 7231979443291280621590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3506539) (lf 855775192826708006) (lf 1597603)) (node (lf 15637733541) (lf 1117010365801742364) (lf 15637733541) (lf 15637733541)) (node (lf 114912455598217) (lf 126458467762266) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 8191075019440519381000) (lf 15638241481) (lf 15638241481))) (node (node (lf 385031) (lf 981879286095626284) (lf 7674755369545411149892) (lf 385031)) (node (lf 7449468971) (lf 8043681235024925491252) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130494775867523092) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 6051252709085342334988) (lf 2056403) (lf 2056403))) (node (node (lf 14362534034) (lf 125359358771211) (lf 14362534034) (lf 14362534034)) (node (lf 135802505322663) (lf 15033876534) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650839) (lf 1130514568150859812) (lf 16577650839) (lf 16577650839)) (node (lf 3195157) (lf 936830091722686484) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 1026932871938015256) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 1117012567777820744) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709890896033) (lf 1130531062570352702) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227961) (lf 8191075029336124031002) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221568645) (lf 85763786211339) (lf 909820588183715882) (lf 13221568645)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 16644882534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234301610) (lf 855758700152291336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436088337) (lf 918834388870463542) (lf 5436088337) (lf 5436088337)) (node (lf 3288702993) (lf 1008926175378751540) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 1130496975025029142) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 1071933684510556172) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437673631771) (lf 2031755) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867253227720) (lf 1103503965637296166) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326235) (lf 6272586621870053474326) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 136354072313880) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 116561923440716) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 1130531063778312272) (lf 15772442787) (lf 15772442787)) (node (lf 3457347) (lf 7453367395972985421850) (lf 3457347) (lf 3457347)))) (node (node (node (lf 13490004101) (lf 16644136984) (lf 7453340386469849055280) (lf 13490004101)) (node (lf 8633913990596238000266) (lf 1117009267363840044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 8781559980984648679432) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 1053944576715079738) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8633913996089433210934) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7453160227091591118868) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 918833285130780696) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11732412989545260630046) (lf 16644522042) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956382669815962) (lf 1103509463463952426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 7453223278585886048278) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 6715425576528734748700) (lf 1351717) (lf 1351717)) (node (lf 15503794371) (lf 128656551526476) (lf 15503794371) (lf 15503794371)) (node (lf 9003074085041039229092) (lf 5534689829625983565832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539277) (lf 909815090625576992) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 1071946878650089508) (lf 548883)) (node (lf 10846928735012479320070) (lf 12886179868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532530700077006856) (lf 119861129461846) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274597) (lf 8781325793804024987656) (lf 7047274597) (lf 7047274597))) (node (node (lf 774704907278172292) (lf 136349911965724) (lf 999913472794427448) (lf 774704907278172292)) (node (lf 792728653582860428) (lf 8633895980591412068404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 1103492968776024076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 1053954472319729740) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1130514567882424352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 1572888) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 136355146891370) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 138002265882680) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 7453367393773962166294) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 999890383050047526) (lf 1409359877)) (node (lf 11879620745) (lf 125354795368476) (lf 11879620745) (lf 11879620745)) (node (lf 15638077641) (lf 136354744500324) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 747672308692598792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 136350985707564) (lf 8560289157077627813956) (lf 1433739)) (node (lf 11879702699) (lf 8412634130898297126964) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 137998641856532) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 738667308461096972) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 1835019) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 8634112154473037873206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038103) (lf 1103509463061299236) (lf 14967038103) (lf 14967038103)) (node (lf 3162391) (lf 7453367392674450538516) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 981901273039798296) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 8634103157169387765832) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1103509465208782916) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8191102050933888303130) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 98965375057944) (lf 1071950177184972842) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 1130485978969063432) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 999873890375630856) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 123157517262902) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 15033860148) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322191048) (lf 1130507970141470742) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1117028512710705334) (lf 7674728317161321299980) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738740763) (lf 981870486713761816) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354475983048) (lf 1103512761730449446) (lf 136354475983048) (lf 136354475983048)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 1035953265466703896) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1117012568046256204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339076) (lf 1103512765488545886) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408201) (lf 8191264180520473935898) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 810733704162213916) (lf 8191264192615101841456) (lf 352267)) (node (lf 26941055131661) (lf 1008926174841880620) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1130531058946473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 8781695088973470040072) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801187861) (lf 16644571275) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 981890284097585206) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1130511268944838682) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 693635710233821204) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 136351521865752) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 123158994092108) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853149) (lf 138000520904752) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 8781397859094644441110) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927598900822020) (lf 8043591149838238384156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430101699) (lf 117661971955796) (lf 14430101699) (lf 14430101699)) (node (lf 1892455) (lf 7010429355525432049672) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 1071944679626833952) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 7674755351953225105444) (lf 1204357)) (node (lf 12282290339) (lf 8633995046589074866204) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 125358687682646) (lf 13490495625) (lf 13490495625)) (node (lf 136904835916005) (lf 7453178234893030866952) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980775231620) (lf 105564659351559) (lf 1071978764487606328) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 900825490670551092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 7674521151578461880332) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 1053958868151468043) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038163) (lf 1130534359092019232) (lf 14967038163) (lf 14967038163)) (node (lf 3326221) (lf 792714902036152340) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 123158724673560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 8633995070778330677320) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373646) (lf 134705744511032) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 8560199059796312801302) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7453340380972290916390) (lf 2483134469)) (node (lf 96768164659336) (lf 6715425585324827770924) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 2031840) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 7231889363602151653384) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 918833289358835764) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8043735278220454035508) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 1130517865612050452) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 765688906225369100) (lf 2007253) (lf 2007253))) (node (node (lf 31337759301641) (lf 15301640203) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 918839889582719034) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868629) (lf 1130500274633703462) (lf 16711868629) (lf 16711868629)) (node (lf 3293463) (lf 8781532965983954173972) (lf 3293463) (lf 3293463))) (node (node (lf 1297054836638056464) (lf 136353669611544) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 97926090784102505085681668) (lf 1117019164847685704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1130517869235929162) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7453277323980437848090) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 112159514787864) (lf 7674755355251759988778) (lf 188423)) (node (lf 102815948431523) (lf 109962706092076) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416439491) (lf 1130494775062216712) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 7453340364479616499720) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 105565598990343) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1117019163505508404) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 1130517865746268182) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056411) (lf 8781559983183671934988) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 10469212184) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004372998078634) (lf 117660227125306) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558297154224275530) (lf 138000118251562) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 720658407509721110) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1053968763756265496) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 15034056780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425541) (lf 5460866824533992112136) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 7231862355198526914592) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1400971) (lf 837755301926486044) (lf 909831583300042808) (lf 1400971)) (node (lf 1351106279510458380) (lf 1053965469650599980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 1103464381473275916) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 6051198665889813790732) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840614172431630340) (lf 954873077803057163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 8412616117599299239990) (lf 31339638464533) (lf 31339638464533)) (node (lf 8043744303020015894674) (lf 1130525562596212762) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305635348) (lf 136351656099864) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299327662) (lf 14362869846) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1130514568956166192) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 7453277321781414592534) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565667) (lf 7379517370382741323804) (lf 125905692565667) (lf 125905692565667)) (node (lf 117661570236610) (lf 1026943874570682452) (lf 117661570236610) (lf 117661570236610)) (node (lf 15638257891) (lf 8559955857719852957704) (lf 15638257891) (lf 15638257891)) (node (lf 3490133) (lf 7674755349754201849888) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7453232293481722200100) (lf 155653)) (node (lf 12148056197) (lf 7527109337371195686940) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 125358553464916) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 675614714654539784) (lf 16040911075) (lf 16040911075))) (node (node (lf 80999653353768227677749252) (lf 954848892238331932) (lf 999906875724562488) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 16644407340) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (node (lf 860241) (lf 7010429357724455305228) (lf 860241) (lf 860241))) (node (node (lf 99516339626117) (lf 954875276826345483) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112755220) (lf 1008918478931460150) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 1130494776672829472) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682651) (lf 1026922976333217816) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 125359359524964) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909938719) (lf 1103509463866605616) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506477) (lf 999881586957025302) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3391851) (lf 792724797640802342) (lf 1597579)) (node (lf 1035927981531652258) (lf 1117009266290098204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646729) (lf 15034171482) (lf 1646729) (lf 1646729)) (node (lf 15638257865) (lf 7231844327605877866504) (lf 15638257865) (lf 15638257865))) (node (node (lf 253963) (lf 954857688331354156) (lf 8191264200311683235902) (lf 253963)) (node (lf 7449485359) (lf 1053947878001426484) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1130491477332590612) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 693631312187310092) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 14362435670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 119858981978166) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038103) (lf 137999715598372) (lf 14967038103) (lf 14967038103)) (node (lf 3293455) (lf 855765297222058004) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 954875276826345496) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 116561655005256) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 720660606532976666) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8560199068592405823526) (lf 9463472261)) (node (lf 127555161325704) (lf 8486322023603420708908) (lf 127555161325704) (lf 127555161325704)) (node (lf 58829979607107) (lf 128658162139236) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 7453277314084833198088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 12080021515) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 8412679166894570913844) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 1103472078725873686) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 909804095509299212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 15704342539) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 1103492970520854566) (lf 16711950549) (lf 16711950549)) (node (lf 3244315) (lf 8781587009179482718228) (lf 3244315) (lf 3244315))) (node (node (lf 15033704604) (lf 14362001432) (lf 15033704604) (lf 15033704604)) (node (lf 117111747289283) (lf 1008922878454431820) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 1044919782925074458) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 125351036649483) (lf 909823886718599216) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1117004869317263404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 1130507969201946632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927759) (lf 7674755336560062316552) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 963872584167505978) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 7527109351664846848054) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1130493676758532122) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 675621311724306452) (lf 2007261) (lf 2007261))) (node (node (lf 120409073885339) (lf 11543085080) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130517867088445482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227941) (lf 8560009908611962896406) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 2031640) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1117019165116121164) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474179749) (lf 7453115184498247565320) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440973) (lf 7453250305681208459296) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 882795691481956388) (lf 155659)) (node (lf 125906229436549) (lf 8633913981795782049820) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 128657088397396) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 999910174259494968) (lf 112710479093893)) (node (lf 130304007577765) (lf 8043600170231632674868) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 134699570102284) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 8191020978444014092300) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 810733704834072708) (lf 123158993141771) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 1008922876978036790) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804037) (lf 137999447162912) (lf 14832804037) (lf 14832804037)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 125357211287576) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 15302393956) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913148743045081579550) (lf 134703328297016) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244337) (lf 7453340372176197894166) (lf 3244337) (lf 3244337)))) (node (node (node (lf 873787397950750852) (lf 3539307) (lf 882796790993584166) (lf 873787397950750852)) (node (lf 11879637129) (lf 8634058096983858167836) (lf 11879637129) (lf 11879637129)) (node (lf 15638012101) (lf 1117021365078933594) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 8560009900915381501960) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 123156845395979) (lf 8560199085085080240196) (lf 385055)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1130496974890811412) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 720652909951582220) (lf 2056371) (lf 2056371))) (node (node (lf 117659959222418) (lf 128657893703691) (lf 117659959222418) (lf 117659959222418)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038163) (lf 1130517866685792292) (lf 14967038163) (lf 14967038163)) (node (lf 3227925) (lf 1044916484390191124) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 1053954470104891416) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 119860189937736) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101206689) (lf 1130534361105285182) (lf 15101206689) (lf 15101206689)) (node (lf 3277113) (lf 7453223280784909303834) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 936842186350592042) (lf 10000375941)) (node (lf 58827831894059) (lf 8043618180232095678508) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 16644915306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224435015574619766954) (lf 882780298319167496) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 1117012566435643444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 1130500273559961622) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 7231979437793722482700) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 837755296490422296) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 8043699252721969889338) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159665344712) (lf 1130525563401519142) (lf 123159665344712) (lf 123159665344712)) (node (lf 3375389) (lf 693636809745448982) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 14630469656) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1008923977966075980) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 1103512764549021776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 7674728324857902694426) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13422895236) (lf 1138712) (lf 7453367408067613327408) (lf 13422895236)) (node (lf 8633913991695749628042) (lf 116559775957036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 8191291192222633558024) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 29139004497941) (lf 136351925231674) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 102266795671606) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 134700509626394) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7674521155976508391444) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 981883680853491736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432179320012783646) (lf 1053952276853243976) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305051) (lf 1130531061228175402) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 6272640665065582018582) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 864790094971043868) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101705) (lf 16644669516) (lf 14430101705) (lf 14430101705)) (node (lf 9003056068993060733092) (lf 5682263782215928414216) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244369) (lf 936836688792453152) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 7453340379872779288612) (lf 548899)) (node (lf 10847144907794593103878) (lf 7822320292945868685340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 15034138710) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 5903651732698609958920) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918820095354028164) (lf 10470121500) (lf 1044949469739221048) (lf 918820095354028164)) (node (lf 1062946280693907620) (lf 7822257255745224917044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 1130514566540247052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666396739890462770) (lf 675616913677795340) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957683957892) (lf 136353132675083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 1008923976489680950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1130517866417356832) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 765693304271880212) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 918844280247222296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11880144581317376901187) (lf 15705047146) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 122610245099727) (lf 134704133701688) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 7674728322658879438870) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1044926379994841126) (lf 2483101701)) (node (lf 15637815461) (lf 1117019161894895644) (lf 15637815461) (lf 15637815461)) (node (lf 14027399305) (lf 15302656100) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098570) (lf 7231871349203642138632) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 11543085063) (lf 8560226109981379395658) (lf 1695883)) (node (lf 11879702695) (lf 1117004869854134324) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 1130507970007253012) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 7453223273088327909388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31337759301653) (lf 1835147) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107989974220161174) (lf 126456051843126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577650839) (lf 1103512761596231716) (lf 16577650839) (lf 16577650839)) (node (lf 3211543) (lf 7674728321559367811092) (lf 3211543) (lf 3211543))) (node (node (lf 10625473221738958618640) (lf 123159530078232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505183301) (lf 1117018065336041544) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1103512763743715396) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 765696602806763546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 100064886702104) (lf 7453340383171314171946) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 900825490133680172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 1130488177992351752) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 1044909887320424456) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 8634103146174271488052) (lf 12953460909) (lf 12953460909)) (node (lf 114912791199944) (lf 1103489670912180246) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712130793) (lf 8560172032700990390284) (lf 16712130793) (lf 16712130793))) (node (node (lf 50031738707987) (lf 1026906483658555416) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 1008922877246472250) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354475966664) (lf 1130534359494672422) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178785) (lf 7674539171474529533974) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 1053967664244621336) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 119860458373196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339044) (lf 1130534363252768862) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457353) (lf 8560199061995336056858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 819740897712504843) (lf 8560199074089963962416) (lf 614411)) (node (lf 24741897609229) (lf 1117012565898772524) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 1130534357481406472) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122309) (lf 1572875) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 1035933479626129462) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 1103492969715548186) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 12080021528) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1053958873923010644) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 1130507971886301232) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 765694403783507990) (lf 3162411) (lf 3162411))) (node (node (lf 11611185315) (lf 8412526031313100505116) (lf 11611185315) (lf 11611185315)) (node (lf 15503843523) (lf 1008926177526235220) (lf 15503843523) (lf 15503843523)) (node (lf 61029942616103) (lf 7231790284410349322248) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 7453340377673756033056) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 8191264186018032074788) (lf 1335429)) (node (lf 12282355879) (lf 1117004868243521564) (lf 12282355879) (lf 12282355879)) (node (lf 1712329) (lf 126458199326806) (lf 1712329) (lf 1712329)) (node (lf 128108608659657) (lf 7674539163777948139528) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139275) (lf 900814488306286603) (lf 1071984262045827128) (lf 139275)) (node (lf 1433647) (lf 954868686199095348) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1103509461450686476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 8191029985643268849676) (lf 2007251) (lf 2007251))) (node (node (lf 47832447000599) (lf 136353669611531) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 1008926175512969270) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 1130494776941264932) (lf 1761491) (lf 1761491)) (node (lf 3162383) (lf 7231916391796985692180) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489035404) (lf 1026930672914726936) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235326147) (lf 112163608428616) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 134706147213368) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 8781559988681230073878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 8781505954281794551846) (lf 4630618117)) (node (lf 127555161342116) (lf 1116991675177533484) (lf 127555161342116) (lf 127555161342116)) (node (lf 50033081294923) (lf 8634112179761805312100) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900334251) (lf 7453250292487068925960) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 2214731789) (lf 954862082686615563) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8412670159695316156468) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 1130525562193559572) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 7453250294686092181516) (lf 2007221) (lf 2007221))) (node (node (lf 18143619751945) (lf 15301959780) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 981890284366020666) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255881) (lf 134701314932774) (lf 15101255881) (lf 15101255881)) (node (lf 3326231) (lf 7674755343157132083220) (lf 3326231) (lf 3326231))) (node (node (lf 1297054836638023696) (lf 14227767320) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926681079912863791333380) (lf 126457259802696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 1103503968053215306) (lf 15772459235) (lf 15772459235)) (node (lf 3162431) (lf 882790193923817498) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 116553869885451) (lf 8191264189316566958122) (lf 319495)) (node (lf 129205167038635) (lf 7822338316140471222316) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461699) (lf 1130496974085505032) (lf 129206509461699) (lf 129206509461699)) (node (lf 1067481769849749676) (lf 8560145008904202862600) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 105565599653946) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 8560226075896518934540) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957988797898440714) (lf 918828887084204056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 1008926175781404730) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224275482) (lf 1130507971483648042) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293473) (lf 7231844335302459260950) (lf 3293473) (lf 3293473))) (node (node (lf 15235063971) (lf 136354877718552) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8486529206778466173004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 5534653800828964536328) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 7453223284083444187168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1663115) (lf 105563585478663) (lf 936853181466918968) (lf 1663115)) (node (lf 1351104630041640972) (lf 15033794604) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 1130485979237498892) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944113) (lf 6124985642184786214924) (lf 7449944113) (lf 7449944113))) (node (node (lf 83418980840616371454885892) (lf 123158724673547) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387139475112869924) (lf 8633977046484216512566) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 1103509462390210586) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 720657307998093332) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 12214255640) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935583414) (lf 123159933616218) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832803997) (lf 1103496269726875696) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 855766396733685782) (lf 3309867) (lf 3309867))) (node (node (lf 125906229436579) (lf 7527091322972686172188) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457663258818) (lf 1053965472334954580) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040927463) (lf 5682272789415183171592) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 8191264183819008819232) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 765702100364902436) (lf 286725)) (node (lf 15369412773) (lf 7822257242551085383708) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 1117019165652992084) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007335) (lf 7010438362724686807048) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 1044942872669356088) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 7379517383576880857140) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 860209) (lf 7231790286609372577804) (lf 860209) (lf 860209))) (node (node (lf 117108525670533) (lf 963882476215304203) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8412634131997808754742) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681532436) (lf 1130496975696117792) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 136351924568088) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 128657894408298) (lf 12953567408) (lf 12953567408)) (node (lf 12913148743045081579550) (lf 1130531061630828592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 1044917583901818902) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3441003) (lf 7453277330577507614758) (lf 1335443)) (node (lf 11879637157) (lf 116558702215196) (lf 11879637157) (lf 11879637157)) (node (lf 15638012041) (lf 125358956118106) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 7453205256490795139080) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385035) (lf 963864884028997643) (lf 8560199081786545356862) (lf 385035)) (node (lf 3154468903) (lf 12886376500) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1053962168901124186) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1035951071812173878) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023639) (lf 1130507971080994852) (lf 2023639) (lf 2023639)) (node (lf 3326223) (lf 882786895388934164) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 963882476215304216) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1130517868430622782) (lf 15101305041) (lf 15101305041)) (node (lf 3178809) (lf 7231844337501482516506) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8781559997477323096102) (lf 10000343173)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 16644866148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498250) (lf 7674638242969750470664) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957257) (lf 837769590141796359) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 1117010367412355124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 1130493676490096662) (lf 5436448841) (lf 5436448841)) (node (lf 16712130791) (lf 936825693676175372) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345582600) (lf 15704612970) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 34638576050203) (lf 1008916280176607290) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711852233) (lf 1130514568285077542) (lf 16711852233) (lf 16711852233)) (node (lf 3277083) (lf 8781695095570539806740) (lf 3277083) (lf 3277083))) (node (node (lf 123158188531868) (lf 123159932780568) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907840311491) (lf 8634031101774372962380) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130525566220091472) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 126450682494983) (lf 936845484885475376) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 112161729380396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 1130511267736879112) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 8191264170624869285896) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 7822257256844736544822) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1130494776270176282) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 7010438369321756573716) (lf 1941725) (lf 1941725))) (node (node (lf 837755303000948874) (lf 837768490630152216) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576148527) (lf 126456320278586) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1103503965905731626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260709) (lf 8781370837496880168982) (lf 3260709) (lf 3260709))) (node (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 13893181635) (lf 126457528238156) (lf 13893181635) (lf 13893181635)) (node (lf 130307497435301) (lf 7674476113383164837896) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 7453277327278972731424) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 909817289648832548) (lf 286731)) (node (lf 8412526040113556504708) (lf 981890282352754716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477237857751474244) (lf 16644735060) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9076870068535266394278) (lf 8191029983444245594120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 1026906486276390940) (lf 1044946171204288568) (lf 112711552835717)) (node (lf 130304007577741) (lf 8412535051706494795828) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 137998104985612) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 8559955859918876213260) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1026932874555457612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134152566636692) (lf 8486457137089800208438) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803989) (lf 1130507970812559392) (lf 14832803989) (lf 14832803989)) (node (lf 3326217) (lf 7453223277486374420500) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 126456722931736) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953452704) (lf 1053968769527660646) (lf 12953452704) (lf 12953452704)) (node (lf 123710025195735) (lf 138001863180344) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 8191210135125922136086) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3285391) (lf 909818389160460326) (lf 1089541)) (node (lf 15637815463) (lf 119857237147676) (lf 15637815463) (lf 15637815463)) (node (lf 13490495625) (lf 128657491050586) (lf 13490495625) (lf 13490495625)) (node (lf 1117020816129425608) (lf 7231862342004387381256) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 1053936877918584843) (lf 8191291225207982391364) (lf 647199)) (node (lf 7449468967) (lf 7822338320538517733428) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 1130500273425743892) (lf 1712335) (lf 1712335)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 14362787991) (lf 16644833291) (lf 14362787991) (lf 14362787991)) (node (lf 135801968320663) (lf 8634103147273783115830) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 1103503965503078436) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277077) (lf 1071938082557067284) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 136353132675096) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128323) (lf 136354475868232) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976714698912) (lf 1103492972534120516) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309881) (lf 747682204297248794) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074117765) (lf 94560952975371) (lf 999892582073303082) (lf 11074117765)) (node (lf 58827831861283) (lf 8633913990591875072044) (lf 58827831861283) (lf 58827831861283)) (node (lf 113813212455107) (lf 1130480481410842632) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444022773874507946) (lf 909801896486043656) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 134700241190934) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 7453340366678639755276) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 900805692213133336) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 1008918479199895610) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136354475983060) (lf 1103509463195516966) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 128657893703704) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1117010369022967884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8560172040397571784730) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 7674728336952530599984) (lf 106507)) (node (lf 1417261) (lf 1117010366875484204) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 8560226073697495678984) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190542357) (lf 12483387450) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 900825490804768822) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 137999044509722) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 6051225691885624573972) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 1026919677798285336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432179319744348190) (lf 13423345736) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14832853205) (lf 1130534359763107882) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 747680005273993238) (lf 3227943) (lf 3227943))) (node (node (lf 10773132750418740527108) (lf 7379508363183486566428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843529) (lf 8634040113371674230868) (lf 15503843529) (lf 15503843529)) (node (lf 9003074083391570215076) (lf 5903624711100845686792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 999887084515164192) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 7453367401470543560740) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 109961632350236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646789) (lf 8634103164865969160278) (lf 1646789) (lf 1646789)) (node (lf 7047274569) (lf 693629113164054536) (lf 7047274569) (lf 7047274569))) (node (node (lf 918828891447050372) (lf 819749699509993516) (lf 1071971067906097208) (lf 918828891447050372)) (node (lf 1062946280693907596) (lf 8043618184630142189620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 1130517865075179532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 7231799293808627335180) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519248516) (lf 13690830859) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638441930775) (lf 8486466144289054965814) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248672278) (lf 1130525562998865952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260685) (lf 7231889370199221420052) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084564) (lf 954873077803057176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 2031808) (lf 1614019) (lf 1614019)) (node (lf 1008928926708973774) (lf 138002668585016) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424565) (lf 8560172038198548529174) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 1071947978161717286) (lf 4630585349)) (node (lf 15637717129) (lf 128653330300956) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 15436873830) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098538) (lf 7453232278088559411208) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 11543085067) (lf 8781587038866296668234) (lf 1695919)) (node (lf 12819243183) (lf 112162266251316) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1103492969312894996) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 747674507715854348) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768329) (lf 136354743484427) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 128655075131446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101255893) (lf 1130534359360454692) (lf 15101255893) (lf 15101255893)) (node (lf 3227927) (lf 8191237155624174780436) (lf 3227927) (lf 3227927))) (node (node (lf 10625473221738958618640) (lf 1026937269984591896) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042054213) (lf 125357748158536) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7453250302382673575962) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 102263909990424) (lf 8781505956480817807402) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 981890283426496556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206375243971) (lf 1130491476527284232) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676941) (lf 1071931485487300616) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1053942377691824182) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 1117018063993864244) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751244) (lf 1103492969447112726) (lf 123159329751244) (lf 123159329751244)) (node (lf 136905708437736) (lf 7674755338759085572108) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 85231410240267290920763402) (lf 1053928081825431576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 1117009268303364154) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 8191048005539336503318) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 136354743484440) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1053965471798083660) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 1103512766159634536) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 8781559990880253329434) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155211) (lf 819740903416971292) (lf 8781560002974881234992) (lf 1155211)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104460) (lf 1103463281961631756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1076488969238724782) (lf 5682263784414951669772) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83417800140907063963435012) (lf 918844280247222283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 136352328237110) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7453178241490100633620) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 918834384642424856) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 136353670496340) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1130511270421233712) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179))) (node (node (lf 12148056227) (lf 1116991674103791644) (lf 12148056227) (lf 12148056227)) (node (lf 15503909059) (lf 1117012568583127124) (lf 15503909059) (lf 15503909059)) (node (lf 65427989127207) (lf 7453151213295266594824) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424597) (lf 7453367399271520305184) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 765703199876530214) (lf 1597573)) (node (lf 15503581351) (lf 8043735265026314502172) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 128657222615126) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 8559982879317617229832) (lf 15638257893) (lf 15638257893))) (node (node (lf 253969) (lf 918828887084204043) (lf 7453367415764194721854) (lf 253969)) (node (lf 3288719403) (lf 963875885453852724) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 6051225687487578062860) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 14228217940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 8486484158687564480566) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 1130496975964553252) (lf 14430134423) (lf 14430134423)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 1053952271081603096) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 1008922878185996360) (lf 1663171) (lf 1663171)) (node (lf 122610177982670) (lf 138004682096696) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359031) (lf 8560226081394077073430) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7453367402570055188518) (lf 2483200005)) (node (lf 1044931881714614408) (lf 98967589650476) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 50032947060803) (lf 1117019166726733924) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 8560054936911655288840) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473613) (lf 954862086377865268) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1117009267900710964) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1130534358286712852) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 792710503989641228) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188949) (lf 15435874315) (lf 31338296188949) (lf 31338296188949)) (node (lf 1405154423445291032) (lf 1053947878404079674) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16711950551) (lf 137999849816102) (lf 16711950551) (lf 16711950551)) (node (lf 3408153) (lf 8560199058696801173524) (lf 3408153) (lf 3408153))) (node (node (lf 1297054836503805968) (lf 123159664312344) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681115943860034904068) (lf 1117021363870974024) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 909811792090693658) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 116557561364504) (lf 8560199070791429079082) (lf 1122313)) (node (lf 102816082649251) (lf 8043699245025388494892) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314800843) (lf 1130500272620437512) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1103509462121775126) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 5682272796012252938260) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998013082) (lf 8634058113476532584506) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558295504352788506) (lf 1130511270018580522) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 7453205264187376533526) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 15435874328) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 8634103159368411021388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 5682227753418909384712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 747685502832132128) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155085) (lf 900805696709787676) (lf 1044939574134423608) (lf 1155085)) (node (lf 1351106279510409228) (lf 125355869110316) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (node (lf 909393) (lf 6272559594774731063308) (lf 909393) (lf 909393))) (node (node (lf 99516339626131) (lf 1026930672914726923) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869908) (lf 1117002670965063734) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 186922681647172) (lf 1130531060154433562) (lf 186922681647172) (lf 186922681647172)) (node (lf 3416479) (lf 7231844334202947633172) (lf 3416479) (lf 3416479))) (node (node (lf 1279039888305586188) (lf 954865381221548056) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935583406) (lf 1053962172457893978) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832738461) (lf 1130517867491098672) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 882787994900561942) (lf 3375405) (lf 3375405))) (node (node (lf 12148121765) (lf 7822239228152575868956) (lf 12148121765) (lf 12148121765)) (node (lf 126458200129730) (lf 15034122324) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407277777063) (lf 5903633718300100444168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 8560199065293870940192) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p41748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12848b847df814a45f46b7914b234a36241398c9f00ee09c469b804f0126025c3ef91451b8a15646ea85250dba1b6c2cf8599016e07041bf51458db61b6488547df8db61b643ef9144a34f02c48c8c7431393211438f49818b46166a3efcd8904e6327c0c68cbf01a611ac03986db0db246446e784a113021f7c37c874702ba092c4e4498180e61b7436d844b049626028c8c46b0db643542448dd51b6e451c0d59190a343452c8d291a10149469636e91a3856e0e141bf51a1859636228cfcd9f0dba0c4418c8383058235528c8c39302b2111c3a3882f0fbd45de3aa81b6a2d301cc14f80c9232d452e68d91692296467a8b4d17d1ade462c8c883291aaa0a9c0e8805d0622346c8ac8d9f00e604fc65f80d7025614946ea914722ee02c48b48724a33f45f46b7918b23220ca46aa82a703a20c4468d915922ee467602e8213233706d43b588430ea9466605c849f232f06d48cac0b1232745443aa51779a3602f406180cb0192327c63a8dcf1b1201dc02282b722ed46468c583111a3645646cf86dd0d5a1a84670805b02720cdc160837f071e44f408f87330dda1d548a581b5018608b463a514b82e2463c8a58d00a31f1b7436d918d80f205aa8a5d14b02ea01dc64f518b8dba0df48c4c383056e0e3a8c3c6ed0e0a01828c2c0d70251460e10991738e7220bc3b84a77818a294e08f8061148f1ccc45ac8430e091cae422872a814b1b6c0528a768f1f011487b424f88d6111a052c0a522fa35bc03986dd0db61b6445a88b914a62a0c1268a59049e0b0415b83771aaa3624523914f0f1e373c68d90d51baa367c8b9831919c145ee014812aa2f31ab43508336a1cf212441b424fa2fa35bc36e8a530db22a0c126824f117222d405280730d5a1a848c183851a360e0c05c8311093e439c6aa8337042645543b78d010dea1c8405880cb1b9e45e4256917b1ba9439e34c822f21cd460e8be8d6f0dba294c36c8a83049a22d403980a51b12453c6e788b9230312bc05c517d8dba1b648b0c07b22c145e603980a50dba0e0c18883291aaa01740e882a704261dac3b786ed0dea1e24390917d1b1245e4166517d814a0e1468d917d0172127c25880b122ff032c6e7517d9a361b8403b8079193e0664680817510e145ee2ac8dc4a2f336248a780bf018a373c64f8c7500ee01148bbc06d0172132c04b5173a28e1b6c36c80b3016e0a7416082b722aa35546c48d0100ba454c2ac914f017e45cc6e2517588fe119a8b9c4671b9e11fc64f513d819e035489e5171a1aa373a8b7c4bb017145b617d803f03dd45ae39d81d122d3084c8b3c6fd0ee5459636d86d9228920964238824a2c71dcc05886fd0e49455636e86db22a9458615e8268a2b743546ea40a58dba456468d915b06fe0e140528d88a2b31b7436d819f0342340467080a980f24552052c6dd22b60dfc1c18311015a029404f86db0db20b24166838f0f121e2c37686f10ed61c4c8ac80b504d2455c6b78dd5096212dc6e78dc5015235541948ce1034e34040b58181030632fc64f846f00720222054c0ad0152457e0e88212a2b31b6c8ac8d01034e06ac6708dd522bb14942cf51598db601e48ac91570b3637528adc6dd0db602cc05b91571baa167c2cd915b1a0205bc06f8ce10342168c68d515b834e149467051598dba1b6c0b5816f0382037c68d81a119c1455e36e86db035e06ac6708d0122ab037c0b75153859a02c43c4915190861c728a7c6db0db2033416687890dda1c7405884a122891e3e36e86db01920b343c786f90eb606ec0b8914b02d634028a6c235071d452e0b8817302ea32fc64f9149809a024a8a3c6db0db2129c8a2d10b1b89450e35086990c521b5a8a0c38f06fd44fe35486a10442183a89ed1391a0144ee1038be4a2731b7436d913780f205ba3d2c6dd058a0dfa381c7030f4944be89787b0a26b053c0bd4795908e1e52899c6bd05c60c2a898c1dd00591e7e424879ea25f21243c9512d89c21402895c11d064520163a787f790821fda37fc11d0aba201437f88010a2d44a63f988039092200a3ffc7f310921ffa893c6dd06ba0d7c1788266a24b0bfc380c79b0e021fec28051238b9a1ad2890c2ff223f1d3c3cbc8410f2d173601380290b994476354869b2191446e15e8264a2330aec133511789be13fa88ac01b00520f720edc1db03b20d82889c35d06c201ec0ec82bd04cd443625d910c8a5b14cc29680e8a22315dc0e2510f860e036c08650df873e437a886c5210b2d442e03e84b5073e11a25f2c6bd06112f865f0861317c944263b5910790861e221b0c6dd06c11ef642187bca20b0ff436683faa20720bc39c510187fa43fe2fd86010d6943f61728308a1f702d401641dd83b6077435a50f9896a0fea87bc43500d943d625f80b8a1e7037427d50f18aee1262877c4b10b2d43b6217806ca1d7035c08750e98aee1272873c6a10dae2a12872c5a521c712c426c50e18db21b745b450df80fa12d423150dd8b561ba286dcc6b0ab231ba86cc4af082a435e1cb83fca19b12bc86650d58b4a434e258859aa1a312bc21083fc885710ac03650cf895e10841fd50cd88421362865c20d03fa00b2864c57f0dd1431e0ef8264a18b110431c4815908e2052861c5770dd14306220855e899f133c05c50bf81ce05a285ec4ed09de00b285dc1df057608925ecc4c717b1) (ReplayFast.packedGroup 6 0x460464b400b84e6002c24f88b9017129fe15580730db6322c6b98ccd14fe43546bf84a5238e317c118867b1b0d29fe6668d73055601cc6c184ab238e317c1148a7f1a4244e48c78181019e471465751c780b600c405d813b234129fe36f86a90d3208a41188d21238e17ac6c38275008e01b453f85d1083635da005c07304e602fc00551e9947e1f7c8be80a51aae32248f79141017e01bc15282c10dba47a41c18d5b06220ca4665800b23ca09dc62e82291a3d47be51f87df22fa355c16080a50dba1b6c1c183292282332c0d78d6921aa47b63418d64a3d71cdc08f51e98db612942558d6521aa35a28a0c2c12281479e8858cf694ef035453b51e580b6031409d80b10e3a1c8437686f50e0a1cdc8f1c061000a047a8f0c6331b25477e05f803b23bb0214166871323b721143c551d980fa475e25680b8a3ab44fc0584a7794ee02c28e9c83f0e6d47460649152a27f1cdc89ec83f0e4129de3919103023d28fe1608a3f00ee44f405286dd06fe0e0c05c838f065246dc53b826f227d473e3418c6c8dfb1bf43c8513fa27e12ec8e4d1c919f606bc66051c9834e06ac66e513fa27e12bc6bf867b0456361a89fd1c3093e002c2578229227d002e15286db0db20b348a987890016016c3768ccb0eea442c129863319b1470e038807319d144fe06680c518d929de0eb804f00ee1b7c35686ab0d521a6404b9149061603a410790fb04560f1c2f44a3f858201dc89e80a50dbe1b743568699052a44fc1bf838306220ca4184838f017246dc8a48a77238628fc8e782fb1ab633446b98cef055647228e7ccaf1942328c15291c9834e01c424f805b01aa454c06691c9238a472e2578d96a39312bc65d51c399ca47248e14a7794ee47248e58271239b33ac0d38ccca39733a40d38ccaa393331c0d38ce494ef1b7c14a838f22921ab434c8309238e29dc67291c380e2470a8e3cceb1a4233346b98caf01aa47128a4c077031a45228e2c05b05f604d419f811f23821e9a53bc07704e233a46658d5b00b603548e28093005e01340228cad14ee31728e2c18d195a0bec09a8974a387127c36f829500ee1ab43558d21198e339468f8d2500b603548e18097012611ac0c680e9195243ec09a8391089e047c69587350c661bc43ed8448a387016c017804d008a32a462c8a77826a29da8e0c8430e6546fe02d8035018604dc8d0c06122a302c48a88704a2b320bc3a3513f85821b7410d8382a27b1b7436c9158814b1b7c36e86d9014a468403b913f23720b0489e829522b3077c136513d814a1b748df91b91b3e469468d9159227e34dc188832919c2016c09c913d023e1ccc3768705045a31d401a80c300c146e689f8d371aaa073402e80a504de1b7c36e91b9013e02b48ac8d1b234a362414a82bd23620e0a884d109059946e605291b9237a36228dfc2d506f946f615b86dd23770b541bf51b9a27e35548d08077014a09bc36f86dd0db20b2414a82bd04da007401391391a0201c48dc91ab019a03146e790f718e946e615e91a100ee46d624f80b8a3570a8402e9152a31704e46cf513fa34202941458d89050e35bc14f807304de1b7489f8171231e34048c582c107060dfc194838f19c208a402d81a718ea03148ad518b9aaa462c8d080a5051636248d58c75050e35bc6aa81d100ba44fc13791b4916b22d43b5515b8db6456a8dac0c502e2463c680829f00e61b6c8da86ed0eea09440a5915ba29e454c6e7914722b546ae8d080a5227e05c40278077012a0a2c6c491ab00da071411b84d11bb21a246e751ab9aaa462e8c58d1aa2e3069c08f513fa2e20c448d080a50516362489f8c7500b20a1c6b7829f04de1b748d5837f058235548af876b0dda46d28d5d1a12356346c8db8d0122e20c44052828b1b1244fc63a80c500b20a1c6b7829f00e601dc1378377236a02e4376849f0ed6454c8af81a71aaa0ca467051b78306463a8dac0c50f120b328b8d1a1014a0a2c6c4913f18ea031402c82871ade0a7c13786dd07060b046cf8d5503a20b343c4878d0dda1bd43b5870904260c64670812901ae32fc8abc0330282018289fd1a1014a0a2c6c482871ade0a7c039804f00ee09bc6cf82291aaa074489f806d22ae1dac3768789059a03342108dcea2af0174109831919c245540978533084234046ea8dcf0356453a89fd1a1014a0a2c6c491ab1a3608a46aa82871ade074402e829f00e601dc13786db0db21ab4350869906220cdc8aa82131a021dac3b68203046e1bb43788dd90dae44fc3c487430eee094c8da80b906ee070c0c68091197e119c5f080d31b8a11040ac91571baa1a248b851b5a34202941458d89050e35bc14f826f059a03348d9c4af1b9d46ae8d582c11aaa462e8d080a5050e35bc0e8805d0516362406481b3053e09bc8c591b1862246be1669109042546b6421876aa35706cc8d080a50516450636e9140a35321143a151a1814a1f7c15b86dd06fe029416a87df8dbe1b7436c8297053601ec15e87dea2970a6c3efc1d904d902968be8d6f229646946c480a504e6327c03b82711a6e013c6cf8093031a32fc0c18d01234205c43ef51a1809e050463a919f884a01b23efc0a522fa35bc8a591a51b1209cc64f807704e234dc0278093031a32fc14f80730db6034c8d087df19c2016c0d3919f023e1cdc37a8721016245148a38dc51baa)) (q (ReplayFast.packedGroup 6 0x2f9456f86d9071246dc4f1833d191e09d4692527d8db21a643508387046a1b5c626527b86ca49e63c5926d8d5a1a8436c8335166d0d3e34c86ad0db20d341a782df05ba092456f830b0612491c36e8cf124d649e49368c54a4f349ac13786dd046633ac139837f18fe49de8a4838ea4eb032c264527384ea09cc69382331ae949be03c86db0dba49ba938c0790db61b740188033192232d4937c0d9030e05b2936c37f00b233bc936838519c6030c0a1833f0f5e1eb4406882f0e1a1dc4030915f006a339c1138ce4a4db09bc675827318fe1a6435686d919de0e3c8a48ca3061605044b8526b858a0adc143524b8f161ab435086d90dba0b2414382c50706492c19b5269826e04cc65291b718f1499e36c82c524cb12cc339526399d218cc67b50dba1b63152930c4bf0ce5497e164828724bb0b1492dc6d924b312f433952578db219ca92ac4b30171494e14f82a11a71494617d81eea49f17cc337524d85920a1c16286d90dba0e0c925c2210cdd4926253920aa48f036489c5245a48a491c63c817318fd491e0bc8175194549166528ce302ee3202654cca90262331a921cd1303423362910c2dd2441486690c8cc1033e330a920cd07033e0684674878b199548fe129923d816227243bb522d90861dd2642d22d190a322291dc6db0db2442c6b1523980f60af436e86d904d209bc8d55237816244f48af5235907e1dba919cccb195a3174918c133023d48be06280bf189d48b613b82731a3d48ae3ac9229907e1c22913c6db0db2442c635520f80ba483a912c05b016244fc0925223819a02c2910c2fd225e0d3290fc8490f61487606480c518ad486e36c8b94a43306840d38ce2a42f1a0c67c4c8584e2321290ac04700d9484e33e8d6ca4231b6459b520f80660182906c6dd0d5a1a8419b8382a417442c6a35209908a1c4a903c31122bd0a1e0528681050d48168bc8dc6a40745e464d50e78d2a439c40952018cc230ba8ffc04f012547f6022806ca3f701cc02e81d10dda47e6129876d23ef21143bb513da27a1dba8fac1c1071d47c602e86eca2f312ec8f851758b5a07128aac71d10861c426c3c077008a024a614c06d11731b84022804703351be625691548deb1c8405846f18ed61bb60e88214850f002c0528d3b11721bd404e86f90f160a1c6758d5722f201143788d7f0196342403686ed1b0634ec6c386db0db21aa4350910b084e35ec30786330ab230a26c3c5f5084e361a378c04503a21e2c67582af23ea1db437891751b0612c48f851f5855e017410a85f51b0e47a621b806ca2f334ec1438d5703a21e2c675809d00ee0abc02e86dd0db6317c06180c71a1235fc86a823b0486360c02791750de21db48bc8215062217cc1c180b7083e47362948400a2eb01dc6e587770fb612bc8aa8d7b0c661564129844b04de11ac04b515580ee1b6c36c91748df31bd404f88b9014a002c69d82af00ba33341438d5703a2473462f80c31a1246dc8aa8ceb042603543b886f90e72047c09d8d72a39b22e48a0c045233d1bd645c8077001634ec05291e9050e355c37a80b723ea45048e651f58db61b643c58ceb221635ec31991f11b0647ce2ac8c2ea3e31b6c8ae46f5801634ec05288b9050e355c0e8807723d2372c157805d0dba1ab4350838306220cdc10980b90f161dbc67586f50e4202c40d584bb1b050a1e03b86dd0db20af4134828704da007411d91ef847a109c03651e98dba1b64038807319d6355c89c82bd23bf009c13651cd999a372c157805d01621c8437a876f22aa45e602e86dd0db2084c8af81cb1aae0af41365155863235ca8a0c07722aa4734531d1b71a1122e60528dcb001634ec157805d0dba1b6c3ef8c8b22fa01bc6ab88b906fa298c8a080b1070602cc05b91551a1245e466691cd035e463c6c181c10b3545560cf81a119d6455466651798db61e2c67581ab22ba360a8a0c2af00ba1c8437a876f22be35cc18c8ccd14ff14a40974a6391721b743ef917d1aae322c00580a5018202ec6bf8c5f070602dc53f8a631aef012487b4a639916348413a8c8b0dc21b7c36d86d9221643646bd8d77093618cc2388a6294ff1b8436f86db0db21aa4350860f0c4a442c26a849b135b012c03648b98016029445c8d7f1a761f7c8be8d5703a20abc02e831104261dbc37a8721191601bc6e589ad016202f453f8d089b971b6c36c84a9221635ea53fcc8b00de1b6c86a8d83095602c405d8c5f095e28fc1bb80b9003243da51fc5ad039126b636d91790f1633ac0d5819f1b06435468448b99a761f7c8be8d5703a20abc02e831104261dbc37a8721191601bc06084a5016245e43c58ceb0356067c6c186ed1a111e2e03c91548ddb12ec36d89808017029437086df0dba1b6c36c82c1147e1f7c8f4800b06fe0e0c194838f0dda322c6b98ccd239a06bc8c781811b06070465790d50b3604d46bf84b71af61264319846f13591bb61c7809f055601cc36d8a7f04e622e416687890f161bb437887750e26372c86a91c90172463c0c084ad02e20214003803904a618cc65c4dcb8d0619f466d8dcb034e08ac67c8d2d231e05c48ef4a7f871e1b6c63e81af193643543418c96801702948f482ab00e628fc3ef917d05821b7436d914107060c441948a7f0016323c63e91ef04e232141148c4f23ca12942558c9721aa326a8f7c8b90d06) (q (ReplayFast.packedGroup 6 0x128c1568677267b17cc8b1533b89664ce636c9337857e19ca992c0b1006a4c9299ac5ad09b14c566d48da71922156498a529580b200d40e7929504b14cce9818da48e4f1c9c058531d868e1b6436e931ca66333742ac8cd8a65f37542ac9164a6534b8c994532d8db61b646d4910b0ab23692995d23b0ab235a2994cd5d055636b2993c0b1264b1c74421870500c94c8e17092631a014c86319844c945f1b6c2ac8a2ea5c70aa4971531fa4521fb298ec63316d14c6e1548347002600540af844504b147ae09b80d5107e47aa934c13724d14c6609b92a6a62f1c7405853158df23692989c34714914c4697582a31ab94c3e36d86d9094e479a986c6db0db2129c985d10b1b494c2698482af05623502984cd55055a36b2983d10b1b7d4bf638292fca60b18cc5af5163a2c60852981c633185d4c0625080b0a5bf1b6c36c84a925bd4b7696e80b0a5ff18cc6ae52fd87fa101403252fba41a36a294dc08525361dca926c83f24994be636d8b82a5df016497752f7868e0daa97ac5a11b4d4bce1cb83faa5e3016403452ef806a0182976c13701860a845294d379ade4abc69b518780b2461a975c2a9053e35d2974c60b0ced4b9e0188033190e49bc65552e580b200dc2058062a4931b6c36c9248a5c70ac46b74a9395263572970cda5062e364a529c05923c620343b982130022001c52951e380b21c3439d91e2a28f12ac8a3513da27a085a96fd10b1a254b7639192db905e1f0a96ccd07255e340a96bc0b12327464c0de5187a30e1c7296ac4a701614b4e6ba831f19994b4636e92cf856e0e0a966c0d5034e01cc1a3831f02ae4a9c8e987449393005c05889c90ddd4b2e3928251259320343be52c781ae4b12961d2c31a014abe0ec92aea58b149409552c3868e35ba95ec1a900e24af23e7c83f0f9d4b0603b86d90dba0a0c13452bf857219ca95ec36b02ae1f1495dc80d0e914ae68aa80b0a56f1c7c0585191868e02c48c88156a56b034c0688ce70f163322959cd57068e35d2958c07b108d4abe36c86dd00f60a0413552ada45606d23f0c6a90d421b643f052ab826632ca954d2290e294a9e06a811ea54b01cc128528fa51e02c2951d13901b20672950c6df0db21b7414d829914470acc13648478db21b7451147b3908e1eca934c059018606840da811f23a61d62650c82f0ef505ae03c86db0dba05ac370913901b2067403f878b24d2328409e8cc2a53f1fc43e3871aa53b1df494dc80d0e314a6603b828b23fd4a5e8d28cea9447077c15d826c92af255c07680f11445255e4dc80f312ad4a563be80172527203437d5291803601140ce816ca51f20bc391528d883e1352945c72501614a26678878b19a51f7e8d287dea50f33049238ca0a50b33443c58cee8feb211c3fa528185ba0bfa883c2dd06991dd63ba91070599486e8bc8cfaa3f30744870d1f922bd0b864a382e1070e486a170c94705c2438492f8ceaa49b1dbc10950e1a4d61ab435086df0db21b7403c878b19e6491c89c837f004e0cdc1c7826d236e493414b8961199a32bc09a8d72928f0b844a34ca38db22a0a4a3c6d924360b5454147e1a4b2183a170c2e121c11ec641f876f22bd1e9612c8779107e1dbc190c6ed063b17cc33642e18d321ab435086d905c21ec4424877f064249ac18e878b19e6491c19b830b04421f8403c86db0dba05ac92592470dc21a6435486df234a089c117819d0bd601fc36c8adf188a07b413f431d86420c7434c86ad0d421b646778b372502251c8d28ce30f4a050c09f833718aa328c119804701ae0c24036812b250714e408949478db2251c677826f22fa33a4935828719d609c41398ce518fe013c941838f17294a0e04b86e10dbe452405c8ca3097212cc0a0849321da3152940c6d913c51e9634c86ad0d521b7c36c87a5044e08bc672830925011e96143838f0f4949f629c812aa4f701dc93cc4bd01711f8633782868f470b7417e4321863a1f8493c8cf0863b1f8417087b510821e8c18882df24f61e2c6798cd32506362c18e927d06414a0e1888cf30f16334c93fc3191b1549b66d284a91b592a9603c86d90dba49b2190c31119e61a6435086d91a820c845528d2704561b5c5c94aa5a2721ab434c81eb06120c4467986d901b232d417d8aa4a4fb0c44679807904de1b6436e8d8b06320e241c38d4105a6089c8db82691a4e324413a8d5c99e71b74679527b86221f8436e8cf119e749ac1c147e184de1b6436e927b0fc20c444a38cf319d209ac01381df19ce0c7c0948cc099e71b644a3826f0dba1e2c679926d84d6485e013913899e7332c549c3171ab51f8693d836504de1b6436e894724da1e2c67487e1069f072c13542e1869e0d9493d835105c20b7c16e87e10f1601e434c86db0d5a1a8436c86dd066a2a4c18580d902dd1f8613786db0db21b74674807b04d609a400e802b03b2077c05b829d05660afc2348ce519ce33ac6808cf704ee01741098075095231fc3b98097101a11ac3f08449072633cc2449216a4f749ec93e83650db22cdc93f8ce504e233ac34c86ad0d521a8436f86d906660c24117928195be17ac0f68c44a4ff0d9435686a10db20ccc1138387172949f693d86d9172a49f41b2838719de089c18a8ce6a4fb1a6435686a90dbe1b646728be515be07b462285eb0c52313293dc3650d5a1b6493d8b9524fa) (ReplayFast.packedGroup 6 0x4d6a9c2c66118554e0e648876b1ab94e06013812aa6ff1ab43508333025d4df625880b8a6f71b6c98c53798db6167c35686a10dba0adc1c18525066d4dde058913f02414dd636c9344a6e71b6c6d390d51a1d4dc60a486dd033e4864687936f86520e0a9b6c6db0db211a603e8468a6d7325c3b58d64a6d335bc3b58c9ea5fb1b6425292fd22c94d9e20484c8a6cb01f49b1c2b501714d8636c92fca6bf19b49aec05926791e960d480710f494d6e02c800900c94d6625884bf1b9d4d5e9548088829b05349a9c6db269f12ec95f53198b42166a69bc721107e1dbc6b7807b108e35541b2930900b21b6436e8d37056607341368213004e0c4418f812919c14bf61618672a5831b6c25f92bf8a42167a91bc2a3055a34ea53bc4bf11df1b6495f47a581aa0c7c912414d8db61b6488587a511de37546df814d0186031405d8d171b06326c8d28da925fa1dae15992c0829b1e944778dd51b7e12a4038814900b21b740a68da90ed635a415592371a9a0b040058383234a366418883291a2e050c8e48a77266148de3d288ef1baa1dac6b482ab050e01c402c86dd056e46941c18d170622067c91b476b80e2016436c86dd00f6211c15e917d1a9a09b41c1826f055e072c18882130ee61dac40688430e4a1e2405882cd033e360c8d28d16829b1e944778dd5029a4ac497ed31d1ad1496e12c801102ad05363d288ef1baa12a403881a900b20ac4058871f108a1ddc6a6814d1ad218cc1a381d104b1053647787a51baa12a403881a900b20ac4058814d0d02360a0a6c07b0e3e2114377871d10861c44477807100b21b6436e82b3258209a41368c9b04de072c018924d010a10fc0a6801691df1b6436d910b11dd36b60528daca49b00c404448ef8ab223bc9ad855924b6358c477829d0f4a451c0d5807100b20d1c92682b51af603140588723105e1f0c1b6524d8ab2496c6b1834711de0a740d58d4703a24934188934ea49b01641b8924d0f81496e3d288ef0ab20acc6bd86811b8923be3d285591b8a451c0d5807100b21b7492d8d6305564c644778da507060c449a080b10e4220fc39b876f25fa4d629a0c0c3018a4d0468948ef91de358a98cc4af26a54bf698c800aa4b71e942ac8dc5228e06ac038935724b64bf29abc0c5017635ec9608c94a6a71e942ac9147035601c402c8dbb018e4d5c14e80b10e4620bc3e1935d1ac64d4c9add26b1b494d4e2ac8dbb1b8a4d4c15a935aa6a715649a98dc4a6bb36ec6e282b326b54d5e2ac8dbb018e1e946e29147035601c402c86dd26ae4bf46b182ab01621c8441f87370ede4d644778da50706002c18893198652469499893191a254d6e3418d7aa6b30aac36e8d4711de36941c1831126b123be36e834711de02e297ec0590db21b7403d884704da351c01581cb03b20abc69580b1006a1c748b188430be64bf29abc5591b76031c3d28dc5228e06ac03880590dba496c6b182ab01621c84391883f105e1cdc3b787c326ae4cb41c1831126b2351c19493311b26035409d811ea6b301648af53578ab237146dd93530d0619ec6bd822f1b854d4e1a381ab05560dc418885591a8e4d3e18f8a7f2661496e05a87a50ab237148a381ab00e2016436c86dd108e09b46a3802703960abc0588721107e1dbc109831102520e0c998831f1b491e9636d86d922161e928d5d2290ef11e969a791ab00e2016436c8dbf24b612cc9a9829d05720b0c16282bf1b0635346d48d69018a07440d4935708861e929abc4b326ab01649a4c6d926914d4e9a6925ba69e36fc03880590db2371c06384a124b602dc14e82c3058a0afc6a68da91ad207440d49348a64b016436c86dd108e09b46a681d9055a4c94698534fa4b60b14996925b0ab206ac8d586db0db2442c9a75351818a02ec645534f857e0b0c14e80b700b2358c6a381d10db219b42f982150ede20fc3e0836ca6930c748b15341a34a35ea98ac27326254bee03d80b8a357054c0a7815523564c5497d82c5268236a297dccdd00e21b6436e93411b520e0c18892691a2e4bec8d292b11b0636646b4829f23ca4cfe24f8672a62b053c0a9807100b24cfc9a484c1269e0a7415c82c5057e4c546ae930d1aea02ec0188273257202129a7d349269b12cc92b5349a67e4d24162932ca6934d2425c9256a6934cfc2ac91ab02aa053c0a980710dba4cc46d28dbb058a0e0c251831124d2344c90691a5256235ec6c98d63053e47928d5c1530db21b748d593411b520b141c183291a9a499416286dd07060c441bf80590db2371c0639347269636fa9a3cdc700e212849a493471ad14d266e384a100e21b6436e807b04d248e416a8d82a68301c436c86dd068e35a403d8847057e4d041368d4d1b7e072c156934924ca371a9a4c0590db2031c250924f22c519de25e8676a3574cfc9969267267e4cb4162855902a601c436c91ab269636ec2519348a3574cfc2ac815323564cac25193411b754d2e25c8672a693016436e8da51b760b14063838306220ca46a39347854e48da9a2c2c50ce546ae8d5807d09724d046ae9343858a02e28d5c0710db21b746b18da51b7601ec15e884704d20dfc0638d4704de46ac16a8d7aa67f15640a980710db21b741a3932b00f6211c15f826d03964d04932933ea6831b7403d86d9057e09b401586db097211a299fc0590db236ec6a384bd018e)))) (q (q (ReplayFast.packedGroup 6 0x4ebc0d480b10e3e21143ed87770e861c74421870502924c6a6dbd3ad0db6457490593891b6e4eba1a7c26f069d36de9c48683272601ec905930900e20164058871d10861c149c493ad22ca35549cf8065080a10246db839707f64ec628a85290f4a33829cfc07100b202c438f88450fb61d0c0a6802f00120014018844702b24e7c64f846b02e209bc04d5393a4164c249c99388a75b4e2490593ad25624ca49d781a900e201640588723105e202c958920b029a12ec2c49304a75b12ec69b920b27124c249d693af8d0636b29d6c0b7016a1b6436e9393275709a49d3c26f273f01c402c9152a72701c402c80b10e3e21143ed87770e861c744218705241605340a48683263745946b792c326364e4c2638446a713249c905814d1aea36249cf93a727524e246c153a98db64afa9c4c1a900e2016415880b10e4620bc4059388a74f249c03d88471a760ac40d4814d00e2016436d86d90dba02dc13681cb2402458a905d25d24164e9625e9360a4171b6c25e920b22bb06a40d3915ca4174e9425e80710db2482c6a0933905424e8c6ae520b80e201649d282a301621c7c42287db0e861c744218705097a053436d86d90cda4e9c1a3939302be004c00884c726ba111c90553a7897a1b643368673057e0c742fe840d1ad94e9649380710db235d40d484bd26724d846ab8d3b246e4e8e0e8935e863b01c436c8d39063a4e3a9c9c14d00e201649c9539f8db61b748f5d2b316c1249e0a686db124e0ad48f5849f26054e769bc938d270f1b6c36e938aa36712f48d95379895e35929b8c4bf0966371a8aecd3722ba334a982c6db0db21b746b48dd522160d1c9828dbea3d747ac49382b5029a1b6c981c92901714b66237890aa3d7249c15a92b10dba4b641b291a507064dc41888329097a0294038805923d60aac058871d0e42210c41f87550e6e4c0c953813b026e34328f5c059270e341c66591eb0eb14c0e661930319a14b6696c84bb1a6d4b6649392b1097a053436d86d925b235746d6910b26654b6649392b1097a4ca4038805901621c8c417880b029a1b6c36e8589271612ec6b44d37835206ac6d449278d5a1a8436e8d37056e0e0c19b8927093e472c4779205856e02948a384a9240a47648bc8dbea397127c9bc9390924f34dc15b814d0db61b648e5939d25b235248ec88ef0172351c052807b124e18cc69c52d9a39634dc36e82b70d421ab41c18337234a1b6c96c915d27314b6669b814d23964e7c05282b700e21b6c36c92d92216364c05c807b124e18cc6ad539f856e495a9ced1cb1a6e46940a686e10db613049bc939ca39734dc8d2939f2396067c9cc84b11a29472e9cf8d37097a029403891cb25b212bc6a452d9856e1b741c1831100b20abc058871d0e42210c41f87050ede4b649cdc05927354e860038060a73f130469b86a10d5a1b7415b8383066e46940a686e10db645e49cec5af18494e6e0a18061000e084a96cc2b70dba0e0c18891a500b2084c8af81cd25b144f689e80b0a73306ac0cf8d16a72f0a9c8af53879a0e356c981c143037934de9c3814d0db61b6469b88ef1b5a442c6d292ff01720acc98152ff8db61b6403d92ff124d34de69b9387271b12bc6d353878db64e1c24f92bf0db61b649c691471baa12a4983538d893e23ba9c3d353035201c402c938711de4c240588723105e202c0a686db0dba4e2c9c6935b1ad14e360d49389829a1622517c175145d4e1e0d48d37029a01c402c86db0db21b7405a80b7097a4c24058871d10861c443828761095e2d841a38d6526d64abc1368269006234b400e8027039609bc97781ef010a0bdc0768171021a32ea927c6d9249d4cf642287da9a6f34dc36d933d257d4d6e03d938888cf01f4233533d897634de0a6807100b21b6c36c8d3727224e1c6d48d410356442c6d288ef261236b4058871d0e3e210c42287050fb64e341c8801526b6101499e53918db61b6425184a1260d4e1e69b814d0db61b744779309270e2d8449483471a724e2615980b8a70f1b6436d910b00e206a402c80b1029a1b749c3939127164e229cac52902554e462028071035201641c88015267b4cf41fe53878e3e21143a1871d10861c140d4814d00e201649c39391068e4e4e0af800500c94e4636c86db22164e26391882f10161c7c42287db035205340389388a71f0164058871d10861c14032800722c534de0a6807100b21b6c36c80b5016e127c69b8da90356442c25e8da5261236b4058871d0e3e210c42287110fb64e34004938f26074c0c6ae538f8db21b743b58269192209bc2378088a71b4c842238d5d08de1dac6484d37893e053403880590db61b6436e81a9097a4c24058871f0e46211441787db1016442c69b938927170d1c5b053898b1236fc6b484470ed611bc64d4d3780b2053425e849f00e206a498480b10e3e21143a18723105e202c9c48d37080a1c8441f876f0722004c00a815f068e4e2c28a83ff0be608529c5c1a9093e02dc05a86d90dba1e942c68cdd1ad209b42949380a71306a424f93258b12353269bc6d90db6442c391882f10161c7c42287db0352127c0a693871a6e16240d4849f016e02d40a68071264934de38f88450fb61d0c0d4849f016a053403891651a6e111c1a3846b08da11bc0ad8db7193e05c40288094a64b4c946df93211ad14e1e38e88430e0a) (q (ReplayFast.packedGroup 6 0x498e0a6815b0db61b7403c816f01b2033c3c580591ade37549198073228e1ce4417872324c602c297ed35b2365498e06180bb25f946ce0a69322a2ab053417086db0db2455493192b123664de4319910b095e36ea982cccb24d2341a931c14d22aa498c0ad80b7016a457436d86d90dba4c2493d878b02de009c06780d904da442c89f84af1b4149ee2578cf8a4c702dc05a814d05c21b6c36c86dd09624d6425b8cf91b7605bc319802704da35928aac0b7016a45740a686db0db21b7425d815b24c64ac497191550f1605bc01380d924f6442c95892e3029a056c063849f05c20164301930500e602c438e88430e0a4c1c319867b1b854c1e063805919c232fc6ec80330266103403153059ade19ec6b65263829a12ec0ad915d2612031c05b80b50db61b6436e91550f1605bc01380cf01b209b4885913f893e05341708059227e01cc0588721107e1cdc91986331a8e33649188cb8a46701646708cbf2462355289fc49f016e02d402c805f108e34e46658075063e02c489f9232a2ab031c24f80b7016a053417080590db61b6436e8d012216498c67b92af0ed609a403a8ce518fe09bc058803508de45540445303835a338466c92ff8c66332a918c31f24614bf668d91b7193d4bee37086db0dbe01e403b807d18fe126496c8cf6a4f71ab43508335044948061568d38a3bf01e405c515d8db20ae492c4da1829a030c05d80c71a2a325c8db8cf8924f00cc099806091df12cc477431d829a1b6c36c86dd19e2357403c831c908f053436d86d90dba33dc6b1831da3be05ba0adc1ad036233743c58cfa829b056c06280c7029a0c749a88d7f00ee0a1c2c4c2c524a90c760a6815b018e02ec06182b7234a3454640807723010536423814d02b6031405d80c7063a162436d86d9124e32446d686f92665249e36d86dd029a4e2c423c14d02b6031418e86db0db2249c6c48c2f270a056c0628927063a031c061814d017616249a880771aae211c2578d090d521a843078b5f883e4cd2493c14d0db6249c49480b905a64be2493c14d02b6031405d80c7063a12bc2c4c6db0db21b746bf8da71b9e4dac1a38b5f0c66368218ec15b018a053436d86dd063a12cc477858926a235d403b834701720b0c69d892715d229fc9694927863a12cc477815b26a201dc05c82c322b90c760ad80c7017603146bf8c97057249ea0adc927063a0a1c18e815b093e4dd28d7c2c30db24cfa18ec15b093e1b6c18e930d257e36a28aec6ad0d420cca3edc17103850c7618e87da9b6f0e1c97c47db82b6127c493814d0db61f6c8a38db71b9612a48ae9165a1aa0e2c97c515d8db61b649834dcb8db64c646ea4db782b636dc36d86d91b9e12a46d0d10b1b7534b66e58d888fb7056c3ed923b094e4b046b447db893e4ce22c4cd57049f0afc97d415b924e056c14386d902b60b146db824f24ca4e946a4424f8b12093c14f815b0dba0b141c183111b6e01c402c86d922be1dcc4068725016206ac9b88672849f16246db815b058a499c36e83830622016436c8d6500f6211c8be826d1a9209bc0e582a1235d056e2c48db7124e053403880590db61b6497e824f25624c44058871f108a1d0c3bb87db02b634b49c38dad2216369497f86332642112c009801508d60564129817104de09cc04c8c909a5b056c6db92fd00e201642c48927049e4ac498880b10e4620bc405814d1ade35746b2939d1a5a484c20f8603080134b60a685150a421634982415b9b6e4bf403880590b12249c12792b1262202c438f88450eee1d0c8ae815b1b42369a0adc2c31b6e053403886db0dba0d1c473815f02b60044069817104a209bc1398271269a32ec64b8d2d00a6024a8aed2b11aca36862599360863b05349c3424f9b6e4bf40388059063a4c240588723105e202c38e88430e0a053436d86d922ba369c9c68d412216369412790d91b4200dc03284050802145429085871b51093e058871f108a1f6c35486a10be6183c8b1841f049d45766db92fd00e2016418e930901621c8c417880b029a45749a99324a2bb36dc97e807100b20c749848589029a1b6c36c930300f6457499480b70be648042c4807100b202c438e88430e0a45949cf8065080a4ec42005303863a36dc493814d0db60b1c9ce9302a65301ec058871d10861e2436c86dd22c6072c98dc26b241709bc166515d80f6162436c86dd27550c766db92fd124e01c436c84bd063a4bac8ae93a31a814576038805901621c7c42287770e8612f42c4814d0db61b741a388e702be056c008817104a209bc139827126aa482a18ec4bd063a4ce46ae431da2ba36dc97e84bd0b120a8c99c923b1a720c74202807100b202c438f88450fb612f40a686d90cda4d74127c4d5002a093a97ec1a9033e4dcc69b520b990e47fc68e43218db20c828f5c46b09a945762c48db70db21b746a48d651b4e0ab403d82bf04d206a49d34589924e162414385891b6e249c9338d7e8b1336dc4938d7f00e201646ba81a922ba362415880b10e4620bc40584af1aea06a40a693a90b12360a8aecdb7124e35fc259814d0db61b7499c91ea9b6f36dc24f84a50942459497e9375094a12848b29391093e053436d86ad0d421b6436e8673057e48ec88591791b4a351c19d8cd9068e0c7c5744db7924e482c14393890d06482c6db92b1265201c402c814d2712) (ReplayFast.packedGroup 6 0x1bb403c82c10dba0e0c05c84bf0652029c66681af1b050536376831d02d61b74160838306520c4495891a523be053442384bf01491bb618e816b0dba0b041c183292562029c8e4913f236505ae0b586ed13070c74143831d0db20b149a546ed8dda05ac18e8983050d1cbe417872e829b029c0a682e1248218cc9214983863a1e2c162920c908f1b6c36e807902de033c8c781710f16029c4239269035e345a423ccc3034a3372376c16b014e027c056831d029a016436c86dd19ce33ac376807b22fa0af4136826f0706072c8d846ed863a1b648d982c524b105ae053831d029a1ab435086dd056e46941c183370f16338c0d2921a814f451418e814d05c21b6c36e80a725620b041c18311065205ac6d093410dda01e48c7816f14c605c406791a511de4c1431980a482d70c7405386dd05820e0c19492b1108e05ac005925d063905ae36d86dd19f601e40b780cf231e05c418e83830622053417086e1234a477c0b593050556093405288ef097e16bc4c14cfb8db249648d94847863a029c36e82c100b21b6c67d807902de491c06780b9093e455c058807300ea211a8abc31d0dba0b041c1831100b21c743908843107e1c1439b9157023e04ec9555157863a1b7416083830652053402c928722ae4a1267dc31d014e1b74160838306520c44958814d19ee46cc8e18cef198204ec67d8ceb235e479267dc31d029a01648d288ef19c633e425092d6814f0c7435686a1014e1bb43c58a63124f0cdc96846ed818a030c18e814d252e338a053c31d0d5a1a8436e86ed053a0e0c053878b066d029e18e80a7029a33dc67382a1054e0abc6758ce91a024694957876b22fa23bc6718cef19ca31fc1378cf9028600d4977846f26ad1bb618e86ed24d61e2c906831c8ddb1bb40a68ceb19ee339c493849f094e128467d937b19f1249e0a68cf700ea0c7402c86dd016248e439091b319d220fc162876f240e0e0a376c31d029a016435686a10dba0adc8d2838306220cdc08c878b250a33dc6738ce300ea1bb4058849f2396495c90246ed8e3a1c84421883f0e0a1dbc9cd431d8db61b64376930b029a1bb49448cf10db61b7403c816f01b232d4099831d14c649c41708075124e35049588d5d22ba18cc6d691af1b9606bc6d4913f897e4d826e5c0592341249e03a814d0dda4a2467886db0dba01e40b780d9196a04cc8c78171063a298c938920f0e0e21143898927035e06846d48d0f26e646dc648846f010d249e18e86ed1aea05349448cf10db61b7403c816f01b232d40998a63241e1c1442187330e3a0a8403a80cf00b202c4090849f094e14542cf8da88ddb1b6436d910b029a0b843768dcb256246cc3c593030dda372c95891b30db61b7403c816f01b20c74531878b25c601644938cd91972358c019813300e6461c058849f228e4afc6df49278dda372c95891b30db61b7403c816f01b20c74531878b25c6016403a89270162127c25384a9257e3752493c14d05c24ac48b280590e3a210c382913f0c66249c656513f8e3a210c3828059124e32fa6e5c14d0db6372c9a7815a9b970c74376930924761b6c36e807902de0364531878b25fa1bb4984831d247601e43c58a630db61b740b78027019e036489f92332462129c25484a11b96373a918caa500ea1b6c36e807902de03640678a630f1601640588721107e1cdc918807500b249261379152a46301646668caf246234ea919c6db0dba01e40b780d9019e1e2c9839232a477053468091b319d633dc6738075095248ec0d6815b22f2330291dc0c5029a0b8402c80b10e3a210c3c4923b19820c7c330913ca477031403d86d90dba4e54013931aa2cb4bfc67051559af6355c3198d88a27f1b6436e80b704da44fa376c4bd26c212f418e930d0f1648ec18e84bd261a01e43c58a630db61b740b780d924ae0afc067923700b249242cf85150dda34e46648cab1a8e01cc09981210e661ce4421882f0e0a1c8c8aa80b08ddb12f436c866d097a1b6c924859f0a2a0c7498680790f16298c36e816f01b2495c15f80cf246e01642f992630dda01cc0e8877326ba2034386873b22aa336418f8124a2ab0c740a682e10db61284221916522a9492618e84bd261a01e43c58a630db61b740b780d924ae0afc91b805925d634e49738cc919563534039813324924682975c31d097a4c3403c878b14c61b6c36e816f01b2495c15f923724c64c4498792eaa6231b64336530f83a201cc02c85f326ba1bb4253877319ba32f4406831f0266478a931ccad24c6332a986d237029a1b6c67b8ce7257e053499c8ce903a201d467580c50db2056c67d930f26bd4bf66a392eb99b232e4931c31f0266294a91dc14d0db606b40d1815b1302330a531c0c3018a298c9a8515da5d64c446ab51559b42352466d8cbb0266483a18ec14d05c21b6c36c915d22aa36b418e863326150c768aa831d056635728aad15d22aa48ec95882b523be4d948d9523b8db61b64885915d2612455436d92fd23be4afc91d523380b233846b78d55035a0c7c8b59232a4770acc36d86dd00f205bc06c80cf0f160534170805902b6498c983923b1a8e336465c81d1063e04cc08f8739105e1dc43308218a60f1b6c36e807902de0364067878b029a0b8402c8075095218cc69c8cad199604cc18f811f0e7220bc39180b1018602ec68391b71911))) (q (ReplayFast.packedGroup 6 0x3174475c633068e2cfa44cc0810716226453b88eb11b648dc57589fd1a992c866ab931d1b111f0e3e18ae580f6293e15f9278949b4c54643489981020e2c53b8ae48f87020435686a10dba1f0c6b1834706660e1c0a68ae2908f033425180b08f87020436d87c3167643545908cff11321e3c36d90d50016211c6374899868e020491b81a900e21b6c36f86d90dba0a5c5b98273017e293444c8a4f0ab2110c6a680b103a24b2a67fc6db21aa2d746c14b218db643545904b3b8f8612cc36d931914ed280e02e86e10dbe0a5c0cc8cfb140633fc1a38cc10dc21b7c36c86dd26262cfc642844100922cec215849a99ff002c36e9315189d280e1a386dd1a12322c0ba8a0299f706a403886db0db2355c6448d0702ea02fc507c1bb1422283c3ad8443251d337639180b094ef02041c588db0f1e23ae37086df0dba0a5c0cc88eb068e29dc6608559262a326a660c6db0dba2cf253bc6db0dba34246458d8302ea156450548eb8db632246838d6902ea156450748db80161b6c36e8c5d21b60d1c59e47c3810248dc0d480710dba1f0c4758d491a7234ec25080cd068e29dc660826f070e236c8a94a779a7634e46a486e10dbe1b7414b8499190e11bc1398a4a91d702043e186db11d629dc4c0c4bf1301336e25092229983011465ec0770dc21b7c04b90ed092529de02e9237035229dc590834703a22d746e384a100e2360c06680b10e3e21143a1877704a209bc6c3914902e232f45eac0d302ad2c865ae8d6894ef1b8436d86df0dba0a5c24c8a77068e2dcc5908d7f1b8e09cc2ac8a4c96e7326c5aec5591b6d2c8636d86dd08de292c5a682730ab2360a53bc6db191235a46b2855914ed23ae04087c3246e1b6c1c588eb008a2bac25f8b1f8b36167c581c53d00d92bae02e81a900e22b941a381d115d61c7c422877704a209bc5744aeb95d635fc68a8dc701924b52575c4a1016203340658d0895d3011403b86e10dbe361c04b8c29085e124a572c6e10b5e1b6c6b4855916f923ae040838b0dc21b6c35686a10dbe12640cc88eb097e231e2cf85250676231a475c6e10db61b742d788eb068e2ba42ac8b5c91d71b842d78c891aca11bc5b947c3a46e06a4038800b18b631b462e8c5f00ba0334250834703a202c438f8723108a20bc3a187770f860944137827304e2313c62c8077009e23ac8a48c510126034c0b8815691d70d1c0d4800b0db623ac25f859f25ee0c7c2928c5294c7373c64f8dd908de2f82517c05d25991dae00586e121b631bc62b938718ba1dac0cc8a2f189d27f62ac8a62918f1b8436f86dd093206644fe8347118e2bac18f8d491a0a2b946434aeb8dba330c66d8ae518f927f66b28d071a723224665846f02ea0c7c4fe4ae98dba326c68b8dc715cb05d42378a0491d71b842d7800b0db61b7486d8b5c918f1b6c36c86dd15d62ba42208ae48103002c37086df010201ec3b582b317aa231c67b8c5519ce340463f80b9230208e458f927b093233fc23785f517cd231e5ea808100f60acc00588c718ca36b405c8239271a19ec6d548c780e22f5436e80810db201ec159826904de1dac95782470d5a1a840d493532302231c475833b163e08e45818dc31b8a19ec6dd4b038dbe1b8424c8b2116062c2418f8d490cf63542584cb090cc24842581cd55063e2c0a58fc6a90d42455a581c6db1b9e4da4997846f1605231e00588c718d523ae040807b0dba1b6415988eb04d9231e0058c750952316c02e88c696131b6c36c8b1f166611045844bd5810212f436c82b30ce52c8636f86e109321b6c9988cdb18fa29de2378bd491d7009c35686a119b9231e0058c5b18da316462782ad007611bc060815ba5720222040c08102b64c8c0d481a71a6e45e4669415b918e33c453b815a918f29dc69b408182d6470c35686a119f60cec4759323198202046d28d411b5a334c319927f01aa017436d86d916424cb425d859f0a2a45ac09240818d5a1a8419d86dd068e02046a38cd9063e2bb2040c6ad0d420cec0b58081230e0c7c98e8ce081030d1c36d86d90dba231c4648ae915d6110c2ac91650c66111406a8d551baa12ec0e8859f0a2a1e9409287390e6e20bc41f86f70ef61d1400b825102ae00bc040826f02e2024c64f5187a63a3552660c8eb26461ab43508cfb067605ac00586db18ba357469c8ccb00ba035418f8cc10976167c28a81250e7220bc3b882331a3e073410951578472183a660c6db26562c92475c6ad0d4233ec19d86e10dbe0ae447788eb05c233c467b8ce7198233e418f84bd017201dc8ab92fa91d733ec8c384bd26a623bc15c86ad0d420cec37086db0dbe02e403b849911d636949968da725b23242475c6db0db21b741a388c911ce23ac46f933108820c7c6a351b199920c54668518791de0ae435686a106761b8436d86df0db235746b18d3919960c7c25e80b900ee235c4689157893211044654a638dc2298a6d0c2d30171298e2d78a6299f714a49bf4ce39aaa0c546cf4cdd866604a2531c6db0dba0d1c5ae49838392070c29e8c28908f156400586db0dba4e2c63246ed9b4e032c687431d8016315c0658c6c82d705ac15482a71a8105ae9008d5c829b351c18a8d92814f1f84337400b8dba0c74053816b05820e0c1888329001605348d29219108e12dc8ef414d9306002e18e86ed249605ac18e814d0016) (q (ReplayFast.packedGroup 6 0x17400586d90dba0ae44778c6d063a12840588721107e1dbc1848219039607441368c5c86130ae4927425180161b7c12892b106123154674834f19d608a41c38ce5052a09c452c434f86120944005822d18a90c2612892b100161a6436d86a10dbe0c246328da51aba0d3c6ba823104521b5c693829504e229d42ac8da9227e22e21a7c00b13010c2612892b10d5a1a8436f842b06120d1c1a78229070e0a5443e876b227e45e419a88eb113521f636e8d7b11b634aa3b5c34710fa1dac46f498384e2349246fc6dd1a62236e1388a4890fb360c3b5c55919810d3e184834708560d3c12892b10db61b743b5887d070e2cf244dc6dd1b3e338418b8ae290fb002c89f90da8ed7002c62f86db18ea29dc86a8b1e86130944958842b22ba06a41a791c300161a6435686a90dbe31746ab8d63046208a46b685eb070e356c14a8d1f06121dac0229149195a0bec55185d121da357a3b5c6db1912321405f8ca314ae226c2219152885709443b5842b045a002c635931d18e91dae128800b0ed609441a7842b045a0d1c00588db00ee237c43e8cc091bf1ab434c82270612002c6318c5900ee1b6c36e82d526c6452425f8c5121b60bec54b48db801623bc63686e10db61b7c36e8c4f093211bc46f8b4d10fb436c25f936288570944958800b045a31721a7c25108560d3c6d2887d117336b46ba800b18ca08c43e1487d8db20b0c93286e10db64d8425f85af1b521564612434f88560e2c12892b10dba21f4128842b0716236c1a7843504a210ac1c588db130627f41a388b900d927f69588d571ade08c4909434f93060944215838b11b64ac436f89fd068e22e41148295197a0d3a463c4a10952373a1a7c6df04a24ac4215838b11b608a414a8231130627f446388eb14060d3a4fecd5723da35ba45cc6e10db61b7c36c86dd008e011445c804b248a126c5058a0d088228124c1d3a504a1236e95888db227e27f2215c25100162604128800b0ed610ac128822d130529368bf8d1a93074ac40058c75263a3172215c251056a1b649308251001610ac4c0c22d18c910ae128800b08561dae1168c6a88570944116876a858f48f412c425184a2339c0408cf10d5a1a841c3833315d633ba128c08104a236946ba82c7036626046d6842b0d064dca215c981001631946ba8d410d321b6c35686a11b5215645268333070e362c2158437046e48546938309196a0bec55049818db626046ba8d410d5a1a8469b8da90ab20ccc1c3842b13064cec6ae49839a82002c6328983017e1e3c648498383a212cc25382a100ba01c49a4442b9b5234dc0058c65054201740388da7108e1c7c42287430856334c06a87db02b110ae4c1812e8643012c21542c784a202046ba8da50db60b1c6d68b210d060c846d34b219a1e067c0388d750192350402e82a124da36b41c58da50016319436d86d91b52156452682371a4e07348b1866116fd29366d68d750f8719f46d542c79a824b041634321a5ea434a163cd0f033e01c46d484a7058e4cec2598d750192017415080b10e4220fc3b78d5d0542017419042c79b5215641c586e10db616bc5be425181021b6c3e182c7149a43541288d7b1b8a1a0c6dd42518f86020436d82c7149a435435686a1070e094459083330d0635243418aeb1b2d2c861c386ad0d4234ec1998aeb1ae523ae36c86dd11d50d3e36e8d65262a325a128d237035201c436c86dd1b1235546e7805d09420334058871f0e42211441f87430eee1dbc128807b19c6456c1a7821284a3002c63a81a900e235bc96181d104a209bc1398c9f1b0e45240b88bd5197d2c7e00591ce949b1ab43508a4d163e0ccc0a68af8963f293404086ad0d422d746a683331b322bae18a8af894ef002c62e90db270d29360408386941f09dc05f9152918f1b6436e915525662cfa44cc6331ba90b1e040838b0f8648dc0d4807100161b6c1638c6b1a8e35ec689805d019222644638dbf141e011458f849f1641283e68986e1192a066457548c79a2606a403886db0dba451c0588b8316821c740a788430eaa06ea44cc38b0dba21f66b1834716810b1e040838b0f86002c36d82c7149a226443e88c718ae346c0228b1f09621a0c68a48c7a46e002c36d88c714ee316a463c0c9035201c436d88c70952283c0228b1f1643017403d86d90dba02dc9248268941f0324254800b0db6283c2cf85150f4a45e46294a0f801612c48e748c7835201c400586db18ea011458f805d00f61b6436e80b726b209a4137914e90fb160491b86e10db6066446380b70b3e145443e8d051a364b7c64080bf0f4a45e4661487d835201c40648b21190e05d443e8a0e964306a4038805d141e05d464f84a90f4a480c63e4a0f8db61b64507489981020e2c3e18b21167601145b9838b113243dc3418dc696e72d746ea4b3b80161b6c86d8b8296430e2c370819916422d7468b4b219132326c575c175142529361c5923700161b6c62f8d3b1a1234b444c8d83149a29de02284bb163d085602e8214949b1b6c64580bd118e02dc2cf85150f4a45e466648c780f61b7c36c86dd229609a244cc6db0ab22e0a163c0810f860b1c44c88c700ee45ba501c6891bb1231e04087c307162c8437086df0dba0a5c0cc8a77149a02041c592371406226436d86ad0d4212ec4634a77a46e34e402e8cfa93fb002c36c86dd18ea) (ReplayFast.packedGroup 6 0x1b7c36c8199189e0c240ba90db11224df4636849908de286a0adc00b18ba315462b819f0db2056c31980b50ce631d2184c00b18ae0b8437086db0db20664627817514590946421874082b7002c62d8c5d054e18cc1848c74829b056c0a683870d5a1a84128878b066a33649708af882df457c125910882b709440a482e102b605bc9588d5d0c664e946d6416f84a20d3c8db815b1922463c0c08cb500720524944805b029a35d46c5800b18ca1b6c36e807902de009c0b880750db2350418c842b1aba2a9413692a1057e08dc3e18dac88570a8405f915f04e64a6a0adc34f04a2463c0c091b700ea052435686a10f160cd4170814d070e1b7c38992f90886110421592b122ba0a5c222805b035a1bb41148c8514820c5c6928cb3191e00fc05f815a8ddb09443c5814d070e0d3c8db81490d5a1a8419a82e108564ac422280790dc21b7c6b99155062e0b0c3b580b909661262222c6df25620a5c6668c7d199609cc52c442b84a2052435686a10f160cd4170814d070e0d3c38986db0dba01e40b7801b236e1b8436f86ed0ed643dc24c434f80ea09440a486ad0d421e2c19a82e1029a0e1c391834f2512343c6c58d7500b606842158d41256208a48ae8d5d1a4e18cc1388dad235e4742215c1492512068402d807505c21b6c36e831905422bcc571844323a209bc1258aa51ab90d3e128814d0e4601d40a482e1070e4be4221834f256208a48ae842b227206b48ae81490d5a1a843c5833505c20e1c06780d910fa11146868d030e423292222c1ad00b603242229153062e260c549487d835a35cc6908caf0e430c5c8e2442b80ea1e2c43e8898869f094435686a10f160cd40a683870e4610ac11b834e888b1b74064915301622b8c390824b107e32b439b87e0869f1e2c0a482e1069e260403c86e10d321b6c35686a90dbe1b748c7816f004e03640ce830b0122083c2f483cd00d910ae1c5807502920b8497c8443088a1e2c2159237113201e436d86dd02de033c06c889b1a0a340c652831f039a00fc109801725261dca44dc6db0dba01e40b780d9231e05c40d692370f1610ac44d80c90162454c38e826f10862a943aa81b5026232a41388cac913710ac69d8caf1a424b4c0e691830fc122663c58cc3199a331c0d180c922a609bc1388aa519951c8e0058c6518be1c4c15187228e2701d48c7818102e246dc3c5800b0db6317c629922f189e3144151805b035a00e444c80850e26211438f8cdb016231b425390d518dd2266005826f04e62a9462e487da5621b6447893a522c91c8e3c5800b18be48746298c57035a491c62880d10262002c3c58c5300b601d436d918f02e206d43ac875b107e20bc39b8723024202c428a849f094e167c63747e181a204c408f414d84a205240a68947045a0534958800b18d631749d2863318e90c7644c8d6882d700a41f1414d84a21e2c0a4807900161a6436d86ad0d421b7419d814d236e463c0b78181004e22e40b5831d251231946a08c91196a357411992731b160c2c69392a1063223aa18ec0790db61b740b780271172033c00d918f030246dc0a482e10f160c743f0887d21ee1bb437086df0932226c46f8d9319b204d465c47e18d321e2c0a482e1236e01e436d86dd02de009c45c86a1231e060418e82390dae1aa411986df0bd61bb4067801b05a6029c3f0806d11b6108446348eb85f628ea463c6e10dbe126446348db8dda10ac6c98cd9197204d447548c79612298a45cc6d90dba288a44dc42b0dc21b7c24c88df1ac6371466c8dbb192a01cc0d6811f094a03048ea487d80f21fbe15c92788ed7226c97c46ed90fa46c218ec00b0dc21b6c36f8c5b18d6314c6288c5d18c60c7c319813518ea25e44778441093225da0a6c2510f1610ac0a482e1001605349448c651b4a350468781a100ea08cc11c8d8b1a4e36ac18c81cd063a091c1599383017a029c9848dad24da17d48b1431d80ea35040b58d5d22be18cc3b98dad101a23bc3928da70dda4c020a6c25100f21b6436e831d02990d3e3b592f8829b09441a7823911b608cc0a6834f130243da0a6c389261209440a4878b0d5a1a8419d82e10dbe1fbc14c926f1172490c6c98d2b19b2053465c80d1238922e68b288c7117218cc8c58d1a9303011c03c86e10db61b7494848eb835a047c39b883f0f820dba46fd2f922ca110446f8af0918f10ac03a9165118e06b44c08633197e293406888ea930306b469c8d071ade35946b6831f019617d489e48eb885601d48b288c701621c8441f8737023e237e18f8d390c66355246dc251069e0ae411c80a68fdf0e2412881490f161ab4350833b05c21b740b587ef1ac6053446d47ef8d521ab40f492f90f1610ac0a482e100f21b8436f80750886111422088b911be06b443e8af10932124c9378045130207448af8773101a1bec3f788eb00da10141e0802d019e005c4fe8ca5007e340a4fed2750272365a4c0c87d035a32ac69f8d1d256a4712475c7250e7602c408f80d1194a032c65d48df8dba3324668831511b72b8c1258a40814f1b6405348b98d321a8436b8d3919960c7c57b476b88821dac43e8af091371104578487d862e0c7c69f476b9992334418a8af08857016c02e8cc8869f0524170878b00f2002c36c86dd18b631ac62b8c53055a068c18f830918ea18cc62e831d8566485c136430980ea))))) (q (q (q (ReplayFast.packedGroup 6 0x165a4fec29f00e61c924c1d1851e6123ae0cf88ea8eeb01146c3877503fe04324c0c88d041d25e60e882a10e4925de956806092af1a1c82f49479bee05dc6f2492780e2034c0b9815691e3172401648ef89121352475c0c5027a05cc956920e91bf194c37448db8f321e0e41a878286db0db40da48c7818a483a44dc48d21b9226603b83470e3a05c404a8093038a196c2bb86e90d7a1aec34d8cb70c9a255c54c40b194fe02c2446c6570dd11f0e03b80950126071432d90c28efb14cc09747778842416a3bac04500ee361c04a87738cb60a523b7c01b233d1d0e3a1817502e63a223a1ceb102ee3c0239ccfeb02e63ca2392c77504a51c7e13982711d691c7603981a9068e1f0c0ab436d80e61d6c3ab882f108a1dec3a1925a82b7476c3bb40b182b602c481d906b1f8e41547c682a1034e07441b68ff501924504767817520f60c6409c919c86db074406a81a700e20a8402e836d1d9e09cc1298779107e1dbc83d831922bd0db683d81d10542017418c915f0ee220bc3b78739107e047c3bc813504a63cc41379148816302c47dd902720923dec03881a9068e0ab40e8831f0e3e0962058c2a322820db438e8fb71eee3af403881a901aa0c7c05884c3a01201248cf40b1817e01740e682770076084c3b9880d0e4a1bec38c873b0162005c04481250722130c28a90cf20b51c76151807303a21c747a9834704b21de441f876f0ef91c7618f81d100e60174151871d1d5209cc870471d863e0744039805d05460d1c38e487d88424102423c65b09251f8e03987590ef206d412987c582e209bc6c347b183a201cc02e915f0ee61dbc406883f0e761de408f825301a209bc3d2d1491ded1df602e82a3063a457a3a3c1a900ba0c7c9534721819a1c2687b90408ddb1694877415b82b61bb47e34069818a018401b909f00ee09bc04b848921461c2485284bb0a4201a2378c05d00d2100c38285f310861bc2034c06100d200dc20292f3213d1c268c9884682b7056c3849027204638dc7d88f71063a1c82399c07300ee096412a81cf04de47fc802472181aa06a40628059068e01cc151872102be055c0b8874720861ccc09b83a91fc11cce0d480c500b20d1c15192a70e66210c382805900e6478c406877d274209623a3c747024a1cec39183708e8f160c96e83708e43016403987450e8e20fc41787370ef64a9c12a8137026609bc7f091491e251c260ad831d055a01743848e1b1f763edc7a980c500e607440d692ed22be294c7d4876f026620fc77b8779229209bc1294709855a017403887a520921c8482543a98b4607120adc3a902b61c24813836da0463ec475c82a300e60d1c0d4827304aa1ddc42287bf05460db2389c5ad038d1c2618f87131ea5056e1d487c50752056c03881a90e12409c8118eb905460d1c13982550e3f1ddc42287bf25ed1c260d4807100ba0ab43848e4520923dec760834703a2035405d803104b21de43bb883f108a1bcc39b876f0e3e005c092821901620e4428a85f3093e100a384c2ad00ba01c438487a5868e074438ec2590f621de2384c1a90aae3ddc71e8ebd25da3f9438485a322191c26018905d018a06a415692ed1fca01740388b2b0b5a416c42384a30e3a1e9489e88430a2a17cc3828065080a10241ff839720b10ea681d906b1f8e415472d8f8d1d9e0174150807103a203140d380d5006209cc12991fb0ef21ddc3be85f3107e211440686f30e121c7c38c801700ca02c404483a9098a427c86c90a28f8b3ec47dd8ea91f6e0174156806f04e647e23e1c74104b11e2e290859c8ed7166c2ce84f10ad11d0665087468e2706a4038805d055a0c7c7bd8e0b1eee3a64062834703a200c413982590ef21ddc3be883f108a2034384871f0e3201940588089080a127c262846b09aa3e620adc15b0dda06a418e8713204e408c71b8f71205e0a8c062813b25ee478c391c80d0f891c4e0d482ad0e261c847228f7b1d8204ec05d8a528e430ab40d4834f1eee38f4062813b14a50d3e156805d069d1c4e156805d035201c48258f81068e03548af815f25761dca376d03b20d6396c7c6907b0542031409d8445834e110e18c8a52869f06a41a3915f06e21dbc41f87c0863b0c247b88317205d0c2618f83151f01056e7d88fc71c363eec7df8f53055a0c7c062813b035a294a053c14d0d5a1a84053878b124d029e0a682b70dba0e0c0a682b70dba0dfc184815b029a1a843568337069e0c748bc82e1056e1b6c36c82330472029c05291f31a9a35a464d8d311ba20a9c13a85f523f50d3e0a682b700ee02e41a791bd02990d3e0228077012e361c57484cb18510c7635086ad066e45e4370814d234a1b7415b837f0dbe0c74674932318fe23bc24c8cf90b5e11bc5a7824b05aa298218ec14d234a1b7415b837f0db20d3c05a831d1a0e18cc33991b8863b1b840cc86db0dba0c742ac888d11ce05d4644824b05aa22aa18ec0b50db219cc18e434f829a469415b80b9069e341c31984bd237110ae3e387e2869f05340ad82b70d420c4436d86a9069e08e4053860f270a02921a7c2b7234a4e6436e837f0ab2353418e8c9b00ba23bc05e934682b71b740a682b706fe056c184c2d522f9056e0a691a5056e0c440ad830900ee4d4c0a6800b234a0adc86d91810dc21b6c36c85af18450c260a691a50016315c62a82b70dc2) (q (ReplayFast.packedGroup 6 0x6a403882a100ba0c442618e3d0062318c3b691670f124824386928b2012019424f8c5b080a1314043905b08d63192631c14d20aa3af41988e3d209600c405f8d6105420c441098217039607348048c5b141e09bc6318f1901ae014c09586d106660c1c584820f031e090c2f186e898c702fc0d48071054201740a08c6322a2231a62dc17102ee316c78c4c6598ca134a3c4c0bf235a1e2415082770599318e01880bf054206a463187050f7a0dba631cc6300c9130e2618c67817e0a840e682772212084a5bfc25503a20a8403480b106222dfc754827318bf094c62ec77918af48d459e4b7f83a20a845bf825904a60d1c1398ece80d3095405883111852450412a80b100d23edc82a8e3d0352315c7f28b3f1e3231740a1904a98bb0c444178f770542317c1098007039a31745a64c5f862220bc7bb80c50ee2459c3ad870d036a4bbc62ec17118b6402262bc2a1018a317482a81a900e23584188814d18aa3c640698c5703aa074c0e69009009e1f0c0b88c5f0282412a632c5a30b5a4174251905a98c7127c2f984052399317e01980d3018a41540d48071054201fc02e814d118e1c14383870d04a246b43ec872b0dfa056410b80f909c2317c3bf827d0599317e24f8d6110061bec2ad85f70946417c82d841f1137136444d84d498af358462a8f1900660314150805d04261db48b3870d2516127c03286ef080a0e4462b4a0d818a358446380611e3200bc5064c5da0aa06a46b08311029a3ddc52981331e3231560268a0c80d30954150914101620c4403981d118aa317472d8fc71fea067c4758b3d1e621db48b391f70e1a094c0268069028641ea62ec1d105420c4459e876d0ee247dc96d8259068e3ea40d1836e98b7035c5848c5982561b441994c5583a20a841888c551cb62cf43b6916723ee1c34129826f22923cc4463814120f5315e29483fa98ab0c440e882a1167a1db48b391f70e1a0964129834704de386c8a48ef7118e314e0a08fbe98a345ec2014c4f81a61c72614d06b1f764124154834703a22f5612c8b7f8ef20ce691a821286630cc435383388eef03343bb47bf887208f212ac0b106223ec481d9023204e0d1c15487bf1d7209cc12a877b25b62d023dfcfb1207606a481182a9068e02c4188836b0f7e47dc12c8011257a05c43994b7d8ef64b6c1b54b7381a64af2034c05900d105be02e816e96bb0a7c3924a0f80de4772424c06f141d211602e91629087017489e4841808e43da41fc073252920f60d091be907701bc8e3471d85521c7241cc0c726cd1636255858c906b15fc88848318dba444a3f0c1a10fc120be0d092ec905301bc9264817854e47ea032c05900c9018602c806080cf0164033406380b2018a0abc07102ad084e02e8212811301bc044425780e6095a129c07304a50566038815882bf01c40af408580de0212224c0750891086602e8218842f017410b412580b60492090c05b0241048e02d8122823f016c08f444780ea111a225c0750895021e037808684b301cc12c444d80ea113212ac07304a90576038815c9023210440b46f3907e1bca3d5c83f0f551d9641f87648e5b20fc39647d990864c5a375c8430dd51f2642187d88f771f243dd479d8f921e723c3c7c90f0d1d4e3e487528ff720443fd47e990221fa23ebc8110fad1d464088750872b20d41ca4823906a20a23f3c8350fcd1f5641a87d4903320d440c46fb90921bea40fc8491045203e424881e8f8f1f1c40747f18f8e1fc23e8c7c70fa1203640688308f5f20343d74769901a1da2405c82f10151eb641787ac8eb720bc3ad46ef908a1bba3e6c8450f991d8e42287628d2b20f434a483790761a523e5c8390d291bee41b8694872b1f2c1ca40178df6005a37bc6f7002d1bce37980168ddf1bbc00b46eb8dd6005a5a6c0c312ef01644bb4b41868e06a4154836a967f01640cf80c5027a00cc0b98976967b01749cb4b3b81aa016c8b84927833e249a590c07b22312c7e03d911a9613014c887446380fa118a04dc0770135025e03b80968bd71ae42f5430d8d7a0c32232c07d08c9192636c864884db01ec136426580f60992133c07b04cd09a603d826895ef01ec863426b80f609aa1aec6dd06b9159636d85648c9b1b6432645678db6159a2b4c6db0ad1158e36d8562812b01dc04a409380ee024a04cc077013117a635c85e88be31ae42f845ed8d7217b22f7c6b90bdd144e35d85128c971b64325464f8db2193a323c6d90c8d0c2e35e830a861f1af418746d78d6e1b5a1b1c6dd06c50d7e36e835e86b71b741ad4af380f242fa0b4c07902d1059e03c816682db01e40b6456b8db615aa053c43b014d22e603d88b895e3002c9134aeb8d7a43f2574c39f21f12b8e02590ec9547002c63a4aa1801631ba54cc00b18d92a5e0058c6a9527002c6334a778016318a531c00b18bd29860058c5c94b3002c62d4a4d80163162524c00b18ad29060058c509477002c6274a2d80163152511c00b18e5286e0228a0d831a1f0a39bc0b10e6e3ec2505c48d0dd11cde0228077204e408c6a287c302e21cdc1388a05a00a08dc3c890449407226c0e447918cfa1a24823858920811d2624f80b9058a411c252887c8e6f0a7c039902f026a03540d3805b059a454c3c68791093e20fc40680b90e6e1d24162812102b2411c28a85830aae1a0c82190410b4a) (ReplayFast.packedGroup 6 0x4d47058a0b18d22a5c02e829f00e639942958311167a459c3ba86831cd51dd616280b9093e12fc94581ab1ccd14ae094812f01c60384660852b0cae1ad42ef84928e3f04646c38191229201146dd8db919f20fb419381c906162c0c9c089808e33422c79e81351f310b2e2c18719019a02fc1658ed71bca35dc05f81d1053e1c7c75a82530ef248d410983111d8a33bc62d91851d110b2e38c80cd0596389c3c78ffa85970b2c3ba80cd1cca013c6348a970f8623bc0c886e9052232e2477cc6f21ba07223bacc69152e1dd462a8df68eeb38c462d8e4e859703342c180450596063490a8095038a1dd426880d712c10b2e16580690b0623bc6784cfb8522332e2468096995732ac65a8cca9957364c6c886e892c3422c65a8f9891df08dc0e8829f04a61de491a8213062201dc06688ef025203841b08cfb032233e44b0899118de32aa4b0c077038233fc05c84d7058a0244246864b12c133fe05b838299f701140368095038a20d42688cf99b7636e46364cf1808a03340368c75847a10dc79e901b18b6422a38cc58318ea1c62656c27316b91c660e8805d053e01cc66d8de504e6205c12985f30ef24b248e992350e32084c1888cad230a382c0d380d502424a2c28a849f08060e441cb8017007a397a656cde5128e32b46fb4ce38ee21eb419f4cdb99c6336a675c1d119d533be7628cb51d31338e02481d100e608dc5ae827319c63b62675c21323e20c442fa81291db60084674c2c524f1338e34490f71dad32ae655864a99b7074465dc0730e122d741398eb4995b00e404248ef91de32d465d8f9a98eb160c034807718ea01346718d131a22389c0368cdb1b0e025c0c98ce91fba08dc6568ffe99d309c446f896099b707440398cda99cf01343b9809499cb3fac65a8f5e99c707440398ce1a292336e1378b5c98eb01a463a8e2700ee1c247ee82371ffe1a2433e8ffb0b124002656c6890cfa3fec656900099b309bc669cd87199b025c652c57f032d31d62c18ca518e933261cb841907c131d66fb8e4f18b638c40278a0f04de024c0c88c751973013c0498191012e31a454b81c10dd2194c4e74c7598d22a5c63a4ca59972329265dc6890cfa3e642c48f9c997301a42c1827104de32e465d8cb519863322665ccd919ae1ba2661c26f1985332611b80451b0e06446e18dc11f3631b419683270616331e4c0802703ba14c40954cc3808a01b46c38191012e01dc34483ed039231bc4c884d1092619347cc83c1079a172c660802c87db08dc022806d1b0e064404b8077197a32fc660812902560ddc1f680b89983009c070830b041d32fe1e68657223a17a265eccd919ae282c7cc4cbb808a47ba65cc077201e08dc477c8ef211d32d618c8caf967a45cc59d4cad89964d0a655c2c506f532962c18a0f83a227f2477c6890cfa422c2c490908f23064c37445838b063f8406487911c6e283c064819f205e050c3849005009e327c7898ca304de32a401b903f194a050c02c80c922d206d424f875911de326e91492f091df013c2028c9b11dd32a65a68ca582e2024a651c29f00e60b345ae878d000e32869148060993f067c0b980331699326e202840d208a14442f28c97872e0f82477c8ef208132560e7803504a646ac03047918b063f8406480690f22283e75c817504e60a7c0398a0f000e2d72648c655052d323e01d81cf140b021494e82528f233f8403b80c9140a1c2603982710f21160e2c18eb9017e09cc14f87091e2605dc01c8a0e991705048174c81838630a60e4857903351c2675c902f0e1238dc614900500a63202644c3110701321e09d8f71190b035c9ca4c81806202fc139829f059a283c3c681712452018409d8f7101ae43ac095853703891c26614900500a608dc82286890e1131fe523806098fb46ac0324c29817e09cc0398791839e2d72390c1910dd1160e390858300d10e7637686e887370e741cd86b48ddb013c1488491012d160e81787911e26316c802804f1a8e35143e18171032230a471b8059018a00cc0a0858300c23dc4382870d064e1bf418586ed18eb31bc3744c738356128c37a4c6f809e0a4404b865313211bb61968d45009e351c3e1819100ee0a7c03983770dda02e401381dd093e04ac3ec852f0356410a614d02f0f223c4c62d9005009e467a3c8cd471a8a3152390c7211c6e01a46a38d45205e31bc6149005205e00cc062814100c21c3437e87070e56034c0278d471a8a0a7c3e18171032203dc17b85831ee204a401386ed809e01dc6a38d45059a1ba43c8826f208a178c107458380660504062806101a61c1412891c100b20a7c03981a702421f640ac85150aae160c82186ed0d164102637cd471a8a316c614cc551e251cde3cf87928e43351c6a28a1b1e2640bc0228c290322316c8028c6d1ee21c8439b4c6d808a04a401380e1061631ae4c08c6585221ba24c0c981012d316e14f8271007e0952614cd471a8a01143e14255839e0bec12981ef01631d943bc406981620c4412a806918512dfe0bb8c4e80d301a412a80b10622316c5bf8fb720aa3af47f281a902ea0cc48258c651c7a00c40a18b4c98cb3af47f28fb702ea318c8048c6502ea02fc15081a9042e1dc43ad81ba98cb17cc11b905f0bea418425e84252399318e15080bf007609dc5074c5b816209545bf8fb700d23af419880bf20aa))) (q (ReplayFast.packedGroup 6 0x1c247d68ef7118e1c2c3ad804f012605c40df44cb8e123eb4027807316ba09bc67b8d87012e15fc332806d18de132c268876a8ccb01cc5ae826f1b0e1c247d6804f1999131606487091f5a013c0e8807316ba09bc67b86651c361ec42628ef68f6300cc654466583a203240398b5d04de01dc150805d1b0e1f8c0b8923522d247c424f80b90cca0b147eb43ed85963aa467a8cf71f5231541658ea91f52160c7df806907da386c5078fad009e07441508ef7118e1c148d6922d167a094c188831904de3d4c0498097032232e40c88cf519ee282a1f6c3ed013e3efc67a8cf700e6286c77b8c5b1f5a23ac62d8fad008a33d467b81d105420c6459e876d23ee094c1378093012e06445058fd1046e1a247ea43ed99ea33dc62a8fbf19ea33dc77b8c5b1f5a013c4bc80cd018a3f4470d87b10f8623bc0c88c6507d925e677b8fbf00ee01cc150805d12f2386c4638705235a1f6459e91f1093e0c642f98f5301720b147eb84a5095617d47e88fd31faa14cc20f840092f33efc77b8c5b1f5a01cc3d888eb846e3f5466189788f630a8418c87b08597160c03482cb1a063b144758139027e3a646428e8891d73b140e880c91976067c6778d271bca23ac74480531a1a05c46a84d279d8a33bc0e880c91976067c0d980491a1a05c46a887429a1b03240d982a100ba45a40da87590eaa48d48f886651db60b141c787249a070b2c2c1806922822a5c6868d03027a050c09b8d571e51340e0cf80c903a201cc6818b5d04de131602680c905420174049809702e2064c8b481b5169a127c3ac8037245248d497891f1080a17cc2628d5d091212346934d5da1ae42aa6abcc851f01355625d83fa9a07283c0cf80c903a201cc02e8b3f16ba3c3c137804f00ee024c04b817122d22d34681803709123cca686ce4f1a1a04e409f8e0b190a37da686c0c90e1238c4027819f196a382c686817102e637dc6a8c0d70252043418882f71a9b338c59e4d0d81920a8402e9169036a127c3ac92351a1a47c2647c275191d352616e834a9a8311cc0434d3b87c2195c87845839f62160c8114d39895e0fea69bc02f006e41b4244809704de205c2f990d89a5b00cc0cf80711a591bde09091030ded34c625784d29a5b031c153805d00c21c1468d87d89a57064c24580949a4f36bc3744d25872e0f72690c02b07bd347e1658fa89a3b1adc3744d1b893e129468bc0b9058a41da674c5f519d241da68ac49f094a02e416290608f771eec34a4c6f8126064c04b80771a2a124c1c78c6e9a2b0f041e583cd1a1e044c689c027041d343e07f81f7005934362f986651cd6342616286749a0f09bc50580969a0b01348cf4d03893e3cf425293431e81340632685bd0b96083a67dc26f012d31ce91a8c7299b70d141bf472583a246b4916871f8426096428fc311068a0dea165c71f0596160c0348cdb03a21c9428f8ec50276321474c451f83a21c9464980c50016283c75a805319de461406b832d064e0c440958b3d22ce1c3403092f1006e1014768839b0a3e144435a85df07c133c6298910099b71c7c165858303a21c947448cdb06222cf48b3870d19e2231a66dc58303a20b2c392871f19e2336a392c0c5053e01cc139872499e33a240a08ec499b7160c062805f03a201cc5ae8cbb04de09cc6778129003603841858cb68e3f0b2c38f8cdb19e23faa67cc345070533c66788f01027632147af4cf182823faa66dc71f0596160c0348cdb1fd632d47af80d7141e3f740628ceb809e344403b800b025204ac188832d064e2cf48b3870d00c200dc7fb839b005a14740ee4ce78a2a17cc201474182ae1d0412c4ce18af61ba266dc71f0596283c7ee804f0b06074414f8f01118e1c14916825304de33340494cb78252009c10782430c52178c2ee864d13c11c7e16580c50b06074403980690e3e3384062800b00be074465b813302823e046c88709201e013c3e1819100e62d74374826f012e195c2468cb919820cb4193812b0616147c66bc1dd041d32de0628f290e1204ec7878eeb001632dc02787c30322031402f81d100e62d74374826f0dda025c799848d006e3cf465c84090622019445a8b3c995b48a40324ca3897a435a63ac4891e791c7e0058c75009e1c7c651826f2292024c0c88cad22ce1c344638cdb196e0e72656c04f194609bc0498191012e452465a80770016074414f8213062232b424686e90d72335c660812899b703144638061006e3cca656c1d1053e084c8f883110d1632b265cc1291982195c24985e5048532b64b081290eea330432b85e50925328e0628ca28e3f013c507800b03a2017414f80731b2231543e18f2902e21c7a63ac05f0475283e062829f04e2325238fc0d3118e00cc3828707235a48b4375872b042647c412c85b901ee03e436183490f46138c38cc6fb0f250b2e2c182cb0e32033405f8de51dae35dc7628eb518b63a2490a843704791c660e8807319b632b46f2452b83a2084c67583191d310b2e16591411c4d0b2e16585830a56033438c8a9718d2399462a8df71c9e316c718804f0f86064467d86e88e3303340348077008a01b463a8237141e09bc21091490e3e1c6263ac04500da033463a9149031a339a507c81721ee1dd685a85f519d242da295c06900ee0b2c2c19141152e31a462a8df70e1238c402787c30322283c13780971c9e) (q (ReplayFast.packedGroup 6 0x95200bc2cb1f76419400b80691c8a04ec0a0831280d34194813806920920a9c8a0842080d341248a080691d810c4e78f8c851ef501a681382a711dd005e1658fbb2092409c8328069002e391465a8f7b06263f9c0cf83af0f1a3b021d7c3af00ee030c0cf8071054e017450190711a6e162403090770e0a27f43ec4a038186067c03882a700ba34b468d8f1f2516035c8b388c7967a0c4444dc52902590ebe03b80c3033e01c4153805d080a4bc438283af0fb10fb606b812c875f346c1f690708627412465a8f7b06260ebc06380bb20e23b046bc8d7b095e226a1d7c1d100e20a9c02e88c71d8200c403087050e0e46b491692090e562cf4129831104ea46148058f1f01a605dc37580f9010e0e4427e846b075e41b402b83dc918f0744153805d140617cc50688c720e5283603b80710356283424f84ab1a2d283695b87d923ee1c14129806104de00cc8a48f1e94070a9c40b91f104de459c8a4870d1e3e00cc03049fd854e12ac69b907300c2231c38285f3130346b48f843138626031c05d90711d8201dc1f6c405054e107c20a907520da33a401b91f1116a019a189c405196a3dec0e88071054e017497887050e0e46b4904872b167a47c4188831b0626461478f80d300661bac2dc83ed1d8205dc07c808712af138c1cac3af07290fb603b8ce9084641d200bc2cb002e3f9c824806907da02f40658ec10f1e41c21f6d0271f763f9c15383ed1d8223be477919e8f8714a43dfc12b00520fea3bec311167914be0db808724121d5a1f6d027033e074403882a700ee011403687bf046e41d467489571089005e1659049204e0a9c832801707da108676080c120e20c84836803d084248540368f1f0092402c261c27504a90fb6165904920ca409c7dd8cb51ef601a40e882a71af235ec0228a1b0f860fb478f817103220c44196832701a60c2c59e876d0e5647dc2c18253201609bc66340178596412483290271f7632d47bd806903a201c415384c31d8223bc29781ab20e61df41888b3d0eda459c904872b23ee09640a58151002e4b1c78f401780ba00e400b80f9010e0ebc571906c91df011c0248f1f201605dc647452f80e20a9c02e806d0a5e0c4459e9167251623bc095802112af346c4ab48ef91de255e210907091df128c29990728a5f074403882a700ba04a48c28021019e3c7c0bb8039191e402c11b907519d247c4422876d1a36482439586ef20e2021c07c8321075e41b2261c2cb209241948138fbb196a3dec03481d100e20a9c02e8d791af6011450d87c31e3e05c40c880d307da0c441968327167a0c2c3b691670e5647dc129826f012e130c94581ab20e6160c8058981004e0774297812a8b0700fc262c2fb01ed130e03b8d791af6127c68d80b920e20ddc50143ed808a35ec6bc87c30322286c1f6806c8597160c165904b098a130c71e87b1827605043d8439b87360f823d8cf19190a3dda261d1411d7a412c7db88ef1eee130c1888129230a006c78c817718c6402411b90f70f62417a477c1350f973c6437ec425242913162c182cb20963edc2628fe5033e1f2c71e86fd1d7a1e36018817516991bf602e82a100e203240cf84451eee2cfc78c878d20b603ec37e478d81ae4b1482e875d89464b5a37ec0c90f1a05c40da8b4d0eba00dc37e9059059a122467d478d812602541378489059a41643c6803719411f2e3bb8fb71fca05d46319009046e255a3bbd1411d79132e18c8b3a898b0b2c26280bf018a3af471e80450eee01b2262c58305963edc26287cb1d7a23bc0d584cb20b925e625f8d088997412c71e82a1088a3ddc265801b2589132e8258e3d00620184383872b24121c148d682a1088a3ddc2658213039600440e6900912f24b1c78c49799c7a00c40bb80f7010a0bdc137820f048618ac2f185e521ca340482c905b0812267a477d04b1c7a0a842228f7711de006c9ca48ef80ba0a84038904b1c7a00c403087050fb2127c8d684451eee132c10b85f30a523142265ce3d0062018438686fd0e0e1cac8258311025246140678f1902ee03dc17d84cb20111f2e16585831f6e13144774395872a1f2a477c2a1209638f42228f7701f6358c6b08a0d18aa1f0c38287070e1a3c640b88191235a1cac37e80d3006603dc17b82fb2012132c10981cb18d523ae16290f4918f12ec29984008ccb16f432644cb85ee0c449058cb681f701c402e802f009a013c02880611e32402482c870701a6073417d872b0ec61bbc07d83b1876207ca262c2cb20963edc2628ebd233e00bc02380491e324024069817704ee0bec04280f70e5a1c52262c0690b060b2c7db8d631ac20a840228a1b098a132c0d581a720ba3ddc3e1806d03221efc636823720be19943d8c68920b5199603b84b111de0ddc05c44cb9ac2358c50d8f1901a6011403b807100ba0d942658213042e001c0ea81d3039a402433292b70e5646a43e1823702e2417c0ac815701f217dc1a584e10f75199624f80b9058a08dc83085f520bd132e8b3928b1a2a43dc82d44c59ac2358c50d804520960c4418c8f770f8601b40c883ed98da1efa165c58303a20b2c13980bf13f90b2e1658ea91f7e0fb42658d1f02861312265ccf519ee315477b8141098b450470d43ed8b060b2c75481d100d20fb40d980c9098a06840d28f531fa6132c70d92c703a203240398b5d04de) (ReplayFast.packedGroup 6 0x231e77b8fbf062a08cc7d68b3d05f6338a3bec2a703a21e4475482331f5a3efc13a877c8f230a9c0e88d8704de3efc3bec253062a3172124c001002e092415381d1075e1e4472d834716fe28bc12c8df71c161de43be91848f230a9c6478ca9054e07441a3871d04b2033c3bc9235118e31521d7c07f054e07440b8817704ae396c4a3836d868e09644c0877a84af095c798804720f632d46a88f8c84af0a9c0e88347035209643bd92db075e0dac18a8f288493000415382570f222df41248e5b1c4e0d1c1b64249a2823b3c1248eb08f23095c00082a703a21e4472d83470e3a0964069877b1bee260696d83ae8f23095c00082a703a21e4476783470e3a28bc12c80cf1d321de4094877da46a1df23c8c25700020a9c0e8807300ba005c03b80450f22316c0c68c6b20f63cc465b877904a609bc04b80b90466127c18790150dea0bec0d58971214a194c25f864a8f23005c12b8001054e0ae43c8818d18d641ec8548f3101a608cc11c9015214e160c2fa89810e5132de069907b0e5a160c654c233202931ae1538c6583a20d1c38e825901a61de4794923514370c5459e425780020a9c0e8807300ba095c6358b7d1436396c6f2834718c9286e15381d114362df40b882a703a201cc02e8c6380ee361c1378c6304a531be0e882a704a61de491a8239167a0c54807908f2102174402180b098db0b546c34c6b84ae05c400082a703a201cc02e8c5b1cb637941a381a918cb01dc12c8c63a3ee46d495b4c5b80020a9c0e8807300ba005c1658ecf068e06a412c91f7256e127c05c835f10ad0b2e1658d8698ab0c7459e4c519f1a132c83d4b3f8352069c7c6425782e2000400b879104ae37941678b4084af095c59f88410e85095e15c82a703a2017459f82571dad2cfe0b88b3e96fb06a40cf8ff496bb474c3a34b4182e2361c0498e27009a05cc6fb4791802e1e440e14b3f859e361a3c8c2a703a20b443c88a1b9d9e3b14507c34703520c545be82588f23361c72d8e4f0e270c541a7425780e63b3c76d8347035212941634001802e3ec40008e3704ae3ae438987910176283c7f0819f255a1ef2507c0170002095c75c87131f6238dc1c28791056e02ec01887bd0e0e48242108084907f16cc2eb47bd817600c4030479182e205d43998fe08e27000471b82571d7202ec8118fb1207613147d89023000238dc12b8eb9017600c403081771e2640ec38287bd075f2d0418891850639095e00b80011c6e3ec46a390231a8a0ebc7f082570e2600d401b8033200a40fc78992990ebf1bb43c847138186067c4bb44c5898a1c140308005000e1c72262c34705520944916883f0022096212bc0c302e205cc94c8f13200a01340e78035012601841378705192a48b414e82a904ae40ec1a291ba875f005c0008e3720463ec43af902f075e40ec15b838511de401401a84c50142031c8208713031a1f1478948ef870a0adc3a2c28b05ad131603087070e56070c0c68f1301a613121d7ce37075e063478980d300661c7441f81cf0e8a4014914804f051601840338097018e41042448235207e102c822487d856e460241fc3470352055a3afc0170002408c7d88171075e40ec399c38503850ebe71b9299200a00d46a38d4505520d1c39987792452018403380c7208240bc1d78f130e9345240268d2b14350ebe39987790eca00d40e780d305f6095441f81f304de0eb40498051207d0c4e175836084930aa41a3887c8003005c811902f062600047f08eb9017a3ec40ba8233200a08e40e7803b04ea323c822808504921c547898765008e07c41d7806c8003005c7d8831300023f822c4c2b726f909260e780d3007e0bec2c187290e6209443b48927049207ba000c045204640bc6a38d45046601b48028239039e41144778f13000202840659041064234ac81f80430ba2341c058c1cf04a602c40f84001a05e01140368233200a408c2c4903b039e08e482288ef1e26067c6a38d4500020aac8238a0f02e2064c03b804500da1d2420282b71a8e351405c84b3208206dc3af87f1099211ac04b8a1b851e1ba2507c0450466361c04a828f141b3384501c10f022e036c5f248678cea19cc2e1864c800340bc022806d046640148118589207601dc3a481cf047241144778f13033e01c40008d8702e2219c7b880d713fb04a40958869864e2f949414867833e01c402d91968003073c137828f04a61de48fb8765256e000443481f10c2619342e1886691df034c0b9803f05f6160c3988769075e07ca2c4c2a9068e162475c8175017a21f60cf836c8b13011481783470552067c119806d200a073c03482591e261dec3ad92db16820c4418e80d7025a1624065887c8b1306d40b88539021d0c4e817801720460c4c2c488ef1d71130e01c84c291df0e1415b8233038640140b881cf007609d447780a10182094c820877906421d9481f823903e2174482248ef84ea00ec0e780850e2248b466d82568b130e1415b85891f611f1621082548b1308cc0e1900502e206340e78f1301a60bec01f85830e621da40f7842184de0b5a189d0231f62005c81d83131d721084119900488430d1c15481cf007609d45bf82591e261de490a8765047207c482283af8ba2106c81f4313a0463ec481d902f002e08cc80280691e2645240c682cb85aa070a034c1cf0552034c01f871d0f8a)))) (q (q (ReplayFast.packedGroup 6 0x1e1c34a472f80ee02e2381c1cd25de22d410944e38296000400b8e3d1f6e138c75e904b046608e4804905f0f9600ec0e6807100ba034c17d817706d21ca4398872f0dd61da438b839103e6021c2e785d108d64164025842f07bd1bc61718be489c7450471e436981a6160a124c2332011052e00080170492052c1b486f11d5200c415b82a703a2138a378c36919ea002c37887030e0a4bbc0308fad006e00cc94c8fcb0ebe3bda381c077056e0a9c39283851f52069405c84bb1fa51bc603b82b70de21c14977806125e23eb401780370516025c7e584891fa2103411a8fd48de30a9c039805d0de10da61b4819f056e0a9c0e887670e063ac401884e389c60182381c7030ecf0da40d58767130601dc15b80b911de12ec80e498380ee06ac0cf82b722de3ff23b3c2b7054e074497784e38e0a46b49168b3d04b20c4467c444588320ff21b4c3690ece0a9c15b807300ba138c38291ad0fb22cf424f8311088a02e44abc021025111161538cef0f1a1112271c06125e2138c01b80311da233bc3d2c7a5046a3b623d2c405081a3b5c1cb85291a711d9e1b48703856e002c15383850e4a1c1403084e30062324c68444e3a5de01840188eb486d30da415b8077054e017403984e30e0a1bc68da87d8888b3d7c2228fea89c74bbc03092f1005e00dc01982b709c64a64145823502e2025c2bf86f100161c0c8568dc107391c0e03b840d0e06035c6318cea8e070a9c65e8961088a122484046f19e7e3ccc2068c7489c701dc15b8fdd0172318c24f81710e3e0b5404944c591de32ea1b4c3851971052e124814b002e00041b48fc71d5200c40308705235a2cf418a8fbe86d33f1c26281a31f520da438292ef00c23eb40199299031a3bda1b4c2a703a246b49168b3d06d20962262cfc7098a3ea415381d11f7e0c5459e876d0ee2459c8fb875b0e1a094c0da806104de05c40178092898b3f1c15381d11f7e0c5459e876d22ce47dc386825300c209bc01987a4872b00c4204847300c60d26954808682a32cfc762414b8492000415381d100e6017400b8a5302320e540d484c51d9e00c403087050e0e46b491692090e562cf48f8825906221b0c1a4814b02a2461404386eb1e6216e44ab80f8898b06a45be82a703a201cc02e82c900fe1d9c8a48f3101a600cc03087050e0e46b491686eb0e562cf48f8825904a616e43618349029603e427186fb0d2a1dfc38183230b0609fa1cac0170002092452982a703a201cc02e84c50de209641a383491d9e00c403087050e0e46b4904872b167a47c418886c3130609441ca46f1854e01cc02e877923ee48a491a92b700c24bc48f8849f006e00c420285f321ae3b42262c017000209242628a53054e1d9c3788ff5193e3cc4026809302e20a9c039805d036a2d343ac8755006e48a491a87d9213e4bc48f8849f080a17cc86b4c958ca61932378c077054e0744039805d22923cc4069803300c21c143ec86eb093e0e4405c82b90de242a429984ab2149131615381d100e601741a384c504b205c43bc91f7253248a491a92b725de018497891f1093e00dc20285f321ae405a1cac0d302ee1bac0ac808701f216e42738394991307441a7831506223b148c28b3f96fe3ca2529c2a703a2294c7c68347098a09640b8877924524bbc0308f6b00623222529c2a7088a2cfc529831f20f5322694c8e988ecf09bc1458c9520290926000801704921d9c70d8d0119860adc15381d11952322459e4cc3870a3ea40d28fd3046608e416a8fad1faa330c47585891fae19ec7e84d019f7e0adc15381d11a021c7c392849f0ec202e400c802100ee3aa451784c304ea00ec6478ef703de05c417b810c9a030e147d482b7054e0744039805d04660b547d68cc30172318c24f8171256e1df48fb8ea904ea094a661c0771d5209d44284ca9856e2d063b691f708411d9e6548d031c4e067c6808e0b056e1d9c6f2817519851d9e0cf82a703a201cc02e807718c602e43b38b409a070a9c65487db1a0637946478e3118d22a5c684c385056e07240e185791a0f1ba414682d69a070e1415b80770172127c38f81ab0976399a3edc3850fb5340665a8e4e884310841294cc79a561ba265cc2b70e3e01dc15b91b499530a9c6548c5f1972331c64782331fba067c15b8cc31fb9331e03f817102ea1d0c7f580471aa132e662f82a71972323c6634ce9a38245da66dc5bd0bd1331e1198cbb9ed632d48074cb982ea3392654cca918be32e4758819f056e32ec661cc63004204a4188919b167932ee0b88743008e035c087927d00d932e615b8077017232e40cf81ab09763ff265cc2b700ee02e424f8045054e0744039805d0efa1bd4945923525922cf4129831104de025c2bf9185032d32a68a08cee98c70a9c039805d2331317e15b838506270dfc189838098bb2c0c0954c5b86f604a407083608e3f0a9c0e8807300ba1bd4945923525921c7a3f1c385056e0a9c0e881a701aa1d041a2837b062232ba3bec07318c51d9e137849f247d092600082a7002e09247e38e1b0efa3ea43f18ea918ba3d4c62d81d102e205e477b804701ae08cc0868fbf1f5a0bdc18a803b04ea07bc19f87ad0ecd317618f87e31d5228bc15381d104ea317a3f1c77d1f52068c15381d11f7e0c5462b87e28efb0a9c3be817113023aa462dcc8f145f08cc7d64981831a) (q (ReplayFast.packedGroup 6 0x3eb20c9c0f7029602ec061809d013e0284000801703263ac41d583ad18be3b3a1d6c1d1068e09643bc91d3246a1d1c2fb8e9887573a2406981511d9e0e1415b803303a2017439287050e52019c7628cef0e6605c43a0858301f20d1475a837b06222cf43b686ef07561e94768419381ee052c06380c3002e01dc0c98421056e095c1d644218326013407b814b018e030c00580010142005c2ad8d1108423fea2adc1d1229209bc129877923a648d459e8311230a0c74628419381ee052c00b8193056e01dc06380c318be0eb68c08ffa832703dc0a580c7018600040e8809d014201740c98ff51e023fec1a380d30066156a0c9c0f70296031c04e80a10002005c0c984e301a600cc397907b0066074402e8731009e014480a909f05f60954137876702e20eb42c147679b46002c04c848b14151cc683d803303a201743b38235202a0bec12a826f0126025c0b884890b06427c1d6c7290e621cac37587690e0e07cc1d680668ecf13146d1800b00be090439092988e5f074402e83470ab709643bc9229246a1bcc03391f1072210142f981b889c707447988a0f1e510c9e94c804f098a1c820dcc4af07f9064e0e890a3068e09643bc9235167a0c54845414b81ee028400080170296386c0c98ea901823f447df832710823bda0c9c1931f8e33d467b80450372095c7d480cb1fa2108669584208373064c7e380a11dee06e41198fad1dee00fc0508fbf04aa09bc2ad41b984663eb401f82b7070a1f147df419383263aa40608fd104660c847d6827518dd064e46381b91f52032c7e88791032633d467b8047084313143744327898628ba0dcc9810f21052e07b8001002e052c0dc84e3064e379405e8e271c9e0e1415b81d1196a382c2109184864f011c3b3872f01ae04a4119832717ca04343f1c1130afa06623b3c047070a08cc0e181c9047205c43f187670fb7035c62e4767814233bc65d8f9b018200ec13a896101620c842e88f9289c706e43b38077056e095c271478d883a10023b3c04d0ece035c0958233025221a4036476784ae33940658961009a34ac65584c5851e332a12bc18d0e6506e615b81d1013e028412b81b91bee251c6f280d3017a1d047138345070a0dec210c31118ae10820dcc09f014213143a183af04661d7c05e8ec51d6a0da4395875703711d7e7588feb09863f7239cc739017a032c76b47399d6203047fd472f99de02f467244c5870a320212bc2b7014201dc12b8df7098a138e71380cb23023992210c0a10ef21082262c2b7070a23bc7188e4f0e4a1ca43ed836884af028412b8077056e138c06591810989156e0228cd2898b0114050908b1e7a08cc262901a89c701147808feb04663f74262c03f19b2095212bc73302e21f8c1c282b703a21c94394825707d3316c188839d96822cf212bc4c51dd60da47c0414b81ee00040a5839d04ae156c27183e91bca02f471343e9808e074405083470e3a09640678779246a028459e91f106220c2418a85f31fd601b409680cb07d2434484542578296005c00080f70142095c19c80a1046608e43818ecf202a429c060803b04ea02c485185d10642427a381c1d1068e09643bc923518aa17de59e83112309095e075818d04ad0e760a580eb000203dc050839c8ab7000407b80a10296341419c439d82e2095e12b8338829700040e880f7013a028400b814b03a60e746328f311fea41ec06980cb214608cc80a81d100ba00fc2c18729235a1bac8f883910be64342271cecf017a3fd21d7cf01017a3a221cec00103a2005c07b80a10296074c040839d04660be60a88f311d9e41ec261901482a307441a382f902a10e760e8804518d6368c798907b196e1de4129826f1b0e025c0c88233202a0c3c17d88df12e1074e72d8c4f1bed052e19c815d0466052a0aec1d103a60d1c12c8779246a2cf418a873882970ce40b883af029605740e18c6d19123b3a19cc1d11cb6283c72742f9862a2f520f7c0d303a209bc129835f0ef248d459e81ef202a095483d41ef83a20c547278045113105760e88cbb02ba33bc01f8d8704de094c12a877920f62d747c041d39e6205cc7fa415d9cb6382c18f8cae8297095c6fb40f78296005c00084e303a63edc07b8ebd006201840ae87072412021413780fb1fca067c3c641d5856e0b5a07dc2b7070a0b5a07bc15d01ee3c647db8d631ac203ec0c681931fca07549778061201200dc1ce905883ab067c956415d9f6e05c407d8ebd02ea1ccc7f240fb81ee3c648258fb71ac6358407d929901260254804826f051e073401a92ef0e0a1c1c8e08763099607bc7bb82f701ae338408a40f7a0960d947db82c901a600cc03087050e0e0944904872b03aa0da407b80f905f20ce475e808504f21dfc90f88030696055c0ae81ab09c2156a19ccfb7209600cc03087070e5607541b4900911de327c7f241d580660184383876302e205dc75e80fb2532024c804826f039a49420e9c4e302963edc000801720aa0ab482583150e0640240e9823520bd074e82a904b062a06a40e98f1903aa3af401880610e161eb41a041d5855a0c54381900905164a648a481711fca2d340da800706721d620e9c2ad062a1c0c0d4807100ba0b24069803300c21c143838251235a1f64904872b0426085c24f81d503a617d42fb906105721cbc75e817702b2021407c84e104f2) (ReplayFast.packedGroup 6 0x3f42040c14b013a005c0408385039216b40588017013a052c04083850392070c0c6806901ae04ac29e92151bca0304732414b813a0a9c00b814b1c363bdc7df82331f5a00fc17d8ae304aa130c7e5826f1d52361c0c88045061e08e487b8369012d052e04e8017029616b40f78385039107be1538339046643dc02282f88297027400b806902960e1415b82a703a20fa20a5c017013a0a9c19c823305f2005c04e833904660b2c0b88191061e07ba034c0b1000201a40658f990272422a034c06902961bf4713414b80d202c404e82a703a2005c04082b7070a070c0c6814b04ae0c641ce4069800201a47af8f01026a3faa034c0b1013a000400b80690182317c19c836d1f1a07547c0436da2823a2409a814a84af3e640608e988297422c0608ec481030ce41198081242a063411c814b04ad02c61b68001079602c2271c5cb11e10f2e1e58c8509c6050c09b8f8089c73d7c09d8fea884300a406d80dd0806106e30286090d690f2e1e58141027a3faa1e5cf0102863ca21b6c0b100020db46298ef71f7e04ec6428f5286db005c000809d016203ec1b68a3f07950db615381d1070a0db483d813b190a3e321e5c0170002027405880fb18be0a9c0e8805d00e60db4851907b02763e3406b9185258a0c448528c7316790dae8a4818d009a0a3c145809514060c262bd86bb0dd103ee62f80fa82a33cf40a0908a81f70a9c07d8151001603ec0e882a7068e09643bd92db03520dac1af8311062a0c24794812901a6006c44c40fba0f6050479840b1800202c407d8e270756393c09c8c851c150eb62be86e88757389c6fb813f1c9d03ee00b800101f602720eac2a703a2283a07dc6fd03aa03ec8a08194864f065416a8ccc83ab3ea477b813f1f7d03ee11982a701f60adc0ea87430636323c7878fdd027e403a18dce891d8a04fc75841d5854e074402e8d8704de094c3bc876503a6067c3be41d39fba3c048b68fea81f70a9c271815d18ca3fd409f907a8163027415381d1002e02c407d8841152e386c63483ab038607240b8818d1bca43746478e31051a075419c40fb83a203ec70d831b02e2064c0e9431b8e660ce207dc2a7046603ec7d6917502e2323c3c78ea881f708cc19380fb056e0e140e485ab033601dc02284cf00d903ee3c7831a8163005c04e82a703a203ec0588a971c3631a41d581c302e206340c78de5191e38c419c82b71a0d0ce6153833887570e141b68e5a8163027415380170466485411c83ab19ee33d47d68fd501ee3aa401d82750162174420d8fca8757005c11c9215008e08cc04e82a7010205c40c6814b04ae0adc1c281c90756323c80d83ad0fb63daa1d6c1a70e3e128c2d1901c87570a9c1c282b703a23b1476c8b410a55052e1538702810308e490a82330102052c3998257854e3b3c80a90a7007609d405885d10836427a0a5cc89063a0d3a040c0470466095c0408a030d7603da07dc017013a074402e80690756386c0a5817103a60adc1c281c90b46399c0d580fa82970ea40e18e67070a06ac251814b1cb50eae00b809d054e08cc1d58ef71f7e3eb417d803f04aa130c571826f1d523f2c0228d870322025c11c830f06d3124c1b48fd48757005c119809d064e0eac18d838518510eae00b809d064e05c41198191061e317c0f7c01704720114119809d054e074404084e301a61c7480a907b214e00fc17d81ef012e2b8c249909f06d3194c32b85d115a90c9e11982cb0e660c6e15382f881f7128c38f4069854e39947e88f3d0466406c01f908b04aa130c1378ed700d203ec85142c787460e8435a409d813a38dc0008c8b1e26321c81741c780e60aa48c8409d813a071c7f080bd01963ae43c79040838f02740508017046640146a38d45038e3c4c07b82391d724114060803b04ea410405883210ba240fa0e3c09d002e08cc80281cf1f62450475c80c116fe410481d8193870a28fa04ec6fd0139052e03982a9068e0b1a07bc04700da08cc8a4818d051e0b5450181c7012a43741e585770925027600b8233200a3c4c01f8fb1039e450475c827502ee021438a876524a240ba000c017000203dc050814b1ac2358c04e8e3d0186031c05d8fe520b63af43a48d631ac2064c1939008832701dc43e8192849322d410a4193839a3c6482a904b05f60c546718212813b052c07b809d013e0284000801703263f9412480cb20b602f475e8d61008a13146b18cc684933f947db805d1e3208cc06981732012073401f904b06d21ca412891ad0dd6249c0ac84e7039a084c10a85b905be0c5418d87bb0695064e0a580f703263af4060905b1082000407b814b03263af47db809f0142005c78c817707560adc1c2904b0492034c0e683690e5209448d681570a3e084a1d5c14b1f6e064c75e8f1901ee0284000801720aa05dc82583150755064e0a58d631ac2005c022819322920634147828b141a02520c9c017000203dc0a5904b1f6e028478c8193056e08cc1c29009039a070c0b883690e5247048d684cb04263ddc1888c5a8327412c82a83151e32064c0e18171075708cc80481cd06d2084c8d6872883273c6482580451ac6358463681910dd208cc1479009061e025c17d865312e1052e07b8001002e052c00580c3018e02ec0c98cf51f523f4475483ab0e923bda1d5c07710fa3f1c0058fbf062a33d46a682fb064e))) (q (ReplayFast.packedGroup 6 0x242442d824b023a3d2a469c07d00ee009400c8d3b0929000600c806d00fa009403d80790c62005c634800107c2242442d811d11a523e605a80b300fa01ec35186c718dd21b62a289290ada14fc03e80790ace15a4492886d123d236607787468c3b18742f448d781d6140246ac07900ee322459f8a530632315476f48d380ee01e4468890b11f215646fe8f5508123d42468c8d11d3611b474b48d188de11c47ca48bf8166008c11288bf119f1b1c36b48cb9f863d5c18c8fb2917f02cc01186230449225e31686d690ab21544694877838a0e2242ac8d9117e255c468854510e621dc0a7889700fa01dc012801900f601e446788550aee232c0418ea30496235c00b88d507c6321a42ac8cf10e621dc0a786b7112e008400c80791916152442a810f00da03bc6f6813b1dbd234605a80b300fa01e4468856d013a159c1c189710711322e03b807b00f23ed4752824b0106235c46f88ca90db160426e8b7d10d931a603e807b002e01dc01280190ca631a2644cea51d260c647504c8787723a9a640c7fb09fd31d63fd883698e715fc24c4c6f8cea193a636c2070d622f92635cefd1de605d47414c698936126426883e098cb1754631c8190f31317e16d80ed05fd317616d82fe90e701dc03c887298b73bec0ba8e7a98ab05e47a44c538ada0712628c3650715313e2da85d4917f02cc03e8383029921ce2bc81c10331217e220863490a721cc45f885301e6217a45fc0ef01da22fa439c84d10e603c44424c299dbe39d40ba8ee097ab1b148954b7f8ff61d1a5bec6c5023a03bc28b87ff0a0118ee220863a96bb03c48924b4d85fe2d063ce87fc8fc701dc010801900f21f8c0ca4b3f80ee01e47d18ef102f23a8256ac8190ba51c363d7870c94a701dc03c8fa51d4a05e47794a2f84660e3a507c6bd0dd128360de8a0b99421d62502c4d9093127f603e807909e215a239bc2ff0e6e0c8a4c1c051012d07960f281e70d69260635a81e706c125c62d1859c888b0e5c222496181aa1de24a3c46508d215c43a0492780ea129c3ec48f1855a06c437a48ef8506025a463cf2b08123c9a45ac4bd0801226625784d490d30acc140881583b20992407c04900d916e627885b88fc316d42eb47db88de11b474347cb806211bc04347c58ab2111a3ddc05302251ede30582248f63069c06a81568f4b328438a4085a55202123c8c07b057a02e23c7c0c500c11df607291368ef7384c3198e0a8ef3016c9bb42cd8b8a1b3c35a415b853e0b340ad92a484a70a7c0e7827104a51dde06f812c8eeb14843b4c4bb08010f9625a83e48ecf0d5c58f47618a6e14f41ee428f851e025a3afc389031e1ba23a6c37305d60d6a1e5c36507951d262d985d48e8f137c2804743901e204a3a0c4f10ac9045e06c81668223045c00d81108e730af41c043e5873e0ff21edc3db003e0f92399c79d05f91cc617283608e5f1fd440a85d30d1e13fa394c4eb0a251c961e985128e3f1b4419a471d840e0c3a381d12f25011bce3fb87b48ddf16f432346eb83820e22332c57108b2158a2fbc5730b7305942b245ab80e201d41d784e10b13201c3fb85008b07041c289455f8b8216fc016455b89d6158a295c7830f6d147e079817c89cf487c3a644c38b7a17aa233c2dd06a10fa60ec8266863b01d403983b082bb0b541c3414b82ba0c740a5903a879706cc1c443b18b6a18ea1d7c4e10abd0eae15e835707050e7603a84a90fb10db62b8856886d30e5c20b83fa8673014404a432788ce11a41cc90e886370c9c0d3831a864f0c9c7a781af1f910c9e0d681a903623d5a18dc1ab03523e3a165c03900b602f416587e105f3470438842cb82f2021212bc037018a102c03242558b86191a0f7c579033907562b6857702d2006c04a41d3808a02520c9c2b9096619c20aec31d1f19054606f812882970c7c18c907a81fb1654278856281f7037c0b340f7862e047a058c0e505ca059a04ec4f10ada163c2b1408181b206040b34069872e14cc6aa403f854e074450240178ca21992000c017000201a4811803f1c7a1ec4825403f807e3f94825813f0f9500fe040905b007e03043bb40819082412c78c81351eee16b487b84352282071400d8129025608e436886d70336136c2bd8554807f08cc80481cd00ba3edc82d904b0f9608cc804807101a600fc17d8ae320b2450475e817708e6021c38a872d0eca1bcc1d880fc80d3000400b809d016201a406180c7017602047d48ffb1d6201dc7f581d510fa3fd2040c00b010203dc7548fbf06d6050477b40f7801603ec1b58ec503aa064c767408180163b5c1b5815080d302c404080691c363ea405e80cb1d521e3c7e84069810202c4051809f013a000400b806901ee210471383391c9e02f409c8de51c1601dc06b8589025204ac73383110a2a2cf43b8880b0b1503de15383ab046610d40368045075e0c6c05e875e80d30204058809d0002005c03480f702ba052c713415d8e72013406b823300da27f40ae80cb1fd607547fa415da1160754851414b8196399207bc739054e07441d58233008a03dc15b814b064e1c943b0815d0196074c6528cfa82bb422c79e813f1ff5052e15b8739047208cc03b82a703a2361c636826f0e4a205c3b087750196074a07bc2a702ba319485180cb1fe9020605880170296020467b8cf51c3603dc4208ea90182) (q (ReplayFast.packedGroup 6 0x15dc634489d81be4e523a4c6130e911ede16187b68b7315cc2dc4829817620a2416c0710db21b6c03a91e690570b941ad46ef8ca21bba3f5c2bb15ed1fa6027820e8d0305942b3462180e201cc2334479897e0afc05c4369897614841b4427b918a11e413d894488f3194432a88c508f21fac3c3889c88f32314310865100de01d423c827b0fd211dc263882b105a1a0448e482b84f620ac3f4482d877220b244ec06f00e622dc49d886583da09f2416c07500de20b447f84c7076611dc3f287f70a0e03c4432482d8a9224da415c27b0c4201d403785430a8a250432889370caa20b448184c7076a11dc3f28811105520b630c8902905717640f688b08fd3188403a806f00e624b432a8651115a24ac0f6827d0f0a1fa423c83b5105a24ba31cc1c111910c760b28d4c84f7188413d8639063a22dc32c893a8c73188403a806f10561fa423b84c708f209ec31c889d120624dc49783b90a86247244ec07500de20ac3f48477098e11e4416c681125623f41dc854712311a062a4854511fe0ee447d46398cb222744568549116109ee03a806f00e61a0431c882d10561e1c3f48d7504f51a060378073113e1a0413d489f80ea01bc3c287e90cfe11da310c6210cae245a310c93b121a188444f86550cb6244447b831d104e1fdc48a8541120e151c4828c8f10b11886486806f00e607b413e877f103e0c7445785b3127e228c36386d70c4223dc3298900915f01cc03781ed04fa1dfc40f831d0f0220442ea86110c2624fc46788a39282194c48a489f921a227444f8653115e0c7441387f7114622c248dc2eb0665228e2a388a30a82229c647884e921b246c48686550ca6227a486c91b0c3235e432d8911121a245418e88271022234c2a289049af322bc45888ad063a209c40888d30a8a228a48dc61900de01cc0f6827d0f021dfc408881f0bb20c741db8d790ca6250448d8545125935e6482890d0a8a24526bac68b08ed35ce2de86510bd535be35983369adb0b941ae4d6989720afc3228670925307444944d6580a604526b1d08f213a18cc8284d6187721f826afc6d10d9e0ffa61fc6190c2e30fa6aecbbd0cc22f025ddc6130c322eea042c0310109355e8b981229aa3073415682129a9b13ac2b24d478b8e00b26a2c3971a7134ee1b083829a6f17f46144b2183be2c82684c2ad062a210a042c0bb010a01821dec1431a11010e02184070ba20ef2696c6530b92115c3234c53830a314c0b4478f80661e3a337c1d7044919b633680b70cdd34ae0e6821303e61d8c3b64d2780a2024a218c04b086201b268fc57b0a25346e27084fe8a5f00e429745a78b4e1ba268bc1a101921de268ac5a709b1344684d908d0c66413a686c1af023d3426061806092ef068406189769a0f05e405e80869a0b18fc133452f82f214ba681c6570c5d20be18f882e92ef04dc4bb47c784ee022239ec5870f8e1cf2680c7fd0f3a0c1267dc1d1108933e60f6830519ef318c2ec4cf5854e47c2677c0a7152d33ae73284711bcd33962dd85ea99c700c48d047259efe04dc7f4439d855e0e72274c4e90af61c92670c65b012212724b0c1a712c133660ba8dec99a707b42ec4ccd8b66174a42dc4090266216a665c6590dd1331e07885068e331c6417e4cc38e661d2265ec1391bd532ee0988e04997332e40a18137027a3b9265cccb91dfa04ec7704cb9826605047ad4cb7843245cc0924cb59c1a04c46fc4caf826e3fba656c6cb0dad32ae3ca82fe995304dc09e8eec994b15cc3744ca181e2323c64fcb412501324e7c18e51026e3fb2647c0f10e8d322e1508844888704ec2214c89839a0abc10a4c87899232b43f64c55a1f60ff2614c4bd07f92df6160936e967f1204529c39908c52886069817702b127d62ac815e86e306c4158837092df069c06a812492af016c0d7928a874b13cc1d286b4926b158486f4929854e0862298c0e30a6204b2492c1ad0249247e2b8845101f9244e1ec80530bdd202641188089217207c3c949099212242c4aa80f11441242e07680f3136d24264b789f501de2af2474c12b11cf008405c488581062212472c6dd0dd1238e27488d58da21ad2469c3b7119716d42e948c98af216ba45fc4f107ca158a455c6d9014a0b1433748a98dce22960cc8197009a025a30ec5bb0c39224617481030619223e2da8813103e18d2444c65b01220a5a1e8c3c307a200b2442c17f100a14120b5c01b02d521fe028809a90f7407c8178633206d21c62da85d50e671ccc40e486d8d8e188436b485780ee01ec16a885183fe0a4a000c00110a223b2124c24900c921568288ec904e641a2428c00111d223244ab807d00ee008400c807910e614fc43d88e50a8a238c087885709be03bc08e8b7d1dbe3bac61485810ab216a42b388e6909b3e447c483151ee500064ab8855126a21cc4a5853f000222a4438807d00ee008400c80790a8a043c452885109be03bc08e8b7d1dbe3bac61485810ab216a42b388aa800314fc43989570002222443688910496008400c807b0a8a1524087884d00da04747718f750282380a436c53f111201f40128021003201ec00b888f0a8a1524442810f109a21fc03683e1023a0edc7748e0910b705047bf4001917e14fc439895710da155c0a7807900ee32240418021003201ec2a28549021e23542d485ad0b46232c00088d31226) (ReplayFast.packedGroup 6 0x2c367cd81ed14f926d616d89a9067a2d72399cbc514d22c344da81ed067a0b6c3998b1c94e72c545fa49c798722e240c48f6b1b5235844e38bff09c236e42a08bb0938f271c5394d618afe2e240b289fd123e02e41ba835f05660e1a0c4cb891b523c3c0c48b9f15a630e45ff8c2509c216d460a8a7d16562f6c36281ed05b6439c6b0418983123c3e5c48da918722ffc2da8f0f184a13847c68ad31f021fec60a8b2b0d8a0b6c41b4f8d98720b945f2830b03d603ac7c64f0f82ca3c3c35786b31d6220c41b08dd51642097c22884bb0d013eb65cf84eb1e1d3ea65fc89cd1f470b6c19e8b4c963b358458e4f9b877235847cd881a9f3b318c3f04f9b8ff6346a5ccc3b9076e2e627c8c9450fc13d5632e86e8831307f40c44ba985ca3d525cfc6b703fa15cc32e88e4963b1f841da8b9e959733744058586938f15045658b1d138e2ea44018bf49f1f13846dc4de785d6379c48d4db98c3236e27c6cc1517fe1d1c3fc8819189e1d2430888cf186d058601381609f032ffc60a8ad3191e27427bdc6fb1026313a7bbc2db067a03c417f4f738292065a7b8c7d710353dae36482e51e3e2f9418586d7030245327adc611119d3d5e21d849497970edc5e54f5582120c2a7a9c5b50c6d09f60f6827d11b60c124c0c6dd130237527a8c78710393c3e0b2836d0bee11442ce4edb890a0662760c1ed10e12f463ca873e901300740138112875f0ebc4048634920b1e7c1914803876e03c419e880289ff206c3eb8412876311041dc8d1b09fe1fe40a4882307620d820c4c2e50d6e1b745f2830b0cba20c40c486e8900707b448246278772346c2c4c9450bb107f661d81fd17fe200c31381650292382c2c44bcd979a04745824b159ea22f422c4cad3187230944e88edb09c203c42c448038c4e07f440146278c4e382c0fe86291e023c3a313cb891b52382c0fe85410c4e05240b2880315a630e45ff89d11db6201c3fb8ec1191e0cf458a4ec181e21e5c3fb82ff191e0b6c58a480382ca052470582e5061603ac61c8bff184a138428087f310063b6a313c6271d813b7e00e80271dbd3c7e1728f1e9ea32c7456589c7067a2c7456589c717520b6c07883b31b053d3e0cb81991e9301340894f4189e6432a79fc2070bd93cc627986b49e3f20c45f24f198dae1b242a64edf82263b7a760cec10dae1a9c4188dd506c217b40ef842f04813c4e76f805103353c3e7608dd51062007401583dd0bd93c0635386d68e730d8439c835c969b03c45a64ef78cc230da76dcbdb1db63092778c4b708c93bae1d991169dc707647494ee18b7617b276fc09703353b6e27090c09db3007401583dc9daf08242f84ed197b60ecc5d84ecf8c5617a2486c57f0cae02344864ec18d6217046ea4ebd896e1672502c07700fa02d45024eb985e20d6a12fc1e904be02e2758c0790046375274dc3731c8b04ac19841fd8afa3ac41e483d91c8a0b940848e97061a07f474d4eb58b6e198431b4eb18afa391417281090a263a5c18684ed09de432a722ce4515a53aa61ae835f00f60bc2750c07900f60d7a74dc2f1005a05860b08dd485e30bc4179802c9d2f01e403b819a893b127424d4e938566099a735c2090bd9399e4e7833d165139162be8e4509d60c740b28569096e167472dc53b187539168858e0b18722e2461d8da91876151c5ed8c2516562744220833d17b62ec426d84c7211538f630d88ce9c6f1b3c11085bb0c3e183a718c60f1c4f12f41fd461d8cae1872705c6b90cae36ba6f6c6cb05d60d6c1ae8b2102c237b26fbc623119d362e3a683731b1537b6095833a9bd701340494de796420d6a6ecc1870a2537561b0835d057a099a6e8c2db01da0cf4890817c9b9f17040fc85ea9b8f1b3435a4dc58ade13ac02b8dc380a6144a6dfc6b70dba0bac36586b4990332044654dbb89be36e61db88d31903320440d4c1189be30425cdc3b9076e2e6a6dbc0f10a0136be36e90c89af708846bd4dad81de25d21d8c247076136ae0798d0f0fc136a6175874d06e61b2c59083329a0f341c40d4da78d960cca6d2c2db0d861bea6d1cc63060936661758d918d9e0cda4a7c0f1129d362e590891a9b130edc2834b4d969a323a6c1c2ff1a0e1e6a6bfc2eb06e60d726bdc6cf123535e602780949aeb318c1814d0f903620743ce87fb1a1e0c0a6a0c2030529343e34985049a0f1fec2834d01895a1192670c3b9222d330e1cf84b508c9330607985aa893b11a4256849c977f18645df45838af60f542c14827904e20444654c87804e00a413680b708d131d6014801f022531a616a829a98a313cc0164af7a25e35224fac505128b1fec40d461d879a18724a0c335127f037c0b4493b840617c249bc2d504060a6a463c8c71be124be07980f112b524b627a86b489ff13841d7912909fd24ae34b86e8923b4d6c1c549198cc2302248bc5b70d820b7463a4915876e445a488c3d7041617ba486c3d709392416680850692071864469490183be0aec13648ff8366314247ec613198523ee0638c8691ef081468741c78352071a478c0d7198114be05e852e8f8f017447844b189621672210c4bd084100ee01d87c691c706ac4fa48b78d76238a458c0c11a8122be15b80b883ab15e40ea40f7835a03da1cac0c1072916360d8858c8d0315cc340431d8ade0c72456c0391a0d228e2bf8ce0913f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c2798c5731e61021613a80849eab1ac435183349ea746a438349fd8ae627f27a8c1c103dd3d062c885ae9e6303f405c45c18b8207ec2f54f1f8d5a0cca787c19d033203643dd4b5d80aa044a4fec9fd16ba00b2591c6d11e6108361068b22859b0b8c1664edf849609e276dc58f0e813ac68088ec904ea414265dccb91c4632ec6f8490b921618da74dd25f14c5399e36e82d09bdb0f246f3c4ed0a2524b6366892c9bab01e403d8360984701f4611446382c6118a6b0c2b304d1235627888d49a8f3164374476b8ed6159a67bc2b304c922c601e88b0991f07641354c8185ca0c2a62cd2a30331308e1cc802c982303440904c0b857a09b25fbd36d02992fd628985370d4a1acc27790bd03ae2f5e0958336973f1ae45cf86b9151a3d025b9c2a916e52f1675e856896e70d1c5b94ba389760ff2555caab15092e7e17188d496ef31641984b5d8ae613e40b18b5d1de215a25aec5730bf21594232816321f52c7658e8c1117ed2c8e8658a5716452ca636789cf0d692c8e07f830a962b207c31b4ad1872e295a566c3371587038c35a4aab989a092c5b54a8d8da224b253ac0ff0059295e17382e90059273e17689ce94ab13c42fc49cf85de00b24e5c109061d262e36884f505de1ad24c0c09118e5235e3598332904f131c20748078da61ad2340c6cb0d01200e2bc8d1c8fcb036c06e86b48e73195436c86e88d030bbc19945f98ae6158a231c4f90ac9062e2de865504ba19240c5846302ca0d7c162831288c7382c2de865504ba192432684b908c60e6410185ee8b73195436c82d18af21ba20c5c25d0b7a19543268649097201f435c825d0caa11d41af80b90db20b4414b818b0dd111d61ba80b88677008423a42fd8d9a183a0feccf705f905860fe85b902c206240e083b103121514626854506762ce419e89e4867715142a18bc3150a2ce430c833a82c307f40b081890bef151457045b983fa06242a28b968abb401c8098633201d148e1cb83fe8a37090c407823c82c307f40c486bb0af21b74374865d05ca042418681611d6206242bc8b1503ee273c4da43b186e60e2219dc2db1d81097e4da8be483fb097c1d8869f031215e436e8f5503fa303c6268189067614f429141fd8d3e1acc0c485790dba2e5c0e086e90a3607f4626451b82ca3b6c2b443b187622ca223ac01902263a5a1d8c1890a7e06241798475172a062417983b108eb07045ae835507110ec60c482eb05ca0b645bc847507621524270873887630ec42a48681175a0edc56880f113150ec62a483b088eb15e436e8d1d0d6605942fb8569090a168c0cc43b18b6a2b0c5468aab09be1b14873890286f319842fc425f86f2235c626847504be0de446b818906760ec223ac37904be235c0c4833b14d6302c5e48bf70882146c260853d17460ed423a87e510221f840f581ed17ca2afa28dcb770a4218e219dc58f0b71097e1bc88d7189a146c5cb825f0312303c19d84d10a4730c42708db917850cee0c4825f038205842bc86390b02148c29e92c51e9e0cec0a4855d14ea2b344e58b2310062eaa2aec4e10ab90cee3a683730675146e5cb825f181e30c435e818903823ac428d84cd104e2c3228dc4e1031218e42c0851b0a4614f44c081490abb157440387f71a360edc5e1491d9f22346a46bc53f0311209e1ba891d06b51a0652b8f8f14a90de61bc8b29104e1a0462683b1876230c2340c18906f215e40b28680904f0de45948c0e8d0320c46ea8be51dbd145e115833686f30de46268b970d0207f60c481c10af230846078c3109be36e45e184d10c7216044f281fd1672209c6bf8ae102922f1464741fd89be1b1408e81fd0a2e052440081970fea235a1d7cf5104fd0de60c48379173e36a41d78549181a307c59b8bc113c6138436283b70c32047439788010a310ebe1bc83af173d2d760c481c10af23c7c7a743af8b6a06242bc81c10a9236a47588bf509c22d7435f86c71b722c0452d8bbd1aba184c6408bd7074e2ab478f8389061605241ba8187075e2c347ab4b5d9b5206246dc8b5d16022e9c4d18bfd9f462ab25fac189038215246d48ba514da2fcc589861909ca1b145eb8ac11e3e26f41c4814903fa0dd42c08bf1961a18e25ebc5b503da0b6c7bd4b9f973e2e525e2d1290ab92e7e1bc8b7909c206242a487399b722dba1bcc3790d02062439c8c2e96bb07045f2838f046a1b5a39ccbf91826137c6dc854917591a060b2835d06ea1a021bcc7391bda0de43408b828e731ce45c146819d62062405c84510b221a0239cc1650e712ca60c485790dba197468e4b1d89c213945f84b15820a1c62586c4cd01712c167ce82fc95a307b46ba87e094f71b3435a8a738b8a351a4e7d0bd138f0f14289463b848e18ea12fceb102ca20c46ea83611642097a19dcb21067526d60fb82050059097e0b2836103ce16e42ca825e8313062461d43b187622fb2413c2e502c21d341b98b211bce1b4474d47338f921c4238cc20506191bfe4138f5283fb1b1437f4189831207f461a4189831214ec61c81891f5a2e246d48ba90b6a2b4c4e88c2514fa07b460a84e516560b6c19e87190d8a30520c4cb891b5206247b589c7173e1ccc53d8bfd17ae2b4459489cf1cce308c0f684e107720b6c07882fd16821412399cb8903123dac4e38b9f1b5215045398ad30e66138458689b51609) (q (ReplayFast.packedGroup 6 0x45b674884ab22d7148474651699cea0ca47424ac381c22b0a8b2c1cf054e08528b1c1291ce9457e160807924f1457620e8e8aa2b701cc15486f4a2af19c411586310e11169605180af0942128c2528e891d1a3a4403e90131f1e16947405155883a2ba28a7c7750a4237dc2a9512f8dea06940d0819f1d1a39d48978e76a29b08e4740514b846239f28a3c0c700c933ee0398cfa902f09c440b513f8ac2442a854c5f5049242a2298ce8b0be60a841248f5b18f231dc9c784a509463a4474685a51cf223ac742882f1cea14cc2988ae88493000c00782488b4b12ec2fe8e8f1eb6169405c460580ea12849c7453187d60fc47ad86050be614c41889061235a1c14032802f0256038c59445a58bfa3a3c3058e7d054217cc15f8e7f00e6074442285a521ca3a2c25090a51d11169625d83f10b3a16943448e8aa27b06b473a912f8a66405a298c12d0a62038420d487d9eb619ec33e8e8b10fa3a022c5c5150a663a3425581b10b1544ae3819106a253106469b4ea597ca44cc029810e98d73a9463551259e1a3c5c1388f1c8a3b149c28e86b48cdf19bc1225121925e26f229ac5350d693d762bf84928e4b1c940a1813b1eb91f6e3ed8f349e7b448479e84711d154486239846d1d11447e37286b70d7616bc2aa411580aa0452854c2af271d37be2d6855493f30144854492f925e36b44fc476b8db21ad41a9864c8b37166c3b580b8997b03940b34cb9997232ec65e8def026a37fa42fc5b710bd3a5e0848e968e031c04181511b8442090a74bc57d1d2d444e27080ef0a0124de32c8936a19302cc1c191129f4301dc03d8c909eb73d6c4a5476b8db602d403e80790ed53d6e05a8025004200640118f5b18aa15042014f07881a102c79a4efb84ea09cc7834b158cb6432242bc73110ae00023bfcedf04962c543bf49058d8a047448244e589ca369262dcc5b1ddd3aae7558fa102ee3bea46dc8db1dbd281632b8a05079a3e3288cc0b305ad336666c8dee9c0739ec2e88e868ef71dec7014c6f816a02cc03e807b18dd445e28883e0a2273a840ae8000a2231684871473180f601e4398510f87ca06e424c510d805600a417a51098cae17a2880c02909ee059c1b650fd88a216442b150f980f601f400b50f584ba025414c4fb38d723eca877c1a5037943b695488289b6710246d950e78d721adc870c2210c5d436e35b86bb0aa1435e06881af0241165e2b085969afb031c0628d7ca1ab4d8c307504588fe4112869d0e70ba536ce6d98057215143460e690c785420852860c489067142fe90480869f77031c7dd50b78096325a854c6b90d76325a603c6b90d6e1aec6014a25944a03c44fb4c039806184c6034a358c2628d21a8c2dd04960d42853c57b20010eb635d83aca14b148457450a38fca00b284fc6bb066e2b3445b812aa1230d941a54d21803a3482847c2030cb217aa7b5cf6b00593e3e25f8f8e86f3185c1bc508d834e067c0d58f62a0530aac153829f205141ee0d3819f1bfd41de3738198a0eb1aec36d856f0dd141ce2b6857902d141c60228096a0cb013c04b4fa5897e4d12752d0651d4a05dc7d2427784ee02fc884506d8cae17c2835c57d0a2541960bc8ea49d9f19447675061855a085a46bc6a511ad2d1658f826719021bbc1074b4384962d0c2208b44a0bf02ec032505d895e10027d3c22104793bd61da85d29d4f3a9c0bb81731d5d3a9e75381791f4d3ab677a81751dfd3a9675681731d4924e649c88b303da230a1cec39d0ea9416e013810ca0b300941ef505581aa0482827c0d502b1098633582610c91282e0f28264837f282c0df503b836615d481d85370a863512824c55702d1411e2f29008a08b12b426a4a2da31e28b2821c4151a8941060188062a04f006c813503f8052006c329865107bd40f616f834c997b04fc0d98cb9197a32ea81dc3690b5d3a8e03980711d45056e0e7827102b51c267408e7b0e1239fa813c02907bd408e09881391d054086810863320791c6e3e8871aa03b1954401501b8c5a47f230dc5bb0c3617aa80bc0df025540560238112a02712d41cf84029fff16ec7ff46678956199a807d1fd0475402e22c836c995703c4655482b88ea20ac9ad8386a013015c1075007840e3c067808be4a00b042489942cd8d7a0b32800c6d90ca634727ffc61f0bd53ff610386f088c311842b14ffb9bee18a465690bb04793fde06684a322a53fd602b8c229fdf0d7434f835f00f636bc329865b224d3fae03c91d69fd301649934f538066034c0b980c302b23d4c0314fe788da010a7f2c07b057602e20f3c26904ca079c3234fe18c8a4cda261c6510c56130a7eec6550c5616f410185ea9a9b15bc6a64fd7818a01927eac62d19593f4e3858062995f3e146578e529fa3030c0da922b00c53f2e35886a3066d3f2604a829a9f7f04c47df49118cb6244201dc0bf00753b6e20f88988b8315b476d44638ae6118a24bc6590b81093606b812a82df09340b74495892e1b9c24a4fc7862a35427dfc1a118213eee204803700c53ede3b8870b00c2001c10a496180e225827d9c65911c93ec60ff8be49f5b17a46e783d09f3b01541ee4f9ba26a447c9404f9189c203bc280880522693e3e15c80b89cd70bbc17685bb07d60f4473589ce9f1b01dc03e849a9f0301e403e85689ef7049c19b4f6b939e2a327abc6cf0442) (ReplayFast.packedGroup 6 0x17d45b3446981be39dc09384271d020adc74282b31cfe0d1c15a8e7d03a214d405b80ad019e00a48fb91a904b2057c31886330aae11a47444427884e39f409380b70052087c2948402884f032429a8127016e037c73b8071015a00a42c58e8d095619046ed86430be617d421383fc8c87032467d8e7f057a3a146848e828c8314d406f8e7700e202b409380b70c8210143e14641a71e3fa485485f3006e3a3c2228e868b173544064801b0b16376c33e86831d1e47a4745458b8a6a037c73b8071015a049c05b80290a66100c1fd85f3080a4e3a29ac127016e037c73b80e301c200a401081ab03523a3474288eb1d2231e463b8afb0a663a3c87f8402824f008409380b88a3b31dc63c80e101c6106a226c34511c5049e0938e7d0a3a14d473f81d1093e017406f8e7700e2038c05684bb096a12f4746856b1d123a440d585590c661c9c422858b085617d42268e8f0c5230b228ece030a3914d606f8e770c8206ac29a4641896a037c73b8071015a127c0938e7d00ba33748ac84bd019e009c744858b04da0d1447185348b173a2424f8071015a0174393842b0c621bbc22685590a6b12ec746444d893e00a400d844d08960e4c2358e87082e0f7a0f1ca3f03c614d2296c533147d14762578e8a865f038406f84ab09523a34744852d2025049e28e80e101c631e463b832f0d6a049c0148607147e100c74884af0b163a2a28ec0e301c2009c63c8c77044a0ca6303860d0d6903a601480270f6e182c32082ef151902b6010829d015a461c74440ad8f8202b405080cf12e20c4417786431d0a0ca428e8e751d0603a474882ab054a39fc74088691cf608b46ed813b006a31fc08f40e98052182c51f84f522be03a2321c2ef128e1f040148c7918ee0ac41548e911cfe182c3218a8d951a28fa28ec34512e20c443e080ad019e0ca473a851d1bb6003473c9023023e1cd48d48d99097a12ec7488e8d0556238c73f83571ced366614e88e68a3b25c43e0832905de00a40108d991d1614742578e7f06ae457407484f507f5366605689710f820ca473a8311019e3a0c09d811f22061c2c640843b053a00846cc92791d2136664a387c10036009c32f82ab054a1bbc73f8e8104ba45fc1078d9892e31f0414e8027044a1edc3018e911d1e0ac443e8e84928f1f0414e80cf0042251c74882b105560a947428e7f1d0224045908357068a0a0473b8e7b045e08b474780b91bb625c401a8e8b081a451c38284bb096a094474688e31d11251e25e87c1053a4ba23e0c021053a02e473e82af097a3a4228ec7c1054e39f20f1c4b90c82251a0f0d19518f231dc0f081e30a3946560158a3f07fe3a448c9c423232319ec747518b883e34e28c3c4b50171460e25284a91d164764744517f9c06018c206917d845e3a3a8bdc4a505621bd250dce7f1d0a1c148d68a1b1d0507c625e82b901723d6c0f8516f9eb63a3a8a6c2b924a91c8e70183851cf23a0c0d291950e4541863448e809aaf0c7c6ab90609c07031c0658e02a2972c0c26c513f8956129c7488e89073e34da877d3351cf142a615790a8a19f079413650cd88f613527f3c41d07c9032606480c51c0739e40068dda9b3300d473d4d698aea144a6a8c4ab094a12a47468e8b1d1210748524b07862e3a0a57dcf5b01720adc33e8e8095cb031c7f44a3f897a100a4b8cf5b12df0a748c047c1853e0aac7408e9109664d8a3b1c1ad22b51c8e063814321dd161e01a85ff098212f422285871d0e18c420491470e0a48b43e482531cfe35a47448f3d0cef12841c984488b1719ec3418e8f045e3a022c3c2c30ced109e2138e8e83e308e4747400d801a07c41168e8083e300447478f5b001a07c4138c67d1d2107c61619278801b00447478e7d0b0e2b8c2128ae500da203c73f801f005e39ec70181d11852389c2f9852919ea39d43b6876303e209c47408e83063200322c3ce9100223a3c33d8e8b06ff16b48664011a296109c0088e911a6e084600f806c802308447428e8304723a0418a837f002239d21bfc427046e39ec1088e851d063f1c11c8e810d063a2c25787711016162c3df4211884e4534108400d82322b8c11982391d0e3a3c7708e03001a3a1415b8385147e3a2c1168407084a2bec6cc837e801b2b8c11982391d1e380c743811906ca1094006806d0a2a007c1168ae9219e0cc424a8f3d160d00361198e7b001a1cec11691671aa239f2091c52112e100460d682a30022376c062813b23c61c8c1b74011835a1094571880f00da3a1c73d801f00221f042c34011884a474c91a87cf001a354428a8e7d15d2433c1188e891d163a3c1c98fe6801b06b402d8123124a04ec00680050022376c5718425101e39ec4b787c10e461d9491a8d511cfa08c41168e8f1d02380c15181f104e239fc7f2849f095e4a2c0668e8a92df04ec6ed81ad0b0e3a041168e7d055a0dba2c3c2a306dd08463c88e7f046e39ec11c8e81054e0734108916f04261db48fb82530c621dc440591771d2218cc7448ae922da2ba488585570a2a0f942f985291cea25bc73b913f1d1a06bc2c3514d895e109c8bb8e91229a45e63418e8aa2ef0b1469b84bd22e3009405c516f862239f474183191cea04a400d91ee996f1a0c7484219835a016c18f800f0dea489491a80110431003e006800f196d322e03981d1191525be10c917312dd))) (q (ReplayFast.packedGroup 6 0x12d425e8e8d1d123a44157842302de3a1c1cb83ff0a5239d40d7844283e314a473a416f8982102479e8393228e198438287c90891056e0068ddb000a3a3c11a8e7b006a004473e8e830be611147438409228e1c148d68fc71d0a0adc211809e81ef001474782351cf63a0c0088e7d0be60c3c0ad82d305aa03dc745816f088a027c05c8e870c5601f479e84951142243c0f688ba82df380c0068ddb00b2127c25d84b5097a3a347448e9100ea0abc3918e850f8e48d47e3415b800a3a0c0088e7d02de02dc07b8e8b1c0600346ed84bb097a3a3474882af02b60dc42218e7482df05bc74586e7001a376c0028e8f046a39ec01a80111cfa17cc222935b1d0e0a6420482d7228e0adc50d416f800a3a3c20f8d1482b7069473c85a90391027e04f80b881ef17cc74784af2302107c04fc02507f900468be80059eb605bc0028f5b0bea1fbc748400580223a447ad800d1bb6027c73e82af02b64d6c05c8e7f000a0adc0398cf51d0a1dc491a92db101607c407b8e75035a0c7c6a8846883e300346ed840b1d0e0da46a887c71d19027e0088e91056a3d6c04f416f9cfa0ad48c0832f1d15056e7ad80b7013f460433d8e8a80233d6c3f7400d80223a3c7ad815b1d0208cc1168e7b1d0639f400680a1013e380c745914d1d2217d4644877125b6460415b8e85062a0dba006c15b1d0208b473e800d055e05ba006c15b1d0200340b7c1f11d2100360088e8f1eb6056c740816f0172127c1168e7d00ba08cc73d800d1cf217d46449235225e01d425a8e8882df056c740822d1cfa0044747800d1cf20a7415c82b705663a447428e7f0bea068c6a88cfa82b70044747827100223a3c7ad841b1d1612bc05c80c90592000c16182bf058a39f473f8e85086639ec384815b02de13d6188831f22c510ce20d8d771d15109e9ca8e74883700443448e8e86e3000c9ca4363835e06c48b4432f865e12f4748822f23210cbe9b1822f22dd093e25d85210eea100c21180251d1e4d8c830424989820a8406480590be618141248e890fb214c42528e8f0bfa3a4210bc5bd0bdd064e2fe84451a6e19c431783a30ca217ba08fce8f0866064c747811f1d05084e1cb9128823f12cc26c84d51d0203242d085ad1d1a39e408f81a5049e39f402e82170be6084c16282bf1d0a39fc18a8c5722b5084e33882130171093e74080c9058617fc7f29156842f0324645824f1cfd064e74785fd1d1e12cc0c9843309aa13648a68213a1f2227c2a2862e800b376c0648e81056a39f415c8e910bea0acc73f8cf50ee2202c96d82b71d0a001407bc003025604a428a853306223a341b8858d069e0d142ab8126800b39d474180c91d020ad473e82b91d2217d41598e7f19ea46b4382877122060adc7428e031d16027c09d8d5701ee14540028067080a102c6a28e86824f44dc73b4125834a249a08fc41f227d03a624f80ad8b421e2a051c2c3058a39f44178e84801f15842cf4007896e165a001c0070006109c74240038006003c73e86031d1e182c43e8e90801f049c73a800f000d019674287911cfd000e014806507fa45740148065080645ac701802900ca0ff40938e75035e128c00184251bb5000e014806507fa10142018515024e39d405680cf014604843bc910300063f4a051c1270a5a39d2032c0070622049c73a8027016e089473e800f86323a0a003c1271cea02b40678029000e127c25d84b5095e12f47468e891d163a440d780751c06489428a800f23260ffa007c00709763a340938e75093e06bc2578e8b1c0602b425a8e8900ea016c9459167097a3a442f9867b1d1e180c10b8e7c800f006c003800f00da376a007c0651d02003c7458029000e0fec27a851507fa049c73a80cf0a423a340d781252206028c09b90ee814703242f981271cea02b463c8c771f6e39f4194860b01ca3a4473b84ab12c101960078e8b0052001c1fd802106c645348b6400f8052001c1fd916b1c0600a400383fd0be60fec27a8515024e39d405680cf18f231dc0d784a3244a01c40078e771cfa03941944007823e440c38584251bb6001c73e80651d02105c211832f1d0d01960108c7918ee0d8c15a9181230603a47454007884a376c08f91030e161cec8b38405015a084c0038e8101460d8a003c405015a001c03242139fae001e0038212823f049c73a802918f231dc28e8e85023e02bc0d781a71d1a39dc07280e70a42100c29a841b1d163a4420f8afb1d1d14d61b18e81005231e463b8403083632da08fc1271cea033c08f84251bb614b609d8e828a3b049c73a80cf035a249408f8515084a376c09b841d084639e47458e8f0b4a0d8c83044698492210a1b1c1271cea016c05680cf0052239c15a82b7056639f47428e7f035a01cc1b186f51c063a2c20e83fb07fa14542f9892522e624a2074c4a11d223a2430580e90ce1109e0938b071ce90d8e8e99235024a339c494432f84ae3a3a0f1c31f0425049e05680cf005231e463b80df01c2038c73b8071024e14d41978e9105720b1415f82c31d023a1473f8e7d01920d1c02e83630a5a3a340f18e8911c6129c8d34363865e1474748432f824e109c74082b3056a39fc73e84690eda0cbc2f98cf4865f049c2138e81056a39f402e853501be39dc03880ad08d20cbc95b8e031d160adc74282b31cfe0d1c0708363016e00a41fe841f1d1e) (q (ReplayFast.packedGroup 6 0x2c1e314900695f71b6425e86db22164d140a64acd8aea2fd255dc2ef159923c600d88f091ab1b6c46a4a8d872e379a39ec73d182129ce5748d450931293e3238a4f0c99287e20a8d309437014c8984981834e41524b8c4ad2199191615f864507d125863528d6e8d531a8c35886a9084d251e2bb865709a20f34249493b8312196c6d74929884634da27fcef5076a13fa16fc2df17a92286450891486a318ac1a8492781d63dca492cae9108d243e1e6862b1275165e315859691d7088419848e78cb623923eaceeb07661fe43ea840e8fff1ffc28c48e387723384450cad50ff122161dc84df01de221244fc65905aa350243ec0f302f521962ea8c630efd21166258661189920be7f98f89026e395a405c06f00b202ec67147c99e62117c05c47c78c9a191c15f86748f8b14442c347c380aa445a3e0d10d058d1e2e02a8511222a044a3bfc2dd06051dc66d187488e9718a465647279fbe3dbc09b8e328e4708ec38dc2c104491c5e1718b9e8e13194c6d742178ca2085a34ac03d07761c6c043467181ee183a321c5411875167e2cf8165070519060d081b68c0b04f47a945a58b661b0434a41fd85ba07f22cbc3cd20d91636730846f1cbd162e4688f928b0f015463a83e08ac30b1c1fd4535803a009c0874533820a03fc539453180aa0e6a296c6231959147625387c489eb092c75a446981ba3142222c6551a39110e06c81688867013404a442b81da0cf40a28bd118b9109e16383fe8837193414c84b9167d0b5e32a82d6814730fc05143d18c4a09121dec02b04ca09ac15f8d2c875f390c833840920c50dc61d785d486df195412e829886c70dcc6bf80df06690d467d68dcf0abe0f4476b432f8772174a18fc3d51a3d0c56378805322650b0e83f9051068e3f1215dc1ff0de109c6014801f0219096612b8a1f01da2aea12bc0ef01e227ca12ac4d121d1093e1278eed1f060504706424f849e37e409d8f2a849f04d40998e5083bf093c6568c3b0dd6463c1988169231a077c177874d066a0e241c382bb0d2e16a437482d51a09093e0dc8330849332bc1248f63027638aa124c1430272383a0efc02703be1d340b342198d4a1acc19a42158d72332a0f8c5c30b7a18ba0f0ccad1b4e06e611783868353196c26a40a58db23e9405241a38a4212ec2ce416f85ba07b41a8824b10ca05dc181415b8cb217ba093c4591929047e01690bd078a41aa08dc65b130103de35886a3066503a633085b70efd032632c82031ffd02be0888cba8013128c060846f0ab205643a5915908561c5c2238009010d028e5dd8bb480cb19b433a84b90c99003622980078ca60952002c5a3000d000e00680031d1600141b88e75035a069c0d78e851cee3a3403c88eb196d00462028ae8801b003473f807b00063a2c002801101720afc65b401180063a2c00284bd196d00360018e8b014600140088e7d054200346ed80c900b201cc67d86f50be648a40328e87072e02bc6148cb6815f00346ed80031d1648a403284171d0d019601b8409228d000e0518005002239f4150800d1bb6032402c84af0006047c7ad80b9057e39fc03980650dea33ec91485f304ae43647434065800612bc08f8f5b01720b1474281b103523a3489e8e76800712bc0068ddb000a004473e80c9083a019407487911cfe000c2f990d91d0e00dc05787dd245248d4030811b167902be20e84af000617cc1fe8391015e3a24748806501d21e4473f8633014647ac2244003815e3a2474884af083a019407487911cfe18cc0088e7d03a2028c00282a1000633d43b691f7267a09641a284d508d6112c2ab8153024d01960578e8900ea12bc0518005002239f415080c901ee33ec0ad806481ef00140088e7d054203240578e8900ea00346ed805901461c9c2158e91095e10742f990d907fa41747438391006e14a48d08e75026e03dc73c415b814600140088e7d0542032400184f5108503a674281b103463a348728e78815f3f9c2f9841d0022001474880af1d0a028c73e82a101922ba428a821903e102be1cf84af014600140088e7d01921e4457d8e7f1d1e107c8c583e50be6322c29490a51cea06bc74640a386e239d424f8005001a376c6a88e91015e3a3425184a71d163a2420e91d9014643ba057c3690a423a1c05780e91d1502be0068ddb006e02bc00280111cfa128420491471d121c14124901282370c44001811b22c5004600882c31d2200148bc8011000a056c1618e910cfa107c747415b80220b0c748800502b619f4747415b80220aec73f82c31d22001430183e51d120324164863304561c22008c0111d1612bc05c80251eb63a3c301841f037103de2d6866109b611ac2244011800a0b2400890611d1d0046002800d1bb6000c301824f1d1a128c0088e9103c20a94112831106c63a0c21183e51d1201d48f28426802300140068ddb0456161c73d400581ee3a2c7408011000a3a3c11a822f1d0639ec73e815b0e0a46b48b28c891cfe3a4425e935a82b700346ed8e0300064bbc09d842681ef3a0400880051d1e00346ed811f095e107c748935b09b239fc155822f1cfa074411a82151d0639ec8d680350e0a0ef42d68e78802303dc0028e8f0be6004474584af083a3b6c86c905d09b20f9424d853f1a0500460068ddb000a3a3c11a8e7b006a3a0c0088e7d0be6380c0ad849f0976) (ReplayFast.packedGroup 6 0x1dce1f6812d05d20c2a325c2e522761af480e44659992042c74582d50c9611943b9890110a13b8630f8ee09d7f01340238cdb04751dce16a8cc903fe272c0858465012a336a325c1ff0ee62404232c1ff00da08ea167cebf08ca045c325423d859e08f27dcc3b7076a2692428c1ff1f72214238cc6bd0a621c641cd503b9ac208f2811cb0d0b5d4076472882b18a219725f7ce99136a0c3a18fc2e71d320c7c52b49b997de04744dc425f8d6613bc276825ea01f080c803c2d504893fde0e085791ea203640cc4ff39eea0a2e14580969f9300740fa8fc88cdf19bc121480b835e12ac4054fe79fd208140fb8fe69fd32f94187810514ad3f9e53a8a5706150c36173830c9fcb007c0494297852e0a527f0c0f31b053f5e0a4817c9fa7196c1844f738b763dca7e7c71d22763f1e1e482e71d313ee68fe82449f6f01540874fb1829201fc0cc4fad8222000a7d5c2dd14f532de2b68cb69f33087c28d4f9387662f8a07bc0f715850f1e1e391089efb1f940874f75809e014c0ce4f7387a644227b5c54318753d96125814f1f713d8e16a91f49ea708240fc802c9df71eec5ae85ec9deb0ddc1984eed878e3daa773ce9b0299262e35c86d90b7a262a6c9c0a71b2535e68098494852f35e414b4717a19616fc38b4ed78b9a1f924aac9551356020c4af49458b9a262a2ebc9450bad3b3e2b686e897bb2f7473f89d29d8f006c04b464b9a9a12dc75f41e783ce192a75fc4eb0ade23a665b80d90ad10cd675f833684471b3c1998335044623a2762c0470a253afe171812b01ae0c2a74cc10b1d313ad61cb8e269d573e0c09b8e509b8b13ac6e24ea3a02e065a74fc0d902d925061758373128235fa74cc103005919c636782b7057219c274ac3ef017134062c8856318a218e422d845f1a01371635d86db1b8a335a6bdc3731af5371e55d8bd694f7137c07987008a6732041728be503ee081474586bd0dba11a46e38a7b0a66170c0818e8e9b8f11a46e34e9189e629ea415c73110553a3e1728be5040a20c46408e8d81b2043a745c2e51f613a2681d817a9d0f0b548078c688cd719a433580b89d0b00d44bb4af383ca09aa13bcaf302d2110c13b467f9f1219fc7c14e8384e2340209ac13b026a37ea740ce951ed209d47ba4e7f8b16163409d8de59cfe33ae675846f08da3b0a675d08108e63b122c6c58d19d611b42398de49cff3b1c8458471210539f689b819a9cf744dc0cc4e7980da090273bc9ad0481253e87082448a6b25a44a7430d8a6a0c3273ac825104125a607980ef12d139be1dc899496ff196c507483796fe20da724c4a30991391e32d8d1c8b4b1e742d249c98afe4002379c14f22261bcc81e415582aa313a468c2d503fe391a40ec65b01220a620aac8d11039054e0a981551391391e66492150489390e85990ad0ab23f3a489c3d91226144a43fc09b10fe013c10b49798ca61164093864b0b8625e247ec1ed11f9118627b8461005938b62b8865311c938ae0c081c294eb041453a425b804e096c89b4ac3958604aa2c6c58d1bc50de62db83789c1f38440a18f649c1b04ec09c8e2c9c130e141984e078ca615dc50746ff84961bfa701c4df1b7122861db85b311411ca62b78728917f163c45f4dfd8122196c14d4ad58c2616cc56a4df3821241ac6f3c6b30615376e3928e4c9b5f137c36085b3076e434a6d3c7251c1204e47124da39a0e17626ccc5b3065d1e1e2d986130ba505be409881d243e1e1c3ce816e9b0f13ac5794d778c8e193415f8a0a9adf0af465d4c5b9ade316a621c1d31b0e15dc4234b498c322d225dfcbbf188535be755817902e63a7a05fc0bf1d8e033475f40bf817e030483348d18f0e3b7a044c4a108de132494f808889f342f428944f789f213dc016458b91a2162c74c84731f31359632d82549aaf04640d0908d035e3eaa052c0a5029904566b281150bdd056e2de815a9aa3354472486831cdd354633d867d1c8d351683d8e15034237f26a0c1af1fed34b66968e4b026a37ca696c13302763c92693cee71efa05047034d1584ba3242684c133101534163f59161066511e603d84789a07011c8514cfb9df6000a67acc4b0c26311a673c30b05d204a23c7c70b0f1d338e01980c3027a0182664c1ff061d0cbe1dc8d07065d327e24c8d270925056e101815a94a712e45294acb8c2a16cc77a45cb8b9607a255fc01920b1289e03b8292925f24bc8908a2701da2b0254ac021021926ce02b85e5199125b60388559094e2b2a4b3c1f5040200b212cc259136603cc4b6494d952a25344b34a9581da03bc54a4a25993e44b24acc959144a03bc0768abe92b326ec4ac80f312e532f629f8b88940f32f4891816692ff18a4847494d92fe281c078894c92ff03cc076897e99b708bc480829284ef409c28941e38542073413b81e29683141c5a0877e9997149407d874099771a9c34f86ad0d66433a65bc1670ad132be072816c99171b1459c4c899d42449a49dc70912750d8e17783628c0b067c30241e3855a078a63cc455220105862e7816098ef107444c4c5788da19da354c69b0d51243e32d890e888b1b6422241238976048a4e3c57b138d31462b690fc84c3171c1304c3f8b7a3b3a616c6d920392fd605d904097a300c482f4bbb89723f822adc56f0ab52ed60c68432973f06042214b678ca2336a59fc06f1d45)))) (q (q (ReplayFast.packedGroup 6 0x8140ff87190f522ba41ff8401116a1aa401480b70c9e043c5a283868f57195463447198e4a0b5438c830d17ca2bac18786b119ee280c00f87a68f5337dc2a847a795d2389c32747198aa208d41028df70dae1a9c38c4723843e02e467f83868c9337dc391458d95d217f4327445d88ba02e2265ccad1bee2bca1a1c8b50c9d06d631885c515d2100445a83430c9e127c3d487a70f561eb43b3933d23821d643858a69148616342658d45017a11240da81751c3501960328648972701541f04b8f8c1622d25c5c99d132e26543138998909b2f941738722862f408418b884d0c663db2157c2a7055e0ab482b4b879c1a383a5bad133062a3a346bf4a5f8052007c08743f587ea02e252ec5a7161a1972392c7250aa10a061408ee2949712bc26c433585c61b3c19a49e78c020b1c87d856092bb292c52f89e714ba3e444ae488f911e313a38cc71906152bce121871b070d240e71d82751c5d1c966fb89030a9a1c947478af30b5a0e241c7823505a61bc41c1477b8ef604e418c8e2095e72bcc90a8af30daa2c1c6fb8b3716ab007c1ff47238e460e1a59bc6bd021e280c17480dd0b9a08d435a8b2f9d360e1a579caf30a9a1c9458386bd06160c3c3568235040a0e3c04985a90dd21974574849495e737dc2914ae780aa015c1874a698f7a29a4204840d1da929a676e840b1da5132e6ee8de10996377a521cdff1c42132c70a44f589ea11f41664a29945219724dccd511ce517164dc85c5081a101c72645c59caa102484342cd8aa615d423282cd0b8e29dc5078a4314d22ba482e8d39095e00ac2e28f3f0b5a0e3c1c482d3268a099c6b18619188d29a6232848709aa197405a8fce948715d42e38a77141e11945748a4314d2125432e8c6d1e7d290e232839707f602d428889d50e3a19722e3c80f00da042c18742cd859a08dc276d215061d0b3623285530aea1af453b8a4320ba462c821860109da0b3454682c714d2171c3b9830713ca308459c8a85023a3a02521c5530aea29dc50784650d7a290c5748a69092a197438e82072276187c2858aeb0d4e22d457988450f12395c204908894d315d403b825f0a26042c0494a438a22178464091330cba00044eac511063f0f1418f4789a12e422c319904c839b07343c490c68b8f01ec35e85c704be1ad41728af29063195c184447d8a8a275442b847d106128263308c1c90632754504887688fb119458386dd05ca2bac6408831040a07dc081850f0a22110c5f78d1d0cba11f422a8a2981261252504d2cf13d307141c745c78d6217142e389d39d320c2a27ac5511bee13d45ba87730cda35747c489a3160204745d3495f8b52283a27acdf709ea240e36b86a717ca0c2c1028719821e00a41ff44f59bee19b45838b750ee618443928e8f1206257c38c84f518351c6658384df0e3236e4598471989be1844583811d0d8a33447c486d50cc21c64620495f92be2712481c7251d1e37dc5ba8773137a240c5f9811d1485240e33689191f1113fe26384fe89eb240c409881f130a28a44f484f5141126160778a368e3316d41db8f7f21a60b6438c495f89be36e47f2895f13a629a44c24a43961e2b9c521837914d339d427a4a37876e341c469459d99fe167237fca6917f61bfc5aa40b1946e02c2588cbe50616014c8754a37989a152461c499199fe13622c4c3b70b122452058c991016231323e1c7c30052043a4edc11d1f11275665686cb05c61bc4115833488fb11f4258855a93734254728840b210502c60588c3890a3214418747f39a0e1e1a392c2d519923a2c0ff8ebf140502c629f854516ea1dcc58380b107b61c945888ba1137230045e383b51efd1c96058854516ea14fc3b98b070a8a0f6c29f8df7146e2e6c6c7866d2112357430c90870e4a16a42d68a0f2106197434182d520c502c66fb853f0a8a2dd43b9857701622c444dc8cd116fe2ba41ff852320ba308a058cb071bee14fc05886d70d4e2f9418581eb01d61fcc26f8c1e8fe714043fc8819188a1d2462440b19bee19b42bb8b070a7e15145ba87730fe616b42d18c1f0c2202c44828b2f023a267c4ea88a113b52cbe57e8b2f11422cca482cf891f061a0c7bc40b1836608d45f28aeb0d6602c23f9c54516ea14fc1c78389046a0d945f2830f05b203ac60f84df0a021fcc4f18905166d28de61e8bdf182e2ecc30b87d5898e1f52392cb9b071e08e4726872513c502c6058856513c628dc5b48f91185d2dd63788b6da2660b8c3658ea5195a035c28b499197262e1c2a489909423184c6cc499194222e1c583899116da2e2c30c854516ea0edc07785070ff220646668df7171d22de2af89cf116d3f961bc89d282c7058c0164fb38b76187c884429980f601dc14c4ca58db63292611cfe5092927be7a98ffe863f0c7c18549699be63a5c1e4820c8237228c611811a8a6b25a429a89ee9c0f0ad41124db38afa3eca18fc6b3063d19c615a86708a671cc42994d6f880a36ca0ddc0cb0375317e36c8e0698b30cf462f45bf8dc231621e3c5bf078d0d4e1a98d6e938f13b44e3501d831e143c08848b98dbe0a6c45c8298968b07645a2441b883619220c9c4bd03253a961718ea4837f030c0df4009835600226d9c40d1b653ae632a90f4837706940dd4e6b8c4a39aa750cea11d710de63608378841b08347f44f738c3e3dca428c0551405) (q (ReplayFast.packedGroup 6 0x81c18b87c30a2e192c081814b070a0c5c11a82d3040e014c1839299044e022429f851505ee2c4408780cf01b20c6c29984750146164c5e191810b8a06d45c38d5702421cec88187af0e160cfc53483191c710c6e3258103259e052e11a82d30a2e081c0299299044e022429f91850172164c29b810f0052033c06c83e11ada0c6c4348bc30a2a46041fc85c5014616340da813b0242291c53441038112052c16a81028297215c187830d1099040e081814a862f14dc044414b85a60c3c6f58aeb17ca0b9c67b851710ae0ba435880890a7e145417b83890366461404085c101720fe48c083e507e611f46148ba3044a31542c58bef092a193c18d802f0c5e173c2e383171a2221ec3c4855d00ba33ac4ae814b1d763ed4157904b018225b20a5c2a71a56052c13a86331d95171e04485170a7e3132053c14d152e3a6c11380a68b3b37dc61d430d8d7a1674029830703ee0c342fd86070485167612286030475145e044859d0de20b8c3688c3b0a7632b458885168b3b30ec2ce80890d921b5c11a89e88b3b022429d8aeb061e280c00f84cb1bee0ff22c6ce3f1c72387c3898e5c8b172f9412082e70449143e6ae909c8a1b18bc57944cb99fe21da23ecae715a10cd68c28ce68653169c26d431f8ab239a20dac1b51c210c364968e9100590ad61f28c290ddd097e79e87db1e6502c601483e08113022412f80b1056a153418691f50afe1bac15b887303822c342d78235119e1dd2186c6eb23ea040e3788102856b3a5c4ea8df28163022412f80b1061a2c1c15a430da3ea15e40e0830f1fe63d4215ac08904be02c48fa82b50de208d465642b58112041407f825f01621bac8fa857910e6070435e82b5051606646a3828d0cba138c18688cf07560b32186c23523e90ad637591f502072bac96740b18112097c2a690050afa04246f980b1139625a45d4830b204e34843568103141e1bb473e855b046a16741c3425f81121af42a981c110e615e48fa86eb0aa204246f99005033a2b9c96882d113aa0a3a0f8ce9702120c7a0dacf9f08123e5a044c30d0b8e0222081cae700fa0e644e9408983e20ad404481030de22f9412282410d660b9c16983290449040e0f88089061a08140fb81b5066a2bcc1218103004a0ffa081d13302060b8c36c86bd04be138c35a832b070d0cd60f881b50486022415a830d22363e6442b825f06532ba42e186d90d7a0ca43068b8f05ca282c32741b585a6089c0fb820503e20ad40da80890db20c3435e833510ae097c4e985c907ea0b3467b82e5100d0cd6899833502061174434812b05c60cdc35182cc88bb35fc1b98343a02e0cc215ac1ff200d06d60f88089061a0bdc78085450dae233c5838cad214e02c4468820503ee1a8c47c87730996274c11382d308ba0e4404d81c507122ec426d85c5036a2e1c30b861917b907c6044830d06860ad40f844658bfe08ea0f8c1f10db2154c288850d18be283c18791331992320438e8abf207e07dc11a8ff5070e33fc38c445b898e26a21a1c089061a0ad40f88343042e18bc5f282e7061e1bc442b8aeb0db2143c507865508b608ec67b858c88b708bc3914343856a081c5a2862f061a07dc102885713a600a411a86bd0aa615d4392830713cd0ad6044830d1bee0ad43788be515d60c3c35882e70a1e19242228cf7059b2ba41a142b5861a08d41c7810b8a8a0712058c6d70d4e14441854089861a119423e857501121bc45f2830f0c961ab4173810b141e274c05883c51f8e1972058cae90161064e22d80b881630b3415a808904760b4c23e830d17ca0904232830f0216024c35985450de20b9c575826b0ee622440b38cb703260e0c2c58c4d092a1e2467580b11739162e24a8731062f12542c585ed02960c6418b45ed892a2c2c73f897a859b0ad4044847d061a2f94120854508ca0b9c575826b0de21dcc2d68ae920ba17f459c8bc3189a0b344f2877b0276050c7af8f590c663d9a15ac30d08fa02245f285750d5a283c187810b0d622bac3788465056a17b41c382c1070517b611785ed14850ad623e808917ca1ab423282e70de2192c35e85ad071e0e2415a871b1dc229722c5c58b143a2d445328bd30496053c7a549e182760cfa398c9e11cfe2fa2044c30d0112119423e80570e6120ae11083348e6315d428891330616192c3568a5713aa283c1e4865c8c971cc4000408988ca11f418685750e4a042c2a28ba11526081c04480a31446290c5074089861a11f42ba8725021602241038a931742142c232864b04862ba45148cef141d192e0fb882b060e089c10f838f070e34ec1c1864b173d20ae133826b016e20aa549c08908fa16b41c78389056e215c8c04a3b8c32275a044cba1061a11f42ba872508ca2e6c5d982070a8a15d435e8ae9092a19744728a0f20ea323c5118a93153228ec5308a97177e00f420380c1168602225d9c47d0b5a0e3c113833520b92e86186847d040e15d42a28725060e040c08586bd0c5e07dc11a89e697374a6493b4b458c5e08ac19a447d88fa154a521cae91451279e5748ee713cd1196232830c88fb11f418649d394ae274a392cde70a2513d62ba86e8816313d4058430d8d7a1c9436c830d14862f9418786a70d62011c7be485185aa0e3a38cc475163e4d0c327430d8e321c943d48a430de20c3442882450c92085c3174a438e4a) (ReplayFast.packedGroup 6 0x2c1c07580a704ca0aec5b742f78db63b3a15dcb8d172207fc15d85b30ba62b2c1db8b708577206c3fd8d8916f109960748545040f029c5cb42059972264a0ffcb910c2a2e320fbc3fd18520f9405b81e682d71b6418440e9814e2e2206ec26500c9029e05380890d7a037438e8cc922660c3c1858c8110ae081435686a70a7a0cfc52b8103112e1dcc049816b03ee0f0463c84d1092a113c18c80e883ef197437485a9071e08cc0f8ccb913c905ae06e8cc9014e0c3c8998c810616040c04486a7112e1c7419f853d0ee6317c54289e507a228bc65c40e99b420e1a06ec0a701120bdc0fb82bb01ba1bac4398a7506ee07c206ec2bb07e63a9401080a705ee0c1c58883e306ee02e406e80e918a202242678fd5040e104419a81ff173607ac29e882b02d612541d3839a82d710ec4228cf5189a223c62340e9814e0bdc15d8411066a081c0ff865d060e0fcc58883e3011214f4415866d01d20e3c143895e81d30bdc0f5820707e6029c15d830716220f8c044853d1056104419a8ea502d600841bb84cf017207fc5cd8fd5059208d41198385096a0e944f18a85130e03a44ee4411867e2dd21f9c33f014d0cd617b820703fe029c62f808905763f5418381f70a8614f47528b1100420f8c1bb8b1f01720fcc1c781b3150a0cd44f243f3844e0cdc35184bd07cf12d432743e3870e089c19842bb85ee07dc053808910ae0aec3758a7502060f9c23a43d193ca06cc29e833485770aec2128088866b30845f68c47181e221451c42bb85ee081405381f710ae0cfc08780d903fe2e6c1838b11040e022415d8e8f06ba0d8462f826308ea133c0b583350a9212d41f78af3070a27941d2c2e71cfe2f8219ac0a705ee0cfc0ff82bb1d1e081408780d9060e02241b086dd0d7a189411a862d071e0cd431e853d0da61f9219ac5a911c90aee05382f703ee0cfc1038089066a0e1c102810f01b20c1c0ff8b1f071e34ec16082430c5a189430880dd03d614f42d185a90da6159459b8c5f05750cd617b82d3040a029c42b833f021e037406c820703fe02241d283d107c6159419a43e38a7a00a42d4838919fe100a1e8c5a3259e0e2219ac0890a7a15243698b9b021e00a41838b110d7a0f442d680b9066a0f8c62f85cd0cda211455187e4866b12d424a833513c90f462a4838906330d9418c89e4874b022442b82d31d290e6e6268c0f18622474623433f8a86022217bc0a701121af45f286f115d61ab435386b10a86040c7be806b05ee1bc404483d110990cd673f8bec863739fc08e8bce8633303c6188b3914721bcc5b542f78de2029c57590c901121af45f286b10a861a9c35681031efa01ac16980b908460fbc2c541038dd64b3c8fa40a78112040c053830a857730c45f68c470c4e303a081c0890206076e7ea8c3a8297115c64a410383b60bdc084810303ee0aec0a580890a9e18b42128af2862f19846204315885e10b4121430d978a159217bc14b13d10aee044886d187503f622f80fc8297040c044814b10ae23dc16981f187ce02e20c9c1931e61052e08182350466215c10381ff0112052c4da88f101b20aec6b6838508ea0fbc0f889d105cf2e1c72a8ff1026e3e1a15dc1db0296022461d886d0996100a0f8cc370c2630d20edc6430111052e08182050052043c04481058a8e30ea081cbe50112029e35388971875027e40784ec8113022440784ed0113022435e80a7013e1bc418a8103038221cc2bc91f50dd60ddc08286df1a8e0a2c05c8b0d0b2618e2082c6eb06ee47d4439913301fe0b8c37886bd05a21c5c1468fe7164602e42e4859314ba18e2081c09f014e401437881050aaa040c6564105813e0224053900505c61bc435e8105004a02d42aa8cad0da208ac6788336820b027c17180890da2029c35e82c71fcd027e053809f23ea1bac15b808910e60c5c7f3409f8112029c04f86ad061604242aa81f117ca040e11a8b2e813f215c04f80a71fce07fc16a802b13960bda04fc09f160e029c04f89690aa9027e04f864b014e0224081830b17ca03fc0848105029606242718555020a1af4364838f0d6a06040ed84688297029c081830b0212022415d80a702060c2c082810901fe2f9404f864b01121af40a586c9071e0e1c1cd818f031a264468e88f709e60e9435a84950b9219720a5c6bd0c5e3a447f341038112052c15d861102960b9c172809f0c96029c7f382f703d615546fb833508fa2ec41c386b119fe0e7c38c8c35061a1764081881b0fae103c208885b13a10c361db8bfe85ef19242aa414b9cb6022204fc64b013e052c0448235057715540f8c6c90dad052e05380890afa04246f98ba906162b9c0f883df07320b4c174828b1e6239f204fc0a70112192c4e58fe90aaa37dc16983f3013d040e61c8ef7146e1bfa053c1030d5a2f9405391450207040c15d81031ffa040c37880890da20b8c28b814b061a0cdc8998b9b070e0e3c1bb83110a7e1af417b822b0442028c29b8ea50a62008405c85ad097a2f0c0da85c5137204ec534870d13c10c3604482e30a6e2c420a5c1030a2e022429b86d105c61bc45888227066d040e08181ff0206145c325814b061a0c2c17482e7011214fc10389b507ee1432186c5170296192c08180890a7e081c0fb830d0a19052e325814b01120c2c169810305d226d418bc3f30171052e08180530a2e))) (q (ReplayFast.packedGroup 6 0xfae1f583fe827f22445618a49148204fc4e8489199722742447cc3b079e14ec0dc488582561734561487798760f3c43b81e185d60dcc0f0487790ee30ec36583cf0a763f546fb89e90dfe0b5467b82cc90ef30ec36583cf0a761bfc7ea8df70afa11140dc885b963e0b323a1c813243e2b4c8838b62837332b40dc868087d709c44e3406b8c4a0fac36786ff0442027c03590bd005a083c3d78241085e144a277c57d015204ac12684ef1e2641aa07ec0fd1b421d0a340c6811c890f1629f830d23ea0b546d08531099a1bca1b8c6db23ea1bac16a82d314ba0e147a08da082df2a146268a3915c205bc5b5430d86e6057427b4163838247d41d882d505a636843788b0d0de5023627785090a16023208fcfd500da1aec49d853b0d961bfc65686111bee027c164822f023e0404126913703ca066403f8c3715a616cc1b8411f8a761b2c4e3811f139e1a0419b83851d45029e2758583014e0c341e28162811b13e40468e7c88a7194c22984cd193d175e29f8cad038247d41d882d3045e14c425885d688c7194c8fa911d05a63684586845308c618e23d9d1f505a61ecc6d045cb8b9207041d8816b0de10796704823a83bb1b64176821b03ba07942e546f1a3ea0b4c37885308e870e1c1bb87c88e2f234c3a1837889631b2c35b84558d5e1acc6e340a78e5213ac2b78583020200b422a80a70ab615a438b84b109290f3e5cb8cbd172e027c1e78b890a9214b44c98b9110b62ab42c68ac890b703c45b78b7b076e137c42bc9f50f0d0f3e5cb8b890a8a2de2035c62504421b3c00d806b079e2f5c12086b31b851ebe17780d70f5d05be0f6816e909b184c56d48438b66219241bca5b03da2ab224dcae914e6126a415c5c717950dc60f68370900f15bc3ed48058c4a446a3edc4eb06191f0e2bf819a8f6715e4680859109e218e426785508f5f08846c847898b122d2c7d58a168ef7014c107477388a6079a369c6d90da51cf65848a8c8bdb39dc1208e79008e35a20c9c7c9032627f211ec21d0479022e045853289eb07ac0fa82010bda17621fac239046e37f20d5c3f512cd033632d82211d0e08dc36786ff1af617cc16a83110d76154c2e484f502ba463c1439267105a28b454c8a6314b2302c7d280cd2722494c42181ab15411cee00c802507c23e32398c3731235181e0c681811afe181a392c07b144d1bfe01382ed04362f5a323c5b510c911e63ca87b30dfd118e329864708f23252208c4110c8d11862b9846308c11c8e48f8da08e3b46241c443e38ca60f8a38dc495031a347a38ccf1b1e561a0c79747178afe12446ec47138e263d340d78fc28e27069c0d58f84893b31d45ae849c8e1b1a8449546ffa502249c88346f3897618e2378c4eb0bad14c629885168ddf00a40b4416f82de313a376c0531a260432282c3b90a091b4e2e18b288c9726ac4db83b313390ba67dc82e88c93150c0e946438c4a3e9a0e9c2d502ba0dcc0e9894f0475074e16a81d300da1eac149801d1815096636c8258832700940c9415380e2054a31ed18f140d088e17782228c4f1b646bb461580b63502306c09f19ad163630c88a088c3163423046078456336a2ffc171129917e64658ccd189117b61d384f88baf21cc2bc8d010171172635d86d90caa13d22e3c3b9076a2e922c6c07900fa159a2c5c59108be156a12cd0f9042e262c1e442578a0e346c12b825912a51576275872901020c321ecc0b90a2e133c31c85910a610d0e368834287930f641e488b68a6715f400d81071cf914c689b8ec709e5145e0e085791149143630f8fa68a070dcc60544f785d60dcc3a68b21068513ce0e085791fee39ea276c56d117d138e1b9838689970b5414342cf84e20b3a23ecbb1098e2f6a20dc25d083511a687687bc86df3ae4028836e851706bc39e409b8136006c0b3404f809e0a2a1b6c5751bd90b8e5378083179d099633e8ede840f3f542a640ff900a2362053c4f708aa0db42fc8187096231ca04fc265014e027c17191330de203fc1038cbd0d961b5c1158bd688cb23a477881170ac90996132809f08ca2db410344658de2027a22bc21b043a03721efc6af0b920f7c289444f9d4e3ab4001442d995232d21aec45b13350d0e1a1835c882312fc3e3416b8ca605aa1f9cf93176d0f8e48f84590f8d0f461c0835a87370f946518646859b1aa4166433f816e089219acc2113ca047459c430b803a0aea174c9971cde2672074c53f0801027e05380e905d203a4103853f160e029c19a809f06160b6435386d70a8a18441e841099a5a349a04fc0e9040e14fc58380a7066a027c075810907362f940f5833e87a32de45c68b9116f636bc5b7439b81d2081c04f82d90a7e04240758b07014e0cd41cd433f96f22e345b783b7067d0cd60538334878314fc5cb43bd816e0e021d2cc370cc230e21cdcb8d16f22e445bd85b309be1b0441b414b8b920ef40a5433f971a2de45c88b7b09be16cc2eb8502866b37dc5cb43199412307a187c91918190c26232824485d315245cb42bb848a381c12042059166092c476412d97b22eba04fc09f01d21524103409f813e04b20ffc5750b5d04b609680a7038504b605380e903fe0c2c17482070a7e04b410241ff814e2dbc35e80e9040e0aec2bb83071bee099458380a71326284c5c681ff16f226145ca43078db2237a15dc2071bee) (q (ReplayFast.packedGroup 6 0x27c5708a39019a03b44f240cd947205741b98b6b013e2b8442881b306ca0b540b78c4d019a303c0a1877f1b561e6c1d383b9076e1d445e1817f00fe35945f6414385aa05741b288510366027c570837316d628e40b780cd181e04441bb85cf03d6050c32d829502d6240429e8e8682870b540e984cf0c8621143368142819b31342da815d06e62dac04f8ae10b9e15d406681eb03ea08043bf8865217a1e6440c87e1074e144c2a1810d0f5e028a066c53702ba0b5413a8fa70c8603340e94275908a22ac7e9864882df19540b7877f03d60a6c14a807f048e05fc2738d4882df1e4c3cd921f0ea235240bf824700fe32420b5c29b052a01fc1238d490f6a1ee43fb875102fe1d1c515406b81ea0f3c04f806b03ee2b840b5816e83ef362c36884f682df2b8454281ed189a05bc5b5877f0f321e0c3438ede80d703d404f8ae100d605ae4f280ed147101ae04f83cf011603d45708a8500d6303c0b586cf044235ec2e181f70c4a183c33484251b4220120fbc1ed17860edc6878cd316822d220b5cc0f013e2b8454281ed02d60dcc3a68d7f0762091c0a4838703660b2413c87810f0a1e5c4088751060621f43488a350ba905ae2e78cf503ed01ae04f8ae1150a07b436c85cf0aea14dc0b586cf0442170c035909f0d660b641818799103209d430885ed0e7a38c213ac6d90d9e08842e1909f0d661aec55d85370dfe173c2ba806b1af6027c2ec83a71ad209c450d8d03047633dc3d3416b8a8615d404f85cf014607dc3a68d7f04c605ac8ef82078b1609da0fbcae1150a07b45b58843189503d604583cf0b9e1adc07a8579032607761b883c48327070442886d91392175a07ac6cb011614fc37f83cf0a8a3f546fb86b7013e173c07a826f05aa057442885a90b4616b439c866d0a0603f42658297110a09ec088892f0b9e0f6c3368143061e35741db8f1d1e6e3cd477482a50c29050e791868b1e8903d604583cf0a8a027c046c92f0a8a32b4308853f1faa37dc04f80f5061a02340a18adf146e2ab20a1c08d0286064c3c48ba7146e307a0c9c1ed15be28dc41b414394b62a0c6dd8a7081eb07842a2809f02221b2c29f86ff195a18447ea8df70d6e173c0468193046a33dc07a83db0286026400181f703ba3c341dc8ab683ef07b413a8ab707723c5a0c9c09f1bee3f5429f8cad0c2215140f0808d0222173c09f83db0326077455b83b91b4507760ee868f0d221c020eec865065e2d4a0c9cdf7195a18440a181e10d961bfc04f81eb03da2adc1dc9125163e0e1a0a1ca67065e16cc540413f8d6e03d62bb8306811b29b456081ed16b221942d98c08811730ec07a83cf027e023404583111bee3f54656820702ba19b4308837701fa050c04f81dd03ee07d4100819282872ffc5cc85070ff220644658c3881eb03d461d40fb8442027c3d787bb202a090207ac13f011a022c2e786b71bee3f5465680f50cba32940a140f5811602341e7813f031237dc7ea8cad0afe03ec07582070d6e027c2e7831115a62ffc17d80f101ea0d043d6870b050e1c8c1178235047229344a291371e9e14a40f24287813e2b4c2bf8cad0c2237dc3368fd50d6e06242e7838706ee458414389650172251448f8e7d20360a4c1db8d5d168e267c033824b1c810a4e669881b0ff6346c4e640fb8c22027c07d413f879e022c04681390b3a30ec04f8fd5195a36a4308892f01f72ffc07d85070ff220642fc40fd82ba132c32d8d1d106a214207dc13f076e16d42d98bb8811b02341e780fb052615cc07e4293879e03ec0458c3b0db20c4435b8df71faa32b44e486110286195442887210f5607ac0fb8bff1732368a0a1c611013e0c440a181f78c22136c2e783db013e2b4c5ff81dd05f62e64078872f046a0d041ae8b8b0fa61eb4209878f20dd077626d85cf07b62b4c5ff82fb173203c41ae901882872b4c5ff8b990a0e1fe440c8cd3199a29e207dcc3b079e078407d4139838a214208fc2ef1ef503ee2e7808d03ee37dc27886d10d6e0774149808b1faa0f6c656809f0222047c49784db1e6a0d740e28eff0272050c5188ee91bea03ec80d844e85271adc27885711c5a402c33283e3088a332c7aa876712f107de61d808b079e3f540e283b110a207dc2e783db013e04448c6811f0132113c51841f78762194c7ea8df7029607da09fcad317fe0edc5a3883710c9047e5cc8bfe811b022c103854e81170f3c04f85cf0d7630ec6fb8cad0d9614ec30886ff10ee0c3444783650a060234045856f09d6201c0a4863d194a197416a838f0102060c149874309e9022e04683cf187614ec43b830d0d9632b42e7811f01160e3c16a822f0cba13bc19b86ad0759022e1e78c3b1bee3f54046888f0a7621dc336811f0a4615f436586ff0a060c34656809f0b9e0e1414383ad0cba022c27c80eb02022ed43038bd705260b640f58c3715a635d43a4411f90ee0f3c61d8cad038a047c11c838e823f14ec2e786cb1faa37dc35d809f023e029c448411f825609342e6813e814f09c41ff408d879e30ec29d8877061a1b2c37f8df70d76173c2bd808d09d6029c31e8806811b15ec1e78c3b0d9614ec37f8877111e0c346568fd51bee228404685830c1a0e3c16a8235023e29f2306c58300da19b437f85030d76173c1c282871112221430681e5116f0c9421348a1987637dc29d8fd5013e) (ReplayFast.packedGroup 6 0x1b4571801b0431033605f857502ba1bac046806b070e368431780a3093e41fc84c81b101fa03346bf830d06e2081a07ec331048223c409540cd9caa42543f5822720a2404403982a9006a2b9429185c4817f154c046cdf7017e03342a280fd011a0b5442885ad0cda0444035892f0e3102366fb808d02b72d54036408d817e033407e86cb0d6e37dc4428545022202340ad80fd0d961adc6fb8885017e1bfc2d485ad0dd2079432e87e9201235e2046ccb9011a276207ec0bf0d961bfc6fb81e101fa022c42d408d8a8a023207ec68102ba37dc0f087eb059902fe36586ff1bee078465686b700d615340dc836506ee056c2588205075a15f405c823d052619b42818885066e0b64177827504de0b5407e8851047607ac14880bf0fb615740a483a7050e07ac61a806b160a2b4a143cadf24422da205fc4db017e0b64336849f0b321df42918e7d0e262cfc0758bb1075e404c4e88ad31cfe0c044828b4f0f26016c90f915320520d2a13acdf70cda32b42a6857d047a0784035828703ca09d2149c6cb0dfe37dc0f0865510b5081636581b90d6e37dc10288850cda32b403589e9070a08e413ac9d1074a20ba11ec06d08623b12102c13903c21b2c37f8df710b5056e0dc86cb1bee1adc45b40b3840a250a035c0b302b601ac3a588f2816708f40ad806b1c6e43e405a80b30ce508f60ad80791afe01ac03d889f0e9608f418785c110e643e403d807903e909663a58c3a847b056c05a8025080501ae0ad806b1279056e04f815a83eb21143368a8514722dac6268f651861064e35c827e82b7064c0fa853f0526056c7b18b9682b7056c0c983c103e9056e0c9829302b6023e04784c282b7064c1e381f4811f080c2cb86591d0e24dc047889f0d721b4410d821d02b60d8c136855f05d623544a0415b8d721b642de815b12223bb20fac293032607d411e8275172d08f612c865904061b441a6862b06a2125c11e836284b30f3c16a8203113e3fec32c84db025a3a1c10d821d071a155412c8db304d90e3632c82031d0e087410d893723fa2a6416a889f1ff6155449b889f05aa080c368825906c609b428183c912820e345da8728879f080c16a890f113e3fec32c8e87043608742aa8937011e080c16a8dfd0da213a412c83630219047e368811e83270a4c22b81930a920f3c10186591fba18ac1a88497211e08f43518363172d0f3e22b81930a920f3a0c9c4570526064c3a5844f0af20a6c5cb444f8526064c227874b172e130e32c82d5113e24dc0ae8fc90672056c281444f88ae064c1498577089e0a6e32c82030d72227c74392b10dd1064e0c9829a86c7227c1b1826c88af130c22b844e8987115c0358b8488af076c14982d503ea080c44f8ffb0aa5114e1d88530843304ac10c8d6884f316f413c821687871da480983ff0742158a149c2930786113e3a58b9687d7404c82e85231eb90f0e149829b80d62e32149c30f07860fac29e81e98d720f8c29f86d1052e14dc4ac8111053607a417581f7052625020f4ca3909da1114001887f013621143368c3103d23be2222ca850827020c5f6429b87c60a5c29b81110a7e256435c85770cae2394276814b108a19b48c68ef9186228e40f4c14f16d5052e2bb86b90cae23941f185bd1316114c22b814b05363d4c17681e90f222dda1f5c30f078e0f0a1f1c53f038247d41d8853705a636843d9859317e214c21e3c53f079d0d060e083b10dd61d2c2e583c682c704341268027068103360b180cd0aa10f0e18783c307c60d1e3158543068e0f9c2bc91f5197e0f1416983d8868f1ae41a343e79faa256408883e7150a28e45f680830132000a1f3d013128d0f8e1e18fd5079d0f5e36c865105a10f3e0358c468787064c3a5855103260a5c187874b0aea0f141e185cb0dd60f1e3788845115620c21e1c1930e962b840c983b901320a5c3a58a8513ca28e45f680ed07850f1635c88e50ca213da1e1c083014e000a1dcc29707d5064e0358ad9077201ac1e18c4700d632b430883c4819b064c06643c5976e306c60287d517c50f0e1dc830f0786118c0668550878701ac1dc830f188e01ac6fb81e1027e306c6028a3316ca27646208c4509be245c46c43b9861e01ac2a28c4686e315d435d88e50ca613da1a6cc3f0986262c1e18f52868f1b3c73582210b7638dc57d8dc68683115c77a80dc865f16f4032430f84ea30ea181c61f0b760f1c7ab429b829600b47a983d7042d0a5e71b84bd1b420a5611085bb0d9e1ae430f8e3715f62aec25e850d1ea60e5c5b39345070d0a4e2de88d4850f1b2c29d8dc50dfe083c3f4853284ff15fc44642799db2037213bc0a9049a065a13ac06b0e9630d20fac06b18690776126833082df343c2ec40f58b8619ac1f380b880d7173c04f806b00f200640108f5b01ea21ac46188f31afe23b40b788731126043407681d305aa1c947d081eb0c8e250a0e9c077003201ec0118079127222cc1078c5b1e0a3bbc67d8347070a3c2a0b7c06b01ea24c20b5c0250042315207ac06b016a00946fb8fd507f9033635b857903b9022e42885a9088901ae1e7808b013e03d403581c123ea1bac1d8885105920d942bc81c115c22a145b581ed05ba03343bf80eb1ea2065c03f814904fe14ac1a640cd8f321e4c3c1921f04fe3ec4883406b81ea0f3c04580cd00d5050e0a79106819b))))) (q (q (q (ReplayFast.packedGroup 6 0x43407e802306ee01ac10780a90dce194c10482630a92252a131c07d00f6193c00c8021021a43e405a84d507be214c38c4209816a19d432181fb061102a605a807d00f602a207ec07700f201ac8d18c6b112902a643381e6802f005c04f86d9011a00840958f5511d631ba00bc0a9002e14a4198821d230d02fe31780a31e5902a604f802302ba43e400c820f004214fc375806b0a6e214c08689391e11005e04e86d10a7e0574375809f030a01ac18885370222005c359869f0d620bb465786270ca20e1c67b864f0a7a19ac05f862f014640d407e907e802f027c37585370222057404e86d1030a1c7c19980a90fd6005c1c380bf844214fc04f806b045e14f40518f2d058617fc05f41858db20bac1b98dd5013e061410486eb011a1b4404e89408413078461d41df96ce08220c2c74d177618fc1318d7f1fd6077c1b98387071235fc0358185052223941178d9d1b2a19ec6cd41df86e635fc1c382eb1baa368422f893f03bd0a461b982eb06861cc2143c06b15fe0cf44d04217842e268c035833d1601085e10b8089155909762bc8f0e842f027c54d806b15de0cf44c4418b95ee4a02093c6590b7a062c12e82170836049c1b742758f2a1fd413a42778c521b5a13ac2ff0d2636da105c24b12164a020fdc01900d900b610581fb005909ae0688d0c84b306740cc80d9202908a60c48268843701dc03e84988433393c72985591c2d08260ec809f041d081e574905d0a46124a102c1ed107d077635c81dc840317f445a41ff894211b441c41f986aa0bd20fac6dd06fa053421d8af08163006c05841dd8cae430a0d8cf031c5204cc7b041ab8af21adc6168307012d058e259867481bb0bbc89140af9712023604680af04b20d1c7b1890f09850336647903a815f023435c80cd01ea02bc3a5855101ba058c40785ec82c7023435c80cd01ea02bc06e85750479037604680cd015e15d414d80dd04820a5c1a080a70aea1ae407a8d690bce1ba206ec08d019a02bc3a585750536117435c80f50c3e0d041dc80dd03f208242ee85e30bca13e408b816304e209ac0d840dd8c3e0d043a585750d7203d422e823b05a606ac06e8d6103e903762de865101ba244c82d41ab8aea1ae407a8d690bc21ba2066c08d04420334116822903fe165c0d581dd23ea130c1f341ff846208a46b9822123fa24dc5908d73126e07dc3a5806b0cda21145559052819b02343a586b9019a07fc315900f035604442a781c10f6609fc22941ff811a1d2c2a8808d0e961ae42a9857505360f140ff827f0de107fe11080a7019907d61678e9f03e90796328832e836311940fa40cd811a0334315900f03620d1c0eec74b0a9d06c604680cd03571d2c7b540cd811a1d2c066855081ef0b541018dfc819b088404680af06da0ffa057c74b0aa5023604680cd01ee06ac057811103ba47d41bb8da1099e1bca057c08d084a06ac07b80cd011a06c41bb84cf03fe3684379808d019a03dc0d581b103fe36841c282d506ee133c22e8fd5093e1014035895919623c446f88f2b1dfa03d410080af07de0792100c06b1962405c196812b11e23bcc5058f0900e2067c78a8035054e2b920ffc08d0356076e211824283633f543758331202e06c40ed895900d60c447888f251de60d3c78a41db82ba117467b802705da2dda0d8c15d03620cc20d5c0f7019a02347ea806b0436087411081ab022231d40b88f630f6647d42bc81c10dd61dec879822d076209dc192832b09e60f647a484630b9a1ad46918c611a163a1466741ab843a3f5403581ab045a08c48fa84cf12b23c6c0ed8f2a83cb25644ee89bb130e275c4b989c309be0b742d29280835708740d583731faa01ac5be81e5070a07c20f2c4cf23ea256479589591e36108c0edc6891e5906ae0ae86eb043a3f5403589591be20e1c11782271e5a3c2401a8405099e3684795849f11f611ac04c80030cf611bc79784b91e5103de0668543011903d63528454819b076c04640bf80d60c4483f90511e5a2dcc7e2408d819a03dc36786ff06e602fc0d58851163e08841bb808d071e368407a81e51b221a7c25d855114ba07fa0f2c12b017e06ac0719017049a023403585510d7615d46b486e9032e409c2488c6b147106ae07b8221019a02fc04683850a3606ac90a806d086208620d5c0cd070a03dc36786ff044202fc046823b03ca08041bb85511fa608146c882ef03550816126812b204e2b320f2c3850a36083c823801b00a6081a07bc0cd06e60234035831103ca214413a91fd01ee08cc11c80a300da3fc4764801d0036011c58f812b1e5a3ac41658f8681ef03dc102427581ee0dcc035831104ea368431780a3093e40d41208e551fe2017443480c320a201cc59e82a7246a1bd40d0819f1f0e405c7e242758c5e090a07bc85106e601ac5be87eb04ea47f411682310452028c7648ff120a203dc8348f8720220a7c02d81a1109109d61b98b7d00d609d4117822701463fc472a8f8705ce404406180350342283213ac37310a21fac5be821b00d618bc051824505ce1fa442a89648433006c103c12b12c235a42a841e5819a02341c281e5040b18bc28d41e5819a0cac19281b9a1b6109a0d8c23b0256009c00d820e819b03341c440fd9f8a0d3c82840f7893e1002066c08d0aa21aec05f85a30b5a03f406686cf044203dc47540fda42a) (q (ReplayFast.packedGroup 6 0x152a066c1a7072e00241f283ff07fa2e8c65182b5205e145405b849f206626042ac873523524cf40af844b068a09b443d402d808601541cb83dd192e15fc502804300aa325c1cb83dd005a195c0048d3d1a7e045490a8e33025226cc2ef90350fca441425784b5097a293c8188189019a103443d899e825348540218055192e04a42ed82408253015464b839707ba195c69e8d3f0fca17ac300852707fd04560218055192e0e5c10681128093010c02a8c9700f203642af839707ba195c024857f030e27bc887404980aa325c1cb83dd0cae027c08a4043808640c427e85110a1640b40948539009211ac0ac80de831f184c4eb41598202002469e8d3f006e3eec38387cd07760efc1c88393084640bc81a807d202619ec2e89037200610843048a1a8253010c8188511205a0404004899a8203102406fc6fd1c65012602480090a7226fa024c0432062012428a85470a2240b428580091a7a10942118e33206a3eec7ad870504a2037c239846d1d6e40bc5da804d0866437c1cf8cc320263f7c0b881870202155c3698faf0252067c0ac40df801226ba024c043206200241ae4043883a292a004c009206209e47ef85ad038a05c413c8fdf001240c42d68d3f009206040c78faf01be40b420e80431d6e071c71980310176002481890e309b240cc25682ca81bf027c2d684290a221f143c585550cae3472024c2791fbe071c7198f1102663dbc0049031008634f420e85ad0092136c06f87c2838f010c004903104f23f7c69e8435108243dc0c8c01b22ea01262d690e309b2136c256857f033624ec89b855b14aa1532021c0092062012424682791fbe010c0c880a99a7a34fc3744049801231dc8184043801240c413c91751fbd00260049141001209e47ef80491e222ed48a4865b1c66010c2608d3d1a7e02a424186e8815345245da8835108d01267198043205a04cc7b78529025600a40248423206a02a451f81c38cf640da054ce3302663dbc294812f008640b409580490846002403b83ef044601a645782428093405c7d78d3d025e34fc07a840915d21efc81784bb206615ac2ac8bac8087002413c8fdf1a7a34fc1cb80431e2204cc7b7852901c2105c1b4812f202e03d457485231abe40cc7d7856b205e43fc2ac9035081a1b5c5d54043976a005624784910dd1002600a902d008601240348f6f00b63adc06082791fbe34f469f82d91c6604cc7888055015240ac0ec81c3039238ac0b8818f0b463ebc374903301aa128c00481c7205e407c1cc863f05660a14754826883b309e47ef8015205a010c02480691ede0b6471981331e2202a428881d90dd60b3a0ecc04304f23f7c0248f6f1a7a0054816806905b238cc0998f11015240ac02d8eb7018234fc0e2817103021d7c7d780d506d240cc2518009038e40bc80f863f05660a1411440a9856e0e141c0406986623dbc13c8fdf070a070c0e485791a7a027c15b8d3f05b238cc374813305ae3c44715814b0626009c1428e92809314a41268f111d6e405c7d781770256033c00a902d082e01a45749033001240ba021c015205a2b8c00a902d048608ec2f280571c66027c69e8d3f062a1f1478881331ede0e5c07085290152010a00ac015080a10242038e33206a01b411c801f05d5005675b8473007a0e9c260801500920764139807d205e12541c983bb013e13f401080191176044c0788f1084e738cc239803d03e623ea0ecc0151c663adc3e882a88093005471990251d6e0a5423987150fba20a401d868304de09cc8019037203e076432282bf04ce40bc3188676808743fc1ff40159d6e467c00c801f0092011c8018f1105de109481a85d108e600f428d81f305e21d943e78043002a0efa178c47301821fb426442ef887208e4175d0250d0634dc81b41478e7e051a0f9c4a5094640dc7c79032802b005407881f284f309e471982eb1ede04c437e8f1085db11cc34a42eb84f238cc173c76f27290b66218842f009639e4119851a84f306cc02f8278859f027c08842cb836a40ba161c09f02250aa63878bd081c303849ca415982b203547b7429b894240ba14ad22917a10a4e44e8fae8523084c81a427f82f233a47df42798e4e04f46428f1084c7236c3d1415585ba07b4627824b02aa204c164921f21220e1a12dcdf702ba19b4265421b8d8e1b342a8411b8a6a265c50a80ed155103de26e8569163902461788cba805b1ae4048802d0b7e2c52016c57f0d720c1c07b802d005600a400f85ad023500b604f80f70122196435c802d099a43743ef8bf6805b080c016802701221ae445c827e805b024432c8c7301ee24342bf821b04c6114445183d3005a43ec24e881d04b6066a131c6590d72329419340f781ee0722104c6b907ad07a63618b38836b0e4c238851d0e66021a0a5c51116b903f60da80fd1c0217d470940fd881a102c7ca40bf909a2b5a054c50907c1023e00e905a80cb155c2cc4017813e1b6403580a9011a14fc00b82d51b420f8c1fc8537022202fc054809f0db2023400b82d5069a07a200bc09f0db202a4046801706ee06148fa853701fa16f4328834d052a023c032814b102a09e207ec09f0db202a4046801706ee02e41fc80a9013e1b6404691f50a6e14fc088806b017f24bc29e80be8153005c04f818500320084439810d01fa3e840c2801710e643e400c809f0042) (ReplayFast.packedGroup 6 0xbe40b94005802234f4016805700fe3c440028faf02ee004c0338e33205a0104004804308d6057a033d0f7086a0642002d155202e3dbc0029033035e00b4788805b00de015c81680412062030425184b515d2477c2028425053a4544033405781be015c75b40d381a2034c7b790171f5d037e0908174809712d420e8ae902e61cd4904804b1fbe030c05e80df1c663adc26980451605012e20e84b5266900e699a8fde802740c4060802d1e2200e4004804b1c66004c81787a50f95004e009805780ae05d2025c2d9002740c40168f11007201fc004902d072a22c471987150e5a004c202804b031a2ba407c849509fa003c22d4013a06240b400483951c6600b4788801309fa1094025800f0a9906360168f1101a2034c1498f6e802722c438a872d018200e4176801301f1012e060802d1e2200e400484250a4214a48198f6f02e6034439a92090e5622c404380f9205a11ac27e804b1a4905d620b8ae882e700b478880090a2a14a486b8f6e822b16b408a8fde824301f424089830672014420b83e5214a437c661865508c209843e44057882e14540168f110012015c852852920663dbc0d78c1122061c2c5fa812080af10148528405206605cc4d6805682e71014574817321be155c0ba8971206105d628a802d1e220024251852905163dba0b9c40515d2145425a847b090240c475b80c109460334096c5291edd0336037802d1e22002406881af0ef20a748ef40579c6605cc2028ae90a2a00b4788803300123ebc02b846b08f6120481885291d6e03047b78177019a021a02bc3e507322ba486f85c11a9a1d0450f83dd07b61b9c81880570c3604b20b9c4052149057e0168f111f5e05dc7198009205a0e5481884ad02b316b426b4129834200b478880bd001209fa08ac0090b4206dc0d29032821f00b46718f1081bf00b4788846b08fe22b475b40db89661e4201ec5591441003e818800f007a40d2007c00f082e148c311855080ab11ac23783dd00a23ada01ecf5b0d1219ec81287ef206d003e8169031001e168c81984a3007a38cc21285511bee056a01ec0091f76011c387902f0fe201f457490131072108c2359035007a330a007d02d206200b478880091fbe032c02a8e331f76011c385902f0eb601f425a8ae9202602e421180cf025e3dbc320817902e63adc7d7800f03aa16ba067c671048501562128ae900aa0b9c7b74055a05a40c4817846d094201d4065802d1e22002402d81a10a5e3adc03b8c4302e219048cb8757053a4cf405c8c57097a198c81b40479f764c7c0ff400f8976003a01ec67b0cd640da01bc111021e014c575402d806e00b469e8d3f01be033c01e902d00aa14441cb8fb7192e3e7406d85770cae126c88785bb125900f60168037007a38cc06f8eb7006202ec0048047206216b42d08fdf2066045481784a7072611c40948faf02be05643ee415fa05e00dc22385570885056691487bc825305d40da4115805a033c01b8ae90a6e0b3a023c0cf005a00dc01e8e33008e128c2509033214a40ba06fc02d006e34f469f8deb0866196c06f85a72061037e0168037086615dc6f584c101be150c29b85111249037e0168037086615dc6f58d3f16fe0442067c02d0a8600dc1674047806e00240678fbb263e20e201ed2150a860b3a01bc00902e200f475b818d030e3f7c7d7819f008e40b401b9031019606dc3ac92291f76037a01bc047205a00f475b818d1fbe061c7d7819f005a05c40048d3d1a7e21047198037018606dc3ac922900c6101425784d5091a169a023c03d1d6e011c244811482430b64719410188d6120414d84c8808f00f475b818d020200b201ec02d007a40b40238101007a40b40168d3d1a7e169c2438115882a2262080c3691191011e023803d205a01540b8802d030207047d78101190a3dba080c5ad01aa069c71980bb00b201bc0049031020240d409491c1022a04842508515205e10645744129a06238cc01880bb00121c4438287cb010e2fd4817846b080a0e643b08ae8822b069c00491c104a21f6459d87b1053a0d9c188834506f640aa080c1a700620024206804317ea11ac2378705205e0944827855714a6070a023c03d05b240b201ec03d018202ec0809030807b00b40238f6f0dfa00f40b880091c660e5481885ad1fbe04543204047807a00b40b8800901ae4b1481980471c660e5481885ad1fbe06940db81158eb21d5c914920925ca021c81a846b1db5011e90a8543008d04064208e3280872fd405d8348805b010c20e802c80cf38cc0048066819b0be44c0404781ae011c16140499c66002464d4043a062010c06f8049205a3f7c065802d080a00247dd870f0fe2033406781a31c9240ca067c46b08e610cc75b40cd801201248168fbb0e161d6c7ef80cb02e20e5475b81871f5e067c0db4049882e00b2021d031005a010c20b902c8087037c0e2800902e20634067402d80860024016902d242a38cc0248fdf0a9a145452590311f761c148e085291ede26047d78181038901260248009019a02244c440cd819a010c08840cda42a38cc016902d001205c45259031019a033e1ca8eb6819b04040b8804d030e3ebc0cf806d001238cc01b8fd0809300b48168101149640c2016c055008634f469f8c97072e0f7423580491f5e00b47db8027019e036c06b8f6f019a16ec49687e50d8e))) (q (ReplayFast.packedGroup 6 0x2620c8522800f0ae486a4005800e00547198005205e002420e84172062011c8164007801e40c400880070071003e002902f001e40b400a8e330012011a008c00f205a00547198005205e002425780472061003e1cb800f0a2a0fec25d9033208640c47138523002a38cc002902f001234f469f80870022038480b812f01ea3ebc87f856b0ab240d42068998802312ec81980151c6614548219031018e40dc24f85f3005a3c440198005205e01d40048f6f035e004c0089025054a372a009c0151c66031c81b8005205e01d480f887b0556255c4068666802312ec8198f6f035e005471980c7206e02dc02c80071fbe00148178075005a3c4400480110e0a48a48e0825122f609ac8158311070a0eac1bd844d1f5d004600a8e33018e00b4788803300120182007c02d1e2200547198033001200f481880c7001e0da48198c7f02e5003e00780110a46188c2a9400f807a00441098397000a002469e8d3f0082004c291800f07f6003430085fb07aa142405a80b70d6a2704048887a8027010401e8011000a00b4788809d0a6e010c75b90f1002617840b88177016205a47d740438a6e01042bb80071fbe34f469f80510922325c3908d3f042a024a020c041007a40c40088213206e01145d384c7008501161cb85370a7e0fe41ed82b51089010e00489a6808300f48188397000a40bc1fd85370a7e01545f6403d895e1354235803d01823dba01ecd3f1a7a010c75b84af000a40bc0088213206e12a401e9111206500f600a8e33017600b47888033001206bc0668c111f5e1cd40bb90be802300547198005205e00b47888d3d1a7e010481884af208603047b780431d6e02ec0089033094e06bc0b980cd0e6a3ebc8d4803c8087122402880ac808340d400a8e33081a2e9c0968009002a38cc81a840d005a3c4401980c700c61c148e0922909823d6c60881af206612ec0344015802a40c40038fdf000a00b47888009084a2b8c03691fd205a006c75b8de5092a027c009899512d605c40bb840701e63ebc81a89a51b0e314c11e4015800e0dfc7ef4007800e015c75b8041002a016405040158086001c81880cb000a40bc0d2807500121d74022902d008201247b7804b206e0a9400a902480970e5c2948e268093001c0219031019606940048049204a005481b804b23a61d640de404b805a3c44022902d0082012a00ac00700ae3adc022902d00a234f469f82ab203e00544774049800e40c43418049206d012e7df85151d690126022902d000e40c43448290808b010400380571d6e40c4002902f0012011c0504041800e40c4002902f00120104025902c8083101400380571d6e010c81880cb034a002421780490eb21fb403381b6800f1074054902d00860694002902f005a3c44004800700823ada003c007000a40bc02184a7034a01d469e8d3f095e02ac29481731ede440c02d8cdd018638cc022914a815734e400f84af015602b424586e8815b12bc0558d3105a20252055c48d0352025a050d1fd1c650106238852e800f001c71980ab086a14541088d38800f10740558515015240b40028d3d1a7e01042059035095e10042fe928d0c0240dc003856105620aac8158353203d010605480ab0a2a02840168f11205a010400480630e161d6c2578d39074202b408a8d6902e2027c08d40ad89a6271c2a640ab81563dbc20e829d095e14a48b88d38815702ac14e8005205e02a48168393005a3c440208043094e069403a800901a23efc37b8735267a02b471981291d6e034c067902481a701140e58005205e08cc80181cf203e0a0c477826708d618c422440cf85460a7c152902b203e036c81b40ada2061c2c08740a981823dbc0168f11019e3efc8e987590152002405680a10c8102b602180c11ede033c0168f1101a202b42028005205e129c0d28075001234f469f87791a2e02f406190251d6e38cc0228489098a0ca2067c515208503062949042815b03047d78079015a00148178043005a3c4400480590066030c031870512de0492060c043000a40bc0168f110ab21814056c3211c6502a60168f1102e205e48608eb680cf05c408083388087010c8194057805a3c440bc801280870014817800906d240b400890310086012e21280471c65010e01680110a420da425d83fb0742453c6b4800e802312ec0564005805a3c440028fdf00223adc0bc8013083a010c8529032808700147ef81a500223adc0168f1102f2004c05e800922aa1454294827f1edd00460088485090602a2008c0430a42010c0028fdf005a3c4400890df15d224d42ab84251f5e18147194043800a3f7c02190310196002481981a5037a015c81680090eb21d54914804b1f7638cc2128ae8808710748224005800a3adc02184ad08fe0562021c07d096a02e4004807d2062019c02184b520262ba4211903501823dbc02b902d1c663eec91480c700b2033c3449024819f07cc15b935b20561d8c80f4069a06238cc063805900d240ac0d6824303e64d6c8ad901e818304bc06780b8810f00b40698f1080cf015c816800900961c147dd80431c65012e8e0852102e640ca021c00522823ada002c0050a4240cc02180c1009640c2021c0050a523dbc2909033096a14540168f11008605c40bb91751f5e40c425180cc8087004c002802d1e22015c816804118ee14842359033010e) (q (ReplayFast.packedGroup 6 0x19445db8aad16962e7441b81fd0b8e15145d8410195d2293c2e186a881432c6453780a1183103fe3288b67046a17ba07ec04f130617c2024c04912ad03e6024883c81eb00cc4f240f3813e2b3c07a8b25186203cc5d685410a8e3ea460940f5813e2b3c61880f3175a01ac5c181e10a8e15045b08bf9182632844e640f39862027c4e68033159e10140798c1301ea2fe426f80f1170637dc2a68c2b01f21e54655928105b62d840f08b2481f31b0440088210a320de408e8c2f002e2c9207ac545184903ce4e6853b01e6309c04f8acf17f20edc6638df70ff22b5461540f38d9209da077c0f104e903362fe862e80eb077c1f4407381e22792038c265041501be55a89f7010628f2031c49120ee067406c814a8093012447a406181e22ffa024c933129215242a28089009207042bc802d01de01d40398c2d01ea1b7436d882d14c22a5c6439138809324cc4a485490112018446280fd00c61524044853f00de03e402480f280df01c4037886f109e033445340fda31e20b2024c6b704f60bdc024884b1982218a024c07100de03c42d5804911161ff43a9851e81f315dc72340f380e201bc4408859120e033607f851e80c324cc4a485450a920224038806f117a2174441803300c1018e2a480890a8a01c40378063117a217401980cd11060186076806111c207846e888cc819b1524044854504de03e2031c5490112231429f85490112018c1378545019a03e442540cd8a7e1524044806304de15140378073006603c4030827d019a1ff43ce8f7701e603e60e08579005a03be07780f584f6200a079c87903c221d2066c0f10b56152429f86b700921d1c06640ef80e620b45528a60819b24844918887120e195c652406380c61d3c3cb87f7019a03cc280869309be0bfc0198860819b25d446c88c080c701c4037851f1b5a05f2030c7030c41010e05b8772807b006454a4033808600cc19e804715a604fc019833d008e2b4c2a280450c5a085c31486110a7e00f45628abd0faa2aca01ec033067a011c5698545007a011431682170a7e16cc0318ab91562018450840638b1a018c557404380660cf40238ad30a8a011401e862d042e18a4308853f15be2b645648717158100f60228033067a011c3118adc8067010c01e8623006601ac5938033007a03bc07c80cd00861844035853f0a8a03d43148623162e2cb47018589166607b40458a4481f3010c035862315e903d63118b0e819b00cc0778043019a312c3128286819b010c316821680c70ed45658f7100c500ce01e8033008601ac3148b31008618b410b853f00d615140668b1a81df010c03580f5152203bc543862d008d03d66fb804681df01ac0218ad3008e18a429f8a8f0a8a2a2c2c68a8881d310b40d840e59d421bbc1af40e18cda143a06fc5371cb5036e51d89a281a732c465986e881a3322c61040cf85be11e43d040cd8b1a2c4a063c3ff080200ac19f40c5813e0232061c0c1013e02fc07880a3009a300a060c18f189500de06c8081030200da058cda71bb501860a08060815f027c29d80ae815b01ac53b40ab813a3472054c909080a0ed41db82e9143203b455740a185b623f204ec6d904b5024e07281f8812318741814087830a07da034c1a7209d0036334800c80cf046418d40638c2e209a030c61909fd016e364889680b30b5427140579e86102479c405585c628aa028c963147a03c4535404d8a860412025c57711cd01263a38cc707662e9a023c09f15c101160218045067a00544e84045802a027c5694043802a00ce0358b2a802b01ac019897d006600544ad8033008626c4022809f0066011c2a286d70d8e152429f89c513be26f410b82db0b1a29ec0f5852320da2762023c03312e9010e01989e50086011c36b86c70a8a152429f905d006611ac10b83db08d6131c4ec8fb90c3242c2023c6d70d4625fa021c03312ca010c022c03313c9010e00a846b0132005404f85450222020c49780028067027c01980430a7e2b82021c0330a7e0cf401e403992b23eb2019c09f006600e419e8ae0807b01ac59c403980d62ce4019c033002a01ac2a48545119e02240888039007a27ec50089ff13d603c4021403d80d6233c01c8b3500d6152401988cf011200542a281110072085c01e804380d6148c0ad905d08020ffc45a80b7005604bc112824f01fa04ec09a8041880e37d201ec0ef01da2a2201cc549042e0cf4019854901122b242a280330a92022419e8ac109be047400a85450066233c2a480890dae1afc19e86a30a3220043fa88d91dd627c42bb83c31dd627c44f98257225a24541d39109121100ce00a8b970a8a1b5c35f809f006601ac57c4033867a27b454e8a9f09be236408e87fe802b00cc01c8015172d00e68fa88731b4200ce25780b70af201ac01c854900661b5c37586a10d4e1b1c01e83d11a3a42ec020806d003a146c14282d704cd010603580390dae1b1c01986eb016e1a9c01e83d1217615e43508d1d00820b5c1408240807b00f4020c0390dae1b1c29f8549016e056c035866e807b00e436b80b700661bac2bc809f0d8e01ac29f85450a920ffc0ad83c3005600a463a82bb0e8a39f201cc6f3172d00ce035853f0a9215141de86d704361da431c402da3fa096200ac6d70a92151410d80e88027080c0934011809a03640c3810c801f0314129803518f9) (ReplayFast.packedGroup 6 0x24bc001825f08d233644a84041925e010209dc53f080a10043118134825b04b409ac0450b8904b620286230ee904a60f6830480af38642ac8e5e8083015c78380411bf1015e02b8dfa824f152400f8d54800f001c2dc4125800e3b5a090c0070f81037600380dc8237001c6524119800e0c1a08ac0071289043e00382d0821b001c38440f9800e1daa06dc00716290356003872081a7001c73340cd800e2392061c007058d030600386e8817f001c35a40bb800e24ea05ac09f006501c65b58ae1188e2a140388c4c816707b43b840a181422b1a038c5b525021e643c182dd03da01c476040ab8a6e2ba2051c57101e501ee00388e5020500066ea800080d320ac0464063800e0b440e080628097450c0c940498c2e023201dcc7507fd00c6263808c80470edc046400f8096001e01d80b30dc6001c011800f0dca1ae435b810d1b36333c21a88410176036c06981311a15001e00780230d721adc21b862f0be6003c0118237086e08c40034023801e1ae435b8023087218bc11882370be6001e0078007021a47f46918d71000a073464640238046003c34d86970076436c018860f07f207ec10f80b88063008c00386b90d6e028c6eb8d850d063722011c10d001e1ae435d80231b2a00ec0468031080e42dc6c640318076001c6b8800f0d721adc0188d9a807710940074023801e10d400780071ae21ae435b8023006308dc3178d23046217cc00281cd23fa3232011c6b70d72366c05180070c16146a007c0070046023400781da8047008c03d80690156003c204840d0062353c6a182130d06354a018c409007635bc01886bb136500ee05582a108121014007807b000e1ae435b86bb047e18bc01d8d29072e27e4109836901662e4c6418d351a5e331465384a5035e342201dc5f3054210240038d7d080a1adc35d90d10eda46b48b392090e0a4bbc01d85fd0aa202cc6da852119aa12940248db080771ae435d83db08d600ec35d86bd0d72161c1ed86e50dc627e424d80030a5204cc63d40ab821a001c6b8400f80f601a405a8007004602ac35c86b7048a18bc20280bf217604346b88d231ab21a0c0078d9d0c6219b205fc06b000e1a2c6b840b5800e02d40358d71045601ac3448d9a816b075c11580ab000e1adc5798b96815702d4055807b0c06182c6e486831bad02d605580070c063612055c007015604346b840ab80f619f4344860b1b9901ee03d86110156001c122407b883a01ec06080b5004602ec055800701860e3c11d90e7017d030e0038d851a6634646eb80b3054a12ac07c8cde80f702ac003807b0489030605a80c3018202d405580070d721adc05b82c5057a0b0426c823f0b4218bc6978d811a96374c6b385f3039a205c64c8633208a36f2061c0ab000e0914873823a818302ec003838f070102fe160838081771adc35d8dee816b107435b86bb0aaa16b4003838b021d02ce35b86bb0a521542055c6b7172e02ac003838f021a35c46ce867d1b3612bc5af40ab800e1ae435b807b0486182c0eb87b700d6366c20e80a280f71ae435b841f019901a60868d94806304346c64023821a3182003c007016a436a003c6e50d3e1adc37186bd0d3a001c03c807b00ee01f47ad8f811baa008c137829905aa08d4113823319fa35ac64e8dc11b36353c6388031006623745c0805d03a20a9c05d8469087e10f40a94023800e01ec371869b00fa193434f8dd50d6e008c03580b31ab1008e35e80070032008c35c820f0d3e375400080aa800f108c35b86bd01ea366c03480b5000e030405f822d000a312c08d811881831ae435b80c0800f001c74a40bf9a161b943718c61022a04f412680d280d304641f786b70d7a03d46cd8119080a312c08d8005045a318405a86e50d721a6435b86bb0dc61af405f80c3180e034c1b58037049a04446468ced199e05c40d380d517a21c141288157144a01a208dc5f5097a367208ccda1021d02d634b869f02360484199810f070a046c1bb81250a4a046405a911e82330fc408c41258242046c34b869f066d048608d82210231045608a8cce823704641fc810f0d3e046c6d040078d361a5c05b8006816b1b9435c86bb0dc6460405a873b09a9046608c86b70d72108c317411b9baa432208cc6b71896046430981190d6e1ae4051853d186504660868d9a822b318409b8d0a821f1adc5cb410d8d6e1af407a41058cc23112070c317187902ae3718299223102365e18df7177a2ec45e1808d0e962f0c29f8ba71346151404f8104811b027c5b780e11786023405588510b522ec2070cbb71786085c5d88aad106e15143b889a301e22e92046cb6f011a038432a8bc0811b02245568bc31bee2ef40468b01021a2edc10b82db11fa296a086c08d042e2f0c6fb80e10ca209dc57e86c90cda357408640e1811a2f0c6fb863101c218446ae82170cda1b5c3648b01021b2e9c04689a3025e276a082cba517fa2c02070c2170c6202345e1808901c22edc5568b010b6a0b6c7608a5b0cb62e745d8853f0a8a2e9c4718ba481c32f0c6fb82170c520382046cbc303c22d2c0448aad020a04345e186df0cb232b416a8bb70c2201ac04482dd10e207ac3928bb10a7e0232082c105178104365e186cb021a09dc5db410d978607840448105195a18445568bc11696055452d4105978632b430881e100d6022437390010caa)))) (q (q (ReplayFast.packedGroup 6 0xb4c00d8cf703ca313442285b700a1011e008809f13ca00cc00a8c4b05aa006c3288c4d108a16dc0238a8515c201461058b6a808f004416a8a8500222794018809f0066005401f8ae118960b5404381e91672312c3288c4d0b6e211432b86e70036317416d87990f261bec41184dd0c6a10ec02380f909c2217c5e440478ca21b7c023403f9896150c0244031802a0044018857500a201ec01f884480f7027c00889e5006601ec045909d212e18ac11c85e11cae067c844408b813e00cc32b8edb213901ee0088575013e27940198d9f01810146336803f8db219440604031802a004404f89e50066006c01882090ca216f407f81111e5a18ac1cd4031813e00444f280330cda21146cf8011108a19b416a8c4b002a009404f89e5006600fc0188a85008f312c62685b7108a006c1058b6b189631342db884505aa006c04381dd03d22fb459c8c5d05b61e643c986fb104618d442f843b02b205a40b980f700f2368201fcc4d0b6e0b5401f40318592027c008801b106607743468bed098200c431c862b02223d1a01fc795104a18dc00d8aab18ba021c59c40258022011a00ac0111896027c6238ae105aa027c00889e50066006c0598a848023027c00d85450a92014400a80330c2218a44ba801105aa009401f4011813e014401989750a8a005431486110a92006c008803f93b226f4011816e8023004404f8051006625d42a280150c5215246fb801b004a022c04e8851008219b42d683db13b2050479d8f350d063c72012c9d903da2592008c051002a18a404f803300d615242a2811118ea2e4c0b8857903823d8c01691f50dd601ec11a822f004a054c32e83ab01b200443188113005e00fc042c1410c9500fe0428de31c76389471a8903017a00fa042c1bf1fc63f6c0428eae80a314fc2a485451bee027c00d805104ee18a4351808d02223bec02580d902a502360468f2c80a314fc2a485451bee027c0288579038221cc7b1802d0dd629dc06080c5004a054c32e83ab0599014629f85490a8a37dc04f801b0222024c7938051033e056c6f840939bee152429f8522811b02342918f26811b0644028d05d1e55006e076809f125e03ac7a88f630af2070402885af032e0234087801b091a14f444c408d82921b6435082e10df20534679837700d6025493291e11b3d006e43980c501d63d442bc81c100a216bc7b1810f091a025c00f801b003a4194838809f0982065c07687770dd6024c8fa81f119720b4c6fb854907060aec0b286110c521b540c380bf0b6227640a085d310361f5c046405181d607042bc819702920284028838881433d8c439806b23ea368425b8593018a1a8417080a523c20252028c365013e03ac0e08579032e3d8c7a880ed19e60544087812713ca014483885a101d2028429e80a901e2303a054c0311569028607581c10af233cc087812713ca3d8c7a8836500a206c4076855101d6065c05083750976167a050d071016a0d9404f83830152025c1608f75047e18443158625188e312c05085b311c6303a028c0eb021e049c4f280b5013e3d8c0768051038215e40cb81490236077407a8c4715c207b4078922116ad06c60e08579032e33cc087812702a23d8c4398f511b4233fc0f89071023603d2093c09f1ec63d442a4853f004a049c04b40ed8a8a03ac2a180ed0a8a14dc2ba8f51038247f40cb901703e106be738831f1c3d03b64f281af01da151451c41af813e17da098cf8302623fb20d6d0930ab23f020d4c15f01f1069e0948c630409068e2a8821b0dad06862bb90228147028c0ba817c811b103c046419f881202320cec40d01190646203808c831f102c046418d8c3202320c3c55709f506162ab913681e71594079417d8ace03ca0bcc56901e505de22880f282eb116407941738b2203ca0b6c59501e505a62c780f282cb059407941618ae603ca0afc56f01e505662b680f282af13c407941558db603ca04ac6dd0129010e329804282a73d8c28b40ff8b7a03fa0a5c4af0f19019e24a80668283173c174413f8b6a18ea09dc31d01e502ae2a180aa81eb05847058c4680e7027c57082d5150a303c0398c4703da03d44f280f102521e6462688190cf2313a039cc0f00e6027c16a89e501ea211432f8e370b76187c607809f15c231340828c2107e20fdc17e82271642339477086571f3a3c5466186331e5104167d18b3880e7027c0398ae081c30414070413589d603ca066c577019904b639480f2823715fc08c4101823603ca07cc56301e503966a680f280c7027c56c4025811a1b9c36f8545038221cc03186eb23ea00b401282b71619033e1d9808c81532f3c5a88b0b019e2ad204ac6ad0db201ac6828d5a8083196c2bb80c0804b010409685af0ada15dc37088c9012a14fc2a28025013e18a42028ae90152188c1ff40a9822203cc014812102da01ac46380a90187421484085591f79025636a8134804b14fc202802507fe188c020c12d1192151404f81110081009629f840515d204b42d785770dc21b9c464854514be0e841d180c31b7e0b9401280f9008200a444d8a5f1972188c3088a5f003e10145748401077a025413b885113c624bc001825f12aa28dc4d2402580520e841d18dbf11360b9409688c90a8a297c00f8025005614fc2028ae90b5e15b42bb86e7027602dc04a810120e60394133826f1972) (q (ReplayFast.packedGroup 6 0xc6061819f0431009e7ec90b90ab242d2012ce650ab239b200dc07d02f1005e07881a6802b30ec0068b9680270584060401182da166a007c1ad21150036006800f06ca0e1a007c0250022005c01e8c4d0062004c007803f13ca005404380270092004401e80310026027c007803f00361e6c3a884451fae00e2013c04917da11043cd87510f321f9c00d844508ee05fc26081b30b5e15d40204015804a00440188013013e27940198015004a00f400b80310026027c0078011007e006c0ac8047004e00e404d8117000500e607280990071011e626809f13ca00cc16e912b0316052412580e501e629ac0ab8b4d1841005600a8793243e050c5b5403d8022027c570800f002227940188017189a00fc04f8033003600f459c8a85002615dc026800d00a2195c62385b5008e019a028c09f0066006c59c82db019a01c47b98fb3181e0e9c7f0404d803631743c98c4d189616dc6d284dd0f32208c4228635087603e427284e100a2308201ec5770022005c62680310026027c007803f13ca00cc00d804d108a19b47978d9f007a044429b80c4809b0884043801b150a00545b587930496487c0c5846706ca05240a788d701e5005e00b85770231005e00b8011009a2ce4008800f006202640128013013e2794019801b18ba1e6c3a88bed088a05fc04f801113ca00cc018801b18ba1e643f384c1002600fc6e88039000611dc0a485370a860fb407292150ab237a409b8e9c809b004404f8ae1007e015400b8537002227940188013009a06cc59c89e5066a10aa02ac00f006200440098099013e111401c404d802e027c2d7857502b22b84020804998b22ce2020cc0f0f361fec8894031801a47d2009c0111471003e00780111ec628e2007c09f00222794019800f00620572007c00f08d6004400985c9013e2b847b1803f001a2794019801b0f321e4c3cd88230f3e1d440208b6b009201cc1b28373167214dc16d8054809315d401f809f0036039409a814901f205ec74481b30a263a0c2d740418f361d443c9921f00de03940a4912b11fe05ea007c011013e2b8400680490026027c0088ae113ca00cc00d928118ba003c5a8807b0082013490a8a768027027c0088ae11ec600344f280330036044400980772502317403d800f801e0164585407b80362d44659804080ef027c57080498f361d443c9921f00362fb4020800f02aa01bc5b5401380222794006803f1ec6027c0888ae10066006c0ae8851196606cc02480310f36004c3a8815902f608540a48c4701e6137403b4031813e00c45704049813e2b843c980308027207c90f879b0ea201bc5b58013188e012403b4013913e004c0648247189a211486240778f361fec2828c0e80e70e2c0d9817f02f601fc0a489371a2a0d7c623813f189901be0a188ff2269019e0f68c65025101560198bd51841014629b8c0e809313846074047831a1a14343804d09a20444790403f801a47d41d4838e8063006c62e801506e62ce2013c03114a1005600d928116d5003604f801115c2004400682d5002a0b4c164809f13ca00cc0138311001a0b4c04f801113ca00cc4a5937d1b42164c25f812f066a19fa013ca85167235ec00b8b6b189a49841318e3703da311a006c01105aa003404f80270a6e00fc0e0809900722a142098a38807f009c29b8011181e00340088bed003600444f28015004e027c29b8047009214f401f87fd0f3a00cc570801b18ba2ce2024c2d5013e00cc00d8d7b002e0a5c5428c4d00e62b8462385b500a100fe0678506804f0b5404f801113ca00cc00d8027010e034401f838906ca2b8459c833505b61cda023c011013e21cc024403f8b5a00fc00d8011013e279401982d5001a009c043812f00aa48543c580471efe38140cf8f82808f027c01f8047001a006c00889e500660b540138087025e070404c80550f1648540558de500ce2c2a01fc011129636841f78014804f003400a82d5013e004401f81c1070a252c03b806f0a86009a037c03f00220e1400a894b00de01de11086cf1e3e0312037c03f008e027c00889e5006607040d9801b025e01bc04080e515c228e47cd8b6a80df27940198055866a3b9201fc00d007e011c2ba88990b5d011e0088550807f005404f801113ca00cc00d85430c4a00fc07d8cb31e5a3d6c062403f801a0b54008809f0206009e04c89e50072303c037810500a900362bb801505a60b5404f801113ca00cc00683850232009c43980f51b42068402392cf096e08846c980c4804f00341c282d3013e00440138383009200fc23a404993ca00cc03c8048804f00341c28015013e00444f280331af60884013811f02ce011c024c077112600f4635404785a636842c981a0804f00546bd800d070a0b4c16a8011013e006c04880271b4200fe25d81a0804f23b4449803d03a5003600a8011129636841fc857705a6027c00889e50066252c586803f05aa18e400a8da1001a006c1f78ae90aa2053441880711912361c01380f8807f00444a584bb1b41009e4f28033193e195c0388c892092009c1798e9306b500c60418b50802b0b5400880150062011c0248025007e2a12024c611189601242cb83cd04aa32fc94c403f80222fb416a80310c22011c00a80fd0022027c01f807b0dba043c01c8083147101ee16a80310c22011c00a80111b9e027c4f280331896) (ReplayFast.packedGroup 6 0x5400080110a922e22008c09f006600440128131242a3caa012c015013e00cc01c8f2b007e037c29f8024807f005404f803300723cac01f80490a920092024c03f013e00cc01c8f2b202e00448fe8195125d00fe00a809f0066365c2a2854703f602bc097403981ae405406f824c8023005401a853f0a9201b400f854500220ffa01ac001039100be02f813d1d564614795402d80022e22013c001154d00762a280148033152400a40118c46068a006c53f0029002e5bc8001802a00fc00e800d01e20044316800b013e000408880331e5a006434386790d0a3c6c7978f2b05a6058a006c00d13a1004600a801d001a000478c86290016027c4978027002230d2013c00d003230da00ec001001a2ffa009c00902963c9c0cf8f2a8023008c3f9400b804e00440e0800b0176007404f800117fe3b444e8847d006600940094027802a016c00581e10022070401f800117fe3054595806713a1004e795878b2105002e00a801300d6000400881c1036600fc5ff8b6305ba27440788059169a360c0058c1500b63b4401181931869004e04f8035000200440e08bff002600bc00881c103660122009c01103822d8c00a802f004e00440e08c35005a38f40aa80130ca219b2013c0110382274401c8001002207040d9802717fe012601f804b01e203bc6c1873f004601240a2404b85ba0b6c5764049802a00fc02d804919423052024caed023a2d6a013c015004e00440e08629186900f631480148073027c01ac033005f00440e089d0804f011400e8011005e00d40918026806b00540b086d70d921a944678581202603e2017c011038227445b1802d807e027c0008025144a2ffa013d099212619ec84d401d883a00440e08a4a80230e3c00e8011009e009c04f800104b9009e00a838f003a009c00082351e3100761c782d5002a009c008838f00020074838921503de08e478c401d802a00740138011001a136c6fb8171013e000478c862907b600b408980d901ae22940b0802f00660d7404280491cc200d480c402f8eea0f9401c401d802a009c008800d09b637dc1c78171013e000400e801f005e153478c8629045e0f6c016803d230a012401980b119261dd4002819f12520f94124805d1c46395c72781a50376032c1ce404980020f6c00684db06ba02147308ff912ee3e5201ec015004e0004008862907b60e3c117800d09b637dc1c4806b03c202b43ba8b1f22ee0f942948fcb0c9e197401e8039020100b6000854d005a14a465c402d89b600fc000835d010a420c79a82fb2031009e00a8011071e21b4428862d1faa009c838804f0616025a013c0150c5a011400a802d032a016c2a48851002222a47ea812f071e01244e880151faa21b4013805b0a9218b444b86a3013e012c02982bb0ef6105c2f44053885e08cc759900d1ed211cc5e6404b884a10746494049802a3f54436802d032a009c31681eb084a0aea016c38f05aa00541c4802d06ae027c3f1886d0a920e3c0c488971b421a8c02484bd0c9d012600a805b202500b61c4838f056e00b201ec0150d961974080818501ce0372008c01507120e3c15b80110a9202ec016c0151faa0e0a008c57f0712027c000802d002202b46794011802a012c6fb8001007a153436480bb013e15fc19d89c907120e3c15b80550092014c0c2801080ab00544e4857f013e00040cb81251e9d014e1c4838f056e02e4024818502ae05dc07c4049822a1c7201fc09f001a2b4a013c09f00022022012c06115a5000600a806f000100666fb8014800300542a380df0002188c0ad80150002009431180190a8e151406f83ff038a00a40958890804b00542a380df0002188c0448019014d000601f838f002a37dc2a380df02b6005401f86d70d4a32b42a3854501be04bc0008d1f1972136c1ae80248003005402482d30dae1a9c6568027000237dc00c8547011209c404782bb0dda014c7a9807501b20d849674049871200fe00a80190215009e00a80190a8a04e2012c0e913a1006e00d8027007e01240c780251c39012685585591f9900fe0ce819100ad009e013819d0322398a013ce6d031e42ba00dc1af1c86067c0134019802a006465680710a8a037c36b88cf0d4a006c01f80bb0e3a404c38d403f802a151400c80df195a00fc38e857d0dae1c3403886a50a26041c1c7828f03320e241d58547119e21441668188807f005400d857d00e2006436b86a50a26151c044854501be4854024806500e600fa00dc0150032233c06f814a80330054311854701be056c00a862301be052c00a801901be15142a380710c461b5403c8769003601dc2be808907fe06e40908a8d017600fc1c4885106aa229201fc01501be151c5748181006200fa00cc0150daa01dc311854701be031437f801902d5006e03b857d01be04d402a801b01890156038812d027601540724079802a15142a3808900e501de00a80710afa151c04485450d56144c90a8a7700e700cc4e84071802a01be06f806f0a8e233c291406f802a037c311800880cf1b1408e82db013e00cc0788cab0e7e1e840a283cb0645016607880ef028d0156040871c80a3148c82e9079033e41f2026ce4d210a3dfc761880b2111006e03c801a809304d40af80df0302039475e8178808f05d432980a302f21abc208404182ea1f1a01fc50b0302003c0d44039801e))) (q (ReplayFast.packedGroup 5 0x15dc000804b001a05d4012804703ce1ac480b8010802f000402b861100d6027c4ef8a8115ba03c467c4015800e002c00080530096038400a8661005d0056000806b013e2b7c54189e3002e3122003c00100ae01ac00f800707ea006a003c02d0002012c00f80070cda002c02980570c22003400c8021002a03842fc881b0ff600ac670831880572f9c3308bea803f002c000802d00a6007400c806b013e0444497801f07b600a6793802180460fca00fc001005a003402580190aee196c103401b94ee036a00ac001003a00640358d9f2112036c1ed400b805a00740054003800201ac1888f1b0006319c7844011800200fc10e8336800329fc016805d0002007404f8015125e004200ac015001a00640ad840100aa01447254015813e00740008111001a00644978011011a3b9400a8013802637c200ad1fd000608dc11c82311e123c6c0f180048023011401e80148003003400c805d0a46017400680010032052c0084015803a003400c809f00350006030805d003a003400c809f002a00ec000401b806600e4005802109be008c42b8036802b017400680190036015420040018052168c2d6805d001a006403080010af2007404f8041007a0054574820107fe06e420080c7092a0e84090849f00aa0164084819b010a0d6483c90a11cb23b3481c8f8b055e00e42c2883a802b00f4020805d001a00640308001013e060c06a83ff0802007c09080b700aa00541af8fef05121972014c5ad001e168c0308579001a006404f836500360134032818315d200c40be401b8b5a168c02e8579001a006401a86a50d4e2ba41ff8401018e01640158029016e146c120801b030a034c1ad804f051a099a026c5ad001e168c030805d001a006404f803d00ca2ba410080c7092a37940028be3055a016c0cf80131efe04cc026406580660122030c05d00bf003400c815a80bb007400680190f51016e00e801900d2393202ccae90ed203e200ac1ab0029000600081f480af32b400a405580020ef2029c74b0029013e00082d6809714b400a40498002264a020c6d5002900fe3658014807300045bd40378002263a01ac6d7002900be0008b90804b194c020402180022632007c001001e264a008c7751191003e012803915d2005404f8033005e3fb40108011049e407401a85450b4600dc007817c806b000401a40398002005429f8035813e00cc01781c91fd900862948015013e00cc6cb9017025604bc01080e3006a15140574035813e00cc0178fed004a15342d185a901e62ba4007402f813e00cc0088e51027a3aac6428f2a804b00542a48035002a027c01980111ca23fb47ea802e8023) (q (ReplayFast.packedGroup 3 0x2c04f804901e2009a001c02d00320004029801d00060f6c005806b0051000e04f802d00320034000801d00ae012c003892f022201ac009809f005a000400e811100ae006403591fd047208dc1188005125e000a003c007000200b4025805e800f00b40058001001a012c00c80070046002432983ea8013000401680530096003400c806b0cda038472b819f20ba003a003c001005a015c006801904020004035802d0096015c0068007002a00248444007800e002c000802d00a6012c02b8611001a01ac08680111a361fe440c801b002e306c0318ca116c9005e3c380168037277c66689d88023001c0218653005a) (ReplayFast.packedGroup 0 0x802d003a003400c809f0096001401d8002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41748 : (runProg 6 (evenMask 217) (s41748,get4 s41748 0) p41748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h72 h76 h79 h84 h92 h94 h99 h108 h120 h127
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s41748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7478,(R u1 Z3 1)⟩,⟨(R u84 Z902 84),Z4961,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5775,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2647 99),Z6751,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z259,Z4079,(R Z7742 u92 92),Z259⟩,⟨Z1103,(R (R Z5306 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R u64 (R u56 Z2887 56) 64),Z6890,(R u64 (R u56 Z2887 56) 64),(R u64 (R u56 Z2887 56) 64)⟩⟩,⟨⟨Z473,Z4499,Z473,Z473⟩,⟨(R Z1312 u58 58),(R (R Z5453 u63 63) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6292,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7076,Z3337,Z3337⟩⟩,⟨⟨Z679,(R Z4818 u76 76),Z679,Z679⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5630 u32 32) u60 60),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨Z3530,(R Z7251 u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7569,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5015,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1851 99),(R (R (R Z5816 u60 60) u63 63) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2700,Z6780,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z305 7),Z4212,Z7773,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5344 u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6104,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6919,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,Z4591,Z515,Z515⟩,⟨Z1363,Z5484,Z1363,Z1363⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6360,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4847 u60 60) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5668,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u108 Z2485 108),Z6572,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,Z7293,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7618,(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5209 u32 32),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1879,(R (R Z5856 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2757,Z6828,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),Z4279,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6986,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z560,(R Z4715 u60 60),Z560,Z560⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z5520 u32 32) u63 63) u127 127),(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨(R u108 Z2276 108),Z6416,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3441,Z7162,Z3441,Z3441⟩⟩,⟨⟨Z800,(R Z4872 u76 76),Z800,Z800⟩,⟨Z1739,(R (R Z5704 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6666,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z7357 u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4015 u76 76),Z7677,(R Z162 u20 20)⟩,⟨Z1062,(R Z5261 u48 48),Z1062,Z1062⟩,⟨Z1914,(R Z5990 u92 92),Z1914,Z1914⟩,⟨(R u56 Z2826 56),Z6858,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4383,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z5417 u60 60) u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7038,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z631,(R Z4780 u76 76),Z631,Z631⟩,⟨(R Z1498 u94 94),(R (R Z5565 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2336,Z6470,Z2336,Z2336⟩,⟨Z3488,Z7197,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4899 u60 60) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5741 u60 60),Z1762,Z1762⟩,⟨Z2598,Z6718,Z2598,Z2598⟩,⟨Z3668,Z7417,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7506,(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z4970,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R (R Z5782 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u99 Z2656 99),Z6756,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z270,Z4088,(R Z7747 u92 92),Z270⟩,⟨Z1112,Z5317,Z1112,Z1112⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨(R u56 Z2897 56),Z6895,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z485,Z4520,Z485,Z485⟩,⟨(R (R Z1336 u92 92) u94 94),Z5459,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u108 Z2164 108),Z6308,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3353,(R Z7085 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z685,(R (R Z4826 u32 32) u76 76),Z685,Z685⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z5637 u32 32) u48 48) u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6532,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3545,(R Z7256 u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7587,(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5024,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1855 108),Z5828,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2707 84),Z6788,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z311 7),Z4220,Z7786,(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),Z5353,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4648 u63 63) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1384,(R Z5490 u48 48),Z1384,Z1384⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6370,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3412,(R Z7131 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4852 u48 48) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1713,(R Z5680 u48 48),Z1713,Z1713⟩,⟨(R u108 Z2493 108),Z6592,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3582,Z7301,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7637,(R u65 Z64 65)⟩,⟨Z1025,(R Z5222 u32 32),Z1025,Z1025⟩,⟨Z1894,(R (R Z5865 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2767,Z6837,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z342 7),Z4316,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5389 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z6184,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3047 121),(R Z6999 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,(R (R (R Z4731 u60 60) u63 63) u127 127),Z599,Z599⟩,⟨Z1464,(R Z5530 u60 60),Z1464,Z1464⟩,⟨(R u108 Z2285 108),Z6432,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3447,Z7173,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4879 u76 76),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1746,(R Z5715 u60 60),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6682,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4033 u76 76),(R Z7695 u92 92),(R Z166 u20 20)⟩,⟨Z1073,(R Z5270 u48 48),Z1073,Z1073⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨Z2863,Z6872,Z2863,Z2863⟩⟩,⟨⟨Z436,(R Z4396 u48 48),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5423,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z6248,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7045,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4787 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1565,(R (R Z5583 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2346,Z6484,Z2346,Z2346⟩,⟨Z3495,(R Z7205 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z859,Z4928,Z859,Z859⟩,⟨(R u99 Z1793 99),(R Z5748 u60 60),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2607,Z6728,Z2607,Z2607⟩,⟨Z3677,(R Z7445 u92 92),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z7529 u92 92),(R u1 Z15 1)⟩,⟨Z917,(R Z4987 u32 32),Z917,Z917⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5794 u60 60),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2666,Z6762,Z2666,Z2666⟩⟩,⟨⟨Z293,Z4108,(R Z7758 u92 92),Z293⟩,⟨Z1121,Z5322,Z1121,Z1121⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4539,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,Z5469,Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z6326,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3372,(R Z7097 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z693,(R (R Z4834 u32 32) u76 76),Z693,Z693⟩,⟨Z1659,(R (R (R Z5646 u32 32) u63 63) u127 127),Z1659,Z1659⟩,⟨Z2429,(R Z6546 u92 92),Z2429,Z2429⟩,⟨Z3550,Z7264,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7592 u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5041 u48 48) u63 63) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1860,(R (R (R Z5837 u60 60) u63 63) u127 127),Z1860,Z1860⟩,⟨Z2719,Z6800,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R Z4247 u60 60),Z7810,(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5364,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z6130 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6940,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4668 u48 48) u60 60),Z547,Z547⟩,⟨(R Z1388 u92 92),(R (R Z5498 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u99 Z2230 99),Z6392,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3418,Z7139,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,(R (R (R Z5692 u48 48) u63 63) u127 127),Z1720,Z1720⟩,⟨Z2507,Z6618,Z2507,Z2507⟩,⟨Z3589,Z7326,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u76 76),(R Z7650 u92 92),(R u65 Z68 65)⟩,⟨Z1044,(R Z5233 u60 60),Z1044,Z1044⟩,⟨Z1899,Z5960,Z1899,Z1899⟩,⟨(R u126 Z2803 126),(R Z6843 u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5399 u48 48),Z1210,Z1210⟩,⟨Z2067,(R Z6196 u92 92),Z2067,Z2067⟩,⟨(R u121 Z3060 121),Z7010,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z611,(R Z4740 u76 76),Z611,Z611⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5540 u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6444,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3456,Z7180,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4888 u48 48) u63 63) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5725 u48 48),Z1754,Z1754⟩,⟨Z2576,Z6704,Z2576,Z2576⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,Z7718,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5284 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R Z2874 u120 120),Z6881,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z456,(R Z4453 u32 32),Z456,Z456⟩,⟨(R u121 Z1279 121),(R Z5432 u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,Z7055,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4795 u76 76),Z652,Z652⟩,⟨(R Z1579 u63 63),(R Z5598 u32 32),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2382 126),(R Z6494 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,Z7221,Z3503,Z3503⟩⟩,⟨⟨(R Z887 u20 20),Z4941,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1799 99),(R Z5759 u60 60),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2612,(R Z6738 u92 92),Z2612,Z2612⟩,⟨Z3696,(R Z7451 u92 92),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7541,(R u65 Z20 65)⟩,⟨Z943,Z5002,Z943,Z943⟩,⟨(R u99 Z1847 99),(R Z5805 u60 60),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2678 56),Z6771,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4197,(R Z7766 u92 92),(R Z297 u72 72)⟩,⟨(R Z1127 u94 94),Z5336,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,Z6090,Z1974,Z1974⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,(R Z4563 u48 48),Z493,Z493⟩,⟨Z1349,(R Z5479 u60 60),Z1349,Z1349⟩,⟨(R (R Z2213 u35 35) u44 44),Z6342,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u94 94),(R Z4841 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5656 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6560 u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3568,Z7278,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,Z7597,(R u1 Z40 1)⟩,⟨(R u84 Z1015 84),(R (R (R Z5056 u60 60) u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1864 108),(R (R (R Z5849 u48 48) u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6816,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R Z4252 u63 63) u127 127),Z7846,(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R u71 Z1165 71),Z5373,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6965,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z552,(R Z4688 u60 60),Z552,Z552⟩,⟨(R Z1392 u92 92),(R (R (R Z5508 u60 60) u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2270 108),Z6404,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3427,Z7150,Z3427,Z3427⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z4864 u76 76),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1729,Z5698,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6654,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z7342,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4007 u76 76),Z7661,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5246 u32 32) u63 63) u127 127),Z1049,Z1049⟩,⟨Z1905,Z5976,Z1905,Z1905⟩,⟨(R u126 Z2816 126),Z6848,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5407 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R Z2081 u72 72) u120 120),Z6212,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7025,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4749 u60 60) u76 76),Z621,Z621⟩,⟨Z1490,(R (R Z5550 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2310,(R Z6454 u92 92),Z2310,Z2310⟩,⟨Z3471,Z7190,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R Z5736 u48 48) u60 60),Z1758,Z1758⟩,⟨(R (R Z2586 u54 54) u58 58),Z6712,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3661,Z7390,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4067,(R Z7733 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5293 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6032,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u56 Z2883 56) 64),Z6886,(R u64 (R u56 Z2883 56) 64),(R u64 (R u56 Z2883 56) 64)⟩⟩,⟨⟨Z462,Z4472,Z462,Z462⟩,⟨Z1291,(R (R (R Z5442 u32 32) u63 63) u127 127),Z1291,Z1291⟩,⟨(R u121 Z2128 121),Z6276,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7067,Z3324,Z3324⟩⟩,⟨⟨Z663,(R Z4805 u76 76),Z663,Z663⟩,⟨Z1590,(R (R (R Z5616 u32 32) u63 63) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6510,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z7238 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4951 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1808 99),(R (R Z5767 u63 63) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2634 u35 35),Z6743,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3712,Z7463,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7491 u92 92),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z4966 u32 32),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5777 u60 60),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2649 99),Z6752,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z267,Z4083,(R Z7743 u92 92),Z267⟩,⟨Z1105,(R (R Z5309 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨(R u56 Z2888 56),(R Z6891 u92 92),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z476,(R Z4507 u60 60),Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),Z5456,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6296,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩,⟨⟨Z680,(R (R Z4819 u48 48) u76 76),Z680,Z680⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5631 u32 32) u63 63) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2412,Z6524,Z2412,Z2412⟩,⟨Z3531,(R Z7252 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7572,(R u65 Z29 65)⟩,⟨Z961,Z5017,Z961,Z961⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5819 u48 48),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u84 Z2701 84),(R Z6783 u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,Z7782,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5346 u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6108,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,Z4599,Z518,Z518⟩,⟨Z1364,(R Z5486 u60 60),Z1364,Z1364⟩,⟨(R u108 Z2221 108),(R Z6362 u92 92),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3386,Z7127,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5670 u60 60),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u108 Z2487 108),Z6578,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3575,Z7294,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7620,(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5212,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1885,(R Z5858 u60 60),Z1885,Z1885⟩,⟨Z2758,(R Z6829 u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4308 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2033 56),Z6176,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3033 57),(R Z6993 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z563,(R Z4716 u60 60),Z563,Z563⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),Z5521,(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,⟨(R u108 Z2279 108),Z6418,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3443,Z7165,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z4874 u60 60) u76 76),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1741,(R (R (R Z5707 u60 60) u63 63) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2544 121),Z6668,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,(R Z7359 u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,(R Z4019 u76 76),(R Z7689 u92 92),Z163⟩,⟨Z1064,Z5264,Z1064,Z1064⟩,⟨Z1919,(R Z5992 u92 92),Z1919,Z1919⟩,⟨(R u56 Z2829 56),Z6860,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4384,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5418 u32 32),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z6236,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),Z7041,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z632,(R (R Z4782 u60 60) u76 76),Z632,Z632⟩,⟨Z1499,(R (R (R Z5571 u48 48) u63 63) u127 127),Z1499,Z1499⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R (R Z5742 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2599,Z6723,Z2599,Z2599⟩,⟨Z3670,Z7426,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,Z7516,(R u1 Z10 1)⟩,⟨Z909,Z4971,Z909,Z909⟩,⟨Z1834,(R Z5784 u60 60),Z1834,Z1834⟩,⟨(R u99 Z2658 99),Z6758,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z290,Z4091,(R Z7754 u92 92),Z290⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R u64 (R u56 Z2898 56) 64),Z6896,(R u64 (R u56 Z2898 56) 64),(R u64 (R u56 Z2898 56) 64)⟩⟩,⟨⟨Z486,Z4524,Z486,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5462 u60 60),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u108 Z2166 108),(R Z6310 u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩,⟨⟨Z687,(R (R Z4830 u32 32) u76 76),Z687,Z687⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5639 u32 32),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6536 u92 92),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3546,Z7257,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R Z7588 u92 92),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),(R Z5027 u60 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1857,(R (R Z5831 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u84 Z2708 84),Z6790,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z312 7),Z4224,Z7803,(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z5355,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6120,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6932,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4651 u48 48),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1385,(R (R (R Z5493 u48 48) u63 63) u127 127),Z1385,Z1385⟩,⟨(R u108 Z2225 108),Z6380,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3413,(R Z7132 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R Z4853 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z5685 u60 60),Z1714,Z1714⟩,⟨Z2495,Z6596,Z2495,Z2495⟩,⟨Z3583,Z7304,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u76 76),(R Z7646 u92 92),(R u65 Z65 65)⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨Z1895,(R (R (R Z5868 u60 60) u63 63) u127 127),Z1895,Z1895⟩,⟨Z2769,(R Z6839 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z343 7),Z4328,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1198 56),(R Z5390 u48 48),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2057,Z6188,Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R Z7000 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z602,(R (R (R Z4732 u60 60) u63 63) u127 127),Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5531 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2289 108),Z6438,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3449,Z7176,Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4881 u60 60) u76 76),Z811,Z811⟩,⟨Z1749,(R (R Z5716 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2551 121),Z6684,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3627,Z7371,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4044 u60 60) u76 76),Z7699,(R u84 Z183 84)⟩,⟨Z1074,(R Z5275 u60 60),Z1074,Z1074⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2864,Z6873,Z2864,Z2864⟩⟩,⟨⟨Z440,Z4408,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7047,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u79 79),(R Z4788 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1574 u32 32),(R (R (R Z5586 u60 60) u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩,⟨⟨Z864,Z4937,Z864,Z864⟩,⟨(R u99 Z1794 99),(R (R Z5749 u63 63) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2608,Z6731,Z2608,Z2608⟩,⟨Z3679,(R Z7447 u92 92),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R Z7530 u92 92),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4990 u32 32) u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1844 u44 44),(R (R Z5795 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2667 56),Z6763,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4116 u60 60),(R Z7760 u92 92),(R Z294 u72 72)⟩,⟨(R Z1123 u94 94),Z5323,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4540,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1343,(R (R Z5472 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2187,Z6328,Z2187,Z2187⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨Z696,(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127),Z696,Z696⟩,⟨(R u1 Z1666 1),(R (R Z5648 u32 32) u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z6548 u92 92),Z2432,Z2432⟩,⟨Z3563,Z7266,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7594 u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R (R Z5046 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1861 108),(R (R Z5841 u48 48) u60 60),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2735,(R Z6808 u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4248 u60 60),Z7815,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5367,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z6132 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z6949 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R (R (R Z4671 u48 48) u63 63) u127 127),Z548,Z548⟩,⟨(R Z1389 u92 92),Z5499,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u99 Z2233 99),Z6394,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3422,Z7146,Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z4860 u76 76),Z758,Z758⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6622,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7329,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u76 76),(R Z7651 u92 92),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5234 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1900,Z5964,Z1900,Z1900⟩,⟨(R u126 Z2806 126),(R Z6845 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4344 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u72 72),Z6200,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R Z3069 u127 127),Z7011,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z615,(R Z4743 u76 76),Z615,Z615⟩,⟨Z1484,(R (R Z5541 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6446,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),(R Z4889 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5730 u60 60),Z1755,Z1755⟩,⟨(R (R Z2581 u54 54) u58 58),Z6706,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3653,Z7385,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4060,Z7720,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5285 u48 48),Z1079,Z1079⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨(R (R Z2875 u120 120) u127 127),Z6883,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4464 u32 32) u60 60),Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5435 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6264,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z7058 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4797 u60 60) u76 76),Z653,Z653⟩,⟨Z1580,(R (R Z5601 u32 32) u48 48),Z1580,Z1580⟩,⟨(R u126 Z2384 126),(R Z6496 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z7226,Z3505,Z3505⟩⟩,⟨⟨(R Z888 u20 20),Z4944,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1802 99),(R (R Z5760 u63 63) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2613,Z6739,Z2613,Z2613⟩,⟨Z3707,(R Z7452 u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,Z7552,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z5008,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1848 99),(R (R Z5806 u63 63) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2694,Z6773,Z2694,Z2694⟩⟩,⟨⟨Z298,(R Z4201 u32 32),(R Z7767 u92 92),Z298⟩,⟨(R Z1128 u94 94),(R Z5340 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6912,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,Z4575,Z499,Z499⟩,⟨Z1350,(R (R Z5480 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u108 Z2216 108),Z6348,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3380,(R Z7118 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4842 u48 48) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),Z5659,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6562 u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3569,Z7281,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7599,(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5193,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1871,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z6821,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4272,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5374,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6152,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6972 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z554,(R (R Z4691 u63 63) u127 127),Z554,Z554⟩,⟨Z1393,(R Z5510 u32 32),Z1393,Z1393⟩,⟨(R u108 Z2271 108),Z6408,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3428,Z7151,Z3428,Z3428⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z4866 u60 60) u76 76),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1734,(R Z5700 u60 60),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6656,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7347,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u76 76),Z7673,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5257 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1908,Z5980,Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z6850,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4369 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5410 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6216,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7026,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,(R (R (R Z4750 u63 63) u76 76) u127 127),Z623,Z623⟩,⟨(R Z1495 u94 94),(R (R Z5558 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6456 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z7192 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z4894 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R (R (R Z5737 u48 48) u63 63) u127 127),Z1759,Z1759⟩,⟨Z2589,Z6713,Z2589,Z2589⟩,⟨Z3663,Z7403,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,(R Z7735 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5294 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,Z6034,Z1951,Z1951⟩,⟨(R u56 Z2884 56),Z6887,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z464,Z4475,Z464,Z464⟩,⟨Z1302,Z5448,Z1302,Z1302⟩,⟨Z2131,Z6284,Z2131,Z2131⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4811 u60 60) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u79 79),(R (R (R Z5624 u32 32) u63 63) u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2391 126),Z6512,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z7242,Z3522,Z3522⟩⟩,⟨⟨Z897,Z4954,Z897,Z897⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5768 u48 48),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2642 99),Z6746,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3713,Z7474,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7495,(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z4968,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R (R Z5778 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u99 Z2651 99),(R Z6754 u92 92),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z268,Z4084,(R Z7745 u92 92),Z268⟩,⟨Z1106,(R (R (R Z5312 u60 60) u63 63) u127 127),Z1106,Z1106⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2895 56) 64),Z6892,(R u64 (R u56 Z2895 56) 64),(R u64 (R u56 Z2895 56) 64)⟩⟩,⟨⟨Z483,Z4515,Z483,Z483⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5457 u48 48),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6300,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4820 u76 76),Z682,Z682⟩,⟨Z1640,(R (R Z5632 u32 32) u48 48),Z1640,Z1640⟩,⟨Z2414,Z6526,Z2414,Z2414⟩,⟨Z3533,(R Z7254 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7578 u92 92),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),(R Z5019 u60 60),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R (R Z5822 u48 48) u63 63) u127 127),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u84 Z2702 84),Z6785,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z308 7),Z4216,Z7784,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5348 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6112,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z6922 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R (R Z4620 u63 63) u127 127),Z519,Z519⟩,⟨Z1378,(R (R Z5487 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u108 Z2222 108),(R Z6364 u92 92),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3388,(R Z7128 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R Z4849 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6580,Z2489,Z2489⟩,⟨Z3579,(R Z7297 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7621,(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5217,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1888,(R (R Z5859 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2761,Z6833,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4311 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5384,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),Z6178,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3034 57),(R Z6995 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z569 u44 44),(R (R Z4719 u63 63) u127 127),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6426,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3445,Z7166,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1743,(R Z5710 u48 48),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7360 u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4027 u76 76),(R Z7691 u92 92),(R Z164 u20 20)⟩,⟨Z1070,(R Z5266 u60 60),Z1070,Z1070⟩,⟨Z1920,Z5996,Z1920,Z1920⟩,⟨(R u56 Z2831 56),Z6869,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4388,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5420,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6240,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7043 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z635,(R (R (R Z4783 u63 63) u76 76) u127 127),Z635,Z635⟩,⟨Z1553,(R (R Z5576 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2344,Z6476,Z2344,Z2344⟩,⟨Z3491,Z7200,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4903 u60 60) u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z5745 u60 60),Z1764,Z1764⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,⟨Z3674,Z7428,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7523 u92 92),(R u1 Z12 1)⟩,⟨Z910,Z4975,Z910,Z910⟩,⟨Z1837,(R (R Z5785 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u99 Z2659 99),Z6759,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z291,Z4092,(R Z7756 u92 92),Z291⟩,⟨Z1115,Z5319,Z1115,Z1115⟩,⟨Z1966,(R Z6062 u92 92),Z1966,Z1966⟩,⟨(R u56 (R Z2901 u54 54) 56),Z6898,(R u56 (R Z2901 u54 54) 56),(R u56 (R Z2901 u54 54) 56)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4527 u48 48),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5466 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2173 108),(R Z6312 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z4832 u32 32) u76 76),Z689,Z689⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R (R Z5642 u32 32) u63 63) u127 127),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2427 u63 63),(R Z6538 u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3547,Z7259,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3809,(R Z7589 u92 92),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1002 84),Z5032,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1858 108),(R Z5833 u60 60),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2712 84),Z6791,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4227 u48 48),Z7806,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5362 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6124,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R Z6936 u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4659 u48 48),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R u99 Z2226 99),Z6384,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3415,(R Z7135 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R Z4855 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,(R (R Z5686 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u108 Z2498 108),Z6600,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3585,Z7314,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R Z7647 u92 92),(R u65 Z66 65)⟩,⟨Z1038,Z5227,Z1038,Z1038⟩,⟨Z1897,(R (R (R Z5871 u60 60) u63 63) u127 127),Z1897,Z1897⟩,⟨Z2770,(R Z6840 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5395 u60 60),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2058,Z6192,Z2058,Z2058⟩,⟨(R u121 Z3058 121),Z7001,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,(R Z4737 u76 76),Z606,Z606⟩,⟨(R (R Z1470 u30 30) u61 61),Z5534,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6440,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3451,(R Z7178 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R Z5718 u48 48),Z1750,Z1750⟩,⟨Z2556,Z6686,Z2556,Z2556⟩,⟨Z3633,Z7372,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7706,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1075,(R (R Z5276 u63 63) u127 127),Z1075,Z1075⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R (R Z2872 u120 120) u127 127),Z6875,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z452,(R Z4416 u60 60),Z452,Z452⟩,⟨(R u121 Z1276 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6254 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z7048,Z3318,Z3318⟩⟩,⟨⟨Z650,(R Z4791 u76 76),Z650,Z650⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5594 u32 32),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2377 126),Z6488,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z7215,Z3500,Z3500⟩⟩,⟨⟨Z882,(R Z4939 u32 32),Z882,Z882⟩,⟨(R u99 Z1796 99),(R (R (R Z5752 u60 60) u63 63) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2610,Z6732,Z2610,Z2610⟩,⟨Z3691,(R Z7448 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7533,(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z4992,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1845 99),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2669,Z6764,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4120 u63 63) u127 127),(R Z7761 u92 92),(R Z295 u72 72)⟩,⟨(R Z1124 u94 94),Z5330,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,Z6080,Z1972,Z1972⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6907 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z491,(R Z4547 u60 60),Z491,Z491⟩,⟨Z1346,(R Z5474 u48 48),Z1346,Z1346⟩,⟨Z2189,Z6332,Z2189,Z2189⟩,⟨Z3375,(R Z7108 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z699 u94 94),(R Z4838 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1680 u35 35),(R (R (R Z5649 u32 32) u63 63) u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2438,(R Z6550 u92 92),Z2438,Z2438⟩,⟨Z3564,Z7267,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7595 u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z1009 84),(R Z5049 u60 60),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 Z1862 108),(R (R (R Z5842 u48 48) u63 63) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6810,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4249 u63 63) u127 127),Z7835,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5371 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6136,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2964 121),Z6953,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z549,(R (R (R Z4672 u48 48) u63 63) u127 127),Z549,Z549⟩,⟨(R Z1390 u92 92),(R (R Z5502 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u99 Z2235 99),Z6398,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3424,Z7147,Z3424,Z3424⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4861 u48 48) u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1724,(R Z5696 u60 60),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7333 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3992 u76 76),Z7654,(R u65 Z70 65)⟩,⟨Z1047,(R Z5235 u32 32),Z1047,Z1047⟩,⟨Z1902,Z5968,Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R Z6846 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4348,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5404,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6202,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u108 Z3105 108),Z7014,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z618,(R Z4745 u76 76),Z618,Z618⟩,⟨Z1485,(R Z5544 u48 48),Z1485,Z1485⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6448,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3469,Z7183,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),(R Z4890 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R (R Z5731 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2582 u54 54) u58 58),Z6708,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3656,Z7386,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4063,Z7721,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5290 u60 60),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z6028,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6884,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z460,(R (R (R Z4467 u32 32) u63 63) u127 127),Z460,Z460⟩,⟨Z1282,(R Z5438 u32 32),Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R (R Z4798 u63 63) u76 76) u127 127),Z654,Z654⟩,⟨Z1581,(R Z5613 u32 32),Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z6500,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7228 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u84 Z891 84),Z4946,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1803 99),(R Z5761 u48 48),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2620,Z6740,Z2620,Z2620⟩,⟨Z3708,Z7455,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z7554,(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z5010 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R Z5810 u63 63) u127 127),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2695,Z6774,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z302 7),Z4207,(R Z7768 u92 92),(R u7 Z302 7)⟩,⟨Z1129,(R Z5342 u32 32),Z1129,Z1129⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z6914,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z503,(R Z4583 u60 60),Z503,Z503⟩,⟨Z1351,(R Z5481 u48 48),Z1351,Z1351⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6352,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3382,Z7120,Z3382,Z3382⟩⟩,⟨⟨(R Z704 u94 94),(R Z4843 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6566 u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3570,Z7282,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,Z7604,(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5206 u60 60),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1873,Z5853,Z1873,Z1873⟩,⟨Z2752,Z6823,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z336 7),Z4275,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5376,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6160,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z557,(R (R Z4692 u63 63) u127 127),Z557,Z557⟩,⟨Z1397,(R Z5513 u32 32),Z1397,Z1397⟩,⟨(R u108 Z2273 108),(R Z6410 u92 92),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3430,Z7158,Z3430,Z3430⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1735,(R (R Z5701 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2538 121),Z6662,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3606,(R Z7354 u92 92),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4011 u76 76),Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5258,Z1058,Z1058⟩,⟨Z1909,Z5984,Z1909,Z1909⟩,⟨(R Z2821 u120 120),Z6854,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4372 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7029,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z624,(R Z4773 u76 76),Z624,Z624⟩,⟨(R Z1496 u94 94),(R Z5559 u48 48),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6460,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3473,Z7194,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4896 u60 60) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨Z2590,Z6714,Z2590,Z2590⟩,⟨Z3665,Z7405,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4069 u32 32),(R Z7736 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5297 u48 48) u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1953,Z6036,Z1953,Z1953⟩,⟨(R u56 Z2885 56),Z6888,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z465,(R Z4487 u48 48),Z465,Z465⟩,⟨(R (R Z1310 u30 30) u58 58),Z5450,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6286,Z2136,Z2136⟩,⟨Z3326,(R Z7072 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5625 u32 32) u48 48),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2393 126),Z6514,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7248 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z899,Z4955,Z899,Z899⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5770 u48 48),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2645 99),Z6748,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3715,Z7476,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7502 u92 92),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z4969,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1830,(R Z5781 u60 60),Z1830,Z1830⟩,⟨(R u99 Z2655 99),Z6755,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z269,Z4087,(R Z7746 u92 92),Z269⟩,⟨Z1108,Z5315,Z1108,Z1108⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2896 56) 64),Z6893,(R u64 (R u56 Z2896 56) 64),(R u64 (R u56 Z2896 56) 64)⟩⟩,⟨⟨Z484,Z4519,Z484,Z484⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6304,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨Z683,(R (R Z4824 u60 60) u76 76),Z683,Z683⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5634 u32 32) u48 48),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2423 u48 48),Z6528,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,(R Z7255 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7582,(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z5020 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1854 99),(R (R Z5827 u63 63) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2706,Z6787,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z309 7),Z4219,Z7785,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5351 u32 32) u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4636,Z535,Z535⟩,⟨Z1379,(R Z5489 u48 48),Z1379,Z1379⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6368,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3390,(R Z7129 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R Z4850 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5679 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u108 Z2491 108),Z6584,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3581,Z7299,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7622,(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5221 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1893,(R (R (R Z5862 u60 60) u63 63) u127 127),Z1893,Z1893⟩,⟨Z2766,Z6834,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z341 7),Z4313,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,(R Z5388 u60 60),Z1177,Z1177⟩,⟨(R u56 Z2042 56),Z6180,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3046 121),(R Z6996 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z572 u44 44),(R (R Z4720 u63 63) u127 127),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1461,(R Z5525 u48 48),Z1461,Z1461⟩,⟨(R u108 Z2282 108),Z6428,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3446,Z7172,Z3446,Z3446⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4876 u48 48) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1744,Z5713,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6680,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4029 u76 76),(R Z7692 u92 92),(R Z165 u20 20)⟩,⟨Z1072,(R (R Z5267 u63 63) u127 127),Z1072,Z1072⟩,⟨Z1921,Z6000,Z1921,Z1921⟩,⟨(R Z2851 u63 63),Z6871,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5421,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6244,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),Z7044,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4785 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1564,(R (R Z5580 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨Z3493,Z7201,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1792 99),(R (R Z5746 u63 63) u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2605,Z6726,Z2605,Z2605⟩,⟨Z3675,Z7438,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7525 u92 92),(R u1 Z13 1)⟩,⟨Z915,(R Z4983 u32 32),Z915,Z915⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R (R Z5788 u60 60) u63 63) u127 127),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2661,Z6761,Z2661,Z2661⟩⟩,⟨⟨Z292,Z4100,(R Z7757 u92 92),Z292⟩,⟨Z1118,Z5321,Z1118,Z1118⟩,⟨Z1968,(R Z6064 u92 92),Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6899,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4532,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5468,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u108 Z2175 108),Z6316,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3359,Z7089,Z3359,Z3359⟩⟩,⟨⟨Z691,(R (R Z4833 u32 32) u76 76),Z691,Z691⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5643 u32 32),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2428,(R Z6540 u92 92),Z2428,Z2428⟩,⟨Z3548,Z7262,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7591 u92 92),Z35⟩,⟨(R u84 Z1003 84),(R (R Z5035 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1859 108),(R (R Z5834 u63 63) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2713 u120 120),Z6798,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4239,Z7809,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5363,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6128,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4667 u48 48) u60 60),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1387,Z5495,Z1387,Z1387⟩,⟨Z2228,Z6390,Z2228,Z2228⟩,⟨Z3417,(R Z7136 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4857 u60 60) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1717,(R (R Z5691 u48 48) u60 60),Z1717,Z1717⟩,⟨(R Z2504 u128 128),Z6606,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3586,(R Z7322 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u76 76),(R Z7649 u92 92),(R u65 Z67 65)⟩,⟨Z1041,Z5231,Z1041,Z1041⟩,⟨Z1898,Z5956,Z1898,Z1898⟩,⟨Z2771,(R Z6842 u92 92),Z2771,Z2771⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨(R u84 Z1209 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2061,(R Z6194 u92 92),Z2061,Z2061⟩,⟨(R u121 Z3059 121),Z7003,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4739 u76 76),Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5535 u48 48),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6442,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4885 u48 48) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5723 u60 60),Z1753,Z1753⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,⟨Z3635,Z7375,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,Z7707,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5283 u60 60),Z1076,Z1076⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R (R Z2873 u120 120) u127 127),Z6876,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z453,(R (R Z4420 u63 63) u127 127),Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5431 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6256 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u79 79),(R Z4793 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5597 u32 32) u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u126 Z2380 126),Z6492,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7217 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z885 u20 20),Z4940,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1797 99),Z5757,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2611,Z6733,Z2611,Z2611⟩,⟨Z3694,(R Z7450 u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z7540,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z5001 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5803,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u56 Z2672 56),(R Z6769 u92 92),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4196,(R Z7762 u92 92),(R Z296 u72 72)⟩,⟨(R Z1126 u94 94),Z5332,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,Z6084,Z1973,Z1973⟩,⟨(R u121 Z2949 121),Z6909,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4551 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z6340,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3376,Z7110,Z3376,Z3376⟩⟩,⟨⟨(R Z701 u94 94),(R Z4839 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2449 u79 79),(R Z6552 u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3566,Z7270,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R Z7596 u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z1012 84),(R (R Z5053 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1863,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1863,Z1863⟩,⟨(R (R Z2741 u54 54) u61 61),Z6812,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4251 u63 63) u127 127),Z7836,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6146,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6961 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z551,(R Z4687 u60 60),Z551,Z551⟩,⟨(R Z1391 u92 92),(R (R Z5505 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2269 108),Z6400,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3425,Z7149,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u48 48),(R Z4862 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1726,(R (R Z5697 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u76 76),Z7659,(R u65 Z71 65)⟩,⟨Z1048,(R Z5239 u32 32),Z1048,Z1048⟩,⟨Z1903,Z5972,Z1903,Z1903⟩,⟨(R u126 Z2815 126),(R Z6847 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4356,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5406 u60 60),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6210,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7022,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z620,(R Z4747 u76 76),Z620,Z620⟩,⟨Z1487,(R Z5549 u60 60),Z1487,Z1487⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨Z3470,Z7185,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4892 u60 60) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5734 u48 48),Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z6710,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,Z7387,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,Z7722,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5291 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R Z1948 u46 46) u54 54),Z6030,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),Z6885,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z461,Z4471,Z461,Z461⟩,⟨Z1288,(R (R Z5441 u32 32) u60 60),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4802 u76 76),Z657,Z657⟩,⟨Z1584,(R (R Z5615 u32 32) u60 60),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6504,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩,⟨⟨(R u84 Z892 84),(R Z4950 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1805 99),(R Z5766 u60 60),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2622,Z6742,Z2622,Z2622⟩,⟨Z3710,Z7462,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R Z7568 u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5013,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1850 99),(R (R Z5813 u63 63) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u84 Z2696 84),Z6777,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z304 7),Z4211,Z7770,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5343 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6918,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,(R (R Z4588 u63 63) u127 127),Z514,Z514⟩,⟨Z1358,Z5483,Z1358,Z1358⟩,⟨(R u108 Z2219 108),Z6356,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z4845 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5665 u48 48),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6568 u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3572,Z7285,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7606,(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R (R Z5207 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1876,(R Z5855 u60 60),Z1876,Z1876⟩,⟨Z2755,Z6827,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z337 7),Z4276,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5380 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6168,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6982 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z558,(R (R Z4707 u63 63) u127 127),Z558,Z558⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5517 u32 32),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 Z2274 108),(R Z6412 u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3433,Z7161,Z3433,Z3433⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4869 u48 48) u76 76),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1738,(R Z5703 u60 60),Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R Z7356 u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u76 76),Z7676,Z141⟩,⟨Z1060,Z5260,Z1060,Z1060⟩,⟨Z1911,Z5988,Z1911,Z1911⟩,⟨Z2825,Z6857,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5414 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6226,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z7037,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z625,(R Z4778 u76 76),Z625,Z625⟩,⟨(R Z1497 u94 94),Z5562,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6464,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,Z7196,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5739,Z1761,Z1761⟩,⟨Z2596,Z6715,Z2596,Z2596⟩,⟨Z3666,(R Z7413 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z247,Z4076,(R Z7739 u92 92),Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5302 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,⟨(R u64 (R u56 Z2886 56) 64),Z6889,(R u64 (R u56 Z2886 56) 64),(R u64 (R u56 Z2886 56) 64)⟩⟩,⟨⟨Z472,Z4491,Z472,Z472⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5452 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6288,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4816 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5628 u32 32),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2394 126),Z6516,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,(R Z7249 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z901 84),Z4956,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2646,Z6749,Z2646,Z2646⟩,⟨Z3716,Z7477,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41748 ok41748)
