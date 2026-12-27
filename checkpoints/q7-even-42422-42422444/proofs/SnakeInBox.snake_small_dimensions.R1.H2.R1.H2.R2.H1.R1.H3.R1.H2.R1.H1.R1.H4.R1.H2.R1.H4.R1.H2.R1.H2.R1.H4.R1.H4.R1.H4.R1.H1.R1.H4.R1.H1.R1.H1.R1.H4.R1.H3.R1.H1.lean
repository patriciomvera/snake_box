import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771236130844) (lf 7453367388276404027404) (lf 90117)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 8486457149184428113996) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 137999715860516) (lf 1859795) (lf 1859795))) (node (node (lf 9740205143287027277830) (lf 1008916276754251848) (lf 5903651740395191353366) (lf 9740205143287027277830)) (node (lf 1062952877763674276) (lf 94566456442924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232775721031) (lf 1080981566769725526) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 138001460822078) (lf 3260685) (lf 3260685))) (node (node (lf 1187977) (lf 131949449314315) (lf 891800693055733792) (lf 1187977)) (node (lf 12685107357) (lf 8456585268) (lf 12685107357) (lf 12685107357)) (node (lf 123710025162959) (lf 1130496974085505032) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391803) (lf 5903633718300100444168) (lf 3391803) (lf 3391803))) (node (node (lf 102814874558611) (lf 117653784674328) (lf 8781560015069509140550) (lf 102814874558611)) (node (lf 98531217821735768226848774) (lf 954865381624414266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 137998642249748) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 999873890375893000) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597573) (lf 94567328989228) (lf 7010438369321756573716) (lf 1597573)) (node (lf 30239724199971) (lf 1026906485001322524) (lf 30239724199971) (lf 30239724199971)) (node (lf 15101190349) (lf 8855473095452583051340) (lf 15101190349) (lf 15101190349)) (node (lf 16577781975) (lf 134701315194918) (lf 16577781975) (lf 16577781975))) (node (node (lf 80999653353768227677749252) (lf 963886877818667092) (lf 765694403246637078) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 94566456688684) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 8456585306) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 134703462678598) (lf 3326231) (lf 3326231))) (node (node (lf 7748434236364146507923) (lf 1008892084880637976) (lf 90165859450916) (lf 7748434236364146507923)) (node (lf 1597507) (lf 109959619084342) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 137997836943368) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7305604282303086018568) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638235) (lf 1080987063388209176) (lf 103914654638235) (lf 103914654638235)) (node (lf 48933166964745) (lf 1008908579568877626) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 134700241453078) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 666609717644263436) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 7113965579) (lf 7231844334202947633172) (lf 4630585349)) (node (lf 32438747504683) (lf 94564040228908) (lf 32438747504683) (lf 32438747504683)) (node (lf 1008919579920498832) (lf 8412724220483030745172) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523735103) (lf 138000118513706) (lf 8523735103) (lf 8523735103))) (node (node (lf 139275) (lf 9329000538) (lf 1071939182069088278) (lf 139275)) (node (lf 3557187603) (lf 1035937872303685684) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 123153759010912) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 138003608223832) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 123151745187864) (lf 8781559997477323096102) (lf 1237015)) (node (lf 55530505183301) (lf 126450683035702) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260004) (lf 1103489670241091596) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 8191093033839028895752) (lf 3490133) (lf 3490133))) (node (node (lf 8117414157133615890572) (lf 8456699928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829040083011) (lf 7896161336625625464904) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192058031) (lf 137999044771866) (lf 132507192058031) (lf 132507192058031)) (node (lf 102263909990424) (lf 693631314334793740) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 13221798021) (lf 963872583899070522) (lf 765693306419363860) (lf 13221798021)) (node (lf 1417261) (lf 918828890037256236) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 116556689244244) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 134705073340464) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 125353654681700) (lf 84668301312026) (lf 1695883)) (node (lf 34638576050203) (lf 117655797940276) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 131949449314410) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 7231754255613330292744) (lf 3522861) (lf 3522861))) (node (node (lf 18143619751945) (lf 1008916274136809496) (lf 107758045659184) (lf 18143619751945)) (node (lf 125908377247941) (lf 1080990361923141686) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1130494775867523092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 74772696662024) (lf 3514795) (lf 3514795))) (node (node (lf 10625473221738958618640) (lf 85769960472604) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 182524098199564) (lf 1008916276150272072) (lf 182524098199564) (lf 182524098199564)) (node (lf 811091) (lf 137999447425056) (lf 811091) (lf 811091)) (node (lf 131950455947288) (lf 7305676342096147333132) (lf 131950455947288) (lf 131950455947288))))) (node (node (node (node (lf 286727) (lf 837764092583575559) (lf 891789697939456012) (lf 286727)) (node (lf 1351717) (lf 954848891365916700) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 963882478497087564) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1103512761596231716) (lf 2007269) (lf 2007269))) (node (node (lf 106507) (lf 109959619084295) (lf 693636812966674454) (lf 106507)) (node (lf 1433647) (lf 1008900882987483180) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 123153356161114) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 1103492972534120516) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 131950724497520) (lf 87967910264864) (lf 1812111379)) (node (lf 1564735) (lf 900822184887795766) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 1130507969201946632) (lf 14967029966) (lf 14967029966)) (node (lf 3522875) (lf 7010438362724686807048) (lf 3522875) (lf 3522875))) (node (node (lf 102264984453258) (lf 117654858416152) (lf 999907975907491910) (lf 102264984453258)) (node (lf 127008023060679) (lf 954865384040333370) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 1130491477466808342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342703) (lf 5682263784414951669772) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 94566456066055) (lf 675621314945531924) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1035913684658733084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16175079631) (lf 112158642618444) (lf 16175079631) (lf 16175079631)) (node (lf 2056429) (lf 137999850209318) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 1080980468130512980) (lf 891795194289455126) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 7113982004) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 134703462809670) (lf 3195163) (lf 3195163))) (node (node (lf 46732801155093) (lf 1080949679992307736) (lf 891802893152731172) (lf 46732801155093)) (node (lf 5033746499) (lf 112158642372662) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 8781343808202534502408) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230797) (lf 1080989262411497496) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 1035930175990972474) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 134700241584150) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359103) (lf 6272568601973985820684) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 9329115188) (lf 8191075026037589147668) (lf 2483200005)) (node (lf 58827831894059) (lf 94566053494828) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069563076752) (lf 1008922873220038740) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1040505) (lf 1103512761998884906) (lf 1040505) (lf 1040505))) (node (node (lf 647185) (lf 9329115226) (lf 7453205266386399789082) (lf 647185)) (node (lf 102266595197074) (lf 1035940071326974004) (lf 102266595197074) (lf 102266595197074)) (node (lf 103971162662587912732344344) (lf 1035953267077333092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260711) (lf 138004682096728) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546404981246148614) (lf 8456142872) (lf 909820588183650346) (lf 84023517546404981246148614)) (node (lf 55530505150469) (lf 8456454198) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 1103492968776024076) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 747672308155727880) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 774704904928591900) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 954873080219074632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436039342) (lf 1130534358689366042) (lf 131957436039342) (lf 131957436039342)) (node (lf 112159514787864) (lf 7453205258689818394636) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 319495) (lf 1008908580441292858) (lf 7305793440084505690132) (lf 319495)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1008923971389489238) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 134706147213360) (lf 3350935) (lf 3350935))) (node (node (lf 927837190414745734) (lf 126453166309478) (lf 882790195266093082) (lf 927837190414745734)) (node (lf 1414162721943142426) (lf 1035951066443415604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1103458883646619656) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 630578721601978376) (lf 3260721) (lf 3260721))) (node (node (lf 10330573015638421454868) (lf 1080973869248479256) (lf 6980042800) (lf 10330573015638421454868)) (node (lf 7822338331541218279556) (lf 8053932086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 1103486372243030036) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457381) (lf 7305793433487435923464) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164750401552) (lf 837755298638151708) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15906480331) (lf 1026930674659786824) (lf 15906480331) (lf 15906480331)) (node (lf 2023669) (lf 1130534359092019232) (lf 2023669) (lf 2023669)) (node (lf 774704907143184412) (lf 765688909446594572) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286739) (lf 963864887317676076) (lf 909804097522712588) (lf 286739)) (node (lf 11611185315) (lf 85769960767516) (lf 11611185315) (lf 11611185315)) (node (lf 1958095) (lf 112158642487372) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 137999849750566) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 112157300195339) (lf 7453205264187376533526) (lf 1155211)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 125352379449434) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 1103503967650562116) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 774704900767711256) (lf 765702099828031524) (lf 10403094675)) (node (lf 11732412989545260630046) (lf 102261695397942) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321437) (lf 1130512367248523272) (lf 15101321437) (lf 15101321437)) (node (lf 3277119) (lf 8191029983444245594120) (lf 3277119) (lf 3277119))) (node (node (lf 15944730714125) (lf 123151745499160) (lf 1071967769371410506) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 1008908577555562554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098570) (lf 1130496975025029142) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 6272559594774731063308) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 102263909990452) (lf 693635709696950292) (lf 1335443)) (node (lf 1035923583015338118) (lf 1080949680932519964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079629) (lf 8265105231896812109908) (lf 16175079629) (lf 16175079629)) (node (lf 2007261) (lf 138000118186026) (lf 2007261) (lf 2007261))) (node (node (lf 95118293049477) (lf 1008923973335646294) (lf 7305793441184017317910) (lf 95118293049477)) (node (lf 1369155862660497452) (lf 954865381221548084) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106505241) (lf 1035951066711900256) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 134703731114058) (lf 3490077) (lf 3490077))) (node (node (lf 83418980732527781374738436) (lf 954857684640038936) (lf 765703199339659302) (lf 83418980732527781374738436)) (node (lf 14161584323) (lf 116555346772022) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1103472078054785036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 720650713075810312) (lf 3440973) (lf 3440973))) (node (node (lf 121506840682637) (lf 1080990361923141656) (lf 121506840682637) (lf 121506840682637)) (node (lf 110514274869385) (lf 102262635315258) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574799) (lf 1130493676758532122) (lf 69826572574799) (lf 69826572574799)) (node (lf 85770966892568) (lf 5903651734897633214476) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 10000343173) (lf 9328869430) (lf 7453223277486374420500) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 8486340038001930223660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1026937271729553492) (lf 6107619411) (lf 6107619411)) (node (lf 991329) (lf 134703328297008) (lf 991329) (lf 991329))) (node (node (lf 647199) (lf 123153356161035) (lf 7305649328194964455450) (lf 647199)) (node (lf 1387137825643986964) (lf 963886874261880884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 1080989263351119972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 134706147213416) (lf 3195179) (lf 3195179))) (node (node (lf 117657878806662) (lf 954865381221548056) (lf 7453340383171314171946) (lf 117657878806662)) (node (lf 125907571876035) (lf 123153356161078) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 134699570495500) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 8781397851398063046664) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 927853687049044106) (lf 963880279473832008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856913457) (lf 137999447097376) (lf 62129856913457) (lf 62129856913457)) (node (lf 9328869400) (lf 738667310608580620) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 1368199) (lf 1080966174479351866) (lf 7453376399873705295892) (lf 1368199)) (node (lf 1351106279510409228) (lf 8412679162496524402732) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 1103490773108179006) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 131950724382826) (lf 909811793030365210) (lf 3288473613)) (node (lf 105015911276699) (lf 1080989262411497524) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 1103464381204840456) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 666607514862911496) (lf 3424565) (lf 3424565))) (node (node (lf 32437673631771) (lf 112158642372632) (lf 104460584681534) (lf 32437673631771)) (node (lf 8412670172896167501956) (lf 8456699958) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 1130512368053829652) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 882780300735184904) (lf 3228009) (lf 3228009))) (node (node (lf 123156108116112) (lf 7527172387765978988572) (lf 123156108116112) (lf 123156108116112)) (node (lf 14832738501) (lf 1035937873914544200) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 134701180649508) (lf 2007219) (lf 2007219)) (node (lf 954848891969896476) (lf 76971719917580) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 5682272796012252938260) (lf 1106053)) (node (lf 15369347237) (lf 1008892086491807772) (lf 15369347237) (lf 15369347237)) (node (lf 14966972615) (lf 8486529206778466173004) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 1130511269750145062) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 112158239719431) (lf 738672805482364950) (lf 1155085)) (node (lf 4228243495) (lf 94566053920812) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951382) (lf 126451891093594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 1103512763743715396) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 900805692213133336) (lf 765702102512386084) (lf 12013723795)) (node (lf 1564861) (lf 109957203165238) (lf 1564861) (lf 1564861)) (node (lf 1859683) (lf 137997836812296) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 6051225685288554807304) (lf 3195205) (lf 3195205))) (node (node (lf 1279038238836817932) (lf 8456454168) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964805) (lf 102263037837370) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 1103489670912180246) (lf 16175177957) (lf 16175177957)) (node (lf 3375481) (lf 7305577262904345001996) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 116557561364532) (lf 6125039689778361270292) (lf 1089541)) (node (lf 1351817) (lf 1080958476085526572) (lf 1351817) (lf 1351817)) (node (lf 15101141137) (lf 963886876543598676) (lf 15101141137) (lf 15101141137)) (node (lf 1810621) (lf 1130511270018580522) (lf 1810621) (lf 1810621))) (node (node (lf 7526974222789667537028) (lf 117657073287254) (lf 909809594007109654) (lf 7526974222789667537028)) (node (lf 1466419) (lf 102262634922036) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 123153356243040) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 138002266128458) (lf 3244321) (lf 3244321))) (node (node (lf 116558702747794) (lf 94566456066072) (lf 7453376409769309945894) (lf 116558702747794)) (node (lf 14161633475) (lf 1026938369496236086) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 1130496974353940492) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375445) (lf 738665108900970504) (lf 3375445) (lf 3375445))) (node (node (lf 8117288054694580748428) (lf 8053932056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 102263038083130) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 1130507970409906202) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9060122648) (lf 693631311650439180) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 11074117765) (lf 131950724382774) (lf 765693303735009300) (lf 11074117765)) (node (lf 783720904639398026) (lf 7822320301741961707564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 116556286476372) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 134703730999344) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 125351439925259) (lf 7010528444612839030810) (lf 1187975)) (node (lf 11437512784544503578662) (lf 116556688949300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 126452293779558) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375405) (lf 5903588682303826657288) (lf 3375405) (lf 3375405))) (node (node (lf 48929945346069) (lf 102262634922008) (lf 909820589123387434) (lf 48929945346069)) (node (lf 125907840344261) (lf 1080989262411497526) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 1130485979774369812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 765686709349597192) (lf 3490139) (lf 3490139))) (node (node (lf 18144022470681) (lf 900805692213346332) (lf 18144022470681) (lf 18144022470681)) (node (lf 113263322349706) (lf 109959619231816) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175186156) (lf 1103490771094913056) (lf 16175186156) (lf 16175186156)) (node (lf 125353654517784) (lf 7453232280287582666764) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 9739988966106397196292) (lf 102263910547514) (lf 8191264177221939052564) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 1026915279752085548) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 8855473100950141190230) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326217) (lf 138001460691006) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 9060728938) (lf 747685506053357600) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 1080990361923141684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1130491476527284232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 666607517547266056) (lf 3359031) (lf 3359031))) (node (node (lf 85231410240267290920763402) (lf 1035944469373550616) (lf 999906875724726340) (lf 85231410240267290920763402)) (node (lf 56630687899719) (lf 918836584605384762) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 137998642118676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391851) (lf 891787499989942280) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 900805695837372444) (lf 2886000675) (lf 2886000675)) (node (lf 15906480269) (lf 1080973870188331080) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 1103490771363348516) (lf 2023603) (lf 2023603)) (node (lf 85771235967004) (lf 855760900920426508) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 155653) (lf 94561490010123) (lf 882782498684698636) (lf 155653)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 954875279242330188) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 13490069641) (lf 1035937874518523976) (lf 6272586621870053474326) (lf 13490069641)) (node (lf 1062944631225090188) (lf 8486511174787770613804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 117656200872022) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 131950724448368) (lf 891800694129475616) (lf 1319057)) (node (lf 1548461) (lf 131949449314356) (lf 1548461) (lf 1548461)) (node (lf 15034212566) (lf 134699301601288) (lf 15034212566) (lf 15034212566)) (node (lf 3440955) (lf 6051207670890045292552) (lf 3440955) (lf 3440955))) (node (node (lf 85772310036618) (lf 1008923970718318616) (lf 999907975236354118) (lf 85772310036618)) (node (lf 98531217821735768159698950) (lf 8265096210403906191418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1103512760522489876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244399) (lf 74773770731528) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138823) (lf 1080958476085461003) (lf 7305586274501646270484) (lf 1138823)) (node (lf 10846928735012479320070) (lf 1026906485403975708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174932173) (lf 1035940072535146572) (lf 16174932173) (lf 16174932173)) (node (lf 8121032793) (lf 137999850078246) (lf 8121032793) (lf 8121032793))) (node (node (lf 81000833945388945089052676) (lf 116557292978260) (lf 7453250300183650320406) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 109955995058228) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 131949449314394) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 138001997561926) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 1026906483658555416) (lf 90166933192740) (lf 1220629)) (node (lf 4765294659) (lf 954875276826345526) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103512759717183496) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7453178234893030866952) (lf 3293511) (lf 3293511))) (node (node (lf 121506840682651) (lf 123153356161048) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729259986953) (lf 1026922976736215098) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 137998776336406) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 131948911951883) (lf 7305631310497920057364) (lf 1409392645)) (node (lf 58827026571307) (lf 1026915279751790636) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080977173958426768) (lf 8486511196778003169364) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523604031) (lf 1130525563669954602) (lf 8523604031) (lf 8523604031))) (node (node (lf 139271) (lf 131948912263179) (lf 6272613645666841002010) (lf 139271)) (node (lf 3959873587) (lf 1080973869248479284) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 1035953265735155812) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 16442523736) (lf 3162407) (lf 3162407))) (node (node (lf 47832447000599) (lf 125351036878872) (lf 91266445148198) (lf 47832447000599)) (node (lf 55531042054213) (lf 7114276918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 1130511268005314572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 738665112659066888) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 7379472334386467536924) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 1130525562596212762) (lf 131957436235982) (lf 131957436235982)) (node (lf 109960223064088) (lf 6272613637970259607564) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1105927) (lf 963872584167505978) (lf 855765297221992468) (lf 1105927)) (node (lf 26941055131685) (lf 918828890439909420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1026938369496268886) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 138003608223792) (lf 3285391) (lf 3285391))) (node (node (lf 1433735) (lf 125352782102539) (lf 7305766421785276301338) (lf 1433735)) (node (lf 32439015923739) (lf 131948912263220) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 131949851967594) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 7305541231908302716936) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233365) (lf 1026930672914726936) (lf 108857557303344) (lf 48930482233365)) (node (lf 117111747289221) (lf 126451891093558) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 1130496974890811412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375461) (lf 74773770403848) (lf 3375461) (lf 3375461))) (node (node (lf 87046200935750735069642768) (lf 85770363125788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495237412451287052) (lf 8486529204579442917448) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 1130525562998865952) (lf 811059) (lf 811059)) (node (lf 8053260295) (lf 7453250294686092181516) (lf 8053260295) (lf 8053260295))))) (node (node (node (node (lf 155659) (lf 837764098019508268) (lf 891789699013197836) (lf 155659)) (node (lf 55528894341157) (lf 963856088204754972) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695947) (lf 963882478899740748) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 1130534359360454692) (lf 2007253) (lf 2007253))) (node (node (lf 221195) (lf 109960223506504) (lf 6051252714582900473878) (lf 221195)) (node (lf 3288719403) (lf 1026915281094344748) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 123153758814298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 1130514570298343492) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 9060728952) (lf 999887085186564128) (lf 1812127763)) (node (lf 34638576148527) (lf 102260621656118) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 7305586267904576503816) (lf 3162431) (lf 3162431))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 999910174259609674) (lf 1286173)) (node (lf 127008023044291) (lf 8265105217603160948794) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196226605860044872) (lf 1130493676490096662) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3482023) (lf 5903624713299868942348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 94566456066059) (lf 5903651739295679725588) (lf 1204363)) (node (lf 11745419427) (lf 85769960898588) (lf 11745419427) (lf 11745419427)) (node (lf 15101173961) (lf 1080976068808933452) (lf 15101173961) (lf 15101173961)) (node (lf 2056413) (lf 1103512761730449446) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 116556286296075) (lf 82469278056470) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 8053506100) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 138001997692998) (lf 3277083) (lf 3277083))) (node (node (lf 29139004465157) (lf 85769960259608) (lf 909817290588504100) (lf 29139004465157)) (node (lf 6644392003) (lf 963886874261880886) (lf 6644392003) (lf 6644392003)) (node (lf 1035953273856082082) (lf 1130485979237498892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 6051252706886319079432) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 125352379449368) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745161) (lf 8855473085556978401338) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574827) (lf 137998776467478) (lf 69826572574827) (lf 69826572574827)) (node (lf 3383707) (lf 675616913140924428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 8456142859) (lf 720657311219318804) (lf 4630683653)) (node (lf 58827831861283) (lf 94566456148012) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 8486529211176512684116) (lf 1728595) (lf 1728595)) (node (lf 1040497) (lf 1130534359763107882) (lf 1040497) (lf 1040497))) (node (node (lf 253963) (lf 9329164378) (lf 720660609754202138) (lf 253963)) (node (lf 169328347856932) (lf 1080976068271767604) (lf 169328347856932) (lf 169328347856932)) (node (lf 103972048137830297584173080) (lf 125352379498596) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3309863) (lf 134705073422430) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279848181766) (lf 109955995058200) (lf 93464394334250) (lf 84023517546408279848181766)) (node (lf 97926090784102505085681668) (lf 1035951066443415606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 1130514566540247052) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 7305658325498614562824) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 8855211860285916020764) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 954873080621727816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 1130494776672829472) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 116557292929048) (lf 720652912099065868) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 581639) (lf 102263641948218) (lf 882786896731209748) (lf 581639)) (node (lf 1351106279510458404) (lf 954857687056285740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531272257522515988) (lf 8855446079352376918102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3449251) (lf 138004682096688) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 126452293746699) (lf 7453376403172240179226) (lf 1187857)) (node (lf 105016045559979) (lf 123153356161076) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 5534689829625983565832) (lf 3309873) (lf 3309873))) (node (node (lf 10330573011789929414664) (lf 109959216431128) (lf 891817185730150462) (lf 10330573011789929414664)) (node (lf 8412634141899923931268) (lf 8456585270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 1130507970007253012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506533) (lf 7453367386077380771848) (lf 3506533) (lf 3506533))) (node (node (lf 10805813393) (lf 8486340029205837201436) (lf 10805813393) (lf 10805813393)) (node (lf 13758980237) (lf 1035937872572366920) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 1130494776941264932) (lf 2056437) (lf 2056437)) (node (lf 85770967089180) (lf 8781415867995595816972) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 548883) (lf 963864887586111532) (lf 8781559983183671934988) (lf 548883)) (node (lf 15369281699) (lf 85770363420700) (lf 15369281699) (lf 15369281699)) (node (lf 13893198023) (lf 8855446073854818779212) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1103486373450989606) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 112159515033676) (lf 720658409657204758) (lf 1269899)) (node (lf 3154468903) (lf 1035922480349102124) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 125352782102618) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 1130525565414785092) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 85765396856856) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 11732696719070832476190) (lf 102262634922038) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321377) (lf 1103492968507588616) (lf 15101321377) (lf 15101321377)) (node (lf 3309887) (lf 675614717875765256) (lf 3309887) (lf 3309887))) (node (node (lf 18143888187405) (lf 126450683035672) (lf 122052770775128) (lf 18143888187405)) (node (lf 8486466157489772093574) (lf 1035930175722438714) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098538) (lf 134700241125398) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 666609713886167052) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 112155286732811) (lf 7305604288900155785236) (lf 1597587)) (node (lf 1368229) (lf 85770363666460) (lf 1368229) (lf 1368229)) (node (lf 15101173905) (lf 8412679184486756958292) (lf 15101173905) (lf 15101173905)) (node (lf 2007229) (lf 1103486373719425066) (lf 2007229) (lf 2007229))) (node (node (lf 112710479093893) (lf 1008923973604081750) (lf 891795195497594902) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 102260621656116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 8855473106447699329120) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522845) (lf 138002265997386) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670547) (lf 963864884028997656) (lf 7010528451209908797478) (lf 117108525670547)) (node (lf 15235326147) (lf 116556286296118) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 1130493675819008012) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457357) (lf 720650714149552136) (lf 3457357) (lf 3457357))) (node (node (lf 103914386137229) (lf 126451891093528) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512009) (lf 102263037968442) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 1130494776270176282) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235328024) (lf 6051225687487578062860) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 11074084997) (lf 123154631229494) (lf 738671709728833556) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 837764095804915756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 1035944469642133588) (lf 5839151171) (lf 5839151171)) (node (lf 925793) (lf 138001863180336) (lf 925793) (lf 925793))) (node (node (lf 647215) (lf 123154631426144) (lf 6272640667264605274138) (lf 647215)) (node (lf 169328347742228) (lf 1008922871206674484) (lf 169328347742228) (lf 169328347742228)) (node (lf 50033349713947) (lf 125352782266468) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 138004682096744) (lf 3244331) (lf 3244331))) (node (node (lf 14362534022) (lf 963872580610506776) (lf 855777393594843178) (lf 14362534022)) (node (lf 117111747289283) (lf 123153758814262) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 137998105378828) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 765686706665242632) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 1035913683047710748) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 963880279876485192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584210993) (lf 1103486373048336416) (lf 7584210993) (lf 7584210993)) (node (lf 123154362794008) (lf 738667311682322444) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1630343) (lf 102262634921995) (lf 891794095985967124) (lf 1630343)) (node (lf 103915460059301) (lf 963864885371519020) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 8855464093750886432854) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 1130512370872401982) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 9060679786) (lf 8781559990880253329434) (lf 2214731785)) (node (lf 105015911211163) (lf 125352379449396) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 1130485978969063432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 7231790284410349322248) (lf 3473717) (lf 3473717))) (node (node (lf 32437539397651) (lf 963886874261880856) (lf 1071961172301512766) (lf 32437539397651)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1103492969312894996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 7453376393276635529224) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 900805693421453340) (lf 1335331) (lf 1335331)) (node (lf 15906480325) (lf 109959216709704) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 137999715532836) (lf 2056439) (lf 2056439)) (node (lf 954848892238331932) (lf 76972793659404) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1138821) (lf 1035922481355735084) (lf 5903633724897170210836) (lf 1138821)) (node (lf 15369281669) (lf 1008892086894460956) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 8855464088253328293964) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 1103490771497566246) (lf 7986798679) (lf 7986798679))) (node (node (lf 42333143965709) (lf 112158239719435) (lf 7305649325995941199894) (lf 42333143965709)) (node (lf 7449468967) (lf 94566456573996) (lf 7449468967) (lf 7449468967)) (node (lf 1108003719927611542) (lf 126452293746778) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 1130534361507938372) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 954848888546885656) (lf 765702103586127908) (lf 14161207443)) (node (lf 1564833) (lf 1008916274136809526) (lf 1564833) (lf 1564833)) (node (lf 6913040483) (lf 1103503963624030216) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 6272586614173472079880) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305586188) (lf 1026943867054456856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259987013) (lf 8486511182484352008250) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177933) (lf 1103490770423824406) (lf 16175177933) (lf 16175177933)) (node (lf 3408249) (lf 7453151215494289850380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 6040223755) (lf 6272613642368306118676) (lf 872488965)) (node (lf 11141415048) (lf 94566053478444) (lf 11141415048) (lf 11141415048)) (node (lf 16174882961) (lf 963886876946251860) (lf 16174882961) (lf 16174882961)) (node (lf 1126034063100707004) (lf 1130512369530224682) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 7527046280383705464964) (lf 123154631229530) (lf 909809595080851478) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 102263037575220) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 123153758896224) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 1103512764146368586) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 109955995041816) (lf 891803991590617126) (lf 116558232961156)) (node (lf 15235375299) (lf 117655797940278) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 134699570036748) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7305649318299359805448) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615939732) (lf 8456585240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081294923) (lf 8486421118188385828936) (lf 50033081294923) (lf 50033081294923)) (node (lf 110621361578709332299202606) (lf 1130511268944838682) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 9328558104) (lf 7010456379322219577356) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 13221601413) (lf 9329115190) (lf 7010528441314304147476) (lf 13221601413)) (node (lf 837765199746654346) (lf 8486403088396713525292) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 116556689129556) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 138002265882672) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 7305676349792728727578) (lf 1433745)) (node (lf 11437512784544503578646) (lf 117653784674356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1080990362460094566) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440941) (lf 6051162634893771505672) (lf 3440941) (lf 3440941))) (node (node (lf 18143619768329) (lf 102263037575192) (lf 8191264189316566958122) (lf 18143619768329)) (node (lf 125908377215173) (lf 125352379449398) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1130488178797658132) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 765686710423339016) (lf 3244383) (lf 3244383))) (node (node (lf 53328528793629) (lf 954848888547098652) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679437) (lf 8412724213885960978504) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1130512368859136032) (lf 974947) (lf 974947)) (node (lf 126452897726488) (lf 747674509863337996) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 79791760533807327459983364) (lf 954873081225707592) (lf 999880487445659668) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 1035922479141044268) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 1035945570093285462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 1103503967247908926) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 9329164394) (lf 7453250305681208459296) (lf 10805715085)) (node (lf 9224218816401005428890) (lf 126451891093556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 1103472077786349576) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408183) (lf 8191020976244990836744) (lf 3408183) (lf 3408183))) (node (node (lf 85232590831888008332066826) (lf 1080980466318344216) (lf 107759119564868) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 8486421110491804434490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1103503964429336596) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 8781541966586139164680) (lf 3441003) (lf 3441003))) (node (node (lf 11208532131) (lf 918820093944234012) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 109959619477576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1103492970386636836) (lf 2056419) (lf 2056419)) (node (lf 85769960259591) (lf 8191210129628363997196) (lf 85769960259591) (lf 85769960259591)))))) (node (node (node (node (node (lf 286725) (lf 94567328546860) (lf 8191237151226128269324) (lf 286725)) (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 954875279644983372) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 134701181108260) (lf 1728691) (lf 1728691))) (node (node (lf 900799099506311300) (lf 109960223457352) (lf 7305604289999667413014) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 8855446056262632734764) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 1026943867054456922) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 131950456062064) (lf 909815091565248544) (lf 1204243)) (node (lf 1548445) (lf 131949851967540) (lf 1548445) (lf 1548445)) (node (lf 15034212558) (lf 137997836484616) (lf 15034212558) (lf 15034212558)) (node (lf 3473723) (lf 6272568599774962565128) (lf 3473723) (lf 3473723))) (node (node (lf 102265051635850) (lf 1026938369496236056) (lf 108858631192646) (lf 102265051635850)) (node (lf 118210990497987) (lf 8486457139288823463994) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196226605860044900) (lf 1130534358286712852) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 999873891047030792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 94566053412875) (lf 7453160227091591118868) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8855473069064303984668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101190345) (lf 1035940072937799756) (lf 15101190345) (lf 15101190345)) (node (lf 1693419988264484952) (lf 1130525563401519142) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 81000834017446539126980612) (lf 1008922874092453972) (lf 765694405930991638) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 116553870131252) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 131949851967578) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 1103503967784779846) (lf 3490073) (lf 3490073))) (node (node (lf 29139004497941) (lf 1035913683047514136) (lf 7453376408669798318116) (lf 29139004497941)) (node (lf 5033730115) (lf 1035940071326974006) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130534357481406472) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 693629115311538184) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 123153758814232) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745221) (lf 1026922977675739194) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080994217999302828) (lf 1103503964563554326) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3219847) (lf 5682272791614206427148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 131950724382772) (lf 7453205263087864905748) (lf 2483134469)) (node (lf 58826892337187) (lf 1035922479140749356) (lf 58826892337187) (lf 58826892337187)) (node (lf 1080987069697327248) (lf 8855446078252865290324) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826438225983) (lf 134701583761450) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 253969) (lf 9060679770) (lf 720660605996105754) (lf 253969)) (node (lf 12550824099) (lf 109959216431156) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 8855473108646722584676) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 16845176920) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 131948911951896) (lf 855777391849898026) (lf 84022336846697872777953286)) (node (lf 55530236715013) (lf 131948912263222) (lf 55530236715013) (lf 55530236715013)) (node (lf 9003074083391570215076) (lf 1103490769752735756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 8781388844198808289288) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 774704903854850076) (lf 2214846487) (lf 2214846487)) (node (lf 58829979639883) (lf 8412670170690432434248) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235950) (lf 134700510019610) (lf 131957436235950) (lf 131957436235950)) (node (lf 109960491499544) (lf 7010483400919983849484) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 73735) (lf 102263641817146) (lf 909808493555744788) (lf 73735)) (node (lf 26941055131661) (lf 7896161321232462676012) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 117655797973078) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 16442523696) (lf 3293443) (lf 3293443))) (node (node (lf 1695879) (lf 1080990361923141643) (lf 855768597501820954) (lf 1695879)) (node (lf 1414164371814629418) (lf 8053801012) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 8456700010) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 7453115184498247565320) (lf 3211569) (lf 3211569))) (node (node (lf 48929945329673) (lf 1035937872303685656) (lf 108858631045168) (lf 48929945329673)) (node (lf 125908377182341) (lf 126452293746742) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 134700106907668) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391845) (lf 7305766411889671651336) (lf 3391845) (lf 3391845))) (node (node (lf 10625756950164884652048) (lf 7379535384781250838556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 182524098150412) (lf 8855464086054305038408) (lf 182524098150412) (lf 182524098150412)) (node (lf 679987) (lf 134700912672800) (lf 679987) (lf 679987)) (node (lf 9060679704) (lf 765688908372852748) (lf 9060679704) (lf 9060679704))))) (node (node (node (node (lf 286731) (lf 918828887084204043) (lf 909804096448970764) (lf 286731)) (node (lf 10773132750418740527108) (lf 963856090218020892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695943) (lf 1035940071327088716) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 1130496976098770982) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 1008918476045942860) (lf 6272613643467817746454) (lf 352267)) (node (lf 3288719399) (lf 1026915281496997932) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 1035953265466703962) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293455) (lf 134703328460868) (lf 3293455) (lf 3293455))) (node (node (lf 5570256915) (lf 8456699915) (lf 1071944679627227168) (lf 5570256915)) (node (lf 34638576148511) (lf 1008908577555300406) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 1130511267736879112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211583) (lf 7453160220494521352200) (lf 3211583) (lf 3211583))) (node (node (lf 18143888236565) (lf 117655797940248) (lf 111057654448202) (lf 18143888236565)) (node (lf 127008023109831) (lf 963872582892437562) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 1103473178237517846) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359091) (lf 6051198665889813790732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 94567329153068) (lf 6125012668180596998164) (lf 1335435)) (node (lf 15503515811) (lf 85770363551772) (lf 15503515811) (lf 15503515811)) (node (lf 16174915785) (lf 1080976069211586636) (lf 16174915785) (lf 16174915785)) (node (lf 2056381) (lf 1130534359494672422) (lf 2056381) (lf 2056381))) (node (node (lf 95118293082253) (lf 116557561659476) (lf 7305766419586253045782) (lf 95118293082253)) (node (lf 62125695672337) (lf 8456159284) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 1026943868396666976) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440925) (lf 1103512763877933126) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 85770362912792) (lf 8191264186018032074788) (lf 46732801187861)) (node (lf 13356277955) (lf 116554273030198) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1130488178260787212) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 720650710391455752) (lf 3375437) (lf 3375437))) (node (node (lf 103914654638229) (lf 125352782102552) (lf 103914654638229) (lf 103914654638229)) (node (lf 12101532535098123534404) (lf 1035930176930496570) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856929871) (lf 1130534358420930582) (lf 62129856929871) (lf 62129856929871)) (node (lf 3277185) (lf 7305586270103599759372) (lf 3277185) (lf 3277185)))) (node (node (node (lf 4630814725) (lf 9329164340) (lf 6272631656766815633428) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7896044227642150830124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 8855464092651374805076) (lf 5839167571) (lf 5839167571)) (node (lf 1040481) (lf 134702925594672) (lf 1040481) (lf 1040481))) (node (node (lf 385035) (lf 123154631311456) (lf 6272631660065350516762) (lf 385035)) (node (lf 169328347856916) (lf 112158239719476) (lf 169328347856916) (lf 169328347856916)) (node (lf 103972048137830297449857048) (lf 125352782151780) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326247) (lf 138003608305758) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279781031942) (lf 8053506072) (lf 93465468076074) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 123152416636982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 134699570364428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227993) (lf 747672310840082440) (lf 3227993) (lf 3227993))) (node (node (lf 4228112411) (lf 774704905868115996) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 963880277460566088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1130496975696117792) (lf 131407076245678) (lf 131407076245678)) (node (lf 116557561364504) (lf 6272631652368769122316) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1122439) (lf 102263910383674) (lf 882786897804951572) (lf 1122439)) (node (lf 1351106279510458380) (lf 954857687458938924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531270608053633044) (lf 1008923972329013334) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 1103489673596534846) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 131948912394247) (lf 891797394520850458) (lf 1140957193)) (node (lf 103916399583387) (lf 123153758814260) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 1103463281693196296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 5682263782215928414216) (lf 3375413) (lf 3375413))) (node (node (lf 10330573015638421438472) (lf 109959619084312) (lf 891817186803892286) (lf 10330573015638421438472)) (node (lf 8412670170696942895236) (lf 131949449314358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 1103489670777962516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539301) (lf 882780299661443080) (lf 3539301) (lf 3539301))) (node (node (lf 15100813469) (lf 837755300651417628) (lf 15100813469) (lf 15100813469)) (node (lf 130305886871749) (lf 8855473093253559795784) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 1103475378200330276) (lf 2007267) (lf 2007267)) (node (lf 85771235524636) (lf 882782497342357516) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548899) (lf 94564040146951) (lf 999876089399148556) (lf 548899)) (node (lf 125905692565667) (lf 8486511165991677591580) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 1008918474770874444) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130507971215212582) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 1080976068271767563) (lf 720658410730946582) (lf 1400971)) (node (lf 4228243499) (lf 1035922480751755308) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951430) (lf 126450951569498) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227925) (lf 134703328591940) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 85765531074584) (lf 7305676355290286866468) (lf 14161191059)) (node (lf 12819325103) (lf 102263037575222) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 1130514566271811592) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 8781325793804024987656) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 131948912263192) (lf 130849266532440) (lf 1279039888305635348)) (node (lf 8486466157489704943750) (lf 102261695660090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545428901930) (lf 137998776008726) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539315) (lf 7010429357724455305228) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597603) (lf 116557292929076) (lf 7453178241490100633620) (lf 1597603)) (node (lf 11208532105) (lf 900814488306352172) (lf 11208532105) (lf 11208532105)) (node (lf 16174915729) (lf 8486466160781729382484) (lf 16174915729) (lf 16174915729)) (node (lf 1941725) (lf 1130507971483648042) (lf 1941725) (lf 1941725))) (node (node (lf 112711552966797) (lf 1035945568885194763) (lf 8191246163922941165590) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 1035930175722176564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332425) (lf 1035951067651424352) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670533) (lf 1008900880973791256) (lf 7453250308979743342630) (lf 117108525670533)) (node (lf 13624729795) (lf 116556688949302) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 1130494775330652172) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490125) (lf 6125057697579801018376) (lf 3490125) (lf 3490125))) (node (node (lf 121506572181645) (lf 126452293746712) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 1080966173204283450) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 1130496975293464602) (lf 61030076833839) (lf 61030076833839)) (node (lf 94567060045848) (lf 6125012663782550487052) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 13221568645) (lf 9060565046) (lf 6272640663966070390804) (lf 13221568645)) (node (lf 102815948431523) (lf 837764096744439852) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586627) (lf 8855473099850629562452) (lf 6107586627) (lf 6107586627)) (node (lf 1729451534196801632) (lf 134703462531120) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 81605370723245044590002182) (lf 123154363039840) (lf 7305658335394219212826) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 1026937269984591924) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 1080990361923174502) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 5460866824533992112136) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768341) (lf 102260621656088) (lf 855777394668585002) (lf 18143619768341)) (node (lf 125908377182403) (lf 1035953265466703926) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7305676339897124077576) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 85769960456220) (lf 6375858207) (lf 6375858207)) (node (lf 113263389532298) (lf 1008916274136957000) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584161841) (lf 1130507970812559392) (lf 7584161841) (lf 7584161841)) (node (lf 125351036649479) (lf 6272640659568023879692) (lf 125351036649479) (lf 125351036649479)))) (node (node (node (lf 1122313) (lf 102263910498362) (lf 891794097059708948) (lf 1122313)) (node (lf 95119232770189) (lf 963864886311043116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 1026938370838528086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260681) (lf 1130514569895690302) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 8053932043) (lf 84669375381530) (lf 3288473609)) (node (lf 9224227824150620029098) (lf 125352782102580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1130488177992351752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 7305577260705321746440) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 1008922871206674456) (lf 891820484265033796) (lf 50031738724379)) (node (lf 47834058006599) (lf 900822188109135930) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 1130514567077117972) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342697) (lf 891787498916200456) (lf 3342697) (lf 3342697))) (node (node (lf 2617548835) (lf 900805694495195164) (lf 2617548835) (lf 2617548835)) (node (lf 13758931085) (lf 109959619362888) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651)) (node (lf 963856091224653852) (lf 7231979437793722482700) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1204357) (lf 1035922481624170540) (lf 6272568606372032331796) (lf 1204357)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 1026932873280389196) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1130512369261789222) (lf 7986798647) (lf 7986798647))) (node (node (lf 42333143932933) (lf 112159515148364) (lf 738672808166719510) (lf 42333143932933)) (node (lf 7449600047) (lf 1080958476622889004) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553853078) (lf 131948912394330) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277079) (lf 1103492972668338246) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 963856087935844376) (lf 8781415881189735350308) (lf 12013756563)) (node (lf 1548449) (lf 109958276907062) (lf 1548449) (lf 1548449)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 693629112627183624) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 1035951066443415576) (lf 88521223397525) (lf 88521223397525)) (node (lf 40136939708425) (lf 1008908578226700346) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1130512368188047382) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 666609716570521612) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 9328869428) (lf 720657307461222420) (lf 1409359877)) (node (lf 1400875) (lf 94566456131628) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 116556286345300) (lf 16175079569) (lf 16175079569)) (node (lf 8523800671) (lf 1130514568553513002) (lf 8523800671) (lf 8523800671))) (node (node (lf 7527046286980976582794) (lf 7114276871) (lf 82470352125974) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 954873077803057204) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 1080987063925211232) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293473) (lf 1130534361910591562) (lf 3293473) (lf 3293473))) (node (node (lf 954848892909928580) (lf 116553870114840) (lf 891803992664358950) (lf 954848892909928580)) (node (lf 1613893) (lf 117656200593462) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 137998104920076) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 7453223270889304653832) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615939724) (lf 131949449314328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58829174317131) (lf 918844283200045128) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361574202983892762670) (lf 1130512368456482842) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 9060139032) (lf 7305604284502109274124) (lf 9060139032) (lf 9060139032)))) (node (node (node (lf 11074183301) (lf 954865384644313146) (lf 7305676346494193844244) (lf 11074183301)) (node (lf 837764100167843978) (lf 900814491527741484) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 1080980466855444564) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 16442392624) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 7453250302382673575962) (lf 1695889)) (node (lf 11437512780695877238806) (lf 1008923970718318644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 1080990362862747750) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 6272523563778688778248) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233367) (lf 954873077803057176) (lf 93465468403754) (lf 48930482233367)) (node (lf 117111478853765) (lf 125352782102582) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 1103469879568367636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 891787497708060680) (lf 3277151) (lf 3277151))) (node (node (lf 18143888220177) (lf 1008892084880850972) (lf 18143888220177) (lf 18143888220177)) (node (lf 42336231399437) (lf 8486511190180933402696) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1130514567882424352) (lf 974931) (lf 974931)) (node (lf 9329000472) (lf 765688905688498188) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 9740205138888510980100) (lf 963880280480464968) (lf 81370840498196) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 94565114265644) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 117655798104150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 1187981) (lf 131949449314311) (lf 765699903489130528) (lf 1187981)) (node (lf 1548475) (lf 126452293746740) (lf 1548475) (lf 1548475)) (node (lf 105784551419033653416149022) (lf 1130493675550572552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 666607518621007880) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957989897477251082) (lf 116556286296088) (lf 909835982286176326) (lf 85232590957989897477251082)) (node (lf 98531217785703672605851654) (lf 918836586618650682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1130525562193559572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457387) (lf 909801897425715208) (lf 3457387) (lf 3457387))) (node (node (lf 11476967587) (lf 918820094346887196) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 7896161338824648720460) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403)) (node (lf 85769960259595) (lf 855760901994168332) (lf 85769960259595) (lf 85769960259595)))))) (node (node (node (node (node (lf 548869) (lf 94567328563244) (lf 7453376395475658784780) (lf 548869)) (node (lf 15235113123) (lf 954848890963263516) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 8265105227498765598796) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 137999715991588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1138699) (lf 109960491892808) (lf 693636811892932630) (lf 1138699)) (node (lf 1062952877763625100) (lf 1008900882584829996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232641372183) (lf 123152416637018) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 131949851967499) (lf 909815092638990368) (lf 1543675923)) (node (lf 12684992669) (lf 8456699956) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340878) (lf 1103486371437723656) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506491) (lf 675614714117668872) (lf 3506491) (lf 3506491))) (node (node (lf 837755303000948874) (lf 1035945568885194776) (lf 1071965570348023878) (lf 837755303000948874)) (node (lf 118211393167559) (lf 954865383637680186) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 1130488178931875862) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309935) (lf 5534689831825006821388) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 94567329103916) (lf 675621313871790100) (lf 1335431)) (node (lf 10847144912193109417990) (lf 1035913684256079900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16174932169) (lf 112158239965260) (lf 16174932169) (lf 16174932169)) (node (lf 2056379) (lf 134701315325990) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017453136398098442) (lf 1080980466318344203) (lf 765694407004733462) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 123151745204276) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 8456699994) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 1130525565549002822) (lf 3162395) (lf 3162395))) (node (node (lf 46731190542357) (lf 85769020735512) (lf 891802892078989348) (lf 46731190542357)) (node (lf 5570601027) (lf 112158239719478) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 693629116385280008) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186389) (lf 1035953265466703896) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166948361) (lf 1026922978078392378) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1130525562327777302) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 6051207673089068548108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 8053489675) (lf 720657310145576980) (lf 4630618117)) (node (lf 58827831877675) (lf 94565113970732) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069697294480) (lf 1008922872817385556) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 14093884494345342271550) (lf 138000118644778) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 385041) (lf 8053800971) (lf 7305631313796454940698) (lf 385041)) (node (lf 12550824083) (lf 109959619084340) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1035953266674679908) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 134706147213400) (lf 3227943) (lf 3227943))) (node (node (lf 84023517438318590189256710) (lf 8053489688) (lf 891806189405732906) (lf 84023517438318590189256710)) (node (lf 55531042086981) (lf 8053801014) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 1130512367516958732) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408215) (lf 6272640657369000624136) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 58829979607107) (lf 8855392028460266979400) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 137999044902938) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 112159246352408) (lf 7305631306099873546252) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 188423) (lf 102263910252602) (lf 81369766428692) (lf 188423)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 16845176880) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 126451891093515) (lf 7305793443383040573466) (lf 1695919)) (node (lf 1414164371814629402) (lf 8456454196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 131949852033136) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 630578720528236552) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233353) (lf 109958276907032) (lf 111056580591664) (lf 48930482233353)) (node (lf 8412670172896167502018) (lf 131948912394294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 137998641790996) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424613) (lf 855758701897170952) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164884619280) (lf 7822257242551085383708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758980293) (lf 1026930674257133640) (lf 13758980293) (lf 13758980293)) (node (lf 1666396739890462770) (lf 137999447556128) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 9329115160) (lf 8191120057635816423436) (lf 9329115160) (lf 9329115160))))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 8191264172823892541452) (lf 548875)) (node (lf 10773348923200854310916) (lf 1035913683048022044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1827023) (lf 112158239834188) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 134701314867238) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 1026932871938015243) (lf 720658406972850198) (lf 614411)) (node (lf 4228259887) (lf 1035922479409578028) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 1080989262411497562) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 138001863344196) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 9329164408) (lf 6272640672762163413028) (lf 10134659219)) (node (lf 69823216705591) (lf 1035930175722176566) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 1103490769484300296) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 675614716802023432) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236557) (lf 117656200593432) (lf 1071967769371279434) (lf 18143888236557)) (node (lf 7896134315035445444742) (lf 963872583295090746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076604459) (lf 1130494776001740822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 6124985642184786214924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 9328574516) (lf 6272586620770541846548) (lf 1597579)) (node (lf 15503581351) (lf 1080949680529866780) (lf 15503581351) (lf 15503581351)) (node (lf 13758963857) (lf 112158642733132) (lf 13758963857) (lf 13758963857)) (node (lf 2007277) (lf 134701583302698) (lf 2007277) (lf 2007277))) (node (node (lf 112710479126669) (lf 117656804606038) (lf 855766398478565398) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 900822184887795764) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882121) (lf 1026943868799320160) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473693) (lf 1130534361642156102) (lf 3473693) (lf 3473693))) (node (node (lf 83417800140907063963435012) (lf 900814488306286616) (lf 90166933520420) (lf 83417800140907063963435012)) (node (lf 13624713411) (lf 1035944469373550646) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 1130491476795719692) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391821) (lf 7305631303900850290696) (lf 3391821) (lf 3391821))) (node (node (lf 103914654638221) (lf 126450951569432) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512069) (lf 1035930177333149754) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 1130491477735243802) (lf 69826572574823) (lf 69826572574823)) (node (lf 117656804573195) (lf 675616915825278988) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 9463472261) (lf 102263909990454) (lf 738671705970737172) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 837764094731173932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 1026937271326900308) (lf 6107603027) (lf 6107603027)) (node (lf 991345) (lf 138001460478000) (lf 991345) (lf 991345))) (node (node (lf 385055) (lf 123154362990688) (lf 738675004505620506) (lf 385055)) (node (lf 1387137825643986964) (lf 112158642372660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909905947) (lf 1080989262948466788) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 1130534363252768862) (lf 3162411) (lf 3162411))) (node (node (lf 10134634630) (lf 8456159256) (lf 1071950177184907306) (lf 10134634630)) (node (lf 117111478853827) (lf 1080987063388209206) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 747672311913824264) (lf 3277145) (lf 3277145))) (node (node (lf 6375596059) (lf 774704906270769180) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 8265105225299742343240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 134700912214048) (lf 1974385) (lf 1974385)) (node (lf 117656804573208) (lf 7453223273088327909388) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 1237127) (lf 1080966172666970123) (lf 8781532965983954173972) (lf 1237127)) (node (lf 1351104630041640972) (lf 8265105209906579554348) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522401300) (lf 1008923972731666518) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 131948912394251) (lf 891797395594592282) (lf 2214731789)) (node (lf 105015911276715) (lf 1035953265466703924) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 1130484879457419272) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 5903624711100845686792) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 112158239719448) (lf 909831584239665214) (lf 1269787)) (node (lf 8412670172895966150788) (lf 131949851967542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1103490770289606676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178857) (lf 8191237149027105013768) (lf 3178857) (lf 3178857))) (node (node (lf 15100813457) (lf 837755301054070812) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 1035937873511891016) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130496975964553252) (lf 2007251) (lf 2007251)) (node (lf 837755301926486044) (lf 909804095509233676) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328858156) (lf 76972793987084) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1008892085552283676) (lf 11611185285) (lf 11611185285)) (node (lf 16040714443) (lf 1008918475173527628) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1103489671985922086) (lf 8523800663) (lf 8523800663))) (node (node (lf 1663115) (lf 1080976070084001868) (lf 6272631657866327261206) (lf 1663115)) (node (lf 7449468971) (lf 1080958476085968940) (lf 7449468971) (lf 7449468971)) (node (lf 999917328870719638) (lf 1080990361923141722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162391) (lf 138001863475268) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 837755296490422296) (lf 7453250307880231714852) (lf 10403111059)) (node (lf 12819316910) (lf 918844280247222326) (lf 12819316910) (lf 12819316910)) (node (lf 123709958095008) (lf 134699301928968) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 5903651732698609958920) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 8053800984) (lf 1071978764487688286) (lf 1279039888305635340)) (node (lf 1646665) (lf 102262635184186) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 1130507970141470742) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 116553870114827) (lf 693635712381304852) (lf 7158066364012550996100)) (node (lf 1368201) (lf 1035922479140732972) (lf 1368201) (lf 1368201)) (node (lf 16175079625) (lf 8855401042256591503444) (lf 16175079625) (lf 16175079625)) (node (lf 1941693) (lf 1103489672254357546) (lf 1941693) (lf 1941693))) (node (node (lf 6346382602072256233604) (lf 117655797940235) (lf 891795196571336726) (lf 6346382602072256233604)) (node (lf 1369155862660497424) (lf 1080966172666970164) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769429) (lf 1035951068054077536) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 134703731245130) (lf 3211553) (lf 3211553))) (node (node (lf 85771907383428) (lf 94566053412888) (lf 882796792335859750) (lf 85771907383428)) (node (lf 14161600707) (lf 1008923970718318646) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1103475376589717516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539277) (lf 6272631650169745866760) (lf 3539277) (lf 3539277))) (node (node (lf 6936696433977169445004) (lf 131948912394264) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 110514207752328) (lf 1080966173606936634) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324303) (lf 137999044444186) (lf 69826438324303) (lf 69826438324303)) (node (lf 94567328481304) (lf 6272586616372495335436) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 10000375941) (lf 9329000502) (lf 747678908983590932) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 837764097147093036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 1035944470581657684) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 138001997414448) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 123153758814219) (lf 765696602269892634) (lf 1187979)) (node (lf 34638307581975) (lf 116556286296116) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 126451891126374) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 5682227753418909384712) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 1008908577555300376) (lf 891806190613872682) (lf 13745439023113)) (node (lf 117111747322053) (lf 125351439925302) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 1103464382010146836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 7453250292487068925960) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 85770363109404) (lf 1318945) (lf 1318945)) (node (lf 112163810721930) (lf 109959216578632) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175194349) (lf 1103489671583268896) (lf 16175194349) (lf 16175194349)) (node (lf 125353386082328) (lf 7305658327697637818380) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 40133852209157) (lf 102263642112058) (lf 909808494495481876) (lf 40133852209157)) (node (lf 130303739125925) (lf 963864886713696300) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364884) (lf 1026938371241181270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293449) (lf 134702925807678) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 9329115242) (lf 738678305724858400) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 126450951569460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1103469878763061256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 7453151213295266594824) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 1026937269984591896) (lf 891820485338775620) (lf 50031738740763)) (node (lf 56630151028807) (lf 900822188511789114) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 134700107235348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 8191246156226359771144) (lf 3359083) (lf 3359083))) (node (node (lf 2885984291) (lf 900805695434719260) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 1080973869785677896) (lf 14832738445) (lf 14832738445)) (node (lf 2023635) (lf 1103489671851704356) (lf 2023635) (lf 2023635)) (node (lf 1026906486007955484) (lf 7453340366678639755276) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 675621311187435540) (lf 1335429)) (node (lf 1368103) (lf 8855464061865049227292) (lf 1368103) (lf 1368103)) (node (lf 13893214409) (lf 1026932873683042380) (lf 13893214409) (lf 13893214409)) (node (lf 7986667575) (lf 1130514568285077542) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 112158642372619) (lf 747680007421476886) (lf 42334217805837)) (node (lf 11745452199) (lf 1080958477025542188) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 8053932122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 1130514570432561222) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 85767946993688) (lf 909817289648767012) (lf 14161240211)) (node (lf 12752224416) (lf 109959216431158) (lf 12752224416) (lf 12752224416)) (node (lf 7181492323) (lf 134699302060040) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7231817306008113594376) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 123152416636952) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745223) (lf 1008908579166224442) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 1130514567211335702) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 8191020978444014092300) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 125351036878859) (lf 7010483405318030360596) (lf 2483101701)) (node (lf 25841543503907) (lf 900814488306368556) (lf 25841543503907) (lf 25841543503907)) (node (lf 1080987069697327304) (lf 116556688998484) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8523735135) (lf 134701583630378) (lf 8523735135) (lf 8523735135))) (node (node (lf 7527046286980775231620) (lf 7114276875) (lf 1071939182068957206) (lf 7527046286980775231620)) (node (lf 3557187619) (lf 1008916274136809524) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 1080987064327864416) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 134705073340504) (lf 3195173) (lf 3195173))) (node (node (lf 116558702747780) (lf 117653515960344) (lf 909818391173873702) (lf 116558702747780)) (node (lf 46734412161093) (lf 125351037190198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260036) (lf 1130507969470382092) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 738665111585325064) (lf 3473749) (lf 3473749))) (node (node (lf 8117414155484147122316) (lf 131949851967512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 50032947060803) (lf 918844283602698312) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058063) (lf 1130514567479771162) (lf 132507192058063) (lf 132507192058063)) (node (lf 9328574488) (lf 7453178237092054122508) (lf 9328574488) (lf 9328574488)))) (node (node (node (lf 13221666949) (lf 954865384912748602) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 837765199679471754) (lf 900814491930394668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134467) (lf 1080980467258097748) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 16845045808) (lf 3227907) (lf 3227907))) (node (node (lf 1433739) (lf 125352379449355) (lf 891797393312710682) (lf 1433739)) (node (lf 1531963) (lf 1080981565829988404) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 126452293894246) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 630578717843881992) (lf 3506477) (lf 3506477))) (node (node (lf 48929945346057) (lf 963880277192015896) (lf 104460584468528) (lf 48929945346057)) (node (lf 125907571875973) (lf 126450951569462) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1103472078591655956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 909801896485978120) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 1035913683047727132) (lf 53328528777241) (lf 53328528777241)) (node (lf 182524098199620) (lf 1008916275747618888) (lf 182524098199620) (lf 182524098199620)) (node (lf 974899) (lf 134700912541728) (lf 974899) (lf 974899)) (node (lf 131948911722503) (lf 7010528436916257636364) (lf 131948911722503) (lf 131948911722503)))) (node (node (node (lf 9740205143286557491204) (lf 963880280748900424) (lf 1071938082557460500) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 94566053789740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1080981566367072342) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 134702925938750) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 131950456012912) (lf 882793493800976416) (lf 10805715081)) (node (lf 12685107373) (lf 8053932084) (lf 12685107373) (lf 12685107373)) (node (lf 105785658223678075989245982) (lf 1103473177297993736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 5682272789415183171592) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897410068490) (lf 116556688949272) (lf 909835983359918150) (lf 85232590957989897410068490)) (node (lf 98531217821732469624815622) (lf 918836587021303866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 134700107366420) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506539) (lf 909801898499457032) (lf 3506539) (lf 3506539))) (node (node (lf 12013838499) (lf 7896161312436369653788) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 8265096220299510841420) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 134701180977188) (lf 2056371) (lf 2056371)) (node (lf 85771236081692) (lf 7305793435686459179020) (lf 85771236081692) (lf 85771236081692)))))))
set_option maxRecDepth 524288 in
private def p37239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa943c00706f9002614882af24921b8c004806700d619646c88d9d0d9e47d4127858f1b3d4a16045808d1b694a0e6db81cb1b294a066da81cb1b21490604881ab248149fe39483caa4fb1e8c34b524380f20354921866ea4f7174472346ab8f0a1aaa93cc2a5248949de313820304bd05ce1d7836a82e305cc0b8862d0c52189c140927585420c5a935c28d24d301a492441738c4e05cc926c2a5062d05ce93581711cd608e469280f504ea392c71681f900d249340c5925b1b920164934809101720a2c0468261055e1b8c32c83f507d6195c3678e9b1d7a0934020832502e6005a40ac8150d85495e0e58144a4a3067c92d524da4a2495c935817104ea392c92282a51c5a07e40718e6b0516023492652738d8649c632c86e3055d49be3d186c2a4db1e94354526b82e2499631686290c4e0a14143809505424992934c1710c5a18a431380d701b603f41429267850e49960fe825ea4c71e8c38d526181aa1aa492fc7a50d0d497620580e8a4b7189c91dc093030905c691d8170a4b31964337807882e349140b892351c96023406d80df05120a947168e6b03f2098c1328e0b1aaa016405b818b063637a4926925784723492926d24d02c2056c6c28dad021e053a926c0f7249a01a40f086b50d72196433086850d8619cc06a8225010201e42a4837700823abc8e38e9aa4ab1a743c286c894fb051403c88298d2e20563d1866e8cc71adc3d28692899f0ecc24a41718c4e0c5c91a8e4b0c4e133c5278a7d0492205c40a8171011a198a267c171246a392c0468627099e20a44168a5715360924922866381b6039c735866324a30c6c6f4524f8f561e3291ac62714e7025492744cf82e202342678ecf248a036c06f80e705120a947168e6b00d229ca8edc40f01d1133e04684cf02e2189c18b923f01be039c14482a5249638b47358dc900d2492426880f123b63af290ec3eb07a9476e1ea83eb1aa9133e2678ecf1b5a019c0b8924501b6037c0738289054239ac725808d14e7198c8e28de8949b025c8ed44cf9b5a019c313923f099e023c2688dc9062e024c313818502e2036c07382891cd6198c9248de901e2067c6aa47918d3e07e4111866b8cce1b2a267c4f709d248d490e86270bfa17cc75e809723ea494424f8e4b149a29cc28e85910ef619ac3c884cf1b9246960c480330c7b102c1ec44cf899e0b8c31e91a48ef31e9c3bc52538d960354333868ca497189c92552518c4e493e150825aa49b189c0e181c51b9236b4049924a82e3189c0b88316938b07e4111417181be039c15282a1249a38b47358e4b1d9e07e428280cf0196031492782af1b921b8c0e186591bd21b3c0f6824d02ee05c44e25235a472491406f80e705120a941508e2d1cd6392c03481f9011a48d406282af0dc61964367824d249a3b3c282924f1b9205dc0e181711bd207b44e2524f8c4e06140c481ed022e37a40e28daca49b189c0e981cf1b5a3724925c117031148d631485fb0bd6198c6f491c51d9e48fc92480f101ea3554692923501760fd429f5249855e0354923c6e324871e8c34246638c4e03dc15786e30dd2196433186850d76035491f8ecf0a0a142c0f2818b248606146e452458c4e0c5a921c18b031a063c6c28d552483015c05b523f880a100491eceaf23ea3af291dc62701c60c5a91cc627246f036c18b52358c5217ec2f5805300aa1512919caa10c962a72918c627245f024c0c4522d8c160d5c2718474a447488c37f5209860a139c904522b82ea0652914c2cd0f361bbe3d386eea44f186c1bc8488a44b07fc01b46f98f561be2911c7ab0dd94886227846aa43f050c16d473d8f22179a352c79d0e7919b633686a4a43b2a343248a8aa437135c17392198eb21d8438352178e721d463d58750a42b1d2426a866b0ea9484e2f387550f3a1e423a2c7ab0e894846166920f8d5a1bc63ce86f0a41b114426b520b806200cc295520983d602bc0de52078c3e12b4902c143091546de2fd85ed236d480e182863aa4030a8412b4449853e096221fc43f01ba11228ffc6090a7e18d423a51fd803a00cc1b451fb85ee47ac04a81fd054209628fcc1fd04e6095a090c493091e04828fbc113026d0f4619a83d0a3eb025c209833507b147ce08781369837306c8f8d1f10ae215f461151f1985615cc6104c1b983a306c2bb8c18a3df0acc8f6c6c30f461b8a17dc62705fe0bea8f5c62705f547a606e85048e171e8c38551e7860618ea8f2c0dd03e1478e03983910c420e3a8f0c06d01fe02128efc7850d39080607080e5006d07fe0ff82010c0d47760398413071d476e20a83d8a3b3107407451d78bea180424c51d5a38a472a8e9c51323a3103c223449d8c4e2eca1e8c09708260f4224bc49d0bee125a8e7c5150c754736288863aa39734542688d1ca393126424b8621238d46fe04b832f237d471e2068073075e0cb41c851c58a26470e2078504a38301b408083b5010946fe1f3840b07a146f620683b3071d46ee27383070c7546e62fe85ef236f0c148dac4e70c7546ce151825aa363080c12b51af878616523b2c7a70ec946b62fe85ef0b4646ae26f863aa3530f0c26d51a78ac246728d2c51d0bcd468e212843901d11ea63d587a8a343047c0c14c6ba34231142528c6aa34312ac25b8c36a33f116c22e8036a33b080c14f8230a33713ac8ccc45109a9) (ReplayFast.packedGroup 6 0x36bc02c80fd03da02da333c08d1a9e380c712809100b201a407e80bb25560f6c1fa86c51d261974192927e83b70f2c951829103b6100c2c785b90f06198436386671c4a23b603492aa8ccf18a42ec88ed193a4aac2d8c4d11b65076e132826304c202341e591f50522352c70f8dfd1d6a01a4955805908121b14363865d0cc21aa434487830b72091c0ed43cb88324ae20edc09123ea4a8c6df829101fa103405b92b903163ad420481cf01aa05e407b81091bba49046ba40c3a54605c466192790c5217ec2f9856f0cce076c06183cb0bb2271a1e5c26304c2023495d82910ba2492c156824719b232542d880fd0d1e0f2c06a81771b8d0f2e048808d25761a1c344865d0cc21ca436392ab1c3a387c6f583290796016490e49c78c4e4a9c66a40c383b6199c046927925764a8c0b88cc30522030c6d981f925561b1432e86d1049e163c3478dbe903b16ac64d40c38cce076c0619279257617cc2fd856f254605c4661829101fa1a3c4e38a5114f6399c6f1881c94f7174475c4a518b1e174c66a49c78c52176240ece1f1a2a4aac07a91ee83b7199c0469279257617cc2fd856f254605c466182910c5a18ac3139265063606f49638a8f04ca03c453d8a51248a271c0738175103a36cc6d78a8303b649aa547c08d1a6a34b469792ab01ee070c929481d8c4e207453d8a51151e2a444e3858f086205d41ea8dbea58f0ff420484070cd2351c753809707aa09942828431152149ee0468d351a5a353c96392aa8ccf49e495d817119860a4493d92bd1c1a38ec680840701ea4b2469c92cd0ccd4b4e0e1818f25a3035405192cf8d0a1e8c33d52c9a59e49ec95e8d011c760244964839d1c7203f41fa805b01754b3e93d92bd1a0238ec93292c9259b0e84720527b8c4e49d406192790be617ec2b792a302e2330c3148db50202378c93d85d91ccd4b2e078826905654afe048804f016d492e3138baf0b562ea2733c627192e2eac0ba8a249bc701bc042862d0c56013c02881be818749e495d85f30bf615bc0b88cc305220e5c6f19265246a030c69c8e0d1c7603c420386671a0218ac31485fd0bd60ed42ec8e471c8211d42e88c55136212fc66d46678076380403e82250cde005432c871b06f9030e9518de324ca48d4942839724f217cc2fd856f02e2330c14880c3257e199c04b840b07aa10b4733826515232a3c54a85ab1521399e95d8d351a8e33ac95584071c01030e07b80f501e234bc67591c50185378e1cb92790be617ec2b792a3198605c46f192bd250a4b24333868f8816399a333c2910cd2199c07b80f519f233d468a91d50b1e3252334c403080e3a7a333d2bb0c4e199c70e8dbd1d3e4aac2c786c71752325433081772585199e33492ab0d9638043338d150e46492a334c6271b66387c2c78329175232541be81770e4a0354334868e9c031b0c36586590cce19bc3918e00a59349e495e92bb02e2330c1488e0d1c76340420380f5248a039c7338e3d06520df438d87230cb2199c33786cb00fa001411252c78d8e073c962c66125871a2406a528781aa1a1434486590cc219bc38f8e01a50e01f26f1d2790be617ec2b781711986378c95f8e009d1f1e5c38f4e01998605c43148627076a176470085d124ea391a700c5eb0c5617f423a86290bf614fc04886271362331462a8cdb097e39047628e8f0542096c29882751c014afe1cb92bb0be617ec2b782910c5618a42fe85eb076a176423a92c30ba226c495f8c5519b61b8c25f86591c461b0c95552c3a5763aac74b8e29080e0c8c955837d25831b2c3af8722a57f189c66a8bab048e0aca95dc06900d638726f1c0f9012249e42f985fb0ade05c466180f71bc64aec314840f238a17647338de71bba17442c78cd4a57701bc20791c501d20a846e652b5844a4a860f9825e9bc701bc2fe85f3092a054a061c0f701860c6c6f140c381ee030c14892a125564ac618d8dcaa55707e411252a181ee032406186cb0cce1c8c950831b1bb54a861cb837d07020c8c24083b51d1d492e194837ca43b0f6c05d4e6781224872661d24b1986341407992ae998749e40b892a1257a492c075804f1c2238c4048862d0c5217ec2f985eb0472159c7338df30a820a042a68cc301754a9e1238baa99870fd41f58e531cb614c42c78cc2a5070ca42438382a4974a8404892791c2205c495d92bd1c62492c94192b0a49707e414d8069256a4a8c6db92ab053601a436386610d12035492581cf254d4af63139274a577189c045808d1b6e38c491882a1256f00c412f52b1a5560a6c034862701aa1a2433086c7062e0a8471881f925694a0e048924b250637469288dd0a54305c495592791c220a6c034862724ca34f491a80891c624ac495b80d5062e037c073924b1ba24a846ca928303a6496c73181ed0a094a869518db7039e4a82925c1c3038a36dc9258d94a573124c28452b783f20a6c03486890cc21b1c95ac2252567153473352b19a7a03bc957c31b1ba14ab62fd85f30acd4aae20184072553396c8fa8e56a54f398c952d1c51ba14a8e049924aa54347147314a9795224a8454b481d905a20842d9881ca54316cc54f529fa3ea3a9a94ecdbd23ea36fa94dc07900060512945d28b01a94a6605082af252f19f494ac7a50dc94a4e04b925ca5231e5c34d528f8d364a363cb8688a5171a3415a92898cce)) (q (ReplayFast.packedGroup 6 0x472e8e58cf4a4f729fc27b8a74a4eb189c938c00905520c5a935c5fb0be6493e2b585cca46b10440744e6785160a347064e29883a14122d8c405080216c2703c1112461321e037814e938f0af44e346cf8f461b3a548ca91190e34e26f7ce3d23ea38ea6f1c3d523c20f6c01d80a29a5f1e5c3634cd59b22358c6808cc382ae051254bc0f501e233aa548c26904ca37ba53dc6b911cb1e5c33948bd80d229ea32cc58f1c3d16f60ad81e08b63387c8fa8e1c8aa7019c06a928f0299030e23f84870a123892004c55324f216c470f81711986030c95e8e0d011a47d470e84070be617ec2b785bd1b1e22f431486270636372c0e280090bb238a412385d10a962eaa2a9c8bd0b62030c0b88cc324f218a42fd85f30cb208e42ec85670aa6367c68a8eb90ba215344d8815b063637722a9c23923ea154c4728a910d1e49924e3c2cb24460b9a4d7c7ab0dfd23968fa8553257a26bc14888e50ba2492c1238e4691cb337447289c70b6e34046c8924f1ccd196645e85b1198649e40b8862d0c5217ec2f985d90ace196470392bd0ba215341408def138e2a4232cc5fb0bd618a42a0823b0c5a34bc32c92bd05022a5c2e885a91c8e098c5484a97812e2a5c13182691c7634e4723855501f2013c66280bb0a620fbc71c465983ea01a414882ad1d72335411285d10d861964371831b056603dc6ee4d2f80da47d475c8cd50ba2153454b8cc524ca14c407c804f1d160ec40424cd584c2098c91a8e3c98430e8475949af81ea03c43478cea917b030c31388bd135e49d46c849af917a16c4661927902e2189c2fd85f3184247d42b789af24ea38324d7d1f5012e019c148831b248a039c15083d91c7637340198321080e155407b81c524622d7c4d7814307061c7c94292c49843189c93a8e3c917b02342d880c3198649e40b886290bf617cc18d85d90ace33546f18d2f1842071475c80f7117a47d42038eaaa3c3025c8fa83d507d6351a66ace1f1c5247d42e88e1d0a963352330c0f701ea33e22d8ccc324f205c42d886610b1e478407b926aa3c305c4330858f23c216c4201808f198649e445e81c524d70c6c610521d849e379e93886ce984318a42fd85f30bb2159c6978de6917b01a414880d5117a1a12330d1e10b6201a40b88403011e330c1488c21246a487418d8dcd038a035434486610d8e493c68082391c8e37bc2a681f50449493e03481c501aa1a2433086c70d0a1964337815b00f20014723854d0449487691a80f71ccf0c6c6e64c21a3c216c403481710806023c0618cc3052218b4314826124ca308414082391c8e34042e880f52516071494092511b993086932809104c247842d881710806023c66192790c52189c2fd85f30542097c18d80312462487493580f71b5e17642b38de70ba2153464b8e6719aa0f0c05a8c20a43b07140e58daea3c316c40b88403011e030c66192790c4e47846c880950542096c12f831b04c200c46c4923101ee361c0e1926aa3c3163c6f14e038da24a541594de38c5217ec2f985d90ace36ac697c5d10a9a3352643c2631a652d9e02891e0951f2dac5b385af16bd29ee01e80788b6349e4958817124f2330c0618d8f00ce100c047829101ee071406a86850cb21b8c71482b18ba20ada061c62724ea030a156ce1f0aaa3a7a061c0c324f20ab42d882b11c3d29463d2867c856349e40b891f5056116f6078868f1a6916c60b880c3055a15342d891f51d7116c60b885538aaa153475544f38dc60ada171cdb31b7e15548fa8dbc855b4a8c061927902e20ab46d9854d1b8d0ab60b884f3018649e4156858f0b6238941e582b19c3a152c71442ad82e213cc2c7840307724a8c94280c319860a4403481f90a9a15542de82b1055a0b8c2a988bd8cb21b8c2e982b68aa71a1436780d502ee094a2a8c64917610b8e3148ca10b5e154a156c261254618a407580f701ea03c4156855105c6154e2ec8c9c85c70b8c95f8de307663aaa2a8cd470796353a171d1d519f10ac62a685510aa607e42c782910c5a18a412786cf0cb21b8c15885af1536328424e82810432134c1718209199a14d432ec5e7249e1d8a2dec17109e6163c2d8c4d10c7e3282279d2a3250a030c0b88cc3052249e47068db500d2155471d91f5079613cc71e8e430806073c26880d50d0a196437182b70b5e16a465041db81fa016405b40c3a54605c4661829124f2030c8fa83cb03b64af47068e431b6a38f4204808f09e601a41e58e43039e16c492444f380de03ac07a80f11a0213cc69c45b18796390c26881cf011e01a495182610b62035407580f501e2340469c92bf0766378a2d8c261011e01a431386870d12197433086a90e521b1c1128011002a48e418b817b0792037c0c583db013e02f469c41db81860f2c951817119860a4493c81db0b62163c3c18db30b7a38923c1c08d00d207e4955824f0d8a199e3d286d08b7b05c493c8cc30186076c2d8858f0bf617cc2688567192916c604683cb23ea4a8c0378dbf1c3e3ad40e7840924d603ac07a80f11a2a352c279c04f076602120edc08d079647d4951829104c2098c13281db0ba20ab42798dbf1c3e3ad40e780692556102492944fba51a1b1a279c4030b1e199c27980690b6222f2279c4030b1e199c046927b09e6198436392ab1c5113ce04886890f0603542de81cf09e6072427d8db1190e) (q (ReplayFast.packedGroup 6 0x189c04a82a304be00d420b83d8a68b152492952d385c213440ba8177011601941b9840525a6040c20893411c7a4cdc04b83d501da00ec07483db01460a2496752d3880a0dcc268808b00ca10449a08e3d1b9a4cdc04b83d501e600ec1ed92d326870a3c7185341882217ec2f9809516220a8c927533fa5de395a99ececf090e36b299dc68f1a9d4ce63478d54a62f39f469f84d1262d4cde7218d3909a21a3c71e53359b5a3a0c08582e102fd376e6ed8669031e4782999cd971b3e0f1e1e39322a663369c2688d9ea65f39cc73e91f509a239d2972cdef09a2390a547d2850c4e4b945cc817f02162a3a972d2e505c236447218645090e13fa996c0d50d0a1e8c337807ca6570f6c1ea532982ae051a993c06502b6051a93fc12f24fe3722992cd4b1aaa1344991c58f079d4bae14a92eaa6431a143d1866f00ca4c7e020839d00f94c761ec8e3c878f0a541708013002a05fc1e38252a6370e8c943c065250d19a63348eaf07fe3af298cc68501a94c5e3478e74a62b4bc41478e34a48f491c06a531383f2494a94ec401080a4a72923d247056d4c4620084051cea47d4739530fa61e0a6c14e8e14a61f38b414c8e82a53f4a7c75a52ff8cde4bfa986ce351c7a19142688c9aa617022c70c8d350082063c05153098aaa4aaa983c58f17294c1624c8394a4a7494c11253038b1e38d2980c5a700114bfe1c8839700f91e3e3d3878f0bcd4bde03292f6a5fb0b8418852fb91ca1b9a97cc06501014bde01f8078a5eb056c079828d14f94bce2a485cca4b3019492c52f1852a0a2c72752ef8ac21732958c03b007a34d49588d60a5db019402083a900f54bae14e8e4a94fb019494d875f0d96088c008800514f94a6e03286770d3e4a6a91fc409247d13ee27d8226a4b3496434252e9880210146cf91f51b394b9e72782d71b29497e00b80d524be196a36bc68d049a1d7c36b52e59b920b8472552e383fa0a1296cc10f190d1c9638a8724a59f4b3c06a52a18d0e035293bce3105c2393a8cbc0951621379e53d81e090d723e44354de18c9233425d4cb61061e33725d1c8e50cfd2e763288be096bf114427584d696af13ac6574b4d811a09325a1d23102220702588c62716211c063d387009623080c14f825e951f369c3228dac948f4b5c67248f991f236240b38cf291f3057c0ae8cf890d7368c6f0815b1a311d4e3d3875290ab192c67048218d1a03523c1cdb92546365a39dc7a70e75154615e82cc893b0af4173412f825e49d43c18821093a0616727862d0c4e0c7c0c4818524a200c4088818b1a7e35ac04480f10086028433e87a50dca0abc144828b04be38d224ec8210c5a17ec2f986290c4e154418f8189030a494401881ed050a0a1c12f82330432039c15185670a0a176496c849d061e2d0c5b48b4d16ae2d7c54784ed0ae6465a24ec627093a2e545d88b9d17462ea427685731d991e0e09792751b7215446db828f0c5a18a43c18db5250a21541408db3047207e467a824f01ea379a3c1c62d24ea36e418f878301c618ac2f585fd053e0a8c6d98dc910d62c044dd8b6b05ae361c0a7810f1ab604a423b8c5a90d719148e28dc28f0749d4097886b0f0636ca435c82124ee21566dc862d0c52154411982808aa3189c2a88a528f0704bc41092750c5a1e0c18f48218c5a18a404a8091050a20823c1cdb724ea36e4147812f0f0621545b58a470d861e8c37182af01d603a420891c51b9219146e1478390d636dc93a8db9051e04bc31686290c4e0c3c16b8a9b11f233946c3814f0062097c6da82810f0608646e38573199921ae6db92751b720a3c097862d0c52189c529886b16222ec416b8d87029e00c412f8db505021e0c10c8dc70ae62e8a523c0690c4e271411192a11b69154654d830f148d04be09786270aa2127296fc1ed063d4b7612986d30da21e5c3d286c70dca4aee9558aa98a921bfe15b85cf0b8509063278ce2825f49d41208e4f025e09046dc8261258e38d495d86ff0f561bb41318aa911f70af4165412f84824aec37f87ab0dda098416188fb24ea4b1c71a812f1c2a08cc96e8df4825f49d413092c71c6a04bc96ec2631c9d4b6e73a84031d054b1e0498627258d04be04982610c4e37d416582391a12393c0978d3f04ca38d40fe825c825f03d495c92a31b2e4ac46b5810702ae22f4349812ea593192457f48fb8482189c9388db884830984313824125aa0c3c47d88f9259236d412e8031040636cc16b814f1b0d4b2618492d8a58f09740189230a5774b2412092c705d10906130824125b64b7496f92bb046633d46d98dc71b6e019407a89c504ca1b2c696875f0122016433b80fd01760fd46dd92e18752010403e52df9b6217ac2fd86290a822d5c1058aa8a5bb4b6c18482610c5a17ac2fd8629061e23ec47c92dd046636cc6db831f160226ec16b82651b0e34b40a780fb00b2490401880bb1ab60874094853f06c2316a96ec5eb0bf618a46d88b010416150466652db86124b5418792d9812618b4313831f19ca06140f692d78ca232ea96acb6b0c922da2964c2e7258f0b0c15e8aa8a57708e46db82631b6104be0498627256235ac097818b03094ac6049862725614ae60498627007600f469f8d6b256304440d28186a54f0aa4004528d85524912940c2c3061e0b9a920c0fb24811a4e34987a50ce149fe6da858f1b7d) (ReplayFast.packedGroup 6 0x1c44755923f052a019406a86850f4619ec73580972672378e132840b1b974cac75948778dd62e3c01186eb0d1a21dc6e58171012e039c1ec832f06420a248fa923f039e022c03280d50d0a1e8c3378de3258a155498f8e189b9708f418482aa90ef1bac5c7868d004621dc0b882970dd647d404b923f039e022c03280d50d0a1a243d187970cf6378c34791bf08160f541ec83db00520c840749361020615549858dca9bc70024739487780461bac34681cf01160b8443b86450c4e2ecc2f991f50bf615bc5d785a9176e102c9a8487790ee03b499c48779c5a07e414a91f5012e48fc03280d50d0a1a1c3d187a50cde1b441268e6b25fe09941978d5507de0f5a346c6270d1a21dc8cb924d1c6921de011868d02e21bac04b923f039e022c43b8de301ce0a2415083d9265e3854727832f0aaa03d49ac8e6e9bc721dc37580970c4e4b720b8c1711d0521de3468e35248a008c7258e0d05361bac04b80e707b20cbc9ad468d8dd6025c011923f039e022c032887701ce0a241ec832f0d1a465c9728e391c6201041ce80f526591a36375809710ee039c1ec80350512189c745825d0d1a2e3e34793628d1b098401185f30dd647d42fd856f012e0f6419783d5247e073c04580650c4e17f406a86850f4619bc97f86450d1e1a345d98baf0b522edc2188ba109d612545c7468d8116019406a86850f4619ec04b83d507b605d40538de31a6a34f42aa868ca5ff0194757931f1d353a2e0118e4b1d1603b499b48778dd6008c91f81cf0116019497f8877232e4b9497580d5237e4c8471c52ff812e189c07580ed266e097c013925c90ef008c184930f0dd6025c91f81cf0116019431380d50d0a1e8c33d88771d164b7612f80350c793ace01d80a49d171914011923f0116073c184930f00ca035434287a30cf617cc37591f50bf615bc04b862725ca38342aa8baf02ea4cdc205803b2656028a43bc0970116189c725825b04be098401a81fd07ae382c1ed83eb007e02946aa46eb89a21bac97f84d110ee38f4375828900463af491f81cf0116019417086451cb603d406a868b0f0a1c44189487988fe054a43bc023247e022c0e786eb051201942688e5b01ea035434287a30cde037c5888ebd054239d4322868d0a920ab48e38e8b008201f41d38eb28d1b0354346875f0f0e174c2dd46eb8046134475e86270dd64b7498e8e3d0c4e0b84322887910ee4d5407452dd8046134475e86eb1c7a0a5c91f81cf0116019496e933101a94b7601184d10dd638f4313931d0d1a1d7c3c38ebd052e48fc1708645081a3a7c75e92dd0b9e16ec2a58eb8a5bb189c5d985fb0be62edc2d48565175d1bae01184d11d7a48fc0e7808b26621bac96e533181ea396a97fd2a71ce94b760328627012a2c4412f8e1f004e00d40f981fd053637f406a803f0d0a494c3d1854925fe0ab2755c64506251bae07280e10046134475e923f039e022c03286271622097c70f803103e60a6c06a86890f2e1b1c111814f062e4cc416b8e748047022c03280230dd63aac04b91f5082e4d1c1ec8ea71c860cbc7498041073a1a3c6a780ed23da0a241538e631c4a09940fc824d00fa1b4e47286d2a3db025c20b83d900524d342e44eab8dd6008c04580651d6a10447558289054e0aa41518e631c4a39f472180f503f207348f68ea726be0f1496e535f80ca035492986850a921e8c8e3866f1d264b8476651ed87fe494c2a78ecc9d5710443758eb50046022c73193491d9a390c75581cd248a39f2755c28b01ea17342a4806516e63a9c9778e2503f24aac92986c7078a1e5c369825296e703d41ff931a8e1f0adc8f689c48dd7022c0e786eb05120a9c154870f265e393c70a935d1d011c3e37582a3054e0a2407380df09a2073c011808b26be47d41ea868f07ce0f64190935b26c61c3c218842d16e63a5c74383a91d553a5e1d1839d1d2d1c3e03285c30a924b143878e1ca58b019420292c526c14d8e07a80ed1a794d86032871f0d8e0df41ce92ab1c314d6e26881cf0116019499b8def1c7203b401d840526b54d7e15182a70512039c0328e3d1cb6387c07a870f0b9e170475c935d1d3e471c7458041075201f4339c6730f2e1b9c15b535d81ea10142a7931a8e1f07e42e18549044a494c36384f90f2e1c3c189535b873a4cb29acc39d250d1bae26881cf0116019420885c90b9a173c2a4934926a238f472d80f505160adc37386eb0f2e1d7c363868d2556035470f840525de3a7a5b9c62716ee13b45b9535788224d249aa935701d201c4039926aa6af396c31686290c4e4d5a9a4c627012a097c0139348a6af02446a5828504ca202a9aac3090c5a4d4e081831ea69b025c9a683d4a69318b43148627012a096c12f80e903fa4d229a5c37b25a711fc0a84023a5a6008c07182a9269639f2011c62700460c5c73e534f8b9e0ada011c62705c24d2c72180270046097a969c17502ee022c03292d3269e0a2415482a3262e38d49888e4f01da00ec13292cf01414d3e20885c9269e4d4604b83d507b210d401480e8a69f4b4c2688627263b0c5c73a52d389a2189c17092d3004e008c01480e301ca097c98e534b8c5a18a431382e11c860254151825b04be07f4208934aa69b10d407452d389a218b4314862705c24b4c97280950546096c12f81fd268e3a7c206934b81d24d2607e8286a68f)))) (q (q (ReplayFast.packedGroup 6 0x1b1c34287a30dc6104403292ba9caf0dcc1e384112682493c71a81cd259a2aa21e3c3c700124a341e3c0230116019472781cd24ee39ac14e80d50d0e1a243d287970d521b44394869b24f2395c9548e8b232e0f1c7184e8b881a393c73581cd004618a47088e8b1cc64c7e32285d9194217ec2f98ca50b524b4e2b38c9aa4f3393c0e6808b00ca49dc735829d01aa1a243cb871f004649e48cb92d2a4f339ac98f840f249549de72781cd082249dc8cb82a725a64cfa93bc4111c9e0734011808b00ca189c43b8e1101aa1a243cb869b2676395c6e58e8b24ee49e4731533b9c9e07341b9934125a738c496983a11cbd4cbe045806501aa1a1c3d287290d52008c01c8007000600ec1e4817b265e35541ed818b04c202fa99bc25b04c24cbe045932b80ca4922745c509092611fc745481d903a325298fc3730be617ec2b78e4f1c2239ac73186450aaa326a969c08b00ca4bc406a86890f2e1c7c34387a50d5208f4011862724ee21940bf81050026042c1bd92d31b292aa6045806501aa1a143d186e31c1a2aa46104c9d9cc6121c6ca4c97994a32742d98c96a617393c9898e6aa60f103c208930726164c7c9898ea6a63f103473953138c4e0b843228b98a61710442068eaea60f103471d530389361422980c47f00ca38ec2498d911c82042c0af81469d4f189c7538e431d9e47d417093071d690a5e011808b1d9e390c14b8eb51d470ca49914e87839a073c73e44fb89f603526edc2931389230604a930311811bae1fe8505004605bc316862b0cd2025c1ea868f237e471421581bd1d0e376c75183a713e50e06284847f00ca4c4c375838091f323e427f52c585c249e63218b989cf31c743d287289c47025c1ea4c2180ca035434287a30cde01f4002925289ff191427f438186e60dec1c0832106520f641568ebc91f31204711402380464c7c31388f9249a23e48cb8c2126164b147398e4f23ea4bbc98a92db24f123e647c930111f2169c61092c51ce64cac8fa92da91f34b140b888f9251a05c247cc023258a4c2c28485051842142c23f808b00ea38547398e4f1cf24cc48fa83cb1b96471473388f9038639d46cb8e3524f20f1408581f9264e1a5c34e87a30f0a1ad436a81e302ea094a995d30f24f33084011930b0a1211fc962808b00ca39cc1e58d971cf2042c0e5815f1bab035494781469843008c985850908fe4b140458065184237540b89279080e393c73c933105220e840e181672643035434286890f461e5c337871f00f6001c1bd4dd580464b1404582a70b9a4cac2a491c523da4cbc9468e4f25e23a045b98e7498434c2c9628023011601946108171080e492c990871f0f2e1a2406a81c300124cc2610c37326164b14927933707fe37541d08c211cf20aa49a885c89bab4c2c1b9924f266e0ffc0118505258a05bc316862b0c524ce406f82a90546393c73a8e350d1e47141ea8d3f050a06f46ea842b031e09944e1533986e649aa927c5fb0be60a24927533786e64c2c96285fb0be64cdc1d08e790552493a99bc37300464c2c284847f0116019499b92e581aa1a1434487a30f2e19bc38f92e506f54cde9628023038649ac1549331a38a3752997c62703860c5c6ea532ba32e189c18b8e34a497101c1b9850908fe0194925832106520f641568c2107010f6604b83d8a497101c284847f00ca0dec1c183a10aaa388a5d5c62724962eaa990c2910536384298fc0f301ea4a9298bc2a723d94bbe15392eea6274c4c284847f00ca4c5c085814702be3b2298ec06526894c5e75783cb1b594c4e20c841d1d5d4c2e2078022a5e70194972c00700f94b761569312a58b008c95ec309256b18b4923d1c5063d49160328e1d079610646c78509021611fc0a3815f1c453aae12e8e9384c20aba745c06525ce397c6ca815f02953a0e04a86850f4619bc032862704be07f46f5803f00fa0e847114711853a022c0e6806501aa1a243cb871f1c7a38347418e3b079610643888d909d0701941948555070611fc71cc40f0a111c46284810b05ae11fc2a946eb87423b22346c1cd0116019420e868d232e0a9c9778e3b0dd61c4438f87970d124d0c06a468d883a073443b868d0dd60f2c6e58e0d1c82364470cc15f1bc70b5c53e46eb8dd64d0471d46eb86e60ffc3754877851e0a64708468d883a0734045806501aa1a243cb871f0d8e1c443468e3b10ee0a8c979468d883a142423f81cd01160f2c6e58e0d0d1a36426e5c2a3269121de03286271c3a38ec04a82a325691c4620e850908fe0194388832907060dec2a483a10b9a0a8c720471186e61bae9a08e3c8d1b042c16b85528047008c34686eb0e220a5c0048e7c852f21dc04581cd052d21de076933a852f3b3c14b91f51d4e101c04b806501aa1a143d1867b1cc61a3c2058b8f1a9d1c46011868d1d9e1bac8fa8ea7080e025c0458e431622389414d85550e224af473e81cd10ed1c46346871090ef21dc8fa92871d4d21de8fa8ea7073a46fc74946eb8d1a1bac388c0f51cc51bae3468eb50dd639f401180088dd71a340118ecf0806022c0e680651cc6174c14e92468d1b008c375868d10ee1c446e580ed24f24c5a6e5c68d00461bac43b871102e20a5c04b923f039e022c03280d50d0a1e8c33d92791c9e378c98b4b8f84ca372a388c1cf01160b845c78295247e019406a868b0f0a) (ReplayFast.packedGroup 6 0x3cc9b192a51c9e39ac71880911cc62c443228e11078e4acc64d43c7802603d40be9363012238c458892ac82fb004c07a80eb0046189c208817d26c6393c04882e110ca03a41538e1116164b9c4aa814f021e397c0b28d66877b49b438e401380260024946801283b7019438740138026008c316862703b60ef491f83c705c22e545cc85b7052d0f1e00983bd247e4b6c0b88e7d23ea101c37543bd83b6004c1fe83c700e24bbc15391ed077a39cc1ff8e74877b0ff42e491ed0046189c1709357172a219c1de80e9086a2de21e3c1db0026034406983fd00ca01d41ea83c72622385473e8e730a124cc48e2849308fe365c435810b264e1a5c34e87a30f0a19bc3648079255601042a488ca878f18b492383c70c4e008c0ed82e110ca389458582d71b4e25540a7810f1d8205946be43c78046004c1fe81db078e0f541708659047a18b4314862723c21a3c1328285149d19660ed82e10c4e008c5cc801309e22e4420085b110ca18b458582d7063e07b497489e912aa2acc0a78125021e35d21eac3c703b6004c1fe802302de18b431583ff080a196473e8e750a0a4cc48e280970d1e46fc1ea842b037a34fc74b818f13e51966009840507fe008c17092bd047a18b431486271d6a1a3c1428d4f079b099452743c79c9e004c31683c7255210049238e62878f004c20292bd1cc5076e009862d03b648fc1c084070806491c94f43818c5a0a5e9238ece83b7004c0ed8e35052e37bc1dc84010d1a390a14bc405257a390a0edc3fd1b9505f66e58e308027004c004928d00270f1c011808b00ca395c0ed9197262a035434387a50d521b4439483810cb20a5c0be81711ce647d473a88c10b1e4c8c1e68013002a0f6c0bd824f031609841328d3f01fa02f20bed307262a395c045862705c22e54433817f02fa0044084810b03160934130826504c6478443c93332626163c75383cb1d3d0a5e32c83811cae022c03283c703b6465c98a80d50d0e1e9439486850f4619ec011829702e23a8c73a80970d1e102c5c78d3e852f19641c08e57011601941e381db232e4c5406a86890f2e1c7c34387a50e521b4435480230c4e0b845ca8b9910ce05fc0be8013002204240c5824d04c20994131871110f24c4c2d98297070623e623f850890f336146aa8e0b00ba23e2388c62700460b844338b9901160374207840b052e4c9432280b71b0a017470546598702395c0458065078e076c8cb931501aa1a2c3c2875d0d121e5c34d80230c52392c71a8659260e1c442848ea70c8a176472385d119491c46725802308fe4c0427f8ea68cb3076c8cb8e350702392c72b808b00ca0f1c98a80d50d161e143ae86870f4a1ca43548071004605bc316831f238a2a3c14b887909fd0e0672b808b00ca0f1c0ed9197262a035434387a50da21aa415383810cb210442e692ef0a9239cc98d8e808cb30a9c03880230116189c170886702fe00441268265082247b42e680e926ae152407e8d5325de2dcc6a34381854e465c20885cd25de152471d931b1c8d076e72b83c70046022c03281db261e035434286870d121e8c3d287970dc61aa436887290d8e0e0438886591ce638540b891f51cea4aac9918549064a232e8e38e6e8cb3008c11e9307261e395c045862705c22e540bf8011049a09948f088cb0cb238b2465ce570116008c170817f020a189c4328b9900ca4aac5c9814f26691c461c08e57011601940ed930f01aa1a143d1866f0e2239cc9568e868e230e0472b808b00ca076c98780d50d121e5c34d80230c521c447169245263e3892388c3811cae022c03281db261e035434287a30dc60f1c01186290e220254554854911962e4c65085a90bb232925c9c5af056d232e1e3808b00ca035434287a30cde48f4757932f238e01f474d83a71d911c461c081db004618b41558e4b1bde38ec98383b900e61c44753864511964d4c0744aa9812a035434287a30dc6189c92981f31d550e0672b808b00ca076c98780d50d121e5c36386870f4a1b4435486850f4619bc1e3837307022aa41708e15261205c2554c5f30bf615bc011808b0c4e2e545cc886702fe05f45c980110212062c2d9824d1b0a4bfc130826500be355447cc0fd016d0e062f981db0bf60dcc2b7930f1cae0f1c011808b00ca189c1c08e151c6a05c404a8555192a494c64d81f30b56207612e826125150e0601181db1cae022c032930f01aa1a2c3c2875d0d121e5c38f83811c5a383440e924b11f2389240ec0e71d050e060ed8e570116019498780d50d0a1e8c37183c715524d3c2f985fb06e615bc01183810aaa207464b43818116019406a86890f2e1a6c38f83c707023b3c9ae8ed29553076c2f985fb06e615bc72b808b00ca4c3c06a86870f4a1ca41e3862701c2039c207840b266e392c14b85552619076e72b808b00ca37ac55492f101aa1a143d1866f03b639cc70a81f9263a3a1e8e38e6f25c23a020edc08b00ca035434387a50da21aa420883c70046189c170886702fe05f4008818b049a0984132826303b6019437fc0d50d0a1e8c371931d0dfd2aa62088aa91b9638d2554ce5708220f1c1478dcb1552391c1d58e409caf07340e193311d0d37ae72b92f1078e008c04580650c4e035434387a50d521b447458e1505c2219c0bf817d0022062c126826104ca098c0edcd3503b637aa745c6890f2e)) (q (ReplayFast.packedGroup 6 0x2048fa80c300e2465c4f4931702fa071c01184150a0a2aa495185131b5d05f68fa80970026189c0be91a51b7905f604b862702fa469400980651b6e361c9428dc901ea101c06a86890f2e1c7c20583d906420cbc6dd839d06f611fc24385091b8505f60098065254636dc9428dc901ea101c06a86890f2e1c7c20583d900660c841978dbb073a4d2a061c08123ea004c03280c3018a034401184150a120f64554847f06420cbc9518dbb1b7a3a5c02083d500f9030e43b808123ea025c1dc80130c4e030c9548dbd1c3a03d49518189022229f2061c081012e189c8d2887701860ee400980651b9236dc6d982e3080e03d420583d9065e36ec1ce8c211c02003411240c3a3ea004c0328417268e0f64019832f246236ec6db8dbd1b6636d4020839d01ea01f433787a30d8619649554081802604bc04080c3232e255495188c10102030c8cb89550c4e024c0c48111151e4a8c97580650c5a05f46cf8d751c7a00f40ab808d24b2035491f92471d6905f604080c3232e255431380930312044454792a325d60194316808f02fa03542008403052d05f6009812f232e0ab403286850f4619bc0be858f0b6e358a0bec6850f4619bc03285b71b09030e061808100264c3c0be92a315660204061930f02fa189c049818902222a3c9518b0b01024c3c061817d0b6215bc2008403070115be963808f0c4e024c0c48111020a2a3c951806501aa1a243cb869b0cd2023c2b7466980ca36546b388651c2116c631380930312044408292a30d3a1e420bec0131b9225546db8dbf1b7a36cc047840302fa074401183cb1b0d05f607a8095002604bc032862701aa1a1434487a30f2e19bc363817d1b0e0b5c27d82230b5207cc40e417d81ea004c0be810f1ab622f40b28dc082fb01cc0a740c38102004c09780c3232e25549518a8f11822554975817d25460dcc2f985fd081e4c0a0bec9550c4e024c0c48111020a4a8c1b98669002604bc032817d011e035434487970d360ab42d8858f267a4ca46c245b180ca358c3758e42855b21e46d6417d80ca38f46cf8d751d6a02340ab84871ba9030e1b9808100264c3c2d892a30186008c2078aa88187020498785b10c4e024c0c48111020a00c42f992a3151e0dcc2fe817d2606020498785b101264a8c5478627031200c4082811102fa0dcc3348065055a035434487970d36030c040930f0b624a8c1568627012606240828a8f06e619a437f870f258e15be130932a855b17f42f98373093e17ec2b7808f1d7a367c75a82ad090e22d2387ce5b25ce365464e808f0aa51bfe2d8809325462a3c313818900620414088817d06e619a403288cb0e1e1ca404692dc82fb189c073825f02f916c61b98669002637246df8db30e36155404780131b6e03d498d8dc68103004c3138411010216c403882a725de36f4049925b031203a40888b788b63020420880130dfe4a8c2d88ab383a2071c01191c51b1116c695a841101021bfc04992a324b62a3c3138189004a04445c782a310ee01945598e0d2562363c6b08e25011a055c2d892429567104404086ff01264a8c92d8a8f0c4e06240128111171e0a8c0198877162229f45c98b9115652e4e2f985fd26092e460fc808d00ca152498e92ab08021b2c6d38d7d0ebe0b5c0ab929a971f2de40744a7d9b3a29f46b84b798c5a18ac5bc4b119ac629f46c846ff90ee004c6db8dbf1b7a36cc07a86ff0a12124c6c38dc103a2386237fc0131b9636d40fc808f1b6e03d403280231b864a7437f4081882218b431586270102024c92d8189004a044458882a701d22de608180fd03812c46208837301024a8c5548a8f0c4e024c0c4811110ee4ce415188cb1617387c559cd9f1aea29f616b815714f92aa600985f30bfa4c0c0114a8f81e603d46e8936291970ca41ff808f10ee189c049818902220414951806501aa1a1434386890f461e943cb866f0cb61a6c36388cb151e030e6c78d6101864ca2547c627012606240888105254601940fc8017007a356416b89c49197189c049818902224a8c6b18d9111963832040c411002636dc6df828f011e020415385cd0a92371c5b9871b838e008c8e28dae81030ca41ff80131b6e03d45478dc10a1211fc009806507420dec38d87a30cde471404081671b5d2a3e0098db3011e0a3c0118dc326ba371a4f4d2f1262a38c2465c157117918f631e8e748f2301946d68e4b1c5a074416b879111951a7631380930312044408292a3002604bc032808f0806163c7068d631b22055c16b81450d3a1e1434580d501e603b46e692511a711ca600980230c4e024c0c48111020a4a8c0328e4b1d9e232c046923f0d3a1e1434580d501e603b43944955802649fa388c08d0aa51c3e2f985fb06e615bc72187110e1d05f61fe8013025e01940be808d01aa1a243cb869b1196163c70f8d9f10ca35d2465c0651b5a36144328e2c82fb0ff407380e100ca01d40be8e0d1b22023c16b80d5251e3352460c1d11b5a367c43cc58f1b21219616b8cc28e5337a49288d548e23392c2aa8e0c8e1f392c7068d910c8a0b5c5b246eb890e4ca2346c2991c1919662a78dc68b6f00f40ab807887ab0dec1e3d2630cdd05f600986271b7e38f495b8188804707440ea8da72546370a009c01301e603d4957801301ea03cc011817d078e4a949858e62878f008c00980f502fa) (q (ReplayFast.packedGroup 6 0x18242a2447d8c1611f223cc60b08f111d6305847488f7182c23d42f98c4e0be217ac62705e91b7604991a08307024c0c141878126061a1c9c07307250e3e039838e8daf0cd48ee46d180e24672365c0131a491b1e0098d1c8d87004c68c46c180263452354c0131a211a9e0098d0c8d3b004c682469b802633e234bc01319e51a360098cf48d17004c690468987f218ea343c27b0c751a1615492348d07059c0f1467d9bce01e2334c08b021206340bc46598de618f63c586dc8bd703d445e45b78c76167c10e41b98b3e18ea0dbc1b90c7206da2d8c5b1031e06347cd45b19f920644822456f851e03dc1574395a52a1b42171c3030501089632981e68447142c2e78446830b01cc1ca417d8ebe1c4a06ac7a30d4d01264e2824724e5008e01192a30026012468a8e751cb6367c11b823910ee019c70f8dfd05ae07d411186cb0ebe1a0c171925124b6352c0c580a9811203c41348045014101260b7812f2546024c3168629011e035411b823907020b8c928925b050e062c0ce92c702fa08940248a9103da061404781d1015249241fe8401078a141471282d7148102a62fd85eb0c5215040788d351aa634cc16b83b9148614c46a1404982fa18a431682870702023c7088d671a7a37cc71892e70092099c0fa822314821b2c1e1875f0d0602a2112c3811b1e36546d58d8b1a56356454881f501e2010c050867f0cfa1e5c3d286c10d8e1b9410782250ae20aca06ac0131a12341406a828f0add0356047925b033a062c92892a3002634146798a9719d633bc147806703a2010c2d880a10cfa1e9434380d50802471468e45b18026098413292c71a0115be95180131a0a19846798cf903a2381c677810702aa004c9518cf300ce023c92d818b03c21ae435d87970f0a1a6c345814701aa11fc1fe84010a12347227cc10702aa05121e6c03306dd0e0603380691b1d008e0098023070208dc67a43818046004c1c082371a110e060118237079a0b841718023232e13e411980131a0a18b4314862719fa0a041c0414f80e2053a27cc01323a90f360119197002608dc68040c3806a0dba011c2e3238a0b8c0618dbf011e36cc6db8dc3253a36e4011801319ea03fc034806d10ee17ac2fd85f30c5217f411c83b91b6236ec2a284f91a5a013c0428dc11b8e0ecc2988dbd092a15ac2a7848118e105c604a91b28187030c73a82e3238a05c40eb93311cfa13440098d0901fe01b42f585fb0c52189c11c83b91cde15141e6809505464d0412f83b3003e02121e6cdf51c9e18b43148e350502098c53c85311d010ee602a91c082e339f426881711c9e17ec2f986290bb2159c74085d1192d093615185cc81870b8c8e280c30bf617cc314824d1c3e396c75e8eb50c8a17642b38eb90ba2153466e424d85c6030c2fd85f30c5209341dc8e250bb2159c1e643b9849a0ee42fd85f30c5217642b383cd1d9a17442a68ba9175513e613480f124910f362688645192e32842d48c9a849b0ee443b81cd0116004c2f585fb0be618a46928e2d1d9e08e491f84d1049a355402785d90ace150476984f905ae0f346d644f996822d142b88b3e879b004c69280ff00da02142f985fd0799093670580f104d209321dcce6b1cc613443228e6b1c2217ec2f992b325a50e061318a4e849b49a4716418980d208920bdc0950c5a18a4313926704b5030e31686290c4e030c04a82a304b6097c01381fd050e0b8c07d9234818721dc0e6808b02f6387c71e806903f20b841718189238a004c68a804f05c2387c43b81cd01861e9438680131a2a03fc03681cd0be617f497e82d7010a0f346cf40c38026345407f808b0d521b440618261257e49040c583b91ae9062671e8e5b0c5a18a431382851a9609940788a4f049a295c36887a50d0e035427c91c51d6905ee31685fb0be618a420882e3238a040c0bd85b1070202440c4806d0add0f3626781528313471400981891a390e061708877039a022c31686290c4e0a141e6838104ca03c4527880914a613441e28e2501aa07e436b43cd8026189c8e583cd19d516c61708103238a004c31686290c4e17f46828e6300da13444338239050237cc52782671a7a013c05d9241010a47049168d671ca6397c2338b8082f7040c8e2841110ee0734009862d0bf617cc3148d011c623834721806d00d21004268817b012215be027808504720ecc140856b017610b42e1417b8026340403691c51c86040c0458d3901e2035434286870d161e8c3d287850cf61aa43ae817b03e2142c27e8e4108fe120c2408d911c76054401991bc82f703c4045818b02f608e40018a9101410f5634580d4877304240bc43818c5a18a414286271a7a353c2688a4f04722a42171c62d063d0ab620680e8852f4b3c05242958be617f4981418989a2004c31392c51a1105f60be8295052638520bec68d1c69030e126801103f205fc70f84d11c49020607383168027004c9538627062e004e0098627010236e40498189006618f400980810f0636e43138093031204446b58157151e4ae4097808f018638548cb8e3513d2163c0b8829702fa0194921429787fa0ffc9778e728187004c0408783018605f60e981c5266239f2061c0811c9e004c3c18db90c4e024c0c481111ad6055c54788bd0cde1e8c34b8685051a023c082806501aa051c1fe840108fe142473e40818026) (ReplayFast.packedGroup 6 0x195e03481f50cad391e20183290aaa0e0a721c10b1ba9390604784010e2d38f614c81d5258538ee179818687db137c1f6863a9c6b014c0424e318c9238c25f6c5810afa2fb2718c64f19b92f962bb857b0ae62f92716c64f0c922fe270cc06f1c31389628e85369c3f1b4411d4d4f9c0203a404991ea86f7353c1bd4e1d9f3a057c7c34e1980e6125a70acd2f051623b2708c05d027538362b0823082f3072c08581789c17271433f4e0397460282700c095054203a2349c3a708ce01ec34981309bfb04749174dd580ce37526fac1f704ce2d321cac28b055e0e545a6424f851607dc131824e9be7101c2a5837c9bdf045c0a8437188260dc26f5c2f30e2535ae04f83e51ad606626f4c4e7016a07026f3c51b0a69376e27085169ba3137431d4dcd89ba11d209fc111030d04e609f801d0271372e300853e9b9303f42224371866a0e4210ac525042a15021b3c36700420dc26e1c0fd017523ae37b82ca91cf23ac4734dc18eae36fe39983e29b7b1cec3b285330bc211a26ddc36108f536e61ad847988b211e26dbc35b08f936d622c84769b671ddc36c4db186c215126d7d2230aa136b62d585949b570d6c8ff4da78eaa1a942354d9f8a4a148c01b4d9d85fe18ea6cbc12d03313656370826e9b231ccc3ab4d8f857a0ba26c5c2a31b1307f412c4d87811e02346be48eb8c9223aa6c2c40f087a03a26bec51d0b2d35d622784da9ae30a8417983169ad71ccc3574d6780d21c8c747866b258600340c44d63811e100c38b4d6180b602e26adc32907460f1e1be83c700f9356608191da8623010407a83a900f905f6147882102fa0c426aac4e10381354e020839d06fa353e1e3807a9a8f013c05c4d43822e321a69fc117030d34f606e80db0b9134e60e3867c9a6b074416b814497570cb42498baa94f3098c0fb8a789a67039c2214d2d807e01f22aec5570aba181a695c52b0c0d3496272863a9a430e8c2a7807f102b20540c44d1d87ee06c405c4d1986620da268ac40d0721344609d84e50379343622c84749a131cf43aa84d49a0b1cd437a4d018ca6240a67ec05d23e533e603780e899eb146c29b4cf381da33be01d807899d7039c2204cd588b248b2661c32306f51a160378684993b1ccc1ef4b11883a2c422dcc28d0a9a17442dc4c9b8552476264bc6950cfd325653d81e2975710641c74ba9a31e10248c54b998076063c0e1867c972b0af41724b9389c611da5c8c40d071d2e3e07e81b507ee02e25c0c03506d52de61d592f896e70a342a685d123de06225a2c14724fa1a425a0c03104392cfe0c5813696230aa42e541b3816e02ec0d981b50d112c2e271863a956707fc10e4aa980fa205438f4a9788360cb41c84a918cca1bb2547c40d03090a0e154841b01d109fe141863704fd29f608a922c94f30a2c701824e835f016407d827b035e02da527c3590b3e46dc29f4a43855203a23a5c74b0f0529060e186810d7607824f4c8e525f12716472807892ab03f405b48cb81fa0fd405d48c1865a0db245ec1c3031a058401e867c8f4b0994145808d0f4600143d24879811a098c43c48b58cee4a2415746d38da601f243cc1f70f4921de0d781b10c750cc619983310c0d1a1e13e868690cb0a2c157481d8df21bb2404c0f1008a09a43d147ad8206110238dc15b0e351eae11387a7a5820df2024c06900911e96145921c8f47022494c429781120a5a3cec06924a513ee03484fa8f2f023c5b94795851a4d720edc28d03b51e4e0358e008f230a3c15b44ff881213fa3c6c40125051e2e31391fa89f3071427c4789838a4c9a3c3c1c525e91e160448eb28ee3004c8e5407d80ca01f203cc06500f101fe032807e80f7019403d4179811605e2052c0890149093e046824e82ff022c0bf437f80d60dfa1bec06b06f9028604480a086f701ac1bd438380d60e0a114c0690451089e0348226829b019c0a6414780ce051a0a4c0670291052e033814a828b019c0a243c9811e0f22051c0890145029e04480a684a7023412943cf811e0f3a128c08d04a11cf63ce873c8e931e743a446fd8f3a1bf23b3c79d0ecd1cbe3d3872e8cbf1e5c32f47618f2e1dc23a6c7970e991a563cb86948e2f1e8c98c46578f46195a384c7170e111bde38b86f68dc31c5c37046b38e2e1aca3acc7610eb11d2e3b0874a8e831d843a047358ec21cd2393c7610e4d1ac63b086b08efb1e2c3be47338f161cca3b4c78b0ed119963d586648eef1eac3bb47158e2a1e223bac7150ee91d7e3af87868ee71d7c3b946558f0a19523aec7850eb91d3e3c2874e8d771e1435d465b8f4a196a38cc7a50e311afe3d286be8cab1eb432a45e78f2a179a3c1c7930bcd19963c685e6802f199400b465f8cbe005a32dc65b002d195e32b80168cfb03cc032867c8e5301940e180f502c200f40c6867c8e3f01a46ed471b8216019c92b4669838619a2224c09508911c4e04a92008e1f01748fb470d812a47e237fc10323a502fe04880be8177024405d45418c121502375c071234d0f4e04b83d287af025c1eb423180e208c212fc09504bd095e04a825684b3025412c425b812a096a372c0952361097604a825c85ef189c17b44778c1611da1c8c0730721054e0378152810b01b404240b9812202e205bc091016d02f604880bc82a301bc0a8453f8c1214fa2a3c6090a8d150e30485428a8b))))) (q (q (q (ReplayFast.packedGroup 6 0xfc431d47eb85fa0c7a3dcc7eb0f71407675a85509fbf01cc0388fdd8a4215aa7eac61b0e96489a7e6c28d1acd3eee146879c8f271e4c0c44fb985fe0bda7dac1f51f630a6c0c44fa5827604dc760c4e508e93ace02780f901093a8e20d83909d07037406d85cc9d030cbc1e94e73860246d20bfc4d102fd397e18d831d05e9395e0898d01803e04da56ac29304512a3e0e8814c834f069c09f4a01860e06f46aa89d1822248ba4a1c77d0ead23c63bb86ec8a5f1bb437b86650f4214bc3124835906a23c44918129140123c6092812d12ed20d64a189d1024e2b523dcc7b10f9604b43dc47eb906a1fac09487f0906b049c092883491bb189c17e863a91532a3c1db4897868611bc39f87430ed21bdc29b85e3059d224e1a188718a3a14ca434c5dd0bbe3af2433c63725bd218e0de81bb00ae02ea42fc5210a7d216639a876a90af16a428f859090a70c1c2d180b5050921461a8835f006d0f3600e83cc909f016c05f48458a3a14d440cc8eb0ed9205e40a807c9027144c220480f909204b43ff480b8efa46ba403c3470f071e0c402c74108d11fa63a087828f6f166431d45b79cc634042db880b108a201c40287b705861fa44078851097e3b023f4c84f102e20143db80930fd216ec09281752032050c40986510f662062416c649105921462278816909f1d7c74048458ff20c0c0488095050a09fc31a85a30b420824327885911ba23c444b86130586147442288fb0de61bb43b486650a6e112c19e834708ea22a241ec53510631da4379480b8b6e340440587f910e120be10c827e8ff30c0c3f7c091012a3a8a3e0c2bb024a0b323dfc2bb059916ee015801b026d16de6808e630b6e16ec427475f860a024404990a28b77184c04b802b003602543e08831057616ec09b87ef024a0b3437686f50e8a1d0432888690ebe217c43387b310c612cc0a184510916407481284d11f751ece26e8db48ebf12fc235844f10cd16ee1828d1103da397a2dbcd012186398c048809501261ecc1828d11063607b43df8e730ff20c14688831b03da1efc06f80970122021c04a802d0b6e1d7c2dd882f04d23ea416b8fd4905f428416b91308b7708c411b85ba8ebf024404a914504d23f7a2ddc549039a0c2c187875f1fc63ea47ee8fe91dba019c3cb80f51fc215847f585d10b751d7e2a48269008a42847a9914d2292019c0768d5b228e15848a78d630b7619bc2c1807c8b77100c2dd875f104116de1828d11063607b43df80df012e024404a802d0b6e444c81090971f9a445c88881cd061608c411b806701e2446c2a48f370f2e44542b0911d0f9b1744279cd6309e516de3288261003600b410e860904660c1468881ed063620bc2db87cc905f139c3e6c85311191efe1238e828f67098468090c31cc6035c048802b003600b404981370f660c6c18e81f11cfa1efc12387cd105e3eec7dc87bb1d66182c26e82330b6e3ed404f8892905f00ac00d8137012205d4170883d1f2a099483147cd848e215a3dfc31b0056006c09b809501261f3441787bf024a40bc0ba88508f9b00ac00d81370122025404987f902ea443c41e8f9104d21f3241ec7d1024a20f23e6c7cd20b6413416b823320a91fe67db908321ae436416b826921a608cc86647b39cc6395c3d982470ff11ece3d9802b003604dc04a8fa5207640740ae90609f4b1ecc04a8fa5211a056487e4fa582aa058c8524e578056006c09b8e630122024c74b82471cae3eec8188fa51f6205543ee4e578056006c09b8e9701be024417083171cad40c6132819321893eee04880931f1209948184fb59f4a3ed416b8fbaa21f024404a8fdd03224162867c309063d3ee6048809304ce098c7dc4fc38a3a14d274bc0951d2e3f0c0c7819120753f0e74b8091012a3e440c68fc2a187037c04b83170045428e27081ed0379214e04b809510a622ec7d988cca07f0f0c2c85021a226425c16b910e9f8b147441cc2470b251fce1e184d48fdb12e491047cd9f8a3f2418d90208f771fb43f987bb025a1f323f9c127024a20e23f6c7b30fda04a43f94fc9a0323e1c0c7901a9f8b407417090189d9b187c90f4e9b889a129c2354d0190ea3a6c68087ff02ea2322680c85b0586024404a8093060a3f140de81ed1d9a234c41382850b3a34027e2cfc51d16209a7e2c2c31d993ece12383c322a2428c16b91349d9b0c1404b80910056006c04987e71092344418d81ed0046234c76681bf024604ec166860b0de618ec3be88c90ca6240c2cc859b11c2227447b8ed38a3a091c767c3c30b2d3b3627288ad11923b2622784b91d8304a475ec46b1d730b3475ac6f70e853446048802b0036024c6884e9b9d363abc75a88269a2334440db4eb5812202540498eb311ee091c7db826921ad3ace048809501263ecc8668265219d3a6e424885b04123a6c4e34eaf8122025413f4eab88a246a2753c8d30c9a243a751c59d05093a7e3be87049d370c3c4874e97812202540498fb72186064c8174d5b87fe356a745c6390c6a3a1e048809505093a0e32888cc9d03194440c4e579cae40fc0c88fc49cfb19244004e79938a1ae273ac4ed09ad39ce32888529cdf184c16182cd1cd7207416d4e638056321a438c64f10e1397e32888689caf06340c78f949ca7016c05d4205840a081c3034e4f9b860c1c05c4e4b87fe0ca41c18e79079d) (ReplayFast.packedGroup 6 0x1cc7ba84af0fc94686036807300de3c2c2898f7709063dd28c2c06d00e63dd425484af119d450e2a7828d01ee359c1c1800f002a3eea88acfcd0c7541a61328f5c9f9b039406c83f92396110a779c07300e218842b5478785ae1e1a64ac15b192a01e259fc66f00f1029613480a490fb0094917830103051ebe0ad9042835b1d0c37b82d2834f06b41cb8029004a00640d384df09c213741b487af027a2cfa3d7c025003204f4039806d0f5e3bd41d390688f5f0e841cc8ef2834f06b40d384e91c320e5c07280d908820fc43d7887d167f01cc0368ef920e60e7483547af835a0e5c07280d90882138c88a41ad80de3f348c283a3074242f41cb81a71f9a004c59f9185073a0e8c1d09143222213a470c917b20fa45a47b181ad0f5e473c0ad9108a28701c48a151859f9a01cc0379185233b42cc1d590b6a30b069c7e68b3f002613a41cb8073233a057c0ad90731d4244040d69185239d46767e681a7167e13a470c919d09061f3a8cec013072e01cc8398ea1035a18ec8c2cf631ee11ebe202806303a6121c3d7911381ea0a3438b8dd50cde000c03c4b3f89d23864889839701ca036422083db00e201bc0318025003246141d1856d20fa45a48a190bd07ce0fd407a828d03a6463459f9016a30b13a470c9113072e039406c844107b601cc038806f00c6009400c907322c642cc89d8f7101ea074c14683e707ea45f48048b3f9c8200ec33d8b3f0145444e1cb887c9f9b069c2748e19072e444c43e839701ca0364220807300e201bc03680631ec23dd47878f4d080a074c7c1839b0a9e3db41f383f51efa3b9c3c680f11f99444e0d3807300da46147ba8d170d8613a488981ad072e3e0c1cd8f6d1ec618ea8c2c1a709d2444c0d6839700da46c48a48f63230a0e7c345863aa30b0e5c8d8914922f301cc03686a90c7545de1cf83a51ed106b60d68516a22701cc0369112a2eb18ec8a2c31d0a2d444e77a91451df13dc67b89175075645da7b8c3a7075246127a7c56d10233a841d38e848adb0e741d183a122f5069e1cb856d2226069c7a7839d07423dc4408851122f146260fc879c9ee315b40d38f4f07423dc40d683a300e201bc8849143217a45a4079815b038a0a346f1831922e1451e10582d3106214e27b8c397073a0e847b89111a2923a327b8c3a107460e7400983970c763d8c8bd4f4fa226069c7a78013072e01cc038806f0a22144c7b890b32276440475080f302b607148c283a922ea3d8c31d9163051a378c18c916aa1a70a4c4764f71834e0eac1d391131e9e144c2888013072e01cc88191771d523d8c31d8f71063245b27b8c06f00e642dc0e2815b01e601c4888913c9ec7039406c83f31e2e110a7a7c07323060eac8c44ee183a2378a0d6c025003206b409b48118052006423987b589be0da20d3d1130ada451c1cb80e501b201cc036919d088620440d3839f074a3da478b87b49c873c8417f81868f6b0a5403680731a1e46820d3c81101b20e5c07284430a220a54039806d034e1ed48d391cb1dc60e6477047b581b20394221806d2292472c77441a7902201cc0368f4f1ef20a541cb914901b203942218f17239a01b42898f3300de3c4c0ae8f63034e390c7ad82650f69390e071802704b1069e03685131e6603bc0378f1302ba0bfc0d391bf1c853d3e039806d10373de41cc8f70902301cc0368f75237a01b414a851101b20e5c07284431a2e472c773802900320dac7c182950a22474c012801910220c1c09b481180da144c7988f4f00e201b47a680731eea153c077808900de3c3c0e280e3004e0a34408826504b23d62408c5cf00c6206c94590d31021474e0368d1700e63dd41cb863b1f063c5c1cd8f6ca397036400c8e4f1b8646ce2ce863aa33b01cc036919d236647067ba91bd9eda0e6c7c151b3a33a46c6039806d234a3da41d28f78a34b01b48d251a780e601b468b8d0f0732342a8d2c399073e3dc28ced1130ada451c1cb83f3229246927a7c07300da4672721c07100de01b41cf8f131e9e3ccc7bf8f27090a0a340e2808f07fe390a8d2d1a1052b0394039806f052946860128019239a0c1409b519d9ec63d741cf8f60a31f05740e281e6a2a309941348f36a29f099c7a9514980520064305860906d9451e03680731eee3e041cf8f8490230dd44085135805200641b6859f06d1444e88988d5919e192446a456da26a01b4039856d1de944d6887806d226a45161cf8efca26b01b477c51318a42150288ec6010bea126a88ac025003204ea889c65120a9444614c8de2a0ab193448550318c424152810d0312041443e1d183a120f915b683a83ab20e515a62b685f50ad143f62718db4a1b3168c8f350c7801e0e0a64bc193192d3f1e86c90c703223f1a86cc193031a3ef286bc15b204d36ee22c84e31b75434e3108fdea19b07d47dd4f17805200642cd859906d53b6601281831ce648ba76bced71db2064478b4ed78326063476b50c5841614e264bc0a3192e04c21e3c015000a0f1a851c5990a7d0d361a687190ce1423628d8532a107168431d5063825211ba6a9c3231aa5416e54882ca916320646f34881a5f60aca43ed05b110222c4261887c910312b42588880a0b71f4c3e184a90f9d4156039806f2077116424d414d845249540a6503181b20c140f8502f81ca0364223859b088137a61838de8a043)) (q (ReplayFast.packedGroup 6 0x2f22b7c2630add1e4e20b82a30b8d0f1e1e387928f7307e456a47b5868e38923d8c12d127612ec4a3470d9236246425d892a8d53137423b46998afe15e42c18cc68d2325ac2bb89648cd3315c1a38c228cb715c42bf857d17dd17ae5f38be517c50dde01d83768b8b03e46a345c38c0e0cc427cc529006d114e1968b9088930c5c17e91ea87ef080c224437781da380c03c432b882a1412176c4e1060e46ca175c5c301ce171216ac4a7095a12cc62340b78aaa3ec200cc06f016e006416a83a1074642f216ac06f00da3c3c1cf8f12852b139c0e0422189c611ea0d3c44f08d10686175870c81cb071407b8dd480c702240478fd88033006405b83a3073a0e848bd80b700c6069c00c815704420a54072839707420e7488883a3002606847b191cd2212055c43e8123036e1ec40c9818d1f810a5627484871c321f3a110c063016e00640d381570a2638643e7848701cb02dc1d183a12325018e0318019034e055c3f240638ca2235200cc1a700c6056405b8485003201cc03787cf092e144c110401982b21214091839700e601bc3e78497052a08843d991a5005200648a481a11ec6039476c836884431f4c26087e481cb048c0368ed7036e1ec2031c1a7020e02dc03682d505da3cc40e2806306ee0dd41ff87db0f9e051c7be90310d3246fc3e58a511eda0cfc02587c70d220fac773406385aa01b40d3812305da3cc468b80711e9a1b0c05b839701ca036403187bd05ae3d9c7c1839b1eda46fc0d08f7d1dce0ca4110819307b61ec422083191aa90bb616a806d1a2e1b0c05b839705da0c7419542ed80da144c70c8f81090e1f3a16ac06d1a2e1b0c0d3839702aa3cc416a8123063a0cac28a847d05d90cae07280d9088240bc8da81f085ab0e5c03681a702aa3cc40368d170d863d8c16a87b50a2645d216acf6301ca036481084408443010c0448107038a1a44077867f0cf64a4432f8717044205120d0cf6301ca036400c83f50882393c3da863a816f068403980b722c60eac8b240b7816e069c0d0832b020e055c039807105aa0eac89e85eb0cde49f469a831b22d90b560ab831b05a90cae039806f23390bb60f687b885ab03d4039807100de42cc89d916b051a3b82149c3a91d0902de0d08073016e440c03983ab220109e60e280d581e6325205bc07300de03540e281c7215a0c6406a81c500de01cc0e490b51b3606840d3816100da1aa4091839704f2473428880b71f9a07043d8427980de01cc0b080f3007a0e5c07280d908820f6c85b83a9216201e41fa86711f5a294434840d58342069c0b080f3007a0e5c07280d900e6009413c8441205e0f6c06a829305aa45e427383f103063f1c17683a9065619fc348900a86570584079803d13890bb60398fff21ce290434842d582460e5c039806f0c1218c48a48d9b1d0a35140e081070326325c1a187f68527039406c8397205e110403983f507ee20448bc40d58fea0e5c07280d904f211041ed81a1034e0584079803d00e603541d48293201503563fa839701ca036413c844107b606840d3816101e600f4039807101aa3f5c149ce0b0d2103563fa839701ca036413c844107b606840d3816101e600f403980790cde19c406a8a510d220b547ff83e705250b5603982d505be0bb43348fbc85ab038c038806d0e1a08ea149c16101e600f4039806f00c601e4337867124fa49bc52886911f5a402c8038fe1020e1e2427c83ab0526196c47682d51c82114c1958fd48feb039406c839704f211040d0807307ea3dc213dc2911ac509e60d081a702c203cc01e8e790a1606840d3816101e6078c05bc18b004a01cc0d381a1016e060c7e340b7831601cc03686a9072e036400c80b909be0fd41f580b704f23a1488a427980e601b435483a71d42036400c80b909be0e5c88a40b781b2062c00c80b7031a0584079803d00e601c40378063004a09e413d82ff030e43ac86890db21ce4354842832525ee041c32d8670834301cc03681a7230a06847ba469183261a4232dc08d03f2196a348c0ef014506860368073072e036401480190d22118c2338f6906d2068442e87f509be07c242ec06d00e600947b281831e411fd689a806d00e6343c35487f1863a18ea0d0c3970d22118c014801900e601b42338f6906d20f6c89a84b500de3c2c0ac81070316139c3f88ee300861fd40d08f210396051c34c8a51014603c47ae47f580da01cc77181231e5e07040778e42834301b40398d0f0d52068431d47f1872e00a400c83f506d11a46036807300de3c2c0ac8123004a1a4477187f11e42060c0d487cb1b6a1f3a3f8c06d00e601bc785815902461a447718d0f0d52036400c8f4b017202dc2d187f107ee1fd445781751b3a21823fac5a321fa228c0ba8d9d10b91fc63fa90fd0fe13d96036807300de3c2c0ac8f2f031a1ec27a5c06d00e601bc785815902461f2c3e78b4589ca36d2348c06d00e601bc78581070d223c840e58b4523411a46021806d00e601bc785810700e23d2c0128183245e062c09886910d2a49f433f8d35028e3d9406282f3014241a47aa51a18086064409847b58052006426e87b49c8701b4039806f1e16071408380711e96390c0f186b9252234d418c8f649c8701cc03681931dc60364039806d004a00640c5818d1c8602da8c2d18500da01cc0378f0b034e4684797815500da) (q (ReplayFast.packedGroup 6 0x2752867c2092261430e550864d150d42de25284b718cd380e70183d6a16b147c2d98590a163169c2ec50ad813e0f8a430c65110c141a63248af4a063082c04f826ea05f192462d486f8ca221ba6dfc09f1b7e1bca810cc150c9a30ba809ccd30c9a32b2453c8a704b1400602c80b8903b0b6440e87be9fff20c41684fef8ed61db437b87411fde0b427f5c281050a01647f54ff784320a027f7c5e508d93fae07e80b89fc31d04237488f911e19343288c609fb3193465c4fd791e2165a7eaca330c9a28627e6cb070c9a2baa7e0c6ef0f7d3ef62e282869f6332b42508c749f5b18842b24f7182de13627b4c1d706123d9e181831e9b3b189c6ce4f658816111a7abc08504753d3618182869e971d9c7124815812e00dc09b881498c713bc6314f2f822204da097cca102ea04ba785d21905d13b96772864b0c923172772cc5f0c9e3182770ce9b1db332fc3258ed78c9232f265fce9b197e193c6604e9b8c9a194c3288ce69c9f00c4019825f01ce0f62721c033004204ea217c42f01d1117e22f80369c7b188424a4e19a4462e52706c7410ed5382e4a184da9c070cec197853e840f081c0fe85409b67045c0c14d95841215126b1c79b0dde1cec16685e508d5351e08184469a6b485c2364d1d8432151a64bc219050d32563bd86f105a524b6096812912592f0625584c117812fb601b82c717cb11843034be3889e35d490b8468971f17a431d4ad59b1e488c47d49058e7a1dec2cb42418482192c3248ce08483090467248ff91fe192c327890a91ff241432488fe94831cf43bd4a018862241a4e2c6490c9e2c12490cb070c962c0a483c89f0c96193c58348efa5922c02476ccaf0c9232b246dc57b19512366094812d1241230e25a84b717cd22fe1a18e24835b06b423748938afe224a457cad90c922b5a453c2a30bb1228e101829f04bd227e58286491605225625a84b709422f42448c4ab12e5223e6238649189121f650c886f8c92286a430c64915d921760eb90ce908319244a4483f8c1a184c5564837896a12dc5624833896e12e44a3482389c228023d1c0f10f4520460348e3c8d0703cc34147a5881e141a3c8c0f10f49076e07a81da8f1b04248d040a5808a02922b6c56d1ee105fe0e7817e8f0b15cc5f646e581ee1e4227fc1d509fd1b86035878c8db30a9c706467d81f634722e9c0ed0f09068615081a0819b015c5c740c1853e1b92043c6272185014e3fb85d30dc20f6c045808f0112023402980cd018219f48078fe31f7e1b6404388230b4a20dc382806310de0bcc7fb8643120d021e044808f0dc2168404346d9818219f4044808f0b32014c80785d30fee033437085d707c22044809467d8ba61fdc06686e107b618d4045808f0db219f441185a5106e1d5c46183d71aea0cbc19c8475114d207e2058e22902b0cbc23d467d8b3203042e987f700a60334370808f0112023433e8fe70bae0f847f588118e5a1ddc6c3863f11c519f62e987f70db2033437083db011e022404683f70bae102c1f083d30e5a0cd42b4877711ce147c2cb40cb8aaa0f1a060c5d30fee014c40880fd019a19f437083db0176015c02780bd0316030400080cb0116023c046881522b643747ab905f033e43ec0b080790a1f19d435d850f03c520561ed80bb00b2013c409c3f7047520462e987f701fa1b841ed86d901761b7e01083d68db3033433ec6e1011e02242d0859d010f236c6c380870efd0336370808f0112023447788110b322364105826f0dbe021e39a83e080c7022c0468d8e80a71fdc2e9808b011e022404684e900a623bc408859911b2082c13786d90ea2136445f40538ba61fdc41f805309d2207c047808d01123f8c07e808d011e02247f1808b21ba1b841ed8001019602f405d818b033e069402790fb20be3d5c0b0867c80a720fc3fb84e9103e0fdc02980db04b2096c0fe86370116023c04480631f7e0bcc18f80ff0475018e07c823a80a7174c37087f709d2207c1fb883f106616641ed800d019a023c044884100c63fbc04381fd043a0964808805300c20a8c772900120260c442a68814810f022404780630c6e021c808823b00da212c809854d081e239c2b48e010766204c18f484b883a210e15180e890830fdc37083db0176013c02c823a907f174c37083db107710547114837811e0224046863d0e661df413783e30b2e082419e85190a8520ce480882b8c92241a40fc08b011e16842ce88db1b0e1dfc3ac84d911852046477859d103d200e105826e8fef193c3f2c64b12191b8637085990b3e1fdc44a46e18dc2223c2cd88db0c96238a370c089011a1b843f288030b3623bc411880d9b0e082c6ca878090071f94044808d101a082c448826f1b66361a3f2c59d0b462252370c7e50dc11fde327889a8fcb0224046820b04de1b6c37887e50feb178c16547e5811a0224105826f0db21ddc6c386db0ece14d42be88f48fb704a474d46e18c9620ac2d1889e8ba71b843f288428b2b023c04685d30b291b864208599107e361c3bf8735011e02242cd883307c61674401808d0f021b843ed853104dd1f6e2cc883f1082361c3bd87670a3a166c41985330efe1d6431a808b011e0cf41a388370fb611d23f2c64b10951f6e22584db10750dee9908001001e0dea3e9c6030ad51f3e07a83c68f97058401e8d388f8f0c8c1bf47bd81fa) (ReplayFast.packedGroup 6 0x4844324888f254e113c5a992e18c264b82294c529045a15aa957d2af0c924bba978c4b313494bbe9088aeca5d30d4c23d52af95d648463288abd2422193422c84e516e22c1c6728aa10576474e28e820b05961bcc3b491d30a6d178e3b386f105a60b2c09185e3255e11ea908c64d25d24842975c23d1d9d4ba66418b0719ca2a845b884510a3a082c82dc2bb0c3e416a973ce2507861d8c3a884d89d930aa41528568957b038c8098ec9150e2bac1058cb90a3a330455e8b510576186482d4fe181320f8a764c64d16e248643269185111e3b244e047b5868e3f843da4e0d868e1ed470681a6a5c30aec33287830a5e1e6416585310c494b7e15d905aa5bb12fc2528982a5b7166c739448b8c3e122a969c6f30ed2474c7124d759aea1bb2548ca9105a14b3e32e87b48917050c24552cd8896474a964c2bb0fb53af609484bd1d794b1e0b08f0ca58b1d040d352c190623892245c48b09ad4afe7068e24a57b19943b18fc2816702cc14a52bb857604a416652b9889646d295bc2bb0c3e1cf295ac16f03751c9e393876aa56701745a052b189ca3432957c33d0a6d260627684ef13014ab628e85928cb3082c137865905a54aae1058844a44f1bbc351448ba44e122a217c41f085d48f64a185909d930aec764516d8416436a5f1c3c3068e069c5f1873f02de1df48b691ea96bf1144275923d16bd4a9e64586492431494624c849b08321412903c2bb089e3af28cdc33f1d7143ee02b813aa19f04a475c4ed789862f2274dc11b02a139d6913919a9aeb1d4426b4cbf9cea2afe02d81be9217114427592068fb704a43ed47ed882a0f4a071d18501c6486432486638ca2322a071d241219e2afc071418182521fb2071ced70602223c5239021089e0f0c0c0864d1d36242c487859916e20aec331833d06be0d440718b3723d605bc6ba8c9d993a1d5a331c59923aa43ec30e8cde8303291c81083c31dae223c227830111a6233c660864b197a16645a882bb0c32198c87d913106be0d441098180957f19443248ed72482433c180888f148e32fc5448c17089e16641e18b530576184c87d833d157e4a9c25285190a3e31bc2a08cb70466484e3109250a1f743ec29f816f0a32484c8d452a98a42150a94dc59922614a3e2cc8546a4a30e242b550cfa30a490494d90cf0ca24864947844f0c9a19445238bfb096a0cfc92892a508d14a3e3289020a19f4a6c9208ed7219e2af4644928f19714a9e332873d0dda1cb43bd82cb07c6099c2cb528f982a2f7c19f8c49251d198e65a866323654a3e1e18469193a1cfa867c649219e322a55fc301034e2f8c39f874302de1ccc37b8abf07c60b341658099024608240df86350a81433e2278649148e2d4c5f0928f197e0aec30984bb034e166439c87430cca1bdc28f82cb219e32da952c7330e7d4a7e094896a9ceb06ec0df80fb017535d673a8d75185e0f0c672529d889e46a294dced7111d4a6602a823a9ceb113c73a52958436151a947cc17067e2f82624cc4911294a362608c42a4ef47d424a4c49897212f45ef4bc3989213045e54bc1989213144bf4ad3a5b2472255fc6030a4a47ea55ecc89089e311a41bc837158a2bac25a8ad6906f2afc41b84c115792afe55f84bb15a522564d1896b096a25f2103cbc3112a2f0493b40e3840e038a93ccb3705e92f0e5e1928d24f1038e0718180978730c462384af17854a3625284bb179d4a161c78568a50725b4324896aa4ff024c01691faa4f32f7c2518c6ca4ef30e42548bc8a4e71834309860f16c949a62b58565045e1722071c0e304b12b76934894109662b72934c4c5095624fa933c5831581496649b84ad14e9495e26284ab0982257a0c0c301166e00dc0c091fa92c3258425984c7179d25864b084af13052cde16282c7006d29060498091037d198e28f8a4083c718443098b36826304c433181e28f6f18243db525586c23a02929c6090c4e0b1429286069daf139418086090c4e18ec2cc8cbf0c120c0431384e50c761664325864d1dad4946617924f87860f7a925c16f235143ee29f90fb0a8d491e2b58567248b106c1c752418c12167c739523f8c4e00dc16285c2a47b1d543a49206a45b0cbc1eb52278e921d5240cc60d0c262daa2efc5df1031488e2ce8d9c98c713b4631521d86c211d290ccc8924231934653520189ee13b463651fba3d60bdc1508258a3f3182c2cd84e311b947de27b8c66a36b1bc43b382d1236a14da8f7c2bb024a48440cc51ed8c92275a8f0c4372309477602f836aa3b314941098540a3ab166442f51d3867a11d28e6c6210c0d0b06160865ea39708b42b451bda1fa38928dac33d024611ea8d9ccc1216a32d28d8c06100ba11ea402c871100a1daa8d3c651195d4696094846a9ce7189c73951a197f646763268bdea30b21847e64fd980c20db26dec3471b79291e52386491fb129de5258a77028624e28bdc09f033545e60938948a2eb17a42f68564a2db08f46be4eb99d7211ba8b5c7730e4545964fe864913f5452647890b4a27b04b47f78e24a277273c32489cc9fc33f843b5513594c619245305115947a192451d5111959e1924566510185761874332487b803221ea87ec83105a5009e0138e00a1f7180c3c54fd590de3f523edceb90fb543ae1f188590a6d439e02c80bea1bb20643da50db85760b2a868c9d70c92)))) (q (q (ReplayFast.packedGroup 6 0x4c3e95f8e830bb14c36030853e98cb07f412e480798ca201c63e4b43968606f2985c32f006d43fe1eb8523065e151286bd093208e435c77c50e9820e051a4a8c4b712a1424e7988f0f02c2424a798c15502ae3cc2394d0ff1eda4584835872921d14c26150825ea60f19244c1530587b2008a19cc33907a54c062188dc2a5c30aa42e652db88320e42962d2c515414b4e123826e840308042204fdf8bf23f7c59b525785161e5a4b0d25712c12bfe55c824715fd4b1667282471771232e02d88caa2e3297454384b514d519168ca91710c8a464a95fc441082217628aed15d22e20b8487a511380d2444a957c5dd08d13b5e2778c649893312444a8ed7188d2f0e60b83c319152646272919f006e04cc23b49839322260c5e1499197f6318425a8cc0930712ec25b8be0930326044c884f7130549fe4cc84eb131d0dee035837aa42b14bc00c8649111539ce08981150c0d34d60b78b5e961b18349574893857a0aec586487b815a06f2210c4e10c750fe618a80e885730fe415c84bd0946263a1fccc3b12fe12c45e542b997a6129c4b64027834e009c07181ed08560ae43af830107f212ec43d930d11d90fe607181ed0ebe0c0418f842b062a192444588ec804f038c218824101c613840f68517086213a4215842108660ae418080270be23b9473992ef07f2113c0de8d5525fe05bc09183431a6a135a013c301004e4c040b792ef089e4bfc26b83430eaa1d9c44993031c493c5e259897a9a9f3c5c6a784bd094e2f42908cc5d137a129c63f492fa42212ec25f892ea4232964263893091e700ac4795205a40a129425f8932a40b29942598930a1bb193c4bd402785ee47ec01391eaa05f18842b34f17987225f42588bc89a9f25ac251898c950329ac53a84a7126d069e07184e10602189c0d3860b0c76353c2d28a810c4e038c270860b060218ec3af81ed08b210dc23a8429087a3c5c9874a8181c607b45404d4f8572069a650c649129d1e0e30f8451078613dc90a87828573189c07184e10c160c0431d81ed07e60fe423a81bd08b20ae25f1cc8709352c06306861316dd2af62b9857d15f12a0607184e10a2e10a428442b9a4220ae2475ca9304162bea15cc4e10572067428b48c5885210f46a748858a3a164240cc57519b5201e1e18c088a5f006444242b987e611f20d3c2b9034e40bc40c864916022a6c5b58ca104160aec227852e8f0713dc3c142b981c6069c32488eb17c60ae42f892db21ba201c5258b49155a2af459448079502113c462880697c723ac0d3864901c643745f18a4b16922ab410592bf068610dc5904be381c60c045408be3089e23142188ace95032a04573820b0576233c1a1843717b1437656c8b3514da0aec9558581086e2f2a706c79b0c4923ae0d3864f0c922dbc0d38ee50c9e192458288eb1949201e227851d155a201c5674abd84163832403c613100d14be16586f50a5e4b12475c44f118b1474970480585764aaa3c1c4512409069e07188c5057217c440292db157a49fc3c18a99184e327c1058347034e23ac3a147838a3a4374227843718ce4afc3c1820b154218645244c67868e319a86eca7f181e082c86e527f959a2bfc5558ae5160e0d1c28e844f0c321e0a55ec0e303da13841808a6b18b2300c56b820b0a3a30f41e1843717920d047ff90eb02462af2402c8c50be2038c27083010c4e4c247728241100a038a479c01b0276290244bc129112d2316071830124fe231447981ed26220902462d307260a0c0498588c517c629845de8343257e082c56648c586024c1c98280e325a607b493f88c525824c46214843d261f03a4986c315063d4c2e0719305260e0c0421b92d325822f8c3258c2aa613169431d5307a60a038c18084e10c4e29ac62c8c03187a0f0c9838bc906820f7c39887671c4a082c56b5307886e10942d28e231d6218ea982c0e3260a10c4120530581c64c04218880588564bbc22792ff0686201495f9303953a082c581530181c610c477252ff97f6192c5fb52efa582329a95fd2bf034d4b4e6538be3185d4b063258ca2a57b13a428b52af8c2e186459d5211884214228e9c51d04160aec95e448b88a2122a402c3430afe20128d9c0dd0a11319e1a18bbc91db10cc21080e8858f139423b41e3933612cc63340e383c6038c16388ec9fc312ac7f042c78ca20b1a82dc4c512ed3f8626289849db312ac6194abd81320702163c1e301c6404a0f1ca47058e2af4272921103c60ae430291850c92474c54448cfa5820b2a163cabd09ca147490881e3057218141808a8711a6233c5758b51041646d439887550ef6330476c861923f24b7c60a8c8908a20f0c63685912366169c31f82c709b211ec0b7833d1fc206fa7ffc20b1ffe38924a1c59112861362163c2c7058a180c2fc8135006e3dc61c5856483c7291c97784e5255e48447b8864903c61164544820b16a60aec96982ca83c73dc4324921115124abc1058f710a3a48440f1864918de4a9c5a9845125bd3dc628e92ef09ca4abc9088301150e3224105905b08b2330476c91f9182a0f0c7b891b505762d427b8c7550ef6165c2c8823d0c7e3dc48f5505ba55e4844543820b19121474636845120b62d422efc5df0a69491e22d9246a5fb188430384f98a4e13e2977ca47157b2af490892ef0c92223c97ac4bf13494bbe28e8abd255e) (q (ReplayFast.packedGroup 6 0x62c0c781930aae3bb2155c2ab0772062c0c78f2f03ae13743058517210e0b7c46e83150b5b094408885ac90cb03bc0448f0f1eea3df47b08f5900ce07141ff8265051649222d6c05f026d09ee132886484a34b641cb8f6301de142c84286dd00ce07140f386b90d6e1af435a88e50cce4a2467783f3081e3c741288f1b012a361491685c91e4609ec79442518112099414582510e2e0ad42d685cf0b923ca2843c2ab063213740eb8517031604fc3058f2f01de0ee40c7918f0556017c044850b0c764b6436e9085038a079c35a806707e6103c1cb91bf062e036c14482a908861c5c2cc90f306d60cb487790ed07563c82842d0871dfe0eac84446dda73e3c940ad90868aaf137436e84768557075c26e85171e5e0e5c0c9818f03160ee426e82ab0f6611dc22986dd06eb40cc77683a1206d0aae0eb818b063e0bf409f818b03ae182c79783970772063c8c7840f063e017c8f983030c6e142c15590e106aa155c09b90850a820dd429091c6a10b00c453b8e730466478c790908521be438c3c390d486eb04140878374a1c3017c1cb843386d600cc09b42ab88e2017c0eb860b1e5e0ee40c5818f231e0c7c17e830300320d4c21982ab026d155e2ab83a1073e3c9a2abcf25074643d2155c3970a1600c40158105021e044c1558375a74a0dd40ad815d1e490aae20791e3238e181c2ab855b04ba0aaa1bac0ef01124e9403381c503ce1ae435d88e52522051c9d4848506ea4394870828f07a94ea66778f20a74b3bfc84383a12109463e92d868c9e5f463c02f818f01de0ee4285846327524e9496c8f2f1dfe421c9d086750e9e133431190889e5f463c02f818b1e5d4eb62a783c6a74b062c79793a4a753463c02f818b0772142c2318f2f27514eae24284c8a75307140a0805f031e03bc9d28a7b03ce1ae4472874d2742132423f84851e424e9e1d78452a74b063c0c58137021e4e7c53d53a386520ffc1be53a1807601ea9cfc16702ba3bfa53dc0ef1e4a421c01d81c502b629ec0f3518f8d52075c07783b90f66064c0c7818b0132142c22e86dd1dda40dc01d816700f619d435d918f02a23f229ccc9c10c9626f299cc09f126d407e00e939885cf0b0c1734ef1a03e4ce4778539da5121b929cdd01902b63bb2605c061006e0d549be4a778a764df21cac1f704c60e5243ccf931f1a21e47c8413194ee027c59489710286302a083c10702614e66019836aa72f00d40199396826307140aa8193008604c29cbc2c906611e462c78790a72b0a2c15b50f387fe101c879539380a204ea9c8cca9189612dc663538f88260cd40c2538d8a9a3ed436687750b0d4e2e6b3837d001f003c9c4c0150f394e1e2cc85d8a70b019c03482dc85c716741715383825a1efa2efc5db0bbd4e0607a888100f94dfe21d80e8a6fb018410e537b845e03a29bcc527071615aa9bbc6050bf21262533ca67126a12dc498520594d62a1c25c893694cf131425f8a66950348145405375a33e11d29b9d29b0bb2151c20885cd1d060a9c11d8055076a02129b8c46109354dbe17e933d063d4db62b083b6a6a7109c12652778a3a1da43be93530a6929365269276a6d701848904dc987d6372288bc23d04ce445a3e7c28d0f9d49766ac840d0929123e049810324b90816248848f04094cb6032932ca6d3040403691daa6cf025414f80e88d0714340e486828d2700f4349501f82c2056c80f536582b642729b1c0f500f94d8633a807aa6bf05bc24e535da3be051a9add20f03294d6620381f50f4d078607981e114f729ec03d520389ca480a9abc35b2145415682a88d4a6ab055c0aa8f32a6a74ab4104823d05014d462ce85d8a69f02e4143534d8b32217e1ad885e992f0c0c64b50e982aa43a29a5c5a11a3936c62cf8db0814b03c405242158b4208529a4c10f02a105f60e3817c8093092402447b1824e1ec2139c27318c91e9e2aa87a7016d43a60e290e8a68f1b2433a8079000a06229a2c1250aa14d0e0288084a68311440ba84d6a67f14fc8ec8850a67b040c91a533ba456483c2a85335815a0a1a8e0c091012e0fea8c1c56d23813e068c9918307463e0298fc38d0b7e3eb268cc5f924a1080610084e70b32182418291b70c7614fc1fa83e716860c6c01142018b324764304931f060e08647fb85470a820a1c04a85fb0c0617d4291805b015a108468c8201004a264207cc0f901754cae29183550a7d4c7e2cc8609266a139499b932b26020c140f6931ea67305840aa8f06a66f16641b2929490ff12cc263887ea66b1664304933523aa14fc2fd830508424c3a6a7c30508410ae66a7864905714cd699588cb23fa4c8499853338abe181a998c30503da3552997c44f08d94cae99585990c120c1495f81eb01fa4c4a995c599265618e495f80db03d60c5c18f532b8b321824994d31b01c54c9e22e922ea64b170412f5323838206f40888e10a643017c09d4ed7a4023b5c644531f96861082675c0db19d54c7671180229073147c41c426b848e09aa92cd259150d23c64788592a637189c1808420a6331bdc98bc7a10c494c2e1aa845b08f52f963108be4a23f024c04a91eaa22f3f3c88f8265222d452e2cc8540a243025c9855119a232452c7f8826722410aae15580e8a233446413182691fc944667e8826522314c5693a8022a50b40bc9425313968618ea988c24705c9) (ReplayFast.packedGroup 6 0x478c0eb886b03d205e405340d581aa059c0ad90aa81ab035478341798e1e07fc53b8606818305e41cb850b01820fcc265825183d2029e053816726c907a607780a910121a0406786bb03c9030602f80ef11ba04fc09b86dd0062070c0f286bd2512097413d80c082f309440ad80d582ba3d82060c3770076059c06a90a4814f3cfc0ae8f02814746fc98a80ef07720aac02183ed0a1607a435c86b714a246fc34880a3014e05e430584dd0d6a239446e813f0182048c8f38375122e244448982bd05a21bb449389af048e363c5cc83779eb23d541cf8f5a86eb05e426e860b23ce010c05388dd00be04dc018825c840b00c409b40c191ba01140508261015202241288557077e3c747af8f5d0182042c19486571e9105e605380a30d221e348df850b055603bc0f486b714a249b435c88e51d1e0fb40eb84dd0086145c1dc863707e60c7c1ba82df062a132c10280a904a205e42d64251a1563c1c1d090a8840b0fcc207805f06ee110c16f926d01de08146b8825102f2427478183a12135132e02f853d08650816528809904fe34f410280a11392272c4e7803b0b563d121bbcf6307e616646c2802f06d50dd626e85170c6e103c18f8f6307e6017c3ef843d0b32175c2ce8e0106d600d401780331b0a0a94284847f0996302c1ba820500760282102c09922320ddc10247df87e6103c3a6d2370885132e2ab83be840b3d0c1d09128814f13740eb80430a2e02640f0860b0f1a103c182931310ce0fcc05191bf0a160aac07781e90d6e294435c874d07da017c1dc820504c216742d080a70142110c1b5803b008a036c01a84cb04fe0bcc12f44cb8b4216740b784e9067a118c13b8865236611fc265864f0fbd1f8632489ac8fbf26a44ca92e7136d08160eb84dd00861e34182860b01324c4c7b183f30ebe04cc02f82050a7a2e04605420589ba075c0218517026602640f0860b0f1a103c182931310ce3d8c3af80a3237e0aac1f683b90fae0bc41fc8315118a08148d947d7862e1f56152823a840b075c26e83050c1602640f0931310ce142c07781e90d721d34231847f245e0bcc10284cb0d2b192432fc64f137d0dde1cf83ab22a23d72102c09922320ddc43240a38f1a075c26e80430a2e103c23880990c1601cc19691e3238e028c3af869503c1028e305820500261e3419681d709ba010c28b840f23c6471c02f80ef0556142c0f486b714a200ec05183db06d6148432f45c38c92193c51842058f1a114c23f850b055603bc0f486b90e9a4a441f683b908c60814049875f10021f5432484ca840b13740eb80430a2e1e34229847f238e0cb420791e300e61a4428582ab01de07a435b8a510d721d3494883ed08e20ee404c860b08c61a540f087d50996081408281130b8607140a345c38d2e181c2908f130b02248a102c1d701320784229832d081e478c039805f01de00dc2e181c50409170e196807300be00dc8e3840f23c61a5c72b85c2840b11fc0a38003021602848c7820503fe3c6c1338f188fab3c3c79281c50f87042c0a3469580be044434a46918f1a142c15580ef03d21ae43a6929111ca0fb40eb84dd0086145c207847100be0ee4305846327421a44039832d23c6471c229847f09923c3c0e28147020a042c53d80930d2b48fc91746918d2a1a44077850b055607a435c88e527421e3435b8a5103ae13740218517081e048c1dc8099067a182c48c87c3060a24ec98988670c9e25a421e8e0112ce0efc8de46958f1a25aa348c0ef0a160aac0f486b911ca4e843c6874d07da075c02183b90132137428b840f00be142c305846312c624643e287c306c20d5418289912626166434a896908861a4469e91ca8f1b46fc28582ab01de07a435c88e507da010c02f83b901120e5c1a7835b075e4e84231850b03d21ae43a683970d2a10dc35e92891a5e3a3c35a878d0ebe1f543f087df135226448d181f3051224a42668573031226c415b822f1e911f563af830508c6142c1cb869503ae137421c8517123e1f5c3ea899123460a2449484cd0aee269c116856919360c7a494cf0f1eea3df40e283ff0e2d247e2be8571099a3dd49d18f7c8f1b248c494857d12551a567898f8327563de232fce73026d155e022807887db4b640214375877e0dd479e43bf808a02a48a780a086eb3cd47a28e471e75078618281bc80870ee40eb81e10086058c79490d6847f0fb420a8e80820f3ddc2688f72808703bc1dc82ab01324cc40f084630a16041c02181e90d721a543c685571e523bfa021c50b01de078402182ab02c239e40f441e18772026499882ab047e0dd401d83bf1e52155c813901902ce070c0f043bf838a056c0f043758f663ca477c8f2f1dd6057477a83af123108fe04c93310aae08fa12bc03b04f108fe3d9839708a6075c07783b901324cc4155808909ba142c1ba81c303ca1ae435b86b524da29448428ef50076028c050851704c20f6c03281c309ba103c794847720e6408c19c816702f2042c838891f05be0efc1dd865f0e2e07cc11f828904ae4172842c2ab07721ecc04c9331210a3ca4797508587721ecc1ba81c30556142c01d83a11e5203548134f2f9df23bac0ae848512393ca63d984dd08ee11740a84f2383ae33be26e851686eb0e5c22983748557062c0c781931e5e0e5c15587b308a633bc2ab9037074240ca677c2ab0772))) (q (ReplayFast.packedGroup 6 0x194c4de48339d2a18242f4860b0bde10b44e183cd17c519764d19399086e1824305843106ce3a52232c83308ca272c57584371241119641984bb097e119449d412b8c16223c305865d025625fc305864912f904ae095812302c605949988eb30f6307b467b470d8c922f2a32ec4370c163b92264c1ed0a2d119648d8940825724743058609106a07a4095846708ca13243d8812d12561c3448a86130576302c492851b0cba14ca3d8c4c91066244c4a087b11237251c21b864f1289132625f8129024e2752095c60b03d217c431984c9025624f4552815902c636a46f2831b1a860bdc73f8ad9061e2ac2264c60b123605640b1860b13b617c43198da91bca350c18d82f71cfe282418789e68257281c3058609106a07a409289310256257426089751a3e0e9c74a836708624372095c1e90c16182441a8a07024a04ac49883971a3e01fc33a874f0ca213224b1c21f047524c630586330c5e08e4702820b12620a1c75985c5085a437248ec60b123a258c25f89ff024a2b42690c1f5051a06225e2c3ef06dd27d61db89c981fa0fd46b049c3875e3a524dbc62f0bb1258e570860b187204b450648c3943204b4623483793ea17a42f7925d01d1203e30588370c1245c41058c4f118632b20f4c9c91386188c4b189f50c12182c317880f178a0e7c1d583a5189210f421883671d0a342c0428eb3004234540f489b70bb107a66a081230c6635540f44bc78c12182c46041e98862375c0c983d113f607a47444bc58c162f2455ad29f158927ce3258cd292d318243058d2092c718244f98ab5097612fc4b4857d12c52ad6304860b156a131c2c08976956b18243058bc50afa2f1a4f9c6090c1627cc55a8d21989e31742bf8bc8956b04a44e549f38c1226ac4de857f12d5272e4a384bd1589270e4e48609181629044e58ab513e6270a55ac6090c1629da4e5c9cb0512302c52085f10c6618bc21b85d905460aa415382f51cae34847098ab5097204a45754e13934619344e04d219c2638cc0fc8e6d075e0ee47388d0702ca00f46904e578c16119c4474ab58c162ccc630830f170d29063048ab5097e395c21b8a41134e39e62bb89a89caf12fc25b899d0ae6266a55ac6090c162ad421b8e3b0ae6416c6204e3b988613144bc49f393e62bcc2b88b029c17251c10589aa940f182c56b897d024a281a4cec4b7097e26725c0ca0702522752520cab50afa15cc70549cb9396048c31886330c1629043dd49a1896e12fc4d04a77989e31742b88c5693e718244e18129137a15c44d549cb981627d409186090c1629dc074937f2346040c4e58835170227cc4958a07097228625c0c573156a2e04705c4bf1361302e4fa86090bda17a430585ef071215942b5849b092a0a9c20e8c871cc6007401980e901060edc217836e9703182430585770afa4e4255ac6090c162ad457bc5770afa312a55ac6090c1629ee626857318a929de2f485ef070e103c24a480f824618c4319860b1482203c45649f58bd217bc0378073093527ce30589f30ae231740968b0293e7182c62b812d15f527c69bf85ca93cb289c2b88a2e939718c43198a41038203f407449c98c16188c5708c39025226324c2c4bf1309270e4d9812915f526de2e0933c92e717042ec491d8c1624fc48e812d12e5265624284831d4926064c0927f1349259e4a183c3235e178470549438786250a494c2bd05d3091c17449278c160c1c69242fb9ce600da12ac25505f5248e00f8b80923f015c05f49198432245e2d085409223138c90e48b5946e2ad41238af690cb0a3c40448018c6a18dc0de47df916a4bda3d5c57d14391e4631a863905091e36272937481f3013c07c46dd80b2370a35ed305065e008a35cc4591b6a11d402f91f28d6f1ecc26e869180be11d2340c30f05860b9233dc4510fe5195e20e81788b5b167c2a3455789ca11ea265c09505464cf21f6c64b13810efe63d89b3094e315a113c299044d0dde2a782990f55032e20380ca869b010419283dd069a0dd6076807c85570a8c12f427b881a0e4a13bc4e308f909ce1a08532847f08fc89f917f0aaa464211fc23f2272152c8a0423f8a9e15348c041e994560f0c50840c181823e62051c0a31f1d03567ce9037031e411a060d043031e40ca051d02d031e40e2050c8e1104e082c424404383ae1374285860b07720aac021851707da028c43580c1060a18ec11f80a1014e07a406a40cf860a0c7a050c1d7060a0c7c0eb8517081e017c077850b0466035413982610b3a09dc05081e5019e07140bc827b00761e8a13dcf051e1a1e4478a417985521722050c27704c2035407786b714a205e4050828b051a00ec7a342738a7a0fcc9be803506d610dc2d241798d7a4a2406a80ef1d25030607783b900860fb405181d710d6137402f82ab0a16182c060826123ce168c0bc80a70996035409b802b004a04448d186dd0512070c15781e504a31aec374417981de0114050867b0d021b3c35d81e5019e071c0e181c50dba044409f82df1bea05e40b390a505e642ba0bccf091c763c12060c0a307da0aac1dc850b01aa094406081d70772010c1f680a310d6017c15584dd0c1604dc018937d04660d841ad853d13b227c48df89c311ba18ec13989e5063227cc7d989f48183075c1dc804307da028c26e8517081e11c4155860b018203542858397065a) (q (ReplayFast.packedGroup 6 0x52c0a382d70006042c7ca82391c023e347c881f71f25395e7da87a784723e32391c47f0f4e040414d8555080e1c8c7238ab107063e6c7cb832108160f9c02a83690f661102391c7210e46477c33581471c9700440c447a7872e0ecc1da8f991f2e0c8c2038ab10f4e1c84008935c9c670b7c0c581869c5719249004e1b838e0a3c38b4de38a26141a6dbc28d1f2536be2a78fa09b4f12147ce42b384c60aca6cdc54b1f2e041c1cd8df322d6161a6aac54b0b1e392c6a0c4811f3902de0469188802b15542038e8f1a5e0df400a80b69a2346fc7cb4c9780da0404389cc9b04b702847d041a18ba215340d0808d011600347c88f8916e60bcc150826104b5068614680690f3a433494581f303f23e341308f91034237ac38982ef23f522862a688171141104e20980730a9a38047c881f921a62dcc93782630cde3e341e883e71f2e0c4411c8ed4902f0004006881698933e1c70e8de298171c8c33b92f31be52f1e7ce839f1f412f1676a8b4f87423e72568cad11f16321c08b8f89039a0c6c7ca4ad183862af66a18f88956315541918407070507de0fb8263041a2d34533cdaf0939281e9838c4893ff12fc2628c4093cf2e1c25c8b9e93b7223c8c2812d1fa9272e0af816502ce406a2dec0f30b792656861895d8c9224ee3288a88926324c413382631f5524c67d38265213124b6533920492131f744bf47e788a21f9a466c0f714f122ee7688ea90aaa389a459c06106dd229602d86090c16229209ec05f027922961978bc481871824305801f0185228614d8c20911b366c7508d6f132a04aa43fc87f0a9a153c756487f9c56152c70d486d87d60f4242dc05b178d213628a87ac8fbb24b48bc89d68fb3113c6d384d48fa304049a147c98a3e40fa3e2c459239916c630992de84ef09dc25284b7116509de45084ab1149038607080df0b990356227812708d5028606a80a10c92213209dc247012e024404a8093013e3f8c7db83c302ea21b206ac90910b60284015801b027625740c581370b6203543e4859b126210b43ec85810f890356484813b003600ac4ae818b026e216c2d882770122024c09280d484ef028413b87c9098a1f4445d88cd078622323e8c7b3086e21fa3e4c7d10f920f0c3ee45b1812e024404985b1127643240c98fbe84ef10c427182768f77024404987ba92bb216c0508091012625740db8e7c92bb04ec42d80910056006c04981370f7713940f0413b90b60284048802b0036024c09d81b71cfa0284311809310b6024400d802b027606dc3dd80d49277025c04880930b6240d2484c0a10c9e2422498c4e306c24702484c0a10c922422492c35b1a19240e26e8db690b70c6c49e47e7878648f426a40a181423a9a24fc26704ca413a050c0a1093e1f9c4138431113a1d7c3ff809f11ee00bc015801b11920f0c42d8137086e1ecc5c8485b90921ffc04b80910056006c456813d025a3e6a3f3c7f9093d1ebe2d191ba8183027c1f240a18142212442d82bb0056006c3f38c87124a1ffc09b81250f7e1bb437c893d06360c2404b80910126240c0608e971f921ebc2d881cb02b6495c81e4925927a0c1418d8d10920701d4481815702c24202481d39b2055221e30f81431cd520be22891008fa7059484947af8c3a0b6416d854f0f5d1dd62cc93728147168464b40a18142038449e80a325c24e1c24fc9030c96243a060cfc70181028e49e80a1093e028c2db87d3104e08cc3ba449f81be0254049849f08911f4e29080e1012a024c11a8541253618dc8f585f924d11dd604880950e5724ec3958edb04c63b7a395c26504ce3ce2302c2370ad5028e0488095105d028606f80d7003600b405088e1010a181447482310ae224f42db8849072e1f9c015801b06360bf468887ff026e04940514605927a037c04a8093089208dc24fc5f90fa5028e04880931d2e028c060854f21a6162c3ba86cc8793098c7c941079f1a14c47cb40a18142041c1e4854f11d10f2606f80e10b9a037c01682311ea2152c47440a181be0254049893d014217e422440a1927a037c04a809301420f242b240a18142038406f85c88793180c22440a18e560f240a08107003600b44438605093e1fe4050821d1172121c7a04887812a24f406f809308910f261e4872b8e56038428285090c4240ec470888712611cae070872b0a0a23844648925110e24c496c8db4910f10c4481857f0856221a498c8ad11c2041c017801b06de22741db8347110e0e7c7b6492589be137449888f68e5700ac0a843c99cc60f221e7c47f02a10f260838f11012e3c3419480931dfe101426885490e560f3c49283c88e5710143958e8f070612047874941812a024c370493d812a024c2db86e185fa0be21dec6e1077a05fa49dcedd1e6e09a47a94931915a238404b802f003622741b7834707863daa083c8f7012a3d5404b8f730b1e3dec07080df020e1724218889d124b0f0c464410781c214140498f21012e041c46449218b3e14fa1abc45107864adc3bd859084ef36d413b835712c12476328864f169d246e3248ac68ba72e8c2e949158ca62baa489c41b19f122563248b04906719244df465d8ae626c2232cabd15de15dc57841e989a22b92095c12b03d2119c23281290cba192409581e908ce1194094865d096e12ec4d2896d086e197a32ec60b131a197428588951066) (ReplayFast.packedGroup 6 0x1a42a980c5022e3e24045822910424a240e78f95002a3b540088f8b0dca0df62e88fa0802b031403481171f12022c11492c30242039c019837d1f322d3c00a437d892606141c78549072e30820e7c553034306847d040c58242039c06d81171f1208a4012802b018a03440e781c3039a3e7c7c58f95193600441528fa31daa3e3c0db8f9904a72d3c06541b7801a3e82090c1b702423e6c01983d88243104c7d18403005600940db80e901d6094c7ca84611f1e01a408b8f8901160464114810507aa3e641be8121062e3e7c16f81cf24c205fa1bec4131f46100c0158025036e03a407582531f2a11847c781171f1208a4082837d0e290f562098fa308c23e3c2aa83d4882700ac01281b701d2094c7ca811b023200cc6948d2725c217242a4855d1f320f547cd843507a50f560158025036e03a407584611f1e045c7c4822907fe1a7c5e3938a86fb01a404581cf07aa1aac18b82df02fd06de0db837d1f220ff406e82531f2a11847c781171f1208a4015840d0d0a103c7cc8fa31f3e15540e780b6836f118408b8413036e3b5407a8f92836f3e242058f9b081e3e7c268840d1f4600440db856900223e2c7c7840d1f32155450781dd13250df608b8f891086102c08b8f89011608a41fe84611f1e01a41ea86ab082e3e8c9618e8f020a00c47cd825f05be05fc7cf84191f3215541948bc706f9105e0828031083a105c7cf87df1f35094e08b8f8902320414018830904a61ba435584ff083a105c3908f9e89ff094c20981171f120c242308f8f023604640188d291a4e1d742a4855d1f3213fc489c1cd045200cc05b87c787fe0f647cd475d8b9a094a390cf9b02fe0b8427f428389260a0a374c11904a6045c7c481cd011608a42308f8f00d2104c1ea83fd0dd21b2418480311f260adc2e785cb0a92434c27f4413804a00ac075923484a7045c7c484611f1e00940158fa304a603ac074840d081e102c7cc8f9f1f3613446a0841289ff158c7c844139c8e104c27f42539f46045c7c481cd08c23e3c034808b0452094c33383d525861d74747815308fe1c847cc855527120e0a390c47f022e3e2401980250056124c7cf84ff09a23e6c68a871d885e0f42333c119022e102420384031f3e3e647cd8121271d094e2a48fa3022e3e240e6830908c23e3c0348119045200c42b18f9103f20b8433382530b1e3e6c05b8119022e00cc012802b07fa102420383d31f3e3e6421781211721199e04582290cce3a24950456384be3ee412c4461823604640188d291a4e08c42308f990ab7156c2b1860688c3349c694811b023200c411884611f46152408b8f8904521c843e3871d1da9210e0e7840f1f3d1c7620381050062102c2078f9b1f3e3e8419484d107460df46aa871d1f2249b43efc17f05be097a3e3cfa3080e01ac04580111f163e4c7d081c301ee20843dcd28905611c86012802b01d239f4015802501d203ac6938d2902360464018823108c23e8c2038549022e3e2404582290e422d3c943472180560094074869f83861c8a2acc2371da90ef6012802b02020ab2114c2291f460a447c9422988220a2401883bd04be08a21dec02b0512009434f8033003a34a46938b37077a1734230c55926650ef601982df0d3e0a24082811b023e11847c383d91f123e6c2e685490ac23e641de87158a123e7a34fcdb71f1d19ae20b83d884470c6c7c5407b81e6059c03d410b9f3a0404207810b1f3200447c5806d1f4202841cf80e91f2603dc3358c97054e0a8c7ca8f8f1f22071c2a790d30d9234bc35d86e703ce088c9ca466b9f423e647d1854b1f2601b408080a101d219ac9b38235045e3e4413f8f8d04c6296a335cfa11f323e8c2a5856912c9042e085802102970404042410b883201b496d810b1f1e3e84050810126f5042e0088f8b08320e3c2498f87038a11fc96d854900da04040858fa3192e3e847ca80a105ae03a40a582a30d3e3e4433587b8821700447c58f87038a042a362c0111f1605747ce429b853622822dcce1d1da9154e07b80f51f16004476a42b185220ac2209c75d0e410f261d58f9c86ef3b547ca828f01e608cc7c687df04c2098c7c8820304b1003603980a101d2380414482a51f223e3c7c981f9001a062407a86cd0e2a16e42c784131f350a0e20d8184818f031c2a486d104533e441458f92818f031c6ad803f04663e32107c2a70836171a0a6cf970646366a083c2a71225004611b8f9d029a3e3c7d080a101fe01b41dc8f97074a10440088f990646041c7c88e0105463e546ac8cf91f3e3e1c20282d706ed041e7c78fa100223e642a7814d07723e5c1d280a100da4cf41548f95020e434c7c386cd0e4a1f1c23f8152820f0b5c38f86cd0e4a12143e3401187663e3c0a680111f2207e47d083b901fe38d40428f8d020e008401c8ea30a92434c36286bf0792083a0a6c3b91f423e3c7d18f9704523e741d28239029908a67d085d11f2505367c681072719004620d80ff00da0254421400d8142153c2a68f9905063e8a005c1d100ce0b5c00592c30aa634bc00882288017002c006814c9d4f02340fc8fba9d2f3e8c744c40708063e648fa8f9a9d0339c40f34e7d82023b52738c15b1cd7321c7c34e578516098c3ef472382063e2a085c47f053604043918f99081a042c72b81f78a9a3e82085c06d0d8a1b2433386bf23be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cf407491a31f1610ec0728f9f16220e243d240e58392390203fc0671f3601cc7c78ed51f4202841cb840d080601fc07480eb0206073c7c581c503862af47c3407f9f423e3c2018ed501b600347ca8f930aa6073c0e88ad11f0d019e7c783af1f2e019c7d18f931f423b542a983110f7219da033c33500e63e84050871d1daa3e841d78f971f260c44337926f11ca154c15482a31f2a3e4404690d30e3e152416b8f8705063e7c4088ed5019203440698fa1014200542048fa300ce08cc7c7807f05523e546438c4880ff3e84050807308123e8c06483af1f2e01041cb807d0cea1aec0688f9d267a3e2c0b3850d03cd019e039840d04760a9c2b089f0804b3e2c76a806704b60092033c15b0192034400a801925f219d435d8e810a1638a2012cf8b1daa3e4c0338f8f00fe3b54012811680ff3e2c76a80671f1e00947148f8b1daa056c0a083fd11da468c6c28f9d162215842af8f99221e0ffc242895f1f360ce424d4067804a056c06480d101a600543c38f951c52142c6c28e8116221aec2a49346804b0a9c1548f8f0f0e3e5200ac02b004a00cc00a8f8700fe3e6403383fd080e10141ff8fa31f3e3e6c1e991c506563e2c476842b1f3a0a9c154815d1f1e3e4c7ca810b0f0e3b52033c0151f0e08a40828025005604847cf81f7023a019c7d18147083a03a408181011f163e4c76a815b01c9003e6d7800e80cf01fc7cc80671f1e15540908f9f023a05fc0fb80151f0e08a4012802b001e07146ac8f8a823b07dc0338f8f00fe3e6400a8f870452047408f8fa30aaa002c7ca82a11f22434c36687251c8e2ac40d0411f83ee019c7c780151f0e08a408282a905463e547c881d105ae1c42033c1211f3e074c14f8f91011a08a47c98553002a3e1c03382a51f2a0744961929101ce041408f8f8b11f21e242ac411f802a3e1c03f8f991b4e004476a81d31f26154c00a8f87054a3e540e8829f1f220234114811e83ef01fc7cc80151b4e3e1a0e9c1211f3e05fc03f8f99002a3e1c012802b1ab2103c7c580e9038a040476a815b1b4e01fc7cc80151f0e08a40828dd506f6023c1ce81a19a223e6a0bfc025005603ac8ed41458a9208c2090c1451f1e00547c381d300fe3e6424382291f26154c11b823302fe3b547c6803f00fa19e4090932d0e4a1524863417f846e2f120a2c1451f25051e0198146828b00547c381d300fe3e6424381451daa00447c591431f4105262aa800e828b154c00a8f8703a601fc7cc8487045200cc00785551f4605140a3c08f0cd63e6a0a2c0151f0e08a40e9807f1f32121c08fc1051c3a3752007cd67001e0e0a08ec5531f25045e0ad837680ff00547c38067045234a4693807f028a045c7c785611f463e8408e8f890116072c08f882125120ac47c9411f80fe045c7c7822f004a00ac07582ac823b047408f855a822f045c00a8f8705ae051c7ca81c50445051e7c980151f0e045c16b8f9502923b540a2807f0a9208a408280330aa605fc20d831b1f16056c9a391df028e11fc1c78397102e30820bfc553028a00547c3811705ae3e540d08fa28293045c00a8f8702fe00547c380111f1607140a2807f077a152411782a11f263e3c7c885531d4d05160a28ed5022e00547c3814902ff3e5416b814b846e3e3a0a4c1451daa0ff4012802b020203a41548e96828b005470e814501920a6c97c414580660ff408280d1002a3e1c337927d028e11fc1c78f9d1f42120c7cf8f93028a10e428341458cee4a24337926f01920ff403f81451f1e15841588fa2828b01fc2a48117002a3e1c01282d721a63e547008f9080ff00547c38105006610340c2839108fe0ecc76a8e1d00fe034406481471052046a03fc033081a0e441d98ed5075e3e5c02080151c3a0e5c0c2847f1f0e04140a28f9f03a6051c8ef867500fd05167c98033081a0e441d98ed51f4200547c380250056154c0a281c503a23e2c7ca8103193600347d14145806610341c88397030a11fc00a8f87045204140a281471baa477c0009360828b005470e412184521b447c8808d265903160628f86822f103400e81170242052c76a41219f26154c0198117071e00547ce8e1d0242477c33a8b791f41045e00a8397022e477c33a83b31daa3e4c70e855325f1046e1d78e1d1f424bb47cb4117802a3e1c0198d291a4e046c7ca811701a207140e58f8b1f12004408e811f1daa04840c2855d020606dc7d14121802a3e1c082847f1c3a052208bc0151f0e041408b411b802a3e1c08281d1022f0514062c6c50b7101a670e92f8802b08a40828033022e3e240458121018a00547d182a905460a9c7c98f951f223e3c2a982e100d2046c0fb8f9905063e7c3358f9b02fe100493041f7824200547d182a71f1e07dc1518f9103f208a46d7818883ef048400a8fa3054e3e3c03481171f123e4c2a980c501ce022c11480331a5e1f1c961411b824200547d182a71f1e0a8c7c88f930aa60aa47ca80e7022e3e2408d81191a52349c2a4855d12263e6200acf93002a3e3c0fb8ed500ca045c7c481210aa603140458229045e199c41092890aa608d61588fa083ef045c7c48121002a3e3c1528f95053e3e441708553072a08d47c640158aa6031408b8f89011600547cf840907923b540fb8553219a1e9a1e4c0c5039e0a6e1e48fa0839f0a6c7d04015802a101c1e58f98802b) (ReplayFast.packedGroup 6 0xc7c88f991f421b4406385491f36354c688400d9b6e0002001c00105163e441488fa3051a1bac7c74001800e040c0008011001a3e6c7c5800f1f32045c7c38ed5002a3e3c001866f24fa49bc03386d706e211fc2a48e4b0f11003608b8f870022100c200800c80073e2c00a8f8f022e3e1c0088ed502b6001c000800f1f3203ac03c80690236000c7cb91c708a6152423f934723be1e2200ac1171f0e004476a815b1f2600040078f99000e03ac00a8f8d03f61b647d08fa300fe3e7437383ab13d1005608b8f8700223b540ad8f93000e03ac97b81210cee4a247c98001001e3e6400380eb0dd608d47d1400f822e3e1c0038011080e1014081800d9f4600947cf4001801a00a400040058206001a000c00f00023e3c0028f93000e03ac0088ed500ca490c01c8041007e00547cb4005811a022c7c88f8905e6228a000c11700223b5470e800f022e3e1c00380eb1f26000433a867706361aec9448f8b056e07141124001800e03ac0088ed500f200a400080048053001c08b8f87038a1c8a002cf93022e3e1c00380eb01ba004476a80650e2e4b0c92191130cde34bc002847f25f206241cb83790a920e4c7cc400f9f26001c07580111daa019408b8f871f2a074401492c325221c5c35a80491f1e0b5c0074049822e3e1c7ca81d100223b54032800701d600a438b866f00d23e5c0248039007e00567c681fb000e036c06c80d700223b5400a82310a9200dc890832d1f363e643cb8fa08093045c7c38f9503a2004476a8065000e03ac01480150092490a034c0111daa010400380eb00223b5400a80790093040c0854029800e3e5439180111daa022c7c48001022e3e1c00a815b1a72062c0c1400f822e3e1c0e8800701d6004476a8065002a040c7c58f930e3605f47c48e330b79003608b80c480170cb41c74007801e001c7cc80731f2601c47c7828d00223b542a98065081a002c7d080a101d20a8c7c8808d001a4b0c05b88e50a920c448e38f96801b002c0038f9900e610347d080a101d20aa4014400b9f42002c7cd8fa3000e3e64206800f1f2601c47c7828d00223b542a98065001a1f34014cf95081a07440ea81c71f0e3e7c7c584931bc5002e7d1800f000e3e647c980711f1e0a340088ed50aa600a47ca800b271e0dc41cb8fa1023e228424981d51f3d002e03880071f323e4c7d180291f2a3e3c14680111daa154c00a854900160e240a8811e801701c40038f991f263e8c0148f95001e3e3c14680111daa154c36b847f00163e1c2498f9d1f3e07547d083ab114100a60038f99081a003c00881b71da9003e74b800f1f3e3e4c0388f8f051a154c0088ed5022e047c7ca80071f3201cc389400f9f2601c47c7828d0aa6004476a8117023e3e540038f9900e610242008fa31f360aa49494007802a003c0688029079e001a007c0711f1e36bc7c9828d00223b542a98146800f00a4037800f07fe001c7cd400f9f2601c47c7828d0aa6003a003c0111daa4a4c5a78f9300e23e3c14680111daa154c0658fa31f420a8c2a78f9121a61b3493787250cde0dfc003936280530dcc7c980711f1e0a340088ed50aa63e1c014854900d23e8c7d0841101420e8c02484051f3e00942898da701be3e5464d8507223a3bca06fc2d7044e1b2493791df0cde2a3c001936280d3004476a8f9300e23e3c146855304a500a67c38f9300e23e3c14680111daa154c03280291f461554203814911ce1e7427d8717000a050c59f40299f0e3e4c0388f8f051a004476a85531f42153c1d188e70f9e1e5c3ca8f9b1f3e00940148f9121a649bc33780688053132c3c98029110610b43f64071829a3e4c03882a71f460df4144829f1f220a947ca80e70aa6037c07286e327290396046855300223b5403287171c3607547c58f9f0a26141206fc2a71f460a7c7c880111daa154c2038f99075e3e847cb83110cee4a249ca4071829a0a7c7c882a71f463e4c2a980111daa3e842e880711f1a29e40a5858f0dce3e6c47291bf06223e5a038cf93029a3e8403880111daa0a9c7d18553045e0dc47cc82b107464a24605407183f63e4c0088ed5029a0a7c7c882a71f46039c06f8071002a3e6c2c780e506223e5c0308037065a3e641d1854b045e2faa0a6c17f029a3e620bfc071081a096c074414d80223b545a780711f423e4c2a980111daa028407484111f461ee4605414b85160aca08ec443023a43620a3cb4f078d042e7388f8a80930e8c1e340119f2608e47d080491f4602840368101028e10340748f8d02963e842e882890aa600447c5854d03ea06245b98d2f04c61b9c7c886e505423e52024cfa1014201b40808147081a03a42a98015054e0a8c1548f8f1f223e5411c8f8d10f20e540858048828f04047d080a100223e2c0368f99028e05347d1841101d20a9c15182a91f1e3e447ca90d31a5e1b9c2b787a6829b3e647d085d104720ee40a6414782023e84050806d0a9e152c7c78fa3054e48d2090ce571f21047e7c381d11891047622184df088d045e00a8c86820b0e8c6f940e580e219dc94480a101d20a9c7c98fa300ff154c15840679f420ebc7cb8ed500ca01cc00a8f8f1b6e019c7cd807f1f463e4c188866f24de04147ca80e51f16132c7c8871f02170b5c73540e58aa6019400a81c701ca31247cf849302a104167d080a100e63e4c2a9840d0552)) (q (ReplayFast.packedGroup 6 0x38a256c65117b90a0e0ef84ad05052a9e0ba8d74951f1d8c3bb92ac950f14642c9497588b225d253ec2471af929e606d8d3294b7029c52d90f702be422a52dc0a71e55290e15e92aa93232dd44c889c6941f370c4f8d22f03c127a61e5831e933b4e5c1b549939e961c0a4c8cac504162972238c1ef01d1006600c84708e37006438d479d80321e721eac01907a918b600c862c812f006404b41a18032068227cc01909f125d600c92fc92cb00649b5495f8032290a4a1c0191b3d24c600c8bec8f1b00643c644cb8032132a489c01924f1242600c933c891f006424740e58032039247fc01926dd23e600c912087f300641fc48ed80322642462c019118910be00c842e91cf006459b481580322052428c01910a1235600c8e00916300646c248a180323562448c019193503a600c80e8911700648d14037803200da441c019233d220617681a690f70e4c01348799b7a3832432c70126be06ea2dcc12d0b71212e3288b1a908704a42dc48298232321a410c65117b5206605f884f00ae11ea35bcbc918ce2f9a33cc6790d6d0d4e1a982ac902f05a40d5813714fa04e2408c2f324750c8e19193588feb166c32d452f813e09c200cc0190a5e192444588ff0a5e194421b88d48a5f4154297843711fd1fb6395911902be074a3efc307016a1f662d182868f9f146c2b885328f9b07ac43d47c780be2afa3e2cbdf0afe32f23e1c64917411ee616182bd154d1e9e272847c8f3b1824313925317d911c63058e7308e20f523cbc649234d1e5604f80008f272a1c3248a888f1f0dcc096854c8f1319245fb47859466284427b8a0c8ebb1944655452b8c2214aa03fc3c30fb101c603f80708e47192c66747218c92193c616406789ee019a38fd10d2206155487c471d894a3c5a38dc09510951c565dd8c0106863062389c0f511020c42388d1f7195d1bae27684eb17a5196e3058b0a85eb0bf417a42fb8cb6475a036c06d00a20bea374c00120c2099483346df9466192c51746d998fe192c641449f893e000236bccdf19ce15c466946cd98c212e466046c995262a742b88a8a8d8b00f4079816100f119e623f896117be12b44b5433999ca329c66f8679185d0cae19c832a8d6f25844c68bd1098631b235ac6370bb1085631b821484e715d428d82728d5724443008db0842b176418386370432085468e469fa632154234cc0a5252e4b2a16bc219251e176410ac21513920b5a349c15d1dd519e628f89428cd70b8485346678fba2424504812515b1196e96d911c8c5b084410b80368c1b47f409e43918ac20e4421b85ca8bd711646e645c983ae4af22dec6b1245516e680e92208b5b16b45c08127024a2b5a2d6c97d125604b44a3455b816e26f22acd04b26aa42522a9ccbd097231722a6ceb505a1122622884f7091114d63298c2a8a57184c3068b3c8a4f19346414507961a187c5b844ff9dae329a27dc60b0f8913be07a92f889930c1499a40278a5a009a0d3c52d034d048626f812081b3188406c420f8ac2083a242c4e325d10dd601d837488c318849bc445f88163722229c59d1e9905a60d58168888f116435b441d8be617ec175856b083647d40bc80228833137423e44178c5a2d0a20ac0f51ab505660ac8f30882716847fb4337865a0cdc23d4407979a2f642778bd487ab017491241cb83961f0a1e9d0cb21ea059c7934173865a05ca1e7c59d124d0f2e1848ecc879307f415543c782464ad21dec389073b188422c8494872b138426443938b4636721c1cad31b990dfe3de800086fb16748f3437b8c1637421bbc5a106063fda1b9c12d08dd0dc629a883104b50d66652817514610cee0ba8a3286730ce466d85b319c10ce62d585af19ad0cae66f8ce70b52339216bc28704fe0bfc15542b38b3a086494d824d1fed0ab6271847483a7074c4988fa88537126c0878be28523050c16e42838286053212dc2bd05a108c6152823084a711646da847500be0dac019832d17c508d61878a5484530b0c3c7422784161d9437787f50a69089619e81231ffd088e11282231c5210f432b42259c520aa420e9215086e1722111cc9b0ebe38a20fdc0c70a56482c68041f986b216b20fbc573116107d602f8e4306d9074e04c8931212e09a485041d181f602f20e7c12d035904260848692836f06f402b81ba8343045422f41838a02103424b417f8b263a7c172417d849a4b8417a416981f602e602b80b8829b04940b492270f7d05263288c16828f3b5c660400380061a6408f85810af6331208fc699023e333a090c5e90be6436208fc52d0d32206208dc33b07ad045e2cd91aa8217167410b828681cb4cfc8ec8d9f10a24a5206fc307037503662938f7081970e247ee40c78066008409b407f85aa01fc25f84c5186103164ce8e3a812f025c20a80e8800f001c7f98fd304c63fa205bca2f024a2c0a03fc2d518da0b5425c8c3880e704440c1407180e2268c4be84a1131901c603892dd12e901c625b889080df479428340698c12420a033c3c3193a19ea024c459122100e6096901d08dd00a62fa85f71b5500961238680802b160429c40118602189c3058d24801f168410c9130801b064c4324007800e45341339122800f09a4132911a800b0fac36f8dc2800717ac3c2865b17ed00060068f8f022e3e1c0088ed5000a3e2c0ad800101a6001c0758f930516) (q (ReplayFast.packedGroup 6 0x2ca44f18a4b16222daa09fc60b0b32137446e91d526564a6c05085210c421ecc9c3838d003204fc2e085ff08921af239fc6230e0e019c8ea83650b324cac2908d1125360284305873f0c4e0bf446e8fdf09f611cc3c585d90a0637bc2df92450f5a0ee486b89811f011cfe5e287070402019c2908d110c921944953886f230a269460b8a89166e2e821c5c7b317d60e2c14d47078e7e0c1403384e50c92160423481ed179e2d746668b9d057610c45a78c1f06121c1c63b8ecd0df61bbc3a982cd024606ec0b78eab19251cfe324858108d22f3c5118b5d199a10c460f8c31173a1f04379873319261ba61e183e088d316043cb406780ce11a4772460d82720002234c62308d111ae465933088d3019c71684690412019c3da85210b06241c324846b035a26fa235c33d067e2484616446980ce38b43da80670b064aa419e89070c922dbc15d8eb9025226fa033c0670e1a188c03387b525364754104833d040219244fc81cf158d019e3da800f08d21ed494d91d500c208042cc860900ce23749c385bf07e221341b491fd0c1a0ee41198c8708c20ae432490d712fd019e3da91d508d20cf4100846b111e10c4033864915b230ec62d8a0914da2e2461f8c0505762af2033cb2d16462cd45988067165511ae3da8caf111d11a63da800f09761ed494d91d504021664304846911ba4e1c2df85c113920fc44268d8923fa183411c8c870c921f7486b86e9127111a625d8d2f0f6a4a6c10491d5067a0804699843108d619243c784690e7e1d0c39986f721b62b3c4eb80c1147911ae3248b3d155a2c544f182bd08d534ce3da91d509760cf41008d289a5f1ed429086212536475403080a10b321824697862723b224c411984609a5f1ed48ea833d040232bc694c6490ca246144378039174132be2908621071a4a6c8ea80610c1210c41b49397178f49d435e4bc58c9219445a94bbb8b02160c6f047b58f6a19245dd8bcf173a12fc0948bc5014215f42c08bf926a216fc2e0865117ee2f1a3dac64917762f3c3118b9d02521ed45e2cb5d17d20aec2c18651059a334465786f50e82418c218833f183d1ed65ce81290c4615f42c08bf917ea297c10586510f6a2f145f04d27898e12ec4bb4d2583da038a534cfbd0475296652c857b14d134461b089209a030d6c26e8cb295872b0c2bb926695872b0c2bd8af8996702842a18cb308e933766e685431967116c622c45d0d5906b609484bf035926862d091e692f7268462284c512f530ce56588ef07862b8a356c21b042600da2a1c5430a8e18043564c0781b6039c2224adb863218ea23dc01d06ca30cc9958609014214fc30085fb0bea11ea505c1330aad12de25b84a5180d1e3e227844d15b61794227844d0f1e282a655c4bb251930d68008284986702842a3854106ca250a4c3c3611b962442291c52305f5261621a842301d1220631388808e8f1d1c4c28c3292f3261c61a84b312f1261e25f84a5130d236e2c088da9337266c25b8976993b0d3c4764c9b8c92319a64bc01d017532163cb857318df19243288cb698cf2fa42bd8cc88e231c446424bf18c922fc2624c12915e9310640f8022871b16fc1c6856492e702844b980e89863288c546809f183d308630586070c5611da60cc427087603a2605ced918812fde21e80e88d231a4423b4bed8c6a17625f5c44706d617aa5eec3b9047511ee1ea847a97b7018494c4bd5898e2f4a5e7cac70b022bd25e3ccaf0b022f825ddcbcb0b0231425cec9ad0b0225b2553caa718de13144c74aa789564bc24c8c64919b9244e3288cb290d72a9c2a84747896612944bb473d8c9e37822a6c64f0eb911ae226812d0a9a11aa383c62104a51ab631a847489170fe4489430d84522fec58f830d233a27dc5ba8bfb17ce122c5eb82c3061e05d494087070d6213d45e884f708a2486a27ac7b30bd6048c5ea448b93ee2f245eb82c30c3205d422792810e061cf41c1c51d17e50c361148bfb233a2d0c1148be717f62dd456281ed09c20c1458f830f061a26440b781e1036e4c02186c1ed1ece0c5c15493508453192411442e788b20e0c3d9422996422d0c4358b77178e2e745bb89f904520c341738bd2861b12cc4b6422993f22ddc11482e78f662eec2f5812317aa1ab437887bf158d08a61738b77061a0c2c5f48bd317b227e45bb896d02860b0c309817508a2122c27a82290df61d1c3cd82dd091a18942a7938b03ba05345634229845214745fa42e793f22ddc5e787b3177617ac09182e70e0e1ac45eac195008606625e7cb7713f22f4c161896d1d9a1bec37787c1158d2f1e5ce8bcb17d22f1c5e6c4bf12d92f1e4fc8bcb158e00e41a38bc588622efa5ddc17517b121ae4358b798c922e72435cb4316f22c843248b7717d22d3c18482c3060a13845fa896d03da2b1c4328bd30f6617ac0918133067a0ee46438fff10d60f3c52f48658586050c7668e6f0df6048c4324b798c922de25c0c23d05c52de65bb8bcb12da12fc563884317b113b620384ed09ee2f3a5b9c307016a139c0de4b4f83da033a5a1ce2d25fd2c863248b20967f19245f44b37813e2c6e0ba91ee96230af455ec24715792416123851d1da60f0c3bd92b912092c2e28e87030e0a1d9c31e877d0a6e200c1ee859695a30cf476041f7857607da55fc60b24052af61e1845102ea3c2c26d4ab1879e) (ReplayFast.packedGroup 6 0x77494d801723aa0d441af833d0142109c9a6843b270e170421b8d8904e2188c694888e84e30bf424541dd83ba478400b41dd83ba005c21b886e848b19444ee41dd848a032c00b84370c9219443cb8a47182e2a2428e809f22da1bcc31e87330efa200c0ee8bc30b21091600b8437178907762c783e0819710b400b40678c42032a01cd2a507c5005e0338e2d002e019c48d40178072080400b4039848a0c04122806703ba00e2122c0670c9209c41228a5e84e3192403389f8848b005c122827105ae019c1c68649013e0d645ec896d16362dda1c6c64900ce2efa16bc06716f109c603382450072005c2cc932b0c16028458e8a3f13b22c5c99b91d9013e02fc01b827109ba252c092800102222c641eb83c31f7e352c0ba863b05fa2c22138c0671095091600b8599130e00e200bc0170ae60e3200bc01717e2019e01c80170b0215ec0338ac315de08042c0857b15de0c042bd89d30b022bbc99b8271017e188c2bd8a371592027c2c08aef0b3247641228359116a09747f242458af60912138c57b08620912033c58300ce15ec00b89908487167c4c3406784e2090c18080668487005c033824305ae15ec246864919b1123600b848d0c9228a2246c431002e192454a8c25136a027c3e083590eea1bcc5d782090c7a4b4a16bc57b0c922d92033c0170b02326a01cc0671c5a019c01c82d716f20c1c2ce8017040208a498d85f10bb210a40be42d780ce00e416b83010b3a005c11482ff086217647418429049a0d2661a828085af00e42ce8067002e12b42b982d71041019e01c80170b02160c2bd8067198a2be45b08c550c12168410c8919057612ec2a385fb067a244c1938d4f14490c9e0968eb880cf00e400b8067064e167400b85d908524b845a743278b3a15ec2c08349064e0b5c62543498b3a15ec2c082d715dd0c9e2ce82d7097615ec2c08b5505760d22033c3270402005c0334327802e019c01c83018b3a0b5a01cc3011c5a005c01c8301064e2fc42b98359071b005c64d432796f20c06311857b0b0200e400b830115de2b0c1ac857b18dd0c0600b83010b0615ec4c843018af6160401c801704860c9c270862706021edc3248cc8864f0c9c121857b0b0200e400b835918950c9e121857b0b0200e400b832705760d241acc5990c12189c05082fd239e10f421483f9063d0d262bd8581143a04b475c8431067e1c52193c9df148a2d5409686090b32237426f8139164a1ef43ca42438af6005c6374039807208a400b824311de2b0c5608a3515462abc123851f0b320b0c2ec85a702fe0c3c5634243807238b41218039040208a2121c0391c5a00e43868039048610c43de864914be27e45df812d013e183201cc623007215ec00b864915f900e62bd8583002e00e44c88271802e1924100858118cd00e62bd8583002e264400b824304e215ec2c08039189629645c28a0318a64e1c1238171086230043de880a8073192415d8431064e28a401c85b9067e3032193c9eb16f604b48cd42718af6160c5878b2f13be2d8415e812d0862466c592424396f2005c2bd8cab002e090c033857b0b06005c1008912848715ec00b8243048b19445744243802e019c2bd85830486244c9c385a70ca2310c6588b9b150628541238039025a1efc19e86f321461df454342438ca22d2a033c65111b5005e00b800f00cd03ee07d828482d71cfc95f4067802e05ac03381dd9c5a167411482ff0c4e0dec5bc413f81b627f200bc16b1c5a188c00b813f06b104363d980c717d5005e311816b0452005c0d38b3e802f05ac1ac8067045247e4590860b09ba23742e7864900a62fa44fc8a5f11122f3c5fa8bbf057645b4105851d013e25b446786f30dea16c48f7812506920c9c31e86b1021a19640cd8271048609140ee82b72512005a1accb7902d705ac007878e859f168c32d416b8c46019c2c1838d0f161f741ac89750142182c26e88dd0b4a26040b588ef159625145828adf0f062b8a0b5c0a100ce1e2c1ac838d0fba182c26e88dd0b4a260437481ed05fa160c58082bb0c9209044df8c2d1902050c65283c308a205ac98581bb03820f5c6a18eb321224b1c812416b82460b3c37686f50e8a19b424683a302d52606290862108b2111c2f583550f390b3e0f685210c4e13740508123026a0b3c10492a906aa145c473840f09f61422374c38d0fba160c4ba8649120e090451889bf185a2a7c3e0809f0de61ccc3748ca486b30e342c18649160a019c2c1838d0f161f741ac8981141219240f6830509ba2edc4df8c8110ca0c240674a0983da13743d984470266283a4fec317169d26062c1838d12eb19245b743598b060e343ee8649120e2dbc5188a9f185a027c4df91ef06b22eda405c09f1fc91f76033878f0f6b1484688478f871a2eea3c5c38d1dc111a64778a39156e0094582438d871a11a42ce93510b7e10f44b9473f81fa0a12234c469001e0e32383c60b12e90f96759823a871b1cfc3838623027f4a6c033860b0b32137446e8c6523aa08042908d11109e082409f85d90b4e16fc92a838d0c920f9451689fd13ae273c4f78a1321b6091c40586f287cb0f944778ae715762b3c51e83c30893091c04f8fe287cb0cf486d86f30dda1ccc4d7844907ca010c04f8131029a24e2224d135185230445bf817512510e362908d110c922cf45568b49162a)))) (q (q (ReplayFast.packedGroup 6 0x389428d8cd68973313c25c8cac834300dc0d0810f09312ac6778903d1e5a055c84747879f963fc47738fdb1f5e1e1c7fc4aaf893e4132556c0850d152a9e5ac857716a92a8e3098878950f183c309864f16c12a0e5f98bbd07862f5a374c6e9242129ee116823a8e57074c0ab872a934726ac1a1897c8ab315644d18efc94b310f471a4a4f974a091c54543fb9eca0fea526c44f18b1241662c8905170d28fe62e85ab18c11b5e36b8a3f189d291653d8c5c93df27bc5bf809f14ad28fe19f834318391b5e1a08343180519b633686d6947315c44de4991a2aa457c1328ffc8b0316044c84583a2de454c2c791728b03160c2c089a8917315c4549466d8cda15dc2be8cc8915b2d5c649427784ee22b446984a1117128de0508c18946b19444d24a298ca24bd2512d0210c92052250ec64d19691b3636689c08aa7154c4de4a15868e317227fc34712f9051e76b814709fe13ac6414a138c922a9a507c5eb065a2faa505ca8b0afe2a72504cd150ad9280e96c84988d2f189c9388b4e8387070c0e2868d25461a5a4fcc6eb246527ae8fa8be30066293240dc4d11efd15662ac816102b640a22b6d1830ada45dc40d49e987f24c22497c92f14d612f449b49df80660db24eec4750c6a15124eccf83217a442480b90f502b62e62489c9131351274e5b8864d16a126d659f8be693474d54789407380e647ea2e5c4110b95266e6048c2f09ee303a4c8c9bd0afe26aa4b0d27b154119e64c6899709ee2702254c67912c212a24c5c4dd23cd261e8848f8302b642f24bfc05f06d925e6650894c92972de48d0407981ea0adc97d80788dd7193c3248a9e89db036c0f8440789da101c3758be0928303cc0f3481b8ada206a498c40f0a2d24863258c2e898731d464884f719a512a649084c309522632490c9a3096231b248dc361087d244e32589ac920b091c53548ff8c96339246dc35b19b9236628c8d94916b148449048898bc211b22e4d33b0b9221aa43dc4370401219e5ff84ab17f914ce28e853310cb4b34332485180e647aa27dc52109f5212e09a813312850e2e3108459071520de83e8f8302c24422410c09f048e3fa2291c5210a451f36273887a8c230c0c3e645078c22141a244c6170911202e3cb9012882f18ac20b448588b612123f9c06b25c91f7631389308567250447f4215842a0aca3dcc3a3275904260b281088f5703dc70d43bf92f20efa3c7c103106d1e2e04c91168e8b184c15d92290c491cfe2ce837a8e3b017c1b747158c420e2422c8be28b7312ec263897e85d307b427093310222078214cc3950a0210e40f1c3f9169d005e3278016829b13741c640cb9fc2078a03fc2c305d1005e2dc80cb12ea005c065807f0532053427286490e2a0e3433647158c92032c35489bf0c92032c6408017084a10e40f683050c46192427280cb0142050c6d18abf10ce0c241fc8bb710ca2c1214cc017029a01fc272835b196501fe03f85b883130a640c4407f81963b940658833019625d400b80cb00fe12fc324890719a204a415d8eb908560d1c616407f8b72032c0a680170c92188c48382411dca26fc5278395025230b4274807f19491aa60a8934908ba1aa2388cc730ae631e232ec65d1351123624685770f551c36640845119491ba638e8c37097e262a32dc5c51c3d12365128573143d073e5ac857316c105360a681cf01963b846808016839f193c06586490c46241c7728b6f14624e0c09686f50e824884652414d8c9e0534065801708563b820a6c1cf0c16053406587bd0b4a192431189071dc2090454f8cd1146230b426e88dd0416027c5db8fd1048e31947f241cf8196053400b81cf085616e20e7c6490c46241c7728a9f19a228c461683470416073a0a6c65b0c9e032c00b85b9029a0c0c24686490cdb26442b98cd0891b109421c80a10712123471e8513063e0fe40bc924d0ad1053632780cb0c460c0c4838975057619246408a31137e050c3e0814d0dda075c37c89e88cb74d2c4e480a28b73032c77044a5989a129463945b18c22184c59c448d8bee1804934448b814217dc29488828827189c558435f86b64a3a085cc630e21032e065848b060e005c1af843b02150d7e2ce800f0432347420986d1076a08ea085c017086e3214065859d06bd02c618380b10215122e00b843b091502ae055810a8917005c2138017019610dc2ce830306be122a108c01f04224d3a245c48b26a111ee85b8c0a8197005c21b80170196123423d86490c12166499486230ca2461444792a7134a210c5d0447b8b320284272935706b611ec3008a0b128515ee42890a2891b005c21b848c8a8f113c3f940c5818a15cc25643d187a246fc1db40cb802e10dc06541ad98a212fc4d640cb8196005c24681ad06b632cc31c843b270e109c245d2e10915032e0d68649019604e43288c6f230a21bc4478c17151223642b9809f0f2e000436e8774895b27fc4cd448d835a3212245c1f1063d06b600b843703590776272838c835b005c0d681dd09ca0e349a680cb0c9214ac07184e50ca246143cb8a47182e2e8454487b904162414953438d8c420e2422c829b1b6906b60d68437002d06b60ee80e3019606b41ac859906bf25cc2df85d8835b19243289185111e1e5c60b8a89134a082c1a381ac86b3036c0f58317019d0d465c584b312ad0b5e2f0853683bb) (ReplayFast.packedGroup 6 0x8243078de70ed21e7c3128ac7098e252225fcac709762b62236c533127d091600b864923da11b40038209097e091415d88450ca2285a25fc0070412278c15d82cb000e137410486f30ed214e419e8dcd08fa117402e813688db001c104886f13c6436c32786f30ed214e41a3898f086e281205cc0b9050d07de27b87e682930d1c2364007800e04fc3cb81f70c46001c77081f7000e192425f814905c608f43288c171436322c65d8b53134a0f0c28e8fd70f81052600386490292001c0fb8649097e19447ea8a89013e082c3de8fd2897f2bb4262894883ef005c32481f7000e3f5432889a5024a1d145e244b38ca22bb21f2cfd510d2223a1c5c23d0b26169c9a841f7a30a001e00b813f071607dc2998007097e193c2d889a907ca31cc37b84b3262d14ce26e8b0e897f001c0fb84718c9e225432482e88717193c003813f071622543248cd105d3137458082e919c62dbc37986ed05761da4299438b800e197c1c543e59352287c57887c116b10e2e0038a870c4a1e6c37786490c9e0ba64df8b0514621f045b741f7800e04fc32f88f71289001e00b81f7000e1fe49a88131887a10a42e080e8800f07dc0038437027e169c42583e507161ef429586250f361bbc32487791011025649e8471063d001e0fb813f086e10f421487bd109604c404a800707ca0e2c295882d05d10f9632484be826304fc0fb84370d6a212c3de8bed063e144c09886450c42094c25f41f783ee0b8c22984370da20f92219c4770d2210cc23a44bf827e04e433389f106ce414c83684bf04162be21c8c2a70721141e23f850686a7116c1a9441b88b249421c8c41b0721273e1058b0a902f015c40b41f7827e07dc4e7813f086e212a4e7ca5f027e202c52f92730c4a1e6c377864915de273a3bcc779139f24e452589cf0f8228f23bcc779044e001c5678ae711de08f48d74a5f886e49cc312879b0dde04fc58892730c4a1e6c3b2864914c6089c52f4a63959e2bf41398ac683ef202c3248651230a2f1454481f7196d025604a83f914e5297e54a8a6314bd2c46324880896131bbc3e04a6384e6298a425cb1b021a212a416c7bd087a10a446a83f9000e20b257cc98f159d2516324894518a12bbe1139184901326b45118af50f822d72098c15303de10dc49e842901d20a243248783202e44bc85e916902622022571c649159d2b7e3248666959727440e04aa3897621a20fbc20b03ed26261a385390eda1bdc86d8b1d05a520066b8880091ef193c5808b08895723dc25584c5131129b63c1843715de26fa43cc347255e21e252bc4c7263112fe49c8a4b14c629b425f8aa293e32d7462889ad144606b4309862516221e6a4c7c34706822f2a4bac4bf111d25b608092be928b288c4348af488d310841fc8468922f12ec772486385520c7a425c6490f071e0c25984af12d91e0e5ea898e8ea7148c8a5465b8c02212c2ab45438ebe222a234d22f192e0a62210c1ed09c20c1443142f38c92193c4838ee510d228c2174c6250f361bbc3248939139e295c9a28a3c853307b427082e913e104fe09f82990eea247214cc13f0842193c4ba413f827e1dd4770413f8cb61824270813f0b42479c2fd8916827f196c2348395081e108414c865f0a8604fc22142998cb611a41ca840f16461d7c0f68421002e142414c8443169e03f4400864905e6001c390ca5f098e24e2234c65b09c2182423485a121fe479c46e870da4e2008a234c64f0cb61c843af81ed060a005c30986250f361de4380842108d219243a986ef09c2338c6528c2d0f7e048c3d981bb0e1a492a234cc3315c62b2c58288ef08d2251485a878315f2260456f47218cb607b421080170c2618943cd87530e76138432783051dca19241208721164a3292595c13f1ca5108632d830508412c9694e83c724412c8e0f686091a9e17ec87f85450046105c91c8e529643104412644218b32182421085fb229521a609688691ac618922f3c44f0bcd20ce3278ee51686241c25d8b208e5f05d46b5465b8e5e16847a68377001e196a397c7750e5e005c3278b01138a3b9459084bf10652c86324862514622dbc3cd812d1f812c7609689e296333b9425d8b428e5f1dd4327872f0a8619245a184c7137d1cbe00b864f1602192437582410e423294518809f078618943cd872f07c1174e2e98cf281730a0405c80db04bd197e324865f097e2c6258dc6490b7316e45e68bca9633193c62f4b098c9e19247728b09162f12fc4df4b118e7603546494b0f871a0e2a538c34714e12c263278c5f10f21c82577c4b319010cc663a8c91199619ec60e41ff866207fa574cb7d07862e5a499c93324b12b264cb83c312dd2b0e3278c129583307464883c319952a3e5478fc283ff07fc695474b8c3e1d2a4a8c4c512a129be60183c318b1259e1e190ea92af05d44b34953897e255a1a8c95306a1194e3298cac8943128460a4a4f9f62313a50cc653199d1d2e3a5890a92a713142558952926b24d459d861b16c524d630e861f18f524ce49a84c5095624ca49ac935096629ba2bdc9430af512862508c08942b13b418f499f945e194c50c45358a6a305247bcc690966267a464cc47068e305244ed22f197d21d62e8826a81af035c042454386b6150a35bc6d70d6d209e50a8c2a8fff293c665413b91ee1ffc43a8827113a04ec4644ab78a6e)) (q (ReplayFast.packedGroup 6 0x2cc5ac46458c8a28ea067c0cf03d603a244ec4e103da2d3c6f581e08f131e245fc48959c32154239dc45109ee34222f2c6ef0e761792440c12503be4cea0bfc30f02fd179616685e5234921e612388f10aa121c65e9864917a1035e00d80d68f071e0c2f585b8909712a49ab807085d30c3c17489e710951b3609786cc90d3192455c830f1555219e3248235846a2922250c4a118051ee620287b8909727041878958907f07040de81112725117627282c70f4e117444e4693828e02cc085c693021631da419c15d02be3cca416c5ab16e1208e1058aaa9013082c67a47e78c121f9a402c937048e25623fac3890c420a6a3dcc0f5051a1ee2178c2f11bf91a4e08588ac82b3435c4e5869302b2058c780469393961a4c77747ef803a277a3f3c59f235507e60fc813e8f3f1aac09f479784321f7a36fce0b126d170e2e186de8f2b0c24011465b86b6196c29f41b98c1206e23c6cadf0b5903ee07d83488ef318b413f44a397de128c62b476586b637323a6cae513aa28ec5668ab911de2bfc4ab4745924230aa386c93712de04e42d680bd0f2a24aa375c3530d56311448841b989ce06e234fca2315ea04b46284691a41e066a32fcc57025a289a322ca6b025a2732311c91516050fee1fd843e893f000424f826920b10cde06383368bfb0a343d145df939a049449b45a588621ada24ec175093914e65dc864b176914ce45c8a9c8a1319345dc4485818e121225fc4bf06a1131627281350f8e155a25fc13506ba155a25bcb030ae22bea255c05912a90f9650e8cde878f12dc4334375803600bc1b691c086a332743c642298dde1c040d3422797460dd2097ca29178102ce00b8015025e0f1c30580b3016a168c1138ee103da105c4c5422787ca12cc42940b3878e005409783050166089c2cd87f523723b0418d802308161af2113c015016607b477040b3878e182c00a812f0166089c1f983f5082e353a113c3c7002a182c09787cd060a12ac1e380b30bd60054305812f0f9a10ac2968229044e0d4c5c8422788561f442b640b3802a038c1e3812f044e335418280b31dc20d6455687f4816704d40594227878e04bc2998015060a04bc1e384bf024614ac1a886250f361d9477082270b3621c48dc8ad0897f139c0dd9327172512ae27384bf03750d461a884ab1266290c56e44bfa64e0882113c8ef044e1a7c52944b389964d421f2c0b509ce07847b38d7110a50f1e1e38ee1078e00541f2812e895f17cc5c743e58b36139c182842d260e3b14761863a878f005409784e7078e02d42d181ed060a4c8c7a643c787ca04bc1e3842b16310f1e1f283c707ca27121e3c3c70f36089c37543e5886204ba1e3c6490c4a184c29c8a4a85d325444a98b8284f30cf420c41a78aa20f1c24e412f825e3b84097801509c207b43af83e5169e069c13c860b19de195c0048439084a222c1fc82a5104614243438bdd2561069e09781a705d200545a783150c9238b418284e103da11a43af93690c9e26fc263898688d34b646a181ba87cb00540f6812f0a5a169413c8abf002217f46e68b2b082d0ba61ca801484f304bc47b41a7802a04bc5a780810e9904be0d38015025e104c13c83cf103e1c3213cc015034e04bc20982e8825f00540d38b4f086e04bc1e780b124722ab2097c015169e1d7c097831511620e52097c015169e1d7c09741a7802a0c140d3859d04f24d442d38649146a2f1430992d724ee1e7c1f24279802a14b418281a7086e2d3c1b386490b7209e44408315068b17c44624279802a2d3c0f684370a1602c429683050fde062c1148359010a4d44345868505da36a46f28e951a3e0d1413c43e592ea18920d3c1a7086e12ba0d3c015034e038c174c649096624ec25f8a46834f00543af8b4f0c9216e40d3812f86b202042344015802e192400a83e505d204bc2d18303098a14ce8fc8ee0898b0054271860b0ca221bc31d8ba124b614cc645412f85d20f940978015098a177c8fc864f0ca224744028a848bbf04bc26282e9097e2572262c64909660ba600a83e509c6182c32484c50b46262c1c985df0862193c17445dfa4b6275c55d8ae70a6705d46e344c5898a0f940978649002a193c29991f916de201454f45338a660aec95584310dd514ce5258a43162913165008014897f4aac3288892825f192400a84c50b460f942718a2d025e47e4120412f8c162ecc09791e687cb12fc1f28ee10a660f96324801508620f9421689828b6308245c044bf897e2712262c4c5048114e610585de897f12fc43045338c9e2c0400a842b1065131625f84af895e218225fc431002912be324893b041612ba00ac52d002911c63288ac2802b005c2388015000e082425f82bb0c92211461444bf8c922ca2238cae3002b005c00a424580ba2d0409b40158c920914003801508e20824257cbc5057621145234471895e11c42578007097e0c0c21b859d14b21a2c1bd44bf800e082425f82bb21b621143798a9b0ed243141a0843717e912fe5b58fc30eda1bdc1698125129d12be003820913122cd415d884518b500563248015096511b6348821c802b131432784bf002a14cc5634015800e08241a080150ed21e7c41f8625095e131c2368afc897f001c1048b05086e2b1c4c784bf002a1dac3b487410f3e21e431286131549131632784c50a6710dc44a44c5800e) (q (ReplayFast.packedGroup 6 0x54c0ac40d582fa006c21b8131017a10c41cf81390b5a05c40f483d30a1611fc18081d901aa0afc83d40d594de03543a186f705820f0c56687c1164d0b0606a87430dee23bc3e08b68857f1004032808f181e327c5728bd711e230f427e83c100ee0c9c3ad82bf05810c062d68139208d07a619d89cb02ce36cc82484d1205505c609885ad027210c405e839f046a10dc00d817d1df63be40ac833b1b66134477640bd8b3210c47018131046a006c0be80bd19de04e42d68ef6817b16642188e030262006c0be80bd19de04e42d69044817b10c400d8437026202f42cc8e0302e205f40b0816719de04e483b417192d626e44b789971256251c4e083a907460eac92787310d4a1d241b9848912fa0b9c4c640bd82fa16642188e0302e2441c11a8f7f10f610f40988301017a404437e8167231905c621b8201046a006c0b8817d086204c41cf83d303d20ce477e41e99e66048c0c685591b663c9a0b8c43102620e7c11a801b02fa05c409181610ab2442c43d8db307a6432c09281e882e3006c0be8ddb02fa05c4825801b067105c62188131073e08d4345843d02ce21ec0b884dd027241f20b8c5990c121edc46e831906060f4c032808f0b9e02f40b883bb14c2309c6078b7d048e26441e2865f22990eee032808f0a22327c54c83bb013e264432f8ff28a232ba41e1882114fd0f4e5158a11078627ea1cfcac9137104c621b801b02fa0804098833999de04e2098c437046a005c00d817d02620ce458d8836826304c49398437086204fc10483691636005c31289790f361bbc86d884086d3006c19cc17d19dd04c600d817d19de1664290833923aa10c421b8369005e04c42ec433b932e30f425e8bd686734c342a04235886e29641dc928e84371e144b0809f1335006e21b8e39043616642ec843d0a02006c07485c1023e23dc21882010602144430485a709d21dd446e82090e9a0ce411a8b9716fa2c4c5d883c32292436a11ac8fb0de61bb43be87a90c8e08d4187883916d10ce66538bb906760ce210dc5990bb210f4280801b01d20a9c2e088910862080418087bd0a224764453883b02fa182409f801704362374042923b0c9214543c185b9152e1ae41cf872113220f4c4dd897113323ecc4a743d387a620cc335401b886208042cc85d9003600ac01780e123aa0da409b87b28a2b405c8ae89ee873f27bc5bb839f202d0c7647785b3160d05f618e85990c12473c93a817c856b185430d8c8282fb18242cc8431085214540be425184a20ad21cfc39f20160e84774439f873e0eac77146fd92de4ce449546eb83fa229a372c82316b51b8e1c4862126e21c52369c431273118362d6860c8d433acc41f469b8c12268210ec03500420872232c4650e55093e07a824f007e1b4a334c0711d8505fe12382c302fd197e37287ab0dc5196e35087251985181e15180e880f7010403d45d3821e4e4a2e4c1c9128116c62d88e79135516c62b98a38822b04e409b811508e9154e4bd855287cb36046bf863a82e305c435a43c98fbe0f24429438b82ae174a0e1c1c30d350ace2fd891882fb4c7431d411f823e24440be81a3a6a21044970417d823e24449a88cd70b4e244408f89b31ece167457d838b175a0c0c5b1817d144e0c043e08cc70de614743be8593047a03ec159843109d905f62088b4f099605f417c85f103450e2e3038cdb07ca047c180838a87cb0f9466f44a38cb608021f2ca1d071621ec490438b92222bec6638cd707ca315c251877b0a3a2d8c161811f0b621724104838b05c517265b182c3119e10b433445b1998e047c5f7834326a2169c46785b12559128e57d86f112890f9648882df023e167449d881f07ca182c4c5802301020dfe970800883bf04943e081df0d21047e1f286fd16c62bec15d837f198e23ac08f84a31266308a08fccd706fe331c5498b6315f60aec2e4842b17de089463d811f193108963d982250bd5047e30f845123a610c408f45c986fe331c66b851d11d62d8c57d82bb15261bf45138c23013e32641e190eb067a247463d8935083211440918a9089470f6c62b865f0cd20b447f786f50a6e1d04444437f99ae0dfc63d8c9916c62bec15d86fd144e2a4c47485c9175a05d455e807f18461c0c352842b0dd6128c62b865f244117262e4837f18f6182457d8b6311ba137462b92c9136517262cc891086ff32643048afb0dfa289c4d9812506fe137c2cf804911ba315c5d6844f0b910dfe37e8a2716c62bec4d9812519322a4c611809f23de05d45d6862705fa337c3258cdb0b320dec09c837e8dfb2bec1f289330dfa24fc63d8cc716c60aec1f28a93136645b437686f9122924fe37e8cc711d60f9448e893f18ae25143798769156d25164a28b62927f0f94663891d16c60aec54987b302463ffc66b491d867a17ac33446fd87ca13841828a9319ae24fc62b891d16c626cc15d86f10dfa1efc09187b318f6245648a8ecc927f2d8c49f86f1128b4aec4d9493f87ca335c54984e1060a2476381891d175a189c3db89109277337c32684311969068e0718f670346488a499ccdf086224863258cda923b0af412382e5122b0c245a7491199b6181e3258cde8a8b18242a286290c0d20d641a80b30b5923de30e861516e123c661e8c0f067e2f5a45cc40f01d11cae25b8af2893f1cac24f8aae840b007c10248ad96da) (ReplayFast.packedGroup 6 0x1e04384806310e6189c18a890d0c9624041a2837c8243048405e4133904a23d405e88470232237c090c01b0fca240208ecdad12190466044808d101903365a780bd921a193446840b9867a023c044808d1006237c85683611135021e18a84ed0fd502066a18534805f02042728303005e06fc05a84590aae06ec3d9922d0636008c05c402f817a00ac2728081010e04cc3058611005e0d4c08e843f190e060a017c02f0b6e139422c8ec1010e04cc015860b019a0f543ef869b03b1033604384e50056033434d812117d5033696c84591d82472405e808109ca184401591d0805f02f422c81330606020426284e50c2200bc12a92d90ebe346488f402f88b23b04099802f065a2f8c2fc92d905ee125c2808ee0817b021c1e740b9879e3b8204ec0b507f5021e22c80870be627ac011923925b212644488008810302045a2819d034a04cc09a8d430126062c015860b0146027428585eb169e105c8df82f10f5e1f443838003017a145448980b3073d02767708081968a04cc2ce9231124d00ae0668cd5005607741de814d23d23584714838d0c6a0e247a682330ad100ae0158db5019a0d7404e8137022608ac059835b067a020466a83030c1607ec73980b910a2488c11e832b02321ddc9568240823302cc08f87630dda42343e784fd08ca27943e088ac81730814091811f0232082405c859d00a609040ff908d0f9e306c23289e5194623f404d8bb483ff1db437b85390aa2241a08ccab70eda1bdc257859d0a72096c483402b805603341a781ff023218b20ffc635013a335418182810da229a208cc60b08b2335404080cd06b60d3c11580b3013a00ac31a84dd08e600c408c85f904120cf418181ff04ae0d241258ee084af2adc3b187770876020c1958257047a4ab442a8ce484af03ec8f58d4302b24e620ffc2571dc210ec1a4411980620c0c1c781ff04ae04649bb91e9069100ae04e80cd06ba00ac74581371b69027604083cf013a3b82115c08119aa0c0c115859d124e10ec2ec9353069108ae066835b0456202a12fd2e3050d08ae66a80cd06b60d7404084590c161ecc569809d026e07ec739849104561cf408f422b840a0c0c91682eb0a260c7c118823f0e7a2b0204ec7b3019a0d3c2a1875f026618b404e83b9045608ea12bd309142a097a066d34b0606343431a8e8708f20dfc02e92b10e1e082409184590bd63e9408885df019a109c21d879105ee08f43078fcd05a61bb44d78257057a0b94184831f03ae486499d8fd48c1f02cc40545df8bd63b821bfc3031a1a18d423c80cd050d095601b88e704a902063138cd50c5634349168023010217cc22c85ff0bf630843fa837e8b7308e434545b1859607322becbd725062b145ba8bdf110227da2bbc581250514564c388330a2915ce2ef8a3a8a9b2c342838c8285ef0fe417b454188962b4228acf1302ce425214dc51505350db61b3836d00b61f6229ac2fd105247aa28ac0c702724b6c22c8a0285370a6c09c451182322f9213fc287100209fa284c8b311510e3e018801d24161f7219bc337071d123613f88a304750ec600d824083d3193c509864914d901ce0188133022601ca065c0cb024613f42328129024a14540f485091dc213946da8305037637bc20c83b902b107a627e812308ca049409480cb0a12145427e811f08ca0ec42468ccf0a3607b42728db518fe0aec65e8ca316be07a4269874a891b047c2b881ed0ca50ec628a83b1143207b465643b1823e15c45b640cb89fa11940948509024a048c24684e51b6a073c065864f016607b43ae41cf8a2215f41d881ce8a231444553814318e114462b98577154e0ec60a187108197048c27e846502521424092848d0a8213941d880cb00ea1f4a065c0b31b6a3c0428880cb07721062288c5110a990ec627e84650252142409280030246075c0b1815502c2144429a848d09ca36d41d884fd01660c145538ca918e2323469a81ba8a8313946da81528a6b000c08f8515076313946da82c70f4e3a6c7878237076114564f28a208a2313746da851108310ec6787909f0762153c85945118d520ee47874509948a2bdc53b44fd8b6226c44d384b98afa047a14dc4590535128e15d881c88bb017422e44898c9a0ce2238c9590c92256a22ec11508f9115e238853488ab182c4c5407b874e01ea15ac60f0569106e2f5841a880727fc25c43d3872e24ba1e2c44f0fd24cba1e0ce2d00362de21ddc2190f2e04fa1c9c01b23410dce22c87b3088e0e548f98498853b192c3c4424b9642176210ad35108220852124caa3111d07364308aea83231664251409d88b212fa04dc3c302ea4cec5338551038e1bcc37686f50efa1d444d786b1235213646c781990bc2115422b82490496027404d85910812497a025c20b0a3a0af412388fb15aa233c37986ed009618f43be89af100609ac2c98597172a03c40c883dd053a100c0e692d086d30af410588fb0de61bb43be89af1f8a190498843398f862e7a0b5c30302d50c662b8811e86030aec44387be85833c7c1cd8f20857f24dc51d812914d5095e2848b9e846b1b9452441e99cea242a0efc09f03bd07669cb91dc82fb0c143d3845d08d6038a0b8c841128d04c626f839281ab0d6c26e890300ba045205ed1071efe404412b90ba8037006c0be8ddb06d210c409880bd073e08d40be813901aa))))) (q (q (q (ReplayFast.packedGroup 6 0x6c331405780ae099c1348e2e80af37b41328df0800b018c0028192802718cc18f40058026100413080051d62459c0ce900d012203f402b868520ee45bc064910509964564131912b00b21b740d7867d0d11032620080c901a2034c45e81610d8a1f2c878866f0cea062c38586bb1a7e079c16f84f10625015e130819d201a03f4758801300ae06ca0cec26104d209948958d8b22b100162028401000a0ff419a83d8832713a4204840508022ea48fa918680c7102485f8401217201d413080632155060e9598e1080c7060c852826504c63ebc84e805900c503be0b080ee8307362c409400584c245f48b18005201209a413291271b16455a002c261000905c62e78549029b005c2c540ef81de064c0e4850f0d89048627e8553018a0c64201411b993e28ac5d8934118f904660e688930b6104563a38c7481b7313c6488af3240e2d6a05fc4e11a4a1d7c498843d03c5022e62784bd136900d65178a2b0b5628ca019ce1301161b4c01c839f006a24dc37e80330b5a04e4386860d01b6037405f8e23003e4194828825904c6417a019c1150da600e426e8033006a1bf41cf896f011626e44d586df0a3a43ac7e7891f04f100d63698997007224ac0458119023616749cc403387ae00d4019802108b6205208dc4dd0c16115446e925b08e205d434685c51e99046608c8115135504664cb897d089e00e42d686d312de24ac0b881490e861bdc9c1894c81bf1adc6b640cd89d20e5201cc1150da625bc4d58121007226e44d5851d03da138418286d312de265c1cf80cd037a026487583e30dbe1cb40178751131a19e48cc40cd8da6265c01c81ed12de26e40b780cd0eae1ccc92740cd8da60e7c4cb84d909d233ba01cc0cd024626ac0f684e10da625bc4dc897d068e00e404c81e102de265c9979217253900e606686d3135625bc4be8347024625bc4cb839f00724cba066c9b9135607b427083050da625bc99881bb013205bc066811912fa265c1cf80de82330c1427081ed037605bc99880990da600bc13c898d137225bc4cb839f08a20f8c6c891a881bf0d1c6e0929c819b4cc404c89b913561474369896f0dbe0e7c875846b0f4e13fa045c11b0116048c06685a3026616b406f860b023211c2099c0b52661037e0b882bd02360c0c06691ad0116048c4dc8115135608242d68221067a233a066c20902e204cc3b686f7019a022c08d83030c4e037c2d6873f2731037e31381330ec61d444b7808b0246046c4dc84e103da4cc406f827d02de265c493929d12f9022e1048171011643f4099408b829a11c4313811b060626e408a89ab041205c4167897d011624ac89e89a3085625aa045c4df060607b40458de8829b08240b8825b0de61da4099843102e208244dc8115135614741b8825b0de61da4099842b0aed04ce08a89ab13720824712896f02430d044b584372731046e4dc8115135608240b8893707da26f408d8471100a0af409082d31ffe1bcc31e877d0862200c6be83dd12dd048608d8471126e04544d589b902e21f8c025411b87da26f40b88937022a26e44d5851d04121f8c0908123023616b48fc896f0dfa09e41cf90ea824305c41f689bd022a253415d8937135626e47ff843112de0d0421b896a823b21d443c404b80a6012a08dc05302464cc408d804b08e1046e01386dc8233189c46e8d4f09ba16b208ac01b2731033647d8470817b2b344ea809f1475023e17e91fa811b08e406385bb19fa017404680890272090c102888323fe023c29085f5083622a205cc4ed1141023e08d85210472282417d84a9080e140c8c9918b002e2a0a044c08d040a16ec02e8139110633f429d8239011e17cc04486c324a2212a047c13908e614ec102808d00ba04dc088860b19fa16ec0638e73011e3b8429e835b06c2086411c82330c16237444188190952182c2818adb0bb2104492287ad13b21e1c00b821b1f0215f2047c35b0a7a0d84310930f1dc1023609c801b01aa08e404780b906c214f4044808c817304e426e845c811f04e4063801b01aa08e43da808904661c3c27d8b910ad2104469e8442811308cc044408d80ba04e426e8115067a08e43058cfd0412479c11987bd027213743058205018e048c1eb808d002e19243f888dd15b6145412e84711332253c49c89711f6626ea046c4dd0c16047c046808f0af202e41cf87f10a2902e68c6901121763dfc0af86fc811f2a74670889f194630ac51782d3078636fa046c789023e2fcc5418ac50b52147c64a859081170b3c09c80b5264502262f985fb0d16107400b856706561b2a029c08b0112014a045c7f700a620ac00d80530c92022a044c0b30112014a045c65111ad022632488e280c70fac6e14053817a03343fe88f500c6237c00d89010232209402988ab108e022c044808d1b2e1abc31e877d0b2a09b2029c0cd0ffa046441288f5017a018c46f860900a6022c0478089011a137446e884710e624a4382863d0e661df405c826f11b2165a08cc053017a022c0478303118e04643ac812109b61364455845109d2137445b84af06e5046605e806311be006c48088f5011e02343bf811c80c7014c47a80bd1b0e1e043bf870902322094031812110e622ac313845482330464423406380c6211a090c0cd0ffa022c04486b11b2e211a066c8f5108e04cc06680bd09c20c1409088df1b0e) (ReplayFast.packedGroup 6 0x348471380971c8a093c107806b1da2163c75b40979c0a3994319862f0406235408180fd1bca0a1c6a88deb0152063c6e2406b9cca0f4443683db014a3542016cd1f008a0e5c00680470c6218cc3178549005a0ebc4e18e65009a03d403e86710e3201ac9c781851d6e0084190809707ca119c1a583db07ba354407e8dc311aa0a0204bc60b1c8501ae0228397008e00b41d7804d1a3e399407a807d0ce21afc337927d0d9e1524006847f0c6218cc317812b07ca3814732830904761b4411892d91c8a07cc6d4826305162d340af81cb14ce0832016c045008e152400683b7047608c4152802d085e030a030cd0f1a2e17a42f7840b081e107c6898d1b092a07a42408806808b011c68f8e051d86002c12a400d808e381468f81091d5200fc0308109008a3b0c1cb85490bda17a40cf8e651cfe15ac8ba80f5051e0034153807d00d6040c3378ecb24c6025c9d18eb6833f04241db804480d7075412540458212011c096819f1d8604b402386090c1609546818d071a1e0a3c03583991a160d9c1f383f507b6344c67483ff008a03c41348297038e075467b86ff1a35095609686090c66182c31783a707423a1472a836707ea0a1c6a2826907a5067e67d8df9074237fa084c061008e04220b2ca3f18b1058e096860b04ae203a084cd1f1d86002c4e1838904ce381401f8e6501ea0e5c03e86750e9e19c45288e7f0c6218cc317850b0856058c12a83e508ce05942668007031634e405481091bca35440cf8dc484ab004c28993491d96120c6d441638c6218cc317812b07ca058c0b4831e82c7381473286090c66182c31782871aa209a40528a7114c9002e20686310c6618bc09682ab00160bec23f805f02560f92030c061008e3b2c73f81d51a3e381401f8e65051e03d4761824b1d52471c15582eb02c5092e1d084050365089e07a80ed1caa05a4240812b1ac9058e68f8e651c0a39fc7658ed101ea00fc14781d5081206ca09dc227014903b607a80ed1a75018602386090be218cc305862f081e0184757911f0a0a092c12a800702750186207804700c2013474a8d1f1cca381407a816302061bfc2898445072e0f6c03e867114a21c640528d5108be3adc192834b0c6218cc3178ec308ce205c1f241639cca347c0238e0501ea018474a804d1bca096c33b928902c608ea12dc07d00f60a720b1ce651cfe0a3c2b7825b1c8a354414f80fd117101361498d0b009a33ea030d1c7008e347c7328e051cfe3aa407a803f001a1bfc4508513072e301c03e83db07ea19c46a88a510149003668f803f1cca0a3c31886090c66182c3178de5038e01841ff8eb7114a0cbc1f38d510e3a00341f240619a3e399407a82f10365011e023806105f608cc2f485ed0ad6058c08f82eb030721fc45d4163808e08cc2f485ed00c20bec2b5801705d63aa47138ed10aaa38c2023c0470625055e2a7811e808f011c13782df0c12182c68b8e5d1d1a03d418886772512055c6bb823303063884130828d055d055e30480cb0712054c6d0815704da00ca023c26f05be182430583b7068a0c64685804719da04ac41a81630f620b52023cd030c12182c1198e11030604e467f810f04c2062c1468cf102ba33dc0d58ce9008e1e8a18cc345072e1824305815f069208cc7088183021e09846c98d8d051a0c621a4c34502ce05940af8d571aba0c6c0a98d690c120e242498d7b0c8619b21a2c6090c1613f4019838901661d1a19ac6090c1639446b2846702ca25dc059803286330c6437388e509de0c440af8d98863303d4157426f85be0e5c31886090c66182c31783131386347c732804101ea09bc1f282331c4e0a349b1867725123a4c0c1426f9d8604ac23f8d1f02ca182c1374313876e0b7e09682df0566347a16fc313025a0ea416f4313825a342c1558e8c861b1824305832f07ce0dba17dc6090c160ebc46042f187423b0a172cd1f05bf0e9468b42b3853a0aae1d583a71d290a76746829587523b0a149c041007e37da13ec27d0526343a13ec39b0746342a13cc47b149d09be374864f006509b605987e084cf182c33442658c121a4a12ec05f1181060630b830f243d04b60c089b5016604b20c0c3c1025b2fec14e8ac504ca2c7c12e8bfb0c322f5c15d812d1792113c332873925062ad40c083c50b4a2f7a132c25d070626d2096c265025a0bfc2ce862706f6252a096c25d136a297458f8bfb0c322f5c56282bb04162fcc28e812d177a2a0c39d887104ce2f24112894a84cf147422792ce825b09744da8a5d17e61474562820b163e0aec5fd861904ca2f5c8fc8027179227dc227812d152109961c9830c84bb006c4a5425b81e209a415742578976223a12ac4e111e5092e26f842b06e908ae867803284430874284421b878e12820f5c09f0d2102be18281eb241202bc4e8829483c30c1456581e084233f641b64161906e059c0b041ff8692084415541fb898212d461e41e7978a274a0f1c3a307363dba0ecc599003625b20d3c6ef0aa2048c2738701060a1f9c99881ed07de1e540d341c985661a6a04dc90926a1014e029809a837f014c3f941b380a64cb20d7c0530e2d0696029928a833b014c9244193984e29841238b7c82c3059482541198c9a0162069c64b00b1034625e90ce8193194408c4059994e032465280b300b2324a064c64f194d018e09485e480b3)) (q (ReplayFast.packedGroup 6 0x10b421b86090c160104761827904360d1c4474041800e01341d7800500f217a42f78499085a10dc304860b0082364c72e807b890609e410d8347016630e2020c04d0082001c1d7800500f207542f485ef093210b421b83970b9e182430580f5051e0c4438981b30cee0984200877302e208849c78dfb0a62042a03cc5cf1cc2369475f8e911cf60a3c0af804100f10016003862f0bb20ebc21d804d0b9e01ec0028e611d223b2c73d80f5051e19cc188407b9cc61a12002c0070b9e013421d84370c5e176403d83af084e00147368e4d1ba639fc07a831103e2028433b80cf25120a2415b4005800e173c026843b086e18bc2ec807b02820e5c0ea80970082029472e80f5051e4e0400281b2814b001c31785d9086e10ec02685cf0c6217c4319860b014a379473281f109961b344798e5f1c8a0ba408381db1c4d02960268041000e18bc2ec83af085a10dc21d83970be2182c05080a51b9e132c08386cd066a397c7178e0f05d205a40768aa8814b01040ea85cf01ea0a3c18881b30cee1dcc0b886090c161b3406284f11192163204bc3af0be2182c4e18e511d1a375c05084cb020e1b3472f8e371c2e0ba40ed407b875e0e5c079807b1386394474680a102ce1a1497c8e6d273a19da03dc07b1cba3b0c05083110d0a19dc9ce8e7680f714340b3807b0cea1aec2e4406b8c16081c23f812a80c309a41c5404d800e17a42f7804d1a2e126401f404d9a2e011e68180070c66182c317803f08fe04ac676810f21f63844674828719f609a449683d3008b10dc096403f8c1601c421b82b8805b1c6c140400d8c92005434f40078c12182c023800d01be001c1db802d1a06345c04b823b007e4db41c48d230ba21294667403f808e0034003802d1a06025c11d8609002e333c2e8806b1a4500b600680df000e0edc02386090c1600b472e8df11ca214c411d803f002e333c02283850242005c08f86090cda0e442d78e68808b37c4298840d072e1824319860b0c5e4e3c0c282791cb200842158439069a34ec3688281017500fe1db80a10c12182c1c4822f111609e2016c047047600b406f8397008e001c02680f5001a01f433b8773076e00fc2a4936d008a17447048e990a62005c2c44045871215241cb80a10c16162c635822f111500fe06f8397008e001c02680f5001a01f433b92890562003400b80df000e0edc023803f0da2182466786330c5e0a04981820f1c1100fe2ea800c807715c425c402d81be0e5c0238007009a03d4006807d0cee1dcc94483b71bfe3a34298802d007600fc2e8820f1d8d00fe0a586d11c7d00ee1cb854926da161c2e88ec6800f001c8df8eb101be0e5c0038d171cba011c6ff803f26c619bc93183af1d4200b40068329082a04142a4806b1d8d001e023800d01be0ebc01680450142018405281030186001c08480f31b9e22841138e60800f18cc3178047000e232c140800d01be0ebc4fa818b01fa18243058103079a030c0528061005a01141cb80a10bda17a401d803f26c604ec33a86bb015222e4752888d0d06376467c84cb084a159409040a9831603f40d58dd90d0622e4752403b875e01143058df9027600f49908d5e800f040c06180a500c2011c00680df075e00b402280ed0212001c6fc8d31007604ea003c62f0c660a1c304860b079a030c0228397007e4d8c3388a510276351413480a9031604f400386451add04ee0a284148213011c006802d008a39546f8803f028a356a081c047001a037c1d7802d008a028421740a580c2037c1cb8047014a0f6c1f383f51bf6396409d8d48814b0184023800d01be0ebc0168045072e0284304860b014a03f4452805b1d3a37ec72c836f007e4d8c190866f24c6041475d841101d10296304860b079a0184023800d01be0ebc0168045072e029409e8007237e18bc31982870c1637ec72c8d491ae609a432240a581da062c0528dfb1cb235246968ba30151029631886090c66182c197830d0e3a0292030c047001a037c1d7802d008a18c430486330c160184689832f114a0f9c186871d020602963e3848f038101162f685e9054e15940224061801a037c1d780610142029407e80e8814b029406180df075e343c0238cfb1a0600b41cb8ce90206062c054867f1d1e05149d1410399f6340c67482690c5e18cc14386090c160f3409e80070c8a33b2052c0df075e343c1948061008e33ec681802d072e00341ed83f519d2029433f8e8f1be64e8c6918549054e171a06fc00d0c12000c023823b045a04b43058103087e0d9c2b6840d0886042400388350272037a081c047001a182411d8003025a16042f486330c1618bc2f7818f0822158413e87ef03ea0fd45f18103050e0ae40a98835212611ac6a3418f801a1824001812d008e17b42f486330c5e159400b8969031e12f41438d1710b60a720c7c12d001a011c3048969141612f46ff8d171cba09a414e83f51a990426304862f01fa132444e8057002e282a081cd6f074633b204bccfb0a62342a02bc0571a7634c41318d3680d70a9c2e540458c1218cc317829f0502005c364832b1cd238241318e48805b011c11d400d801a01142128ee0801b3b0c68f8045008e00b400683971cca38141db8ea901ea00fc03e866f24c64e8c8df8eb6801b00b468f8045072e003402383af1cca381402680f500fa19bc338926f14a2) (q (ReplayFast.packedGroup 6 0xfc977800b00820824006839700060c1c2ce8287015a0a0405892bf1eae465c176400795ca00346078007192200fc1a080d31946011c5cb82bd119e327a023c0030c4e001c648803f00822b9400582ed079e322461e81fb112e00ca01fc119007e3222020d21914fe01045cb805915ca001c6488369193d00fe01f812c8083016496080bf001500fe02c864b086e328a01ece39072900c61a08044800f001c977400d81a6328c006805900622e5c5a382c301a6328c2cd800b09ce46e464f851d007a29fc01287030ece10b40968ae5041646d445f8c3c807b0f249a840318006002c3e69241192100561a1812c8027000c098400d800e3242005c0d3001a002c6518015191d002e006800b002600146489219168e0aec61e8437025a0d0c19d822a805b0d1c16b814880270014001800d001628445a38c9100260c0c2ce921909ba488c02c8033172e04941878895047a10c47f54013a43229fc1058b470576327c4678437086204b41a08c0e801b00140038ca280170014572400780364862002c64900b1000e2f7862f0c1618cc2f48631000a001c0068003076645d40058003000a001c1d99175001a182c1df82370305002e23f849b0256174c6c18d6f07ca29040054003800a004c1dc8007000a18242f685e9000600143e8812d001a001c31885ed0bd218cc3178e9507ca0e640958ea908fe00b413d400d800e18bc2ec800d000e001430485ed0bd2182c76185d31aee08dc2b380ca801b001c00286090bda17a400680131d86000e001802d846e159a009c007136d0036003862f0bb2368472e80071d8e18242f485ef1d8617440188ea1093645d42a5811f039e1972005c54b023d001e0028239001a00141d9800b007a04ac009800d000e001430486330c1618bc01984a715ae313c0418e05009a082c01682be807b3b0c009c007000a00f401f8237002500fe01e80050bda17a4302800b025611fc304803f019500f6006803187660012005c00d000e001400582370766004e7108ec30bda17a4750856b02ad002e00286310c66182c317800b050e004c09c883f00622a0426580568063003400286310c66182c0419393006204e44798e4300a218bc14385e90342224438d8057169e24b2009c62f0c66002c143800d000e001431886090bda182c1f28013125a2a0411b843724261b22005c0070066003400286090bda182c11b8041007a011c0058d5f0a62313c20184a7086e045490982ea801700140278091001a18c42f4860b1c8604e440b93930062002c0d0851700e1011e002800d0c6218cc305862f07ca205c2e98de502ba36a2020c3b9000900f6002800d0c1635b440b85d31bae05746cc40139abe35941348000801b004c00380050c6218cc30582391d661a842d6803d046e2f740064013800e0014319860b0c5e03fc11c8b67010a035c7598055050e003415f805705462422006c62f0c660a1c318860907ca357c6b28d6d000214c41348a8a800f001c0eb800d0c92182c00280750c1202cc0098c51135a2bd45ae812902da1a8c37792ba8027001430485e90c1617bc0598d270e8e133c096400d8c92182c304800d016606b2006c6330c5e0014003823901fe1c6c14086091cba37fc71f826301662a32003c60b000e0034324800b0ccd003631886330c5e003401e801707c90036003800b8446004a003c0070016182c00285e90bde01042e9849900e2099475f400b8016182c00286310c661a8400586310c66048c0dd8007072e048c00286090bd2182c2f783b3076a12540598def08f636844468ddf1d7e3a3424390e9080a196a005c007000a17a42f7800b007a0ecc24a800d008d01367658ec31d521204095400d8c16182400640478c1601c46bb40419aee182430580b3095900f630581388017001c305812d04ae00143e886090c1620d46bb40078c62145a002c00b000e10dc8e180048017002c0238041000e10c4026400b807a04b40058040808f011c01e400b8756002a023c60b140d010601e8041008e33c2020c12d028201041728d0a808300f400386090bd2182c2f783670862081c035849b04ba33b201ecd17000a1824305803d00823974746836710b60cb45d583db1a9a25fc7ec8da11aee01846ff4041852a04b201ec12d0c12182c01e8040809b04b4304860b00830d9c7a7403d800a001c21891c2800b001c30485e90c1617bc0268005025a00f402084951e9e0d9c218826480830014096804d000e1824305804108620d9c1594041800a04b402682b3008200f4002804d000e173c31886090c66182c317836707ea0cb49d383db06ea25fc7ec821100ca058c6a68d770d3203bc144878f1bbd01966ff806b1abd0106002812d009a39741d58e64807b3afc002812d009a0eac7654005800e17bc2f48005092a00fc0208005000e10b41cb804d00ca18243058ebf1cba39dc75080f5051e075420281af0cde0edc76183cd0f7201f40df8e21007a121c990814f1aad01062f785e9000a12543058007086e109c21d862f00823b0c13b895f0bb1010603c8006800b001c31785d9000a0104154807b146e270a03dc5e90bde126421684370c12182c03c8ec31d9601ec6d440798c5e17641548a36808317a42f780050932001c020803f1ced01062f485ef000a126400383af008200fc7464041800e00142f485ef0932) (ReplayFast.packedGroup 6 0x2ce0068b06815b003452440a9801a2db204bc00d13d9021e0068a328107003453a404d801a2782022ca47001a013447780451762001401c8a2b01060494019408382ea4cec7b48a66808b291c006808318b20034002844f11de4b5415d8ce50066192c6708ebd0089020e313804d0606291c39f824080a31f04092935a809b001400688ef15320134045820b00a22ec447d86f50d621bb43a88083148e28ac6728175138e190c08d84d709ea2932041ca47001a021c0418ce1060a23bc54c804d0116082c0288bb109c207b44e3816f037a06dc5a78431246e02ea043c00d00a2033a041c00d11fd0136006804d076232e2028c00d009a32e40288a2b013a0902013c00d004e49040454051801a013465c8b69153201442a48241001a339430c88ef05fa189c2e7801b012e022c0198c27041645b4092809f0de61bd48f786590c7a1ac40b7823d0a5e066c17c80f706124e542518e150dcd0146006804d19722da447782fd0c4e2a6408f82410036025c0458c2722da1bcc3b4827300890136006864d19c9011e2ba812c805300345b4882d16d9005e36c800d808e005c00680290776013469280e30f76236a014c04d0052003402381f901aa3b82014c00d002e011c00d93870b32104c026842710be021c2e64017808e013400b85b711b602cc04140178b6e01343078017008e0d6c4928db90c6a00a4072810f0835005e295804d0c1e005c0f486250f361bbc0fc82090191011e05480470c9204ba027c5c11831011e00680ad009e0824028861321b61bdc3d08046815b2f14054c649002e02a4006801b00a2193c0278b6f1602082486d86f70f422c5c31240a9801a006c772404f83f2013a006c0b3001a183c041c4370e79014648380b300a22182035c4df00e1014600d9068807f001c1e7403d867e04b2003c0070fbe00f418d8c40807b0c1493a831e800f08e401e8023007e1a3c182831f004618a4313803904be0a140bd8e4f01ce259471184b3000d00fe030881e807b18ac3138261060a0c6c0f0823308d2070c05a82750d3a0e0473380090cc2088c363803d0b9e207c0d284010d8100f61c0817907fa067201cc03909c2072201cc039005e00f201cc30509c207b45a7803f007200341b386a10d6e1a9c054806b04fe02b422184e103da24c201cc1ed060a138401c869700d62d3c13f80ad0ebe1f5c21283f880730e5411b8239086e0c1427081ed169e11a401f865709c207b404183b9072e1d7c498888b07660fe476480511c860f5c00280390c9202cc5d38c51035a26b44218af4807300e4045811f065608fc05f871f218205748ca40bf807647c41e18ce080a307b405f80390116047c19580510076032c413906e80a3014438f8155218102fe00b8649016601446288c491359022e0458ba519a6202c0688b5b061e07b427080bf060a2bcc15e82290df603346278033030231d42f588cb0531033640580d109c207b40458ba519a62d6c1878af3060a02fc00282bd089e033490d816f03761ffc06b40cd90160334068ccd30e46202c06d8c4f01162e9457982bd086e00cc09680d108621b5a06dc00515e6022c5d28a21006604942a886f50d621bb43a8880b19a605d453384f50c86483463a408b9016022c0198af301de28840928a8b0c4e0bf44f98ccf012e307404f80ed16b61f0437a86b10336075c37686f90576334c30c88e1063e0c2418a82db02ba036c45882e681df202c669809d0e4503b60198af309860bf43138cd31016192c667809706621d5437880ed14421f045ad40ed807a202a06fc59b00c9035e0918894817f022c5d289f316b62bcc15d803f04c207b418284e10a16062c66780a91ece334c184881f158218641148e5b1bba1bec07b82db05b20714146825103c90276270807b017d022e17f862701a6313c5ad8cd30c4e202c3258ccf013a00143258ccf15e628844d5812708c6481c21b808a81a7334c405864b0e7e333a03cc5a309be01e2067cb6917620c3c67240c5818a033c26882c0819f078c7bb40c59ed60e6c7b940c384160b4a035c30700d64c8a001c003133902be00185108153000c1be40a58006353a04ec00305d901b6001806c812f000c08b409180061572046c003272d021600187ae80fb000c43b407b8006488a03cc00323cd01c600188dc80d7000c3434065800618ea031c61f05210186215842d1dc1015e6738bb9160e334c550805719c9016657081251419015e28e85510de618f415e820b023a4aaa028d06d20ae41d4829832320fd0136026812d009e005c10486490c9e241c5808b6f21b6295c34a404f801a04fc355800d009e01340968305027e139c2cf80170c92193c4838ee11dca49040dc84af236e46e458084bb176e17fc2a28625034e1e6a027c00d0f3e005c026812d122e0bca026c00d025a006c0268201002e4614124886e809b003402682190f3d01360068243001a080432887750956006c0e68fd50c92269460b8a89024a027c04680008083000c8d88ab2801b04b4059800d0082349c3248b5d135a314430980630f36011e00b8624808302cc0968041098e1f82020c60f016600343248b5d135a0aec30980170c4a1e6c3cc86ef0df21efc3e0812314461ecc5a783cb18ed00fe00181ed02661ebc7038b72801b02cc834400b8af204b2003c4e7015e0272002c005000e)))) (q (q (ReplayFast.packedGroup 6 0x4a6c050938703b2033c019815301120562058c03f01961e94675800b0022272405080b101160d5494d800f0d5a02849c382fd03b2033c039815301f502c6296901f12460dac47c8147000a02360228a25000e0f0c10e8259132a403c3c5915a8083067c090403f80160fcc21a842312e5004600880b1026a0d8c0be40118142064427280cb00160104117822d110600442fc86210abe23b41978045007e232c236825902a600cc1dc808d13fa12a418b87ed0b06219c079408d860a104c46282f48023002c020822f01420644065808d002226141b5401180220362046c00b008208b405093a711da00441998564802310442eb8011178e0232020c0cb001601042fb860108b2491a020c0a10322139406580ef081a0cb49d391e302e600bc1f383b9262a010411d40ef801615a420885c10bae49ac55f40cb801602841ae83af01960d44294822d0be615a42eb8abe81970d6c0308023011610dc052c33d00770014022851d230a3f544ca8a25013e082c4b3400b80760294065800b0cd900ee005811f014a0354059800701e600ec02383610402039404380d103be00ca01dc0b3000e03cc19e806106b60394045820b10121dac3b687350dee030407680868017047c052833d0c9a002c030835b0216022c01d80ef004607343c9820b10121dac3b687350dee030443e80ed882601ec165400b8c9a047c052833d0016011c0778361039a0804085821510fa1e4c06087310de21dd410490db01d9032e1ad891a814b0cf405283b5086e0d6c065814082cf1cc406040cb8116059c15d803b023e00cc065816b02d200ac01c8045025e041c3e086ed237a1be4104896300c505ae061883110110506052835b086e022c01d80a8816f03fc0a190b302d63c3a052d1c7023e011c005801b06c2045401983550a160cf4052853d0b4201148df88cb01ea147c00283c3249e1cb43bb90b50f923b3c0a0854b0b6a091c36a90071bea4492052c005022a0f5c98a84dd00e202fc22a80a501ea02dc3978106808f047c023808a831738ac06a84eb01ad05c6888801b0062022a08ec03301221ef405e8171023a02cc09f89070c8610dc07f901482e3024450080bd2222241c00d8437011601fc0868170827f02440c58907222a434400d8431086e10a421e80b30116444405e87bd00fe030439b86b30336065c091878d027e1ecc002811d02ea13dc08283f91ff505c60b8878d0272213c0e890408317241c00d808b0b9e024450080bd222202cc88a90d1027e10dc21487bd087a01fc06087310e5a1d9c35289af0eee3c8c45783671fea40141fc863f020a040c7e292810d0206347f688cd005905de0358104829b0e5c0a6412d875a04b20b5c3a30259058625e812c81ff12c409640fd86f204b2078c57f025901d603a8160819f33ac48440c585fa0bda05cc513017102ee01c8420813700e42354093812622e2048c007120d021606780ff061e02d203fc341025901de19c80bb00ee033203ec20b048e0af436d87030ef6200c135807f26224ab453e80f102ee0c2c279407b857a0aec05d40778c3a0aec045820b008a146c01981df21b6233c04b8347016a019637986ed0ed219942a08536809f0f0c00240078b3a0c0c00380390ff24d442188feb085210f430340078046013c18182150b3a00cc503807b0316001c042806502ba0d9c03b807d036a06a4759872880ef4584096826108a6400c11c82331eda44dc03b85fc80f7013c0118a07060608542ce878d027235e4032807b20d60fc41b3407b825a022c1a1888e804700fc181859d0122137439f807b004648e4004843103fd008e011881f0816121498240918136013c0b5809108a63acc22987f926a208ec20880fd040627a2048c09b007e013c0b58811054208f4002812d042a022c18187f9041207f413a8239042e49949a88883059e169c714831703460bbc0488045103e147454785930ef61d9c712833d075203120b5c005007e013c181859d05c60a1411c935102d60fac71482cf24b61dc204dc03f0ff23d9c276809a801b193400640fb82b200ca027c42d26a2013c181859d084e4b847b381a5049a03ea0d2c303000e01940d884cb0f21013e3fc804f26a1068628e92ea801b00344614165801a0592045c00d0115034e00680d280af003402b419f801a149a02cc00d00b10676006899e832700340c940bd801a02f20c7c00d0ae500d60068034806700340194185801a15320c1c00d04690606006862282f7003415f4179801a0c720b8c00d0c19047e006811e82db00343a24169801a14ca0b3c00d096d058e006853882bf0034981415d801a1ada0a3c00d028d055e006890482ab00343e2414f801a156a0a5c00d065502de00680b6828b00349624141801a195209fc00d109104f600687fa827700342c24133801a234a098c00d121d04be0068c7e8257003459d4127801a2e32090c00d18d904760068ae0823700346014119801a2c9a08bc00d181104560068c2a8217003460a4109801a2262083c00d145d04160068ab88207003455540ff801a2cca07bc00d14d503d60068a9c81e7003455040ef801a32f2076c00d16a1039e0068ce681cb003461740db801a2ee206bc00d190503560068cc081a300345b840cf801a3182066c00d16f903260068a54817f00345da40bb801a2c4a05ac00d170d) (q (ReplayFast.packedGroup 6 0x13476680d6808705b44fc85c302c62cdc002403b804e0024019804300220aec5a78657008a0c243af84e900161efc01d86f30dda1df43d487510df2015407380e500b7035c00283c30a8e215c7728981023d015630c86470c960b640a5812f043e14848174043969e0c2400583010021009e483802700860c54184808b001213a4019800b00aa05b44fc820b01861bcc37686f50ed21ea43a0802d1dca150c03f816b228e14dc08f80f10a32176c07380a90c8e01342d38a0f1f59015601382fd0c4e022c0048033001605b44fc85c30416030c04f86f50cb21ac411e819b033202040b787bd23d600042fc8603058a16ec063824500da074c0ad8eda8087009c045800900162d3c3f581d7120e05b44fc85c303d6030a013c08b0012002c01d8027008621a4059404380961bcc37a816d13f2170c0b1863d0d62027c81882e10331009e004803b0016241c01385c302c605d4002403b80162d3c1849237017605bc483802794ce058a004c00b09be00241828039004e2d3c93a80df037200da004c43100220014005803b0606004c048800900960c7c37a81d70b8616f40b1403b800a13a4019800b00aa01ac483804b00761bb44d7800b0b86058c4358175089e11448f792811dca035c02185ea80ab241c022859f0116147431b80050066002c15d87bf00421bb44fc884500ae039c30c80550cca089402cc44f1dc9015e21580f080ab002c02683090a260c7a026c64b120e0c04097404b80f60b32004c0790cae002201fc9f9013e05b2017c02f019100f60b0803d08dd00ee2e1933b02c500de0458057120e01144fc836902c500be04f80cc802302a432580d080170044005878c803b264c012401183da0c1418f8309024607b42708305037600e499892751a8600cc00880f902b1004609180330072002c0bd801103da138418281bb02de1f9c013808b120e082c09489c7016900460919331007210c407c86dd085210f43af8b4f0faa03a2005c1230066002c0f6801c801700cc005801b000e00dc3de808b02461ecc26e8429086e063c02c802f066e03fc0188011023e011c07e908d0e4e04b2008c00b0066001c09187b3002215a411b823302a60fdc24f40378862002a017d111024a459200fcf8510363c9a00ec4dd08fa0ee479481588017048c20c809b029e002c01940118b8216fc00881ef063624f40744011824610dc3d984dd0066004499883051d6606ec6f78158802300cc00e81250021007602285a70036022c00384dd0166445400c81050bae01c200cc51d02fe040a008d0d1000e44ec09e801b01160114105804b012e47e48b28031119e0aec026400b8c9602cc09280868007000c008800b06ba0d9402f805b088e022c078812f113e00cc5ed821f01520aec9988063020e2c2437d400b80320d84001800b001e232c1ad8a7906aa0044050801f020200ec01b802f0066137418b898105fa01c40a9853d04b201cc00e402f80220d6c0058361000629e4017403b842629ea017c0dd0a420d541ad80950c6e44c41198d3d2509007e001801906c20d6c005800f11961484221840d082215a47d683f702a600cc1dc82330fda27e200ec49f13f1006600e808b003203c41d7800b00220ed4001833d003e022c07884dd091611dc03080a1048a04dc087802f0066137452d80a70172047432585c313f2178c0b380e4805f022c4838021841627e200fc3af069e004421c806100160284476822d0ad207b418280bb072a218c049401d802200e4045801901e20ebc0058011076a0cf44e480910872109426e848b003a11da00cc0190006002c00880e700c204541d7808b09ba0cf4245889f08ee048c00f80f502be008408380c10bc61cc2010c549029a1dbc937808b0142077425f812f03e6030c019861701521bb415d81430df20b740c48ecc803f004401c80030022137400583af091611dc44f8439084a0ed4045833d1392007609180a1026e01148de811102260824062848c803300640b9801d000602a480f833d003e00bc097815100660ee405b401f808a02a408a889f020e0014019924f1a0a1f0200ec003113e0064050901f1246220c08a836b0116004426e833d01ea08740af85e30e620304083800302be0ee40088033190e07b452d40198006227c045833d0032057c05482bb119e011200cc01107ea0fcc001808b0026227c19e80bf057a011446782091e99004677080038022000c00e805500be006400f80dd0852054401981f102b1007e005800317b608bc0508bf700060d94045836300222724065800b014211040528021003a007c05587790d6a0bfc992401980060d94045836300220cf422380230075000e065800b007e023431080b1003217ec29080028033032c01f808d0162002c310931f00320dac0018461249a1af200cc08d00164c7c065803f016218842e78549014214b400d83552536003c09d8ceb0f5a11043568c650ec20c5c07581010dce1af400c80af046600cc55882b7272a0a3414791328163002c3108459014202c41aa85210f3902c600580a1203e0dac0b984f901b24c7c2e08bf70a0a0e72046c00b019600fc046801b09ba4e9c24580110865023601f80111392032c67587a501620c5c067901f12460dac47c82c9030e00142b180451faa28940468007078638ac4ca844901b5033e06580110016) (ReplayFast.packedGroup 6 0x77c08a4017802e007c0458039004600a40088009005d00e60158009087d005e271801707e6343200bc01f09c6022c0388017000e10c4017c02f1329005e00b8ee0806f4614770820b006b001c4ca402fa30a011403d92aa805300cc00f808b005600bc7ea8029024a4612017c01f00560432014c995230a00a4512402780463b8200fc02f004e00bc23c802f1b761ecc0158db503b200cc002859926564e1c2088003109a0f5c28280750ab2350c00f402f805611640178039006a08040448474806b012401a8037007214f400185b9157d00de01c8089007200ec873870f00ba048c2f58205026e044404780368077086401cc00b25b200ac3a94037833a0114051818100961bcc4ca84570e66027c02783e0806b3434017c02b08b21394239802f13ba17d4290829a805f00bc08784730c6a017429f8e63128500be0158523005e1374770402f88e6428a015c459001600ac3b28db926ae0d7c292805d005e475c88e83870a0900be0878e630af500ae005802b077a00bc3d984270a0900be01584590fe900ae017802b023e00240198995230a01840058459006a04947ea4035811605ac061833d0de611d43be800517da169c51287c9008900be015808b023e146c22c801125620b1c19e8123001200bc018c04502064454059810502f205fa017c16b1329009e3d98ee0804301fc512401b8416461200cc51f023d004e1e181928023003c00480e2801f00e40038ee080173b84004c0050012002c00780310026005c019804500320084008804b0dea1ac400d81d706120c7c31c9144803748ac017819a80230c2400587eb03ae006c013801080370c2400587bf00a21bcc37a816f0efa1ac4370819b047a00fc00d808b0a3a4ab4767864101c9009e00d808b0232060c01340218032005c02280310026003c0048033000a002c01086ed0dee1be401a80e5023205b415d86191d9a006c08b808b05ce14742f3811a806b1bcc39983c3006a006c045843700fe0f7a01ac6f30e6600fc1f040218f820b4c06881830c96006c0544019806a005e022800f002e445405989070036166c858808b003205da00bc0450062004c0078033001600ec3df82bb0dda26bc218804313f200dc1f48017001e00cc01880450012002c01d87bf0de61df421889f90026010c026859f011614740108055110a015c073863f225a091483c4017801e00cc0188045001600ec3df843113f2004c02186f50d621bb415d804d0b3e022c28e805500ae039c30c8665000a114400b404d808a002c01d87bf086227e437689af057600de035803702c610ac3da88b52622021419e8161064d010e00587bf0dda011408f851f22021bd435886f30efa052c2c88005105e005e22784d3002e13d4772403b81a2192c21880a8806b00c400480b30206047409f81d706120c3c3f58104806300241ca402980fe451a009c00f001644ec868801322ca01142e1801b0116082c013c0312379004e21885c2801f003c01c80070b85003e048800b001e1efc01d400f8026003c02284dd01220c0c00380090066002c37986ed0dea1df437c86b1004e010c313806901a600141e18035110a0c2401482e705760132013c6f50d621bb44d780270009010e00381628027024402180910016004a007c0910016003c02980138f7e0b3402c80130231016603d809080a70244021c6f50d621bb44d78303000e002c0b68013000a009c0b1400f8122001c005800f0dda010a007c091000e002c021800f0009010e3df8010801f1ddc003800f01160164021400f800e0ddc007823d008a052c8d740438dea1d040a48ee4806b0c0c18f81d70336065404c816f01460be404581a10089009e24e885d245500260138091004e002401a800702d900d600280270076002c3df8033004e002401d8045078600e415d8303000e13a400586f30dda1df43a886f90a8e136426a816f0bc217747678591270a08f401a816506ee014c0b1808105f247ac18485f9009a40ec2f5844702e500ee0038010804f002400580270036022c021804500b6082c8de803b0062046201dc00b004e006c045804300b6030c3768009008a082c8de833d0076141c28e82bb0cca112c22680311b9a046a02dc0090086011401d84e9001644d405687bf0dda1d4433d800480ab082c41e80c28077001401d80270036022c021800900160154095811701060aec0188ffe80ab010c01380090016015405687bf0dda002400580270086027402a9135078603cc00d808b0a3a13a43a887771d9e151c26a90b5047a03dc225811f01021374371843280ab006c045820b237a0cf42f5843702b900ee02180270036022c2e7800909d2002c02586f30dda1bc43be875100aa001401d8109023244d403e80cc804b04ac04180d7004a049a01dc01b011614741e18ecf0a8e135401d815680ab006c04584e900162d3c1ac8309017610dc0b78a67019a0324002807f04164b9a021c0270036022c00484e90016444488a81030166011400283c3008602740828ed31d3e0092021d11102e2006c05e83e30e621cb43528751265e1354457803b8896137421b8432804f241c004816d004e00ec01980090022002c3df86ed0f52010c02f87eb06121be415d8ecd0ea21bcc3be830909d2011432b80550262016c073405f8f7e1bd435881d702da27e48bd85c2809b))) (q (ReplayFast.packedGroup 4 0x1e940c88271000a062c003400d802a0024000800b0046005c08f82b5008a147c045800d001e00c4105807700f6019447d400d823e002400a800d008a147c51280190b6607dc00240198012004e8c280330012004a00ac00b085a00041218047011647e40118009023e011428f803100f64aac4ca40138002005c06b80d5010e0a0c068400d8002005c0204007804201147f38013201d0006004888f003600040948032800300248c2800b00120004007804b0dea1d044478033000e2894216800d002a11ba003c0090002003c03d800b111e00cc3ed804b0dda26bc00386f50e820114012803d003a022c3ba93870466169c0338019003d007601b801c800304e400489db000200140058009230a223c0f3920700660036216816080031e3400580070012223c8c28a250042000487381e705761dd4006808a804326547ea809f1449007e02286f30efa164c4ca8145048e122200ac0150402022a007c00f01c5003601b800d003b0d1c1688fef0dea1d04016400d801a199a00dc0092309004600f89950116004402281e7003638943b686f722da02cc00e8104803f00840454017802e116400f80030559007e019802b003e005c023862104a6139426e86350116116401380290bb216fc0018505140611e2014c0f101ea0554083889f0152) (q (ReplayFast.packedGroup 3 0x3c0a3808b0a3a19340e681330242042c43e809f0f7a00441ab80048023190421d842707f21fac0378ffa801f079c00080170082000c0068a25230a01ec022808b006a003c04380db157a0012007c0450912091c4e78680801b003c00084e5002e0614001808b008a147401a9185041603b403d86ed10ca233a005c0030002008c0088003011600d40228a2500fe003432680b30016021a006c1cd10fa002e10580c110b23892001c001000e005c9a691d503b24e1c2df87ad000600cc0a98514800f0004004800b004626540068015001600040118009002e4cdc2cc8775270e380c99586eb0dba038474192bf084e) (ReplayFast.packedGroup 1 0x48ee10006001c2cd85d90b8200048fc85b71309000e00680130002008c01a80030016003402281e7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37239 : (runProg 6 (evenMask 217) (s37239,get4 s37239 0) p37239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h88 h92 h96 h104 h108 h109 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s37239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4120 u127 127),Z7010,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z5712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6388 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4486,Z7173,(R Z166 u20 20)⟩,⟨(R Z1124 u88 88),(R (R Z5291 u109 109) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2194,(R Z5815 u127 127),Z2194,Z2194⟩,⟨Z3376,(R Z6596 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4723 u124 124),(R Z7470 u108 108),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 Z1536 126),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2432,Z5984,Z2432,Z2432⟩,⟨Z3591,Z6749,Z3591,Z3591⟩⟩,⟨⟨Z631,(R (R Z4868 u76 76) u109 109),Z7822,Z631⟩,⟨Z1790,(R Z5543 u109 109),Z1790,Z1790⟩,⟨Z2680,(R Z6164 u116 116),Z2680,Z2680⟩,⟨Z3809,(R Z6878 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4240 u117 117),Z7044,(R u65 Z23 65)⟩,⟨Z928,(R Z5045 u124 124),Z928,Z928⟩,⟨(R u104 Z2058 104),Z5744,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3058 121),(R Z6434 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z268,Z4556,(R Z7227 u88 88),Z268⟩,⟨(R u71 Z1169 71),(R (R Z5312 u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2243,Z2243⟩,⟨Z3430,(R Z6638 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z436,(R Z4744 u76 76),(R (R Z7518 u88 88) u108 108),Z436⟩,⟨Z1659,(R (R Z5453 u91 91) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6024 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z6772,Z3647,Z3647⟩⟩,⟨⟨Z681,(R Z4886 u76 76),Z681,Z681⟩,⟨Z1827,(R Z5571 u127 127),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6218 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,(R Z6899 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4299 u90 90) u117 117),Z7074,(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5214 u91 91) u109 109),Z1025,Z1025⟩,⟨(R u104 Z2078 104),Z5768,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u64 Z3220 64),(R Z6480 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4636 u109 109) u117 117),(R Z7292 u116 116),(R u7 Z302 7)⟩,⟨(R u57 Z1245 57),(R Z5358 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R (R Z5852 u124 124) u127 127),Z2259,Z2259⟩,⟨Z3491,(R Z6692 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z493,(R (R Z4792 u76 76) u90 90),Z7622,Z493⟩,⟨Z1724,(R (R Z5483 u91 91) u109 109),Z1724,Z1724⟩,⟨(R Z2608 u116 116),Z6070,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z6803,Z3713,Z3713⟩⟩,⟨⟨Z704,(R (R (R Z4903 u76 76) u124 124) u127 127),Z704,Z704⟩,⟨Z1877,Z5663,Z1877,Z1877⟩,⟨Z2858,(R Z6280 u108 108),Z2858,Z2858⟩,⟨(R Z3996 u76 76),(R Z6928 u108 108),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4386,(R Z7114 u108 108),(R u65 Z71 65)⟩,⟨Z1076,(R Z5266 u124 124),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z6522 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R Z4688 u124 124),(R (R Z7349 u88 88) u108 108),(R u71 Z326 71)⟩,⟨Z1461,(R (R Z5388 u90 90) u124 124),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R (R Z5869 u117 117) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z6723,Z3534,Z3534⟩⟩,⟨⟨Z557,(R Z4842 u76 76),(R (R Z7708 u88 88) u108 108),Z557⟩,⟨Z1755,(R Z5500 u91 91),Z1755,Z1755⟩,⟨Z2658,Z6120,Z2658,Z2658⟩,⟨Z3763,(R (R Z6835 u88 88) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4964 u91 91) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5692 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6336 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4038 u76 76),Z6975,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4197,(R Z7018 u108 108),(R u1 Z10 1)⟩,⟨Z864,(R Z5020 u127 127),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z5723 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6398,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4509 u127 127),(R Z7186 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5297 u127 127),Z1129,Z1129⟩,⟨Z2210,(R (R Z5821 u109 109) u124 124),Z2210,Z2210⟩,⟨Z3385,Z6606,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z4728 u127 127),(R (R Z7484 u108 108) u116 116),(R u1 Z392 1)⟩,⟨Z1553,(R Z5419 u91 91),Z1553,Z1553⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5996,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3596,Z6755,Z3596,Z3596⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4872 u76 76) u117 117),(R Z7830 u116 116),(R (R Z651 u79 79) u109 109)⟩,⟨Z1799,(R Z5550 u127 127),Z1799,Z1799⟩,⟨(R Z2690 u20 20),Z6176,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3825,Z6885,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4249 u127 127),(R Z7051 u116 116),(R u65 Z27 65)⟩,⟨Z943,(R Z5050 u127 127),Z943,Z943⟩,⟨(R u104 Z2064 104),(R (R Z5749 u117 117) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3197 126),(R Z6444 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z272,Z4580,(R Z7241 u88 88),Z272⟩,⟨(R u71 Z1175 71),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨Z3443,(R Z6646 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z456,(R Z4748 u76 76),(R Z7550 u116 116),Z456⟩,⟨(R u1 Z1672 1),(R (R Z5463 u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6778,Z3663,Z3663⟩⟩,⟨⟨Z687,(R Z4891 u76 76),Z687,Z687⟩,⟨Z1834,(R Z5577 u117 117),Z1834,Z1834⟩,⟨Z2826,(R Z6226 u116 116),Z2826,Z2826⟩,⟨Z3880,Z6905,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4308 u90 90) u124 124),Z7079,(R u1 Z43 1)⟩,⟨Z1038,(R (R Z5220 u91 91) u124 124),Z1038,Z1038⟩,⟨(R u104 Z2082 104),(R Z5773 u127 127),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6490,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4644 u109 109) u124 124),Z7301,(R u7 Z306 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5368 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2264,(R Z5856 u127 127),Z2264,Z2264⟩,⟨Z3503,(R Z6700 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z517,(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7637 u88 88),Z517⟩,⟨Z1731,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1731,Z1731⟩,⟨Z2613,Z6078,Z2613,Z2613⟩,⟨Z3719,(R Z6807 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),(R Z4933 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,(R Z5670 u124 124),Z1893,Z1893⟩,⟨(R (R Z2875 u117 117) u127 127),Z6292,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4008 u76 76),Z6940,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4396,Z7145,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5798 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,(R Z6530 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4704 u124 124),(R Z7373 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5398 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3548,(R Z6729 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z569 u28 28),(R Z4846 u76 76),(R (R (R Z7728 u88 88) u108 108) u116 116),(R Z569 u28 28)⟩,⟨Z1760,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z6134,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3780,Z6856,Z3780,Z3780⟩⟩,⟨⟨(R Z784 u32 32),(R Z4971 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u104 Z1953 104),(R Z5697 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2949 121),Z6348,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4056,(R Z6980 u116 116),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4218,(R Z7025 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R Z5034 u109 109) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5731 u109 109) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3021 57),(R Z6408 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u117 117),Z7196,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,(R (R Z5826 u109 109) u124 124),Z2232,Z2232⟩,⟨Z3412,Z6618,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),(R Z4734 u76 76),(R Z7501 u88 88),(R u65 Z418 65)⟩,⟨(R Z1574 u32 32),(R (R Z5427 u91 91) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u104 Z2482 104),Z6004,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3610,Z6761,Z3610,Z3610⟩⟩,⟨⟨Z657,(R (R Z4876 u76 76) u109 109),(R Z7842 u116 116),Z657⟩,⟨Z1814,(R Z5559 u109 109),Z1814,Z1814⟩,⟨(R (R Z2740 u54 54) u61 61),Z6188,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,Z6889,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4260 u90 90),(R Z7057 u88 88),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z5055 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2070 104),Z5754,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3205 126),(R Z6452 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z290,Z4594,Z7265,Z290⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5330 u90 90),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2251,(R Z5843 u117 117),Z2251,Z2251⟩,⟨Z3456,(R Z6658 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z462,(R Z4774 u76 76),(R Z7567 u88 88),Z462⟩,⟨(R u65 Z1694 65),(R (R Z5469 u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6046,Z2576,Z2576⟩,⟨Z3674,(R Z6789 u108 108),Z3674,Z3674⟩⟩,⟨⟨Z693,(R Z4895 u76 76),Z693,Z693⟩,⟨Z1848,(R (R Z5582 u117 117) u124 124),Z1848,Z1848⟩,⟨Z2833,Z6240,Z2833,Z2833⟩,⟨(R Z3974 u76 76),Z6917,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4340 u91 91) u109 109),Z7089,(R u65 Z63 65)⟩,⟨Z1047,Z5230,Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R Z5778 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6502 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4667 u124 124),Z7313,(R u7 Z315 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5373 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2310,(R Z5861 u127 127),Z2310,Z2310⟩,⟨Z3519,(R Z6710 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4816 u76 76),Z7654,(R (R Z541 u76 76) u79 79)⟩,⟨Z1741,(R (R Z5492 u91 91) u124 124),Z1741,Z1741⟩,⟨Z2626,(R Z6094 u116 116),Z2626,Z2626⟩,⟨Z3733,Z6817,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1919 u109 109),(R Z5678 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2885,(R Z6308 u88 88),Z2885,Z2885⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z6955 u108 108),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4412,Z7152,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5279,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨Z3352,Z6574,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R Z4712 u117 117),(R Z7384 u108 108),(R u7 Z337 7)⟩,⟨Z1485,(R Z5405 u90 90),Z1485,Z1485⟩,⟨Z2409,Z5962,Z2409,Z2409⟩,⟨Z3566,(R Z6737 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z602,(R (R Z4858 u76 76) u127 127),(R (R Z7792 u108 108) u116 116),Z602⟩,⟨Z1764,(R (R (R Z5508 u91 91) u124 124) u127 127),Z1764,Z1764⟩,⟨Z2667,Z6144,Z2667,Z2667⟩,⟨Z3795,(R Z6861 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4991,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u104 Z1961 104),(R Z5701 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2953 121),(R Z6358 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4082,(R (R Z6988 u88 88) u108 108),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,Z7037,(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R Z5040 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2021 71),Z5738,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6420,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4545 u124 124),(R Z7204 u88 88),Z247⟩,⟨(R u7 Z1146 7),(R (R Z5308 u117 117) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u108 108),(R (R Z5830 u109 109) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3424,Z6626,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R Z4739 u76 76),(R Z7508 u108 108),(R u65 Z427 65)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R (R Z5446 u91 91) u109 109),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2507,(R Z6016 u108 108),Z2507,Z2507⟩,⟨Z3633,Z6765,Z3633,Z3633⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4882 u76 76) u109 109) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1820,(R (R Z5565 u109 109) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2809 126),Z6202,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3858,Z6894,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u90 90),Z7069,Z35⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5205 u90 90),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u104 Z2074 104),(R Z5759 u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3209 126),Z6464,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z295,(R Z4616 u124 124),(R Z7279 u108 108),Z295⟩,⟨Z1235,(R (R Z5338 u90 90) u124 124),Z1235,Z1235⟩,⟨Z2255,(R (R Z5848 u117 117) u124 124),Z2255,Z2255⟩,⟨Z3471,(R Z6668 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4783 u76 76) u127 127),Z7612,(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5475 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6056,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3707,(R Z6795 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z700,(R (R (R Z4899 u76 76) u117 117) u124 124),Z700,Z700⟩,⟨Z1871,(R (R Z5586 u124 124) u127 127),Z1871,Z1871⟩,⟨Z2848,Z6260,Z2848,Z2848⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z6921 u88 88),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u91 91),(R Z7107 u88 88),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5248,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z5784 u117 117) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,(R Z6510 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R Z4679 u117 117),Z7334,(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R (R Z5381 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5865 u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3527,Z6716,Z3527,Z3527⟩⟩,⟨⟨Z550,(R (R Z4824 u76 76) u124 124),(R Z7674 u108 108),Z550⟩,⟨Z1750,(R Z5496 u91 91),Z1750,Z1750⟩,⟨Z2652,Z6104,Z2652,Z2652⟩,⟨Z3739,(R Z6825 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z759,(R Z4954 u91 91),Z759,Z759⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5686 u109 109) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),Z6322,(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩,⟨(R Z4028 u76 76),Z6965,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4420 u127 127),Z7160,(R Z162 u20 20)⟩,⟨Z1110,(R Z5286 u109 109),Z1110,Z1110⟩,⟨(R Z2186 u108 108),Z5808,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3359,(R Z6588 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4718 u117 117) u127 127),(R Z7421 u116 116),(R u71 Z361 71)⟩,⟨Z1497,(R Z5409 u90 90),Z1497,Z1497⟩,⟨Z2415,Z5972,Z2415,Z2415⟩,⟨Z3572,(R Z6744 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z620,(R Z4863 u76 76),(R Z7812 u108 108),Z620⟩,⟨Z1773,(R Z5534 u109 109),Z1773,Z1773⟩,⟨Z2672,(R Z6156 u108 108),Z2672,Z2672⟩,⟨Z3803,(R Z6867 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),(R Z5001 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1966 104),(R Z5706 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2957 121),Z6374,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4108 u117 117),(R Z7005 u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4191 u90 90),(R Z7012 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),(R Z5715 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u84 Z186 84),Z4494,Z7176,(R u84 Z186 84)⟩,⟨(R Z1125 u88 88),Z5293,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2196,(R (R Z5816 u124 124) u127 127),Z2196,Z2196⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4724 u124 124),(R Z7472 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5415 u90 90) u124 124),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5986 u88 88),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3593,Z6750,Z3593,Z3593⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4869 u76 76),(R Z7827 u108 108),(R (R Z647 u79 79) u109 109)⟩,⟨Z1791,Z5544,Z1791,Z1791⟩,⟨Z2683,Z6166,Z2683,Z2683⟩,⟨Z3821,(R (R Z6879 u108 108) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4243,Z7046,(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R Z5046 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2059 104),(R Z5745 u124 124),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 Z3088 64),(R Z6436 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z269,(R Z4558 u109 109),Z7232,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5315 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R (R Z5835 u109 109) u124 124),Z2244,Z2244⟩,⟨Z3433,(R Z6640 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z440,(R Z4745 u76 76),(R (R Z7520 u88 88) u116 116),Z440⟩,⟨(R u1 Z1663 1),(R Z5454 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z6773,Z3649,Z3649⟩⟩,⟨⟨Z682,(R (R Z4887 u76 76) u124 124),Z682,Z682⟩,⟨Z1828,(R Z5573 u117 117),Z1828,Z1828⟩,⟨(R u126 Z2818 126),(R Z6220 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4303 u90 90),Z7075,(R u1 Z40 1)⟩,⟨Z1027,(R Z5216 u91 91),Z1027,Z1027⟩,⟨(R u104 Z2079 104),Z5769,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 Z3221 64),Z6484,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4639 u109 109),Z7295,(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5360 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z5853 u117 117),Z2260,Z2260⟩,⟨Z3498,(R (R Z6694 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z503,(R (R Z4793 u76 76) u90 90),(R (R Z7628 u108 108) u116 116),Z503⟩,⟨Z1726,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1726,Z1726⟩,⟨(R Z2610 u116 116),Z6072,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,(R Z6804 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z4925,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),Z6284,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4002 u76 76),Z6934,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4388,(R Z7119 u88 88),Z88⟩,⟨Z1077,(R Z5267 u127 127),Z1077,Z1077⟩,⟨Z2136,(R Z5790 u109 109),Z2136,Z2136⟩,⟨Z3324,(R Z6524 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z328 71),(R Z4691 u127 127),Z7363,(R u71 Z328 71)⟩,⟨Z1464,(R (R Z5394 u90 90) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z6724,Z3545,Z3545⟩⟩,⟨⟨Z559,(R Z4843 u76 76),(R (R Z7714 u88 88) u108 108),Z559⟩,⟨Z1756,(R (R Z5501 u91 91) u124 124),Z1756,Z1756⟩,⟨Z2659,Z6124,Z2659,Z2659⟩,⟨Z3775,(R (R Z6837 u88 88) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z780,(R (R Z4965 u91 91) u127 127),Z780,Z780⟩,⟨(R (R Z1949 u46 46) u54 54),Z5693,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6340,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4041 u76 76) u124 124),Z6976,(R (R Z4041 u76 76) u124 124),(R (R Z4041 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4200,(R Z7020 u116 116),(R u1 Z12 1)⟩,⟨Z882,(R Z5021 u109 109),Z882,Z882⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5724 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6400,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4510 u127 127),Z7188,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5301 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R (R Z5822 u109 109) u127 127),Z2212,Z2212⟩,⟨Z3386,Z6608,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4730 u124 124) u127 127),(R Z7486 u116 116),(R u1 Z398 1)⟩,⟨Z1564,(R (R Z5423 u91 91) u109 109),Z1564,Z1564⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨Z3606,Z6757,Z3606,Z3606⟩⟩,⟨⟨Z652,(R Z4873 u76 76),(R Z7837 u108 108),Z652⟩,⟨Z1805,Z5552,Z1805,Z1805⟩,⟨(R Z2691 u20 20),Z6180,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3830,Z6886,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4251 u127 127),Z7053,(R u65 Z28 65)⟩,⟨(R u84 Z944 84),(R (R Z5052 u117 117) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z2067 104),(R Z5750 u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3198 126),Z6446,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z285,(R Z4583 u124 124),(R (R Z7244 u88 88) u108 108),Z285⟩,⟨(R Z1177 u88 88),(R (R (R Z5325 u90 90) u91 91) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨Z3446,(R Z6648 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z457,(R (R Z4749 u76 76) u124 124),(R Z7553 u108 108),Z457⟩,⟨(R u1 Z1678 1),(R Z5464 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u117 117),Z6036,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z6779,Z3665,Z3665⟩⟩,⟨⟨Z689,(R (R Z4892 u76 76) u124 124),Z689,Z689⟩,⟨Z1838,Z5578,Z1838,Z1838⟩,⟨Z2827,(R Z6228 u116 116),Z2827,Z2827⟩,⟨Z3881,(R Z6906 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4311 u90 90) u127 127),(R Z7080 u116 116),(R u1 Z44 1)⟩,⟨Z1041,(R (R Z5221 u91 91) u127 127),Z1041,Z1041⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6492,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4648 u109 109) u127 127),(R Z7305 u116 116),(R u7 Z308 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5370 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2265,(R (R Z5858 u117 117) u124 124),Z2265,Z2265⟩,⟨Z3505,(R Z6702 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z518,(R (R Z4801 u76 76) u91 91),(R (R Z7639 u88 88) u108 108),Z518⟩,⟨Z1734,(R Z5489 u91 91),Z1734,Z1734⟩,⟨Z2619,Z6080,Z2619,Z2619⟩,⟨Z3722,Z6811,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),Z4934,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R Z5671 u127 127),Z1894,Z1894⟩,⟨(R Z2876 u127 127),Z6300,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4010 u76 76),(R Z6942 u108 108),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4406 u117 117),(R Z7148 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5275 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3333,(R Z6532 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z7377,Z334⟩,⟨Z1475,(R (R Z5401 u90 90) u124 124),Z1475,Z1475⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3550,Z6731,Z3550,Z3550⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4847 u76 76) u124 124),(R Z7778 u108 108),(R Z570 u28 28)⟩,⟨Z1761,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1761,Z1761⟩,⟨(R Z2663 u116 116),Z6136,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3782,Z6857,Z3782,Z3782⟩⟩,⟨⟨(R u96 Z798 96),Z4974,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u104 Z1954 104),(R Z5698 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),Z6352,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4058 u90 90),Z6981,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4220,Z7026,(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R (R Z5035 u109 109) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2016 71),Z5735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6414,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4540 u117 117),(R Z7198 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5305 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R (R Z5827 u109 109) u127 127),Z2233,Z2233⟩,⟨Z3413,Z6620,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4735 u76 76) u90 90),Z7503,(R u65 Z421 65)⟩,⟨(R Z1577 u32 32),(R (R Z5429 u91 91) u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u104 Z2489 104),Z6006,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3611,(R Z6762 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z663,(R (R Z4878 u76 76) u109 109),(R (R Z7849 u108 108) u116 116),Z663⟩,⟨Z1816,(R Z5561 u109 109),Z1816,Z1816⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6190 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R Z6890 u88 88),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4271 u90 90),Z7061,(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5056 u124 124) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u104 Z2071 104),Z5755,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3206 126),Z6458,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z291,Z4596,(R Z7274 u108 108),Z291⟩,⟨(R Z1205 u20 20),(R (R Z5332 u90 90) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,Z5844,Z2252,Z2252⟩,⟨Z3458,(R Z6660 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z473,(R Z4775 u76 76),Z7569,Z473⟩,⟨(R u65 Z1695 65),(R (R Z5471 u91 91) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6048,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3675,(R Z6791 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z695,(R (R Z4896 u76 76) u124 124),Z695,Z695⟩,⟨(R u104 Z1851 104),(R (R Z5583 u117 117) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2836,Z6244,Z2836,Z2836⟩,⟨(R Z3976 u76 76),Z6918,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u91 91),(R Z7093 u116 116),(R u65 Z64 65)⟩,⟨Z1049,(R Z5231 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R Z5779 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6504 u88 88),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4668 u124 124),Z7320,(R u7 Z316 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5375 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2313,(R (R Z5862 u124 124) u127 127),Z2313,Z2313⟩,⟨Z3521,(R Z6712 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4817 u76 76),(R Z7656 u108 108),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1743,(R (R Z5493 u91 91) u127 127),Z1743,Z1743⟩,⟨Z2631,(R Z6096 u116 116),Z2631,Z2631⟩,⟨Z3735,(R Z6818 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R Z4947 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),(R Z5679 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2887 64),Z6314,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4022 u76 76),(R Z6957 u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4415 u124 124),(R Z7154 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R Z5281 u117 117),Z1107,Z1107⟩,⟨Z2180,Z5804,Z2180,Z2180⟩,⟨Z3353,Z6576,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4714 u117 117) u124 124),Z7387,(R u7 Z339 7)⟩,⟨Z1487,(R (R Z5406 u90 90) u124 124),Z1487,Z1487⟩,⟨Z2411,Z5964,Z2411,Z2411⟩,⟨Z3568,Z6740,Z3568,Z3568⟩⟩,⟨⟨Z605,(R Z4859 u76 76),(R Z7793 u108 108),Z605⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨Z2668,Z6146,Z2668,Z2668⟩,⟨Z3799,Z6863,Z3799,Z3799⟩⟩,⟨⟨Z811,(R Z4994 u109 109),Z811,Z811⟩,⟨(R u104 Z1962 104),(R (R Z5703 u117 117) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2954 121),(R Z6360 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4084,(R (R Z6990 u88 88) u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4234,Z7038,(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R Z5041 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2022 71),Z5740,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6422,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z262,(R Z4547 u124 124),Z7208,Z262⟩,⟨(R u7 Z1148 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u108 108),(R (R Z5831 u109 109) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3425,Z6628,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R Z4741 u76 76),(R Z7510 u116 116),(R u65 Z428 65)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5447 u91 91),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u57 Z2509 57),Z6018,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z6767,Z3642,Z3642⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4883 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨(R u126 Z2812 126),Z6206,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3859,Z6895,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4283 u90 90) u109 109),Z7070,(R u1 Z36 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5206 u90 90) u124 124),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u104 Z2075 104),(R Z5760 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6468,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z296,(R Z4624 u109 109),(R Z7281 u116 116),Z296⟩,⟨(R u57 Z1239 57),(R (R Z5339 u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R (R Z5849 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3472,Z6670,Z3472,Z3472⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4787 u76 76) u90 90),(R Z7614 u108 108),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5479 u91 91) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6058 u88 88),Z2596,Z2596⟩,⟨Z3708,Z6799,Z3708,Z3708⟩⟩,⟨⟨Z701,(R (R (R Z4900 u76 76) u117 117) u127 127),Z701,Z701⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨Z2850,Z6264,Z2850,Z2850⟩,⟨(R (R Z3988 u76 76) u90 90),Z6923,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4364 u91 91) u124 124),Z7109,(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),Z5253,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6512 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),Z4683,Z7336,(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5382 u90 90) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5866 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3530,Z6717,Z3530,Z3530⟩⟩,⟨⟨Z551,(R (R Z4825 u76 76) u127 127),Z7675,Z551⟩,⟨Z1752,(R (R Z5497 u91 91) u124 124),Z1752,Z1752⟩,⟨Z2655,Z6108,Z2655,Z2655⟩,⟨Z3753,(R Z6827 u116 116),Z3753,Z3753⟩⟩,⟨⟨Z762,(R Z4956 u91 91),Z762,Z762⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6324,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4030 u76 76),(R Z6967 u108 108),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4474,(R Z7167 u108 108),Z163⟩,⟨Z1119,(R Z5287 u109 109),Z1119,Z1119⟩,⟨Z2187,(R Z5809 u124 124),Z2187,Z2187⟩,⟨Z3372,Z6590,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4720 u117 117) u127 127),Z7428,(R u71 Z362 71)⟩,⟨Z1498,(R (R Z5410 u90 90) u124 124),Z1498,Z1498⟩,⟨Z2417,Z5974,Z2417,Z2417⟩,⟨Z3574,Z6745,Z3574,Z3574⟩⟩,⟨⟨Z621,(R Z4865 u76 76),(R (R Z7813 u108 108) u116 116),Z621⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨Z2674,Z6158,Z2674,Z2674⟩,⟨Z3805,Z6868,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z840 65),(R Z5010 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,(R (R Z5707 u124 124) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6378,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4113 u124 124),Z7006,(R Z4113 u124 124),(R Z4113 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4192 u90 90),Z7013,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z5716 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6394 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4506 u124 124),Z7181,(R Z189 u76 76)⟩,⟨(R Z1126 u88 88),Z5295,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2198,(R Z5817 u109 109),Z2198,Z2198⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4726 u127 127),(R Z7475 u108 108),Z387⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5416 u90 90) u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5988 u88 88),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3594,Z6752,Z3594,Z3594⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4870 u76 76),(R (R Z7828 u108 108) u116 116),(R (R Z649 u79 79) u109 109)⟩,⟨Z1793,Z5546,Z1793,Z1793⟩,⟨(R Z2688 u20 20),Z6168,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3823,(R Z6881 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4247 u124 124),Z7047,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5048,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2061 104),(R Z5746 u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z3095 u28 28) u58 58),Z6440,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨Z270,Z4564,(R Z7234 u108 108),Z270⟩,⟨(R u71 Z1172 71),(R (R Z5317 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R (R Z5836 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3437,Z6642,Z3437,Z3437⟩⟩,⟨⟨Z452,(R Z4746 u76 76),Z7546,Z452⟩,⟨(R u1 Z1666 1),(R Z5459 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z6775 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z683,(R (R Z4888 u76 76) u127 127),Z683,Z683⟩,⟨Z1832,(R Z5575 u124 124),Z1832,Z1832⟩,⟨(R Z2821 u117 117),Z6222,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3868,Z6901,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4304 u90 90),Z7076,(R u1 Z41 1)⟩,⟨Z1030,(R Z5217 u91 91),Z1030,Z1030⟩,⟨(R u104 Z2080 104),Z5771,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3231,(R Z6486 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4642 u109 109) u124 124),(R Z7296 u88 88),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R Z5361 u90 90) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z5854,Z2261,Z2261⟩,⟨Z3500,(R (R Z6696 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z514,(R (R Z4796 u76 76) u90 90),(R Z7634 u88 88),Z514⟩,⟨Z1728,(R (R Z5485 u91 91) u109 109),Z1728,Z1728⟩,⟨Z2611,Z6074,Z2611,Z2611⟩,⟨Z3716,Z6805,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z4929 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1885,Z5666,Z1885,Z1885⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6286 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4004 u76 76),Z6937,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4390 u109 109),(R Z7122 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5268,Z1079,Z1079⟩,⟨Z2140,(R (R Z5794 u109 109) u124 124),Z2140,Z2140⟩,⟨Z3325,(R (R Z6526 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z329 71),Z4699,(R Z7366 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5395 u90 90) u109 109) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z6725,Z3546,Z3546⟩⟩,⟨⟨Z561,(R Z4844 u76 76),(R (R Z7716 u88 88) u116 116),Z561⟩,⟨Z1758,(R (R Z5502 u91 91) u127 127),Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6126 u88 88),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3776,Z6849,Z3776,Z3776⟩⟩,⟨⟨(R Z782 u32 32),Z4967,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5695,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6342 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4042 u76 76) u124 124),(R Z6978 u108 108),(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4211,(R Z7023 u108 108),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5027 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5727 u109 109),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3019 57),Z6404,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,Z7190,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5302 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z5823 u109 109),Z2213,Z2213⟩,⟨Z3388,(R Z6614 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4731 u124 124) u127 127),(R Z7488 u116 116),(R u1 Z405 1)⟩,⟨Z1565,(R Z5424 u91 91),Z1565,Z1565⟩,⟨Z2461,Z6000,Z2461,Z2461⟩,⟨Z3608,Z6758,Z3608,Z3608⟩⟩,⟨⟨Z653,(R (R Z4874 u76 76) u124 124),(R (R Z7838 u108 108) u116 116),Z653⟩,⟨Z1808,(R Z5557 u124 124),Z1808,Z1808⟩,⟨(R Z2692 u20 20),Z6182,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3833,Z6887,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4252 u127 127),Z7055,(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R (R Z5053 u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2068 104),(R Z5751 u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 Z3199 126),Z6448,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z287,(R Z4584 u124 124),Z7258,Z287⟩,⟨Z1198,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1198,Z1198⟩,⟨Z2249,(R Z5841 u124 124),Z2249,Z2249⟩,⟨Z3454,Z6650,Z3454,Z3454⟩⟩,⟨⟨Z459,(R (R Z4750 u76 76) u127 127),Z7554,Z459⟩,⟨(R u65 Z1689 65),(R (R Z5465 u91 91) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6040,Z2560,Z2560⟩,⟨Z3671,(R Z6782 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z690,(R (R Z4893 u76 76) u127 127),Z690,Z690⟩,⟨(R Z1839 u40 40),(R Z5579 u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2828,Z6232,Z2828,Z2828⟩,⟨Z3890,Z6910,Z3890,Z3890⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4312 u90 90) u127 127),Z7083,(R u1 Z45 1)⟩,⟨Z1044,Z5226,Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z5776,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6498 u88 88),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4660 u117 117),Z7308,(R u7 Z309 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5371 u90 90) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2268,(R (R Z5859 u117 117) u127 127),Z2268,Z2268⟩,⟨Z3506,(R Z6704 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z519,(R (R (R Z4811 u76 76) u91 91) u124 124),(R (R Z7641 u88 88) u116 116),Z519⟩,⟨Z1735,(R (R Z5490 u91 91) u117 117),Z1735,Z1735⟩,⟨Z2620,(R Z6086 u108 108),Z2620,Z2620⟩,⟨Z3727,(R Z6814 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z719 7),(R Z4935 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,(R Z5672 u109 109),Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),Z6304,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4012 u76 76),Z6947,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4408 u117 117),(R Z7150 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5276 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5800 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,Z6570,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z335 7),(R Z4709 u117 117),(R Z7379 u108 108),(R u7 Z335 7)⟩,⟨Z1481,(R (R Z5402 u90 90) u127 127),Z1481,Z1481⟩,⟨Z2404,Z5958,Z2404,Z2404⟩,⟨Z3563,Z6732,Z3563,Z3563⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4848 u76 76) u127 127),(R Z7780 u116 116),(R Z572 u28 28)⟩,⟨Z1762,(R (R Z5506 u91 91) u124 124),Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z6138,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3783,(R Z6859 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u96 Z800 96),(R Z4977 u124 124),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1956,Z5699,Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z6354,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4060 u90 90),(R Z6984 u88 88),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4221 u109 109),(R Z7031 u108 108),(R u1 Z17 1)⟩,⟨Z897,Z5037,Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z5736 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4543,(R Z7200 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5306 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2236 u108 108),(R (R Z5828 u109 109) u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3415,(R Z6622 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4736 u76 76) u91 91),Z7505,(R u65 Z422 65)⟩,⟨(R u96 Z1581 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u104 Z2495 104),Z6008,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3613,Z6763,Z3613,Z3613⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4880 u76 76) u109 109),(R (R Z7851 u108 108) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1817,(R (R Z5562 u109 109) u117 117),Z1817,Z1817⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6192 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3841,Z6892,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u90 90),Z7062,(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5196 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2072 104),Z5756,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3207 126),Z6460,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z293,Z4603,Z7275,Z293⟩,⟨(R Z1206 u32 32),(R Z5335 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2253,(R Z5845 u124 124),Z2253,Z2253⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨Z484,(R Z4777 u76 76),Z7572,Z484⟩,⟨(R u65 Z1698 65),(R (R Z5472 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6052,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3677,Z6793,Z3677,Z3677⟩⟩,⟨⟨Z696,(R (R Z4897 u76 76) u127 127),Z696,Z696⟩,⟨(R u104 Z1857 104),(R Z5584 u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2838,Z6248,Z2838,Z2838⟩,⟨(R Z3982 u76 76),Z6919,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4354 u91 91) u117 117),Z7095,(R u65 Z65 65)⟩,⟨Z1054,(R Z5233 u124 124),Z1054,Z1054⟩,⟨(R u57 Z2100 57),Z5780,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z6506 u88 88),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4670 u127 127),Z7325,(R u7 Z317 7)⟩,⟨Z1355,(R Z5376 u90 90),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5863 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,Z6713,Z3522,Z3522⟩⟩,⟨⟨Z547,(R (R Z4818 u76 76) u109 109),(R Z7658 u116 116),Z547⟩,⟨Z1746,(R Z5494 u91 91),Z1746,Z1746⟩,⟨Z2632,Z6100,Z2632,Z2632⟩,⟨Z3737,Z6822,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4950 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5680 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u64 Z2896 64),Z6316,(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨(R Z4025 u76 76),Z6959,(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u124 124),(R Z7156 u116 116),Z141⟩,⟨Z1108,(R Z5283 u124 124),Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z5805 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3355,Z6580,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4715 u117 117) u124 124),(R (R Z7393 u108 108) u116 116),(R u7 Z340 7)⟩,⟨Z1495,(R (R Z5407 u90 90) u127 127),Z1495,Z1495⟩,⟨Z2412,Z5968,Z2412,Z2412⟩,⟨Z3569,Z6741,Z3569,Z3569⟩⟩,⟨⟨Z609,(R Z4861 u76 76),(R Z7799 u108 108),Z609⟩,⟨Z1770,(R Z5530 u124 124),Z1770,Z1770⟩,⟨Z2669,Z6148,Z2669,Z2669⟩,⟨Z3800,(R Z6865 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u1 Z814 1),(R Z4998 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1963 104),(R (R Z5704 u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4086,Z7001,Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,Z7041,(R u65 Z21 65)⟩,⟨(R Z915 u90 90),Z5042,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),(R Z5741 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6424,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z265,(R Z4548 u124 124),(R Z7211 u108 108),Z265⟩,⟨(R u7 Z1149 7),(R Z5310 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2240 u108 108),(R (R Z5832 u109 109) u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3427,Z6630,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R Z4742 u76 76),Z7511,(R u65 Z430 65)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R (R Z5450 u91 91) u117 117),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z6768 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z679,(R Z4884 u76 76),Z679,Z679⟩,⟨Z1822,(R Z5568 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2813 126),Z6208,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,(R Z6897 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4284 u90 90) u109 109),(R Z7071 u88 88),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5207 u90 90) u127 127),Z1023,Z1023⟩,⟨(R u104 Z2076 104),(R (R Z5766 u109 109) u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u64 Z3217 64),Z6472,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z297,(R (R Z4633 u109 109) u117 117),(R (R Z7288 u108 108) u116 116),Z297⟩,⟨(R u57 Z1242 57),(R Z5353 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,(R Z5850 u124 124),Z2257,Z2257⟩,⟨Z3473,Z6672,Z3473,Z3473⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4789 u76 76) u90 90),(R Z7616 u116 116),(R Z491 u90 90)⟩,⟨Z1712,(R (R Z5480 u91 91) u127 127),Z1712,Z1712⟩,⟨Z2605,(R Z6060 u88 88),Z2605,Z2605⟩,⟨Z3710,Z6800,Z3710,Z3710⟩⟩,⟨⟨Z702,(R (R Z4901 u76 76) u124 124),Z702,Z702⟩,⟨Z1874,(R Z5661 u124 124),Z1874,Z1874⟩,⟨Z2851,Z6268,Z2851,Z2851⟩,⟨(R (R Z3990 u76 76) u91 91),Z6925,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4382,Z7111,(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R Z5256 u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5786 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R (R Z6518 u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),Z4684,Z7337,(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5383 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z5867 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z6719,Z3531,Z3531⟩⟩,⟨⟨Z553,(R Z4839 u76 76),(R (R Z7683 u108 108) u116 116),Z553⟩,⟨Z1753,(R (R Z5498 u91 91) u127 127),Z1753,Z1753⟩,⟨Z2656,Z6110,Z2656,Z2656⟩,⟨Z3754,(R Z6832 u88 88),Z3754,Z3754⟩⟩,⟨⟨Z769,(R Z4959 u91 91),Z769,Z769⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6328,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z6971 u88 88),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4478,(R (R Z7168 u108 108) u116 116),(R Z164 u20 20)⟩,⟨Z1121,(R (R Z5288 u109 109) u117 117),Z1121,Z1121⟩,⟨(R Z2188 u108 108),(R (R Z5812 u117 117) u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4721 u124 124),(R Z7430 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5411 u90 90) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2423,Z5976,Z2423,Z2423⟩,⟨Z3575,(R Z6746 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z623,(R (R Z4866 u76 76) u124 124),(R Z7819 u108 108),Z623⟩,⟨Z1788,(R Z5540 u124 124),Z1788,Z1788⟩,⟨Z2677,Z6160,Z2677,Z2677⟩,⟨Z3806,(R Z6870 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z843 65),(R Z5011 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z5708,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4115 u124 124),(R Z7007 u116 116),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4196 u91 91),Z7016,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5019 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z5718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z6396 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z194,(R Z4508 u124 124),(R Z7184 u108 108),Z194⟩,⟨(R Z1128 u88 88),(R Z5296 u124 124),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2207,(R (R Z5819 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R Z4727 u127 127),(R Z7477 u116 116),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5994,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3595,(R Z6753 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z650 u109 109),(R Z4871 u76 76),(R Z7829 u108 108),(R Z650 u109 109)⟩,⟨Z1796,(R Z5549 u124 124),Z1796,Z1796⟩,⟨(R Z2689 u20 20),Z6172,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3824,Z6884,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4248 u124 124),(R Z7049 u108 108),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z5049 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z2062 104),(R (R Z5748 u117 117) u124 124),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6442 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z271,Z4579,(R Z7236 u116 116),Z271⟩,⟨(R u71 Z1174 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R (R (R Z5837 u109 109) u124 124) u127 127),Z2246,Z2246⟩,⟨Z3441,Z6644,Z3441,Z3441⟩⟩,⟨⟨Z453,(R (R Z4747 u76 76) u117 117),(R Z7548 u108 108),Z453⟩,⟨(R u1 Z1668 1),(R (R Z5462 u91 91) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z6777 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z684,(R Z4889 u76 76),Z684,Z684⟩,⟨Z1833,(R Z5576 u127 127),Z1833,Z1833⟩,⟨Z2825,Z6224,Z2825,Z2825⟩,⟨Z3875,Z6903,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4307 u90 90) u124 124),(R Z7078 u108 108),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5218 u91 91) u117 117),Z1032,Z1032⟩,⟨(R u104 Z2081 104),(R Z5772 u124 124),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3237 u61 61),(R Z6488 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4643 u109 109) u124 124),Z7300,(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R (R Z5362 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,(R Z5855 u124 124),Z2262,Z2262⟩,⟨Z3501,(R Z6698 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z515,(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z7636 u88 88),Z515⟩,⟨Z1729,(R (R (R Z5486 u91 91) u109 109) u124 124),Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z6076,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3718,Z6806,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1888,Z5669,Z1888,Z1888⟩,⟨(R Z2874 u117 117),(R Z6288 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4006 u76 76),Z6939,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u109 109),(R (R Z7124 u88 88) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5270,Z1082,Z1082⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨Z3326,(R (R Z6528 u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R Z4703 u124 124),Z7370,(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5396 u90 90) u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R (R Z5872 u124 124) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R Z6727 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z564,(R (R Z4845 u76 76) u117 117),(R (R Z7719 u88 88) u108 108),Z564⟩,⟨Z1759,(R (R Z5503 u91 91) u117 117),Z1759,Z1759⟩,⟨(R Z2661 u116 116),(R Z6128 u88 88),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3778,(R Z6852 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R Z783 u32 32),Z4969,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z1951 104),(R Z5696 u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6344 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4044 u76 76) u124 124),Z6979,(R (R Z4044 u76 76) u124 124),(R (R Z4044 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,Z7024,(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z5031 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5730 u109 109) u124 124),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3020 57),(R Z6406 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,(R Z7191 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5303 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,(R Z5825 u109 109),Z2226,Z2226⟩,⟨Z3390,(R Z6616 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4732 u124 124) u127 127),Z7489,(R u65 Z415 65)⟩,⟨Z1566,(R Z5426 u91 91),Z1566,Z1566⟩,⟨(R u64 Z2464 64),Z6002,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3609,(R Z6760 u108 108),Z3609,Z3609⟩⟩,⟨⟨Z654,(R (R Z4875 u76 76) u127 127),(R Z7839 u108 108),Z654⟩,⟨Z1813,(R Z5558 u127 127),Z1813,Z1813⟩,⟨Z2735,Z6184,Z2735,Z2735⟩,⟨Z3835,Z6888,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4256 u90 90) u91 91),Z7056,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z5054 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2069 104),(R (R Z5752 u124 124) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3204 126),(R Z6450 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z288,(R Z4590 u109 109),(R Z7261 u108 108),Z288⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5328 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2250,(R Z5842 u127 127),Z2250,Z2250⟩,⟨Z3455,Z6652,Z3455,Z3455⟩⟩,⟨⟨Z461,(R Z4772 u76 76),(R (R Z7562 u108 108) u116 116),Z461⟩,⟨(R u65 Z1692 65),(R Z5468 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,Z6044,Z2563,Z2563⟩,⟨Z3672,Z6786,Z3672,Z3672⟩⟩,⟨⟨Z692,(R (R Z4894 u76 76) u117 117),Z692,Z692⟩,⟨(R u104 Z1845 104),(R Z5580 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2830,Z6236,Z2830,Z2830⟩,⟨Z3939,(R Z6913 u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u91 91),(R Z7084 u88 88),(R u65 Z62 65)⟩,⟨Z1046,(R Z5227 u109 109),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z5777 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6500 u88 88),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4666 u124 124),(R Z7309 u88 88),(R u7 Z314 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5372 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2308,(R Z5860 u124 124),Z2308,Z2308⟩,⟨Z3517,Z6708,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z4812 u76 76) u91 91) u127 127),(R Z7642 u88 88),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1740,(R Z5491 u91 91),Z1740,Z1740⟩,⟨Z2623,Z6092,Z2623,Z2623⟩,⟨Z3729,(R Z6816 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z720 7),(R Z4936 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,Z5673,Z1897,Z1897⟩,⟨Z2878,(R Z6306 u88 88),Z2878,Z2878⟩,⟨(R Z4014 u76 76),Z6953,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4411,Z7151,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5278,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4711 u117 117),(R Z7381 u116 116),(R u7 Z336 7)⟩,⟨Z1484,(R Z5403 u90 90),Z1484,Z1484⟩,⟨Z2407,Z5960,Z2407,Z2407⟩,⟨Z3564,Z6733,Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4857 u76 76) u124 124),(R Z7783 u108 108),Z599⟩,⟨Z1763,(R (R Z5507 u91 91) u127 127),Z1763,Z1763⟩,⟨Z2665,Z6142,Z2665,Z2665⟩,⟨Z3793,Z6860,Z3793,Z3793⟩⟩,⟨⟨(R u96 Z804 96),(R Z4978 u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1957,(R Z5700 u124 124),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6356,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4068,(R Z6986 u88 88),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u109 109),(R (R Z7032 u108 108) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z5038 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2019 71),(R Z5737 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6418,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4544,Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5307 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u108 108),(R Z5829 u109 109),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3422,(R Z6624 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R Z4737 u76 76),Z7506,(R u65 Z424 65)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5443 u91 91),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6014 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3620,Z6764,Z3620,Z3620⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4881 u76 76) u109 109) u124 124),(R Z7852 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1818,(R (R Z5564 u109 109) u124 124),Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z6200,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,Z6893,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4275 u90 90),(R Z7064 u108 108),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5203 u90 90),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u104 Z2073 104),Z5758,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3208 126),Z6462,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z294,(R Z4615 u124 124),(R Z7276 u116 116),Z294⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5337 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2254,(R Z5846 u127 127),Z2254,Z2254⟩,⟨Z3470,(R Z6666 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4782 u76 76) u124 124),(R Z7608 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5474 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3679,Z6794,Z3679,Z3679⟩⟩,⟨⟨Z699,(R (R Z4898 u76 76) u117 117),Z699,Z699⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5585 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2839,(R Z6252 u88 88),Z2839,Z2839⟩,⟨(R Z3984 u76 76),Z6920,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4356 u91 91) u117 117),(R Z7105 u116 116),(R u65 Z66 65)⟩,⟨Z1070,(R Z5234 u127 127),Z1070,Z1070⟩,⟨(R u57 Z2102 57),(R Z5781 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R Z6508 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R Z4671 u127 127),(R Z7332 u88 88),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5380 u90 90) u124 124),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5864 u117 117) u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,Z6715,Z3524,Z3524⟩⟩,⟨⟨Z548,(R Z4819 u76 76),(R Z7669 u108 108),Z548⟩,⟨Z1749,(R (R Z5495 u91 91) u117 117),Z1749,Z1749⟩,⟨Z2651,Z6102,Z2651,Z2651⟩,⟨Z3738,Z6823,Z3738,Z3738⟩⟩,⟨⟨Z758,(R (R Z4951 u90 90) u127 127),Z758,Z758⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5685 u109 109) u124 124),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u104 Z2907 104),Z6318,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4026 u76 76),Z6964,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨Z156,(R Z4418 u127 127),(R Z7159 u108 108),Z156⟩,⟨Z1109,(R Z5284 u127 127),Z1109,Z1109⟩,⟨(R Z2185 u108 108),(R Z5806 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3357,(R Z6586 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4716 u117 117) u124 124),(R Z7407 u108 108),(R u7 Z342 7)⟩,⟨Z1496,(R (R Z5408 u90 90) u117 117),Z1496,Z1496⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3570,Z6742,Z3570,Z3570⟩⟩,⟨⟨Z615,(R Z4862 u76 76),(R Z7801 u116 116),Z615⟩,⟨Z1771,(R Z5531 u127 127),Z1771,Z1771⟩,⟨Z2671,(R Z6154 u108 108),Z2671,Z2671⟩,⟨Z3801,Z6866,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z817 1),(R Z5000 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1965 104),(R Z5705 u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2956 121),Z6370,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4098,Z7003,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R Z7042 u88 88),(R u65 Z22 65)⟩,⟨Z917,Z5044,Z917,Z917⟩,⟨(R u104 Z2057 104),(R Z5742 u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3034 57),Z6428,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,(R Z4551 u127 127),(R Z7223 u108 108),Z267⟩,⟨(R u71 Z1167 71),(R Z5311 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,(R (R (R Z5833 u109 109) u117 117) u124 124),Z2241,Z2241⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4743 u76 76) u109 109),(R Z7516 u88 88),(R u65 Z431 65)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R Z5452 u91 91) u124 124),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6022 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z6771,Z3645,Z3645⟩⟩,⟨⟨Z680,(R (R Z4885 u76 76) u117 117),Z680,Z680⟩,⟨Z1826,(R Z5570 u124 124),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6212,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,Z6898,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4291 u90 90),Z7073,(R u1 Z38 1)⟩,⟨Z1024,(R Z5210 u91 91),Z1024,Z1024⟩,⟨(R u104 Z2077 104),(R (R Z5767 u109 109) u127 127),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u64 Z3219 64),(R Z6478 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z298,(R (R Z4635 u109 109) u117 117),(R Z7289 u108 108),Z298⟩,⟨(R u57 Z1244 57),(R Z5356 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,(R Z5851 u127 127),Z2258,Z2258⟩,⟨Z3489,(R Z6690 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4790 u76 76) u90 90),(R Z7621 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1723,(R (R Z5482 u91 91) u109 109),Z1723,Z1723⟩,⟨(R Z2607 u116 116),Z6068,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z6802 u108 108),Z3712,Z3712⟩⟩,⟨⟨Z703,(R (R Z4902 u76 76) u127 127),Z703,Z703⟩,⟨Z1876,(R Z5662 u127 127),Z1876,Z1876⟩,⟨Z2857,Z6272,Z2857,Z2857⟩,⟨(R (R Z3992 u76 76) u91 91),Z6926,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4384,Z7112,(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),(R Z5257 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2123 121),(R Z5787 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R (R Z6520 u88 88) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z325 71),(R Z4687 u124 124),(R Z7346 u88 88),(R u71 Z325 71)⟩,⟨Z1447,(R Z5387 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R (R Z5868 u124 124) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,(R Z6720 u88 88),Z3533,Z3533⟩⟩,⟨⟨Z555,(R Z4840 u76 76),(R (R Z7703 u88 88) u116 116),Z555⟩,⟨Z1754,(R (R Z5499 u91 91) u117 117),Z1754,Z1754⟩,⟨Z2657,Z6114,Z2657,Z2657⟩,⟨Z3756,(R Z6833 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z771,(R Z4961 u91 91),Z771,Z771⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5691 u124 124),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6334 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4037 u76 76),Z6973,(R Z4037 u76 76),(R Z4037 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4480,(R Z7172 u116 116),(R Z165 u20 20)⟩,⟨(R Z1123 u88 88),(R (R Z5290 u109 109) u124 124),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2189,(R Z5814 u124 124),Z2189,Z2189⟩,⟨Z3375,(R Z6594 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R Z4722 u124 124),(R Z7464 u108 108),(R u71 Z365 71)⟩,⟨(R u126 Z1535 126),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2427,Z5978,Z2427,Z2427⟩,⟨Z3589,Z6748,Z3589,Z3589⟩⟩,⟨⟨Z625,(R (R Z4867 u76 76) u127 127),(R Z7821 u116 116),Z625⟩,⟨Z1789,(R Z5541 u127 127),Z1789,Z1789⟩,⟨Z2678,(R Z6162 u116 116),Z2678,Z2678⟩,⟨Z3808,(R Z6872 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z845 65),Z5012,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z5710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6386 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4116 u124 124),Z7009,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37239 ok37239)
