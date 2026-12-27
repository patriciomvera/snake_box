import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s42538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 2080595991) (lf 981902375571374166) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 8633941012189639344172) (lf 35738356211743) (lf 35738356211743)) (node (lf 121510733373595) (lf 1103496268653133856) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9740061028098481635332) (lf 3506539) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1368103) (lf 119852807553048) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 1053942375477182518) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 774704900767809564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301387) (lf 1008911877701107776) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 100064887242806) (lf 48930482233367) (lf 48930482233367)) (node (lf 65425170161703) (lf 864791188308672552) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698602707) (lf 1053965466160939104) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 7674674284960909033504) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 119853613269003) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 963864886311043116) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101288663) (lf 1103486373450989606) (lf 15101288663) (lf 15101288663))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 1008906378532012056) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356277897) (lf 8265096210403906191418) (lf 13356277897) (lf 13356277897)) (node (lf 1071986469458690250) (lf 6124985642184786214924) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10134659219) (lf 105562176487464) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 8264961085922410414108) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 112158239916108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8120901689) (lf 7453277320681902964756) (lf 8120901689) (lf 8120901689))) (node (node (lf 32437673631771) (lf 102263910498362) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 1053947873035026472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 7969786163542802956324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505680) (lf 123154631426144) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389105) (lf 837769594302578742) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008926177661403294) (lf 1103500667773452336) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 647185) (lf 100064618266648) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 105559827677208) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777801) (lf 1053944574500438074) (lf 1777801) (lf 1777801)) (node (lf 13503516619794991923246) (lf 7305604284502109274124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980732527781374738436) (lf 9329115176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 918820093944234012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695943) (lf 116555078467668) (lf 1695943) (lf 1695943)) (node (lf 3195139) (lf 7231862349700968775702) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 1053947873035026443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 123152148201512) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 1103496267310956556) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326247) (lf 7674674288259443916838) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 774704900767711256) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8634031089679745056822) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1103500669518282826) (lf 1859683) (lf 1859683))) (node (node (lf 1433735) (lf 128649974185995) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 117654455762968) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8634031095177303195712) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906513073) (lf 7453277316283856453644) (lf 15906513073) (lf 15906513073))) (node (node (lf 84023517546404981246148614) (lf 94566053412875) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 85769960849436) (lf 12282388643) (lf 12282388643)) (node (lf 15101206733) (lf 117655798071382) (lf 15101206733) (lf 15101206733)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 112158239719431) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 819749698234925100) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565912) (lf 1103469879702585366) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3375413) (lf 8781532985775163473976) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 117656804704342) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893935505438) (lf 918828890037256236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 990912328639266970) (lf 1103478676735262756) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 8053391384) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1053942376416755766) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 6789149491433807593480) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 85768618082315) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693858444) (lf 85769960357916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 105561170165824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 7305649324896429572116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619751945) (lf 954865381221548043) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 1053942375476805672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 6789149506826970382372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 119854821228555) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325087) (lf 1008900881376870444) (lf 12819325087) (lf 12819325087)) (node (lf 15101255887) (lf 1103496269055787046) (lf 15101255887) (lf 15101255887))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339370061861) (lf 954865381221548056) (lf 31339370061861) (lf 31339370061861)) (node (lf 1777863) (lf 963872581550260282) (lf 1777863) (lf 1777863)) (node (lf 1071985919098699946) (lf 7010429357724455305228) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403111059) (lf 116553870016523) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 7084387479601361141788) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 7969822183543728963604) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 963875882702389312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 112158239719464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1103512759717183496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178785) (lf 7453313358275015016484) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453062800) (lf 8053882887) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115624272048) (lf 8043645207327418089526) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510288929) (lf 1103492971728814136) (lf 6510288929) (lf 6510288929))) (node (node (lf 647199) (lf 105562444922904) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 1008918473160097816) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 7822338327135587500096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958095) (lf 7231844329804901122060) (lf 1958095) (lf 1958095))) (node (node (lf 954848892909928580) (lf 864785695783780396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702701) (lf 954848889755303964) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 8265123247394833252438) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 105562445381696) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 128649974808616) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 1103466581033435156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 2751766563) (lf 963856087935844376) (lf 2751766563) (lf 2751766563)) (node (lf 15235342531) (lf 963870382661222454) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 7231754255613330292744) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695919) (lf 8053260299) (lf 1695919) (lf 1695919)) (node (lf 11068262641749675245580) (lf 1008926169741606936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058124478226456714) (lf 963875880085143616) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 7674674273965792755724) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 864791188308672523) (lf 118209782145171) (lf 118209782145171)) (node (lf 3422855189) (lf 819749693805658152) (lf 3422855189) (lf 3422855189)) (node (lf 15101206673) (lf 8634085152666482901082) (lf 15101206673) (lf 15101206673)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 963886877550231636) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 1103483073842315286) (lf 15101272279) (lf 15101272279)) (node (lf 3506485) (lf 7969930289725995352120) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 117655797940235) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 954857685714108460) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853149) (lf 1103490771363348516) (lf 14832853149) (lf 14832853149))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 963864884028997656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 864793389747929146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630361895557480490) (lf 6789194527430081380360) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879587985) (lf 85770967646236) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 8265105227498765598796) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147479) (lf 8781388850795878055956) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 1008908580172857402) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 102261292744744) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1103469878763061256) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522841) (lf 7453232293481722200100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 123154631262304) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1053936877919060012) (lf 1581121) (lf 1581121)) (node (lf 1843359) (lf 1103489672254357546) (lf 1843359) (lf 1843359))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920724719606218145828) (lf 102261292744728) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712325) (lf 8265123232001670463546) (lf 1712325) (lf 1712325)) (node (lf 1941709) (lf 7674512144379207122956) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 123154362794024) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 837755300651417628) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 963886876543598676) (lf 7449731143) (lf 7449731143)) (node (lf 2023615) (lf 7969930269934786052116) (lf 2023615) (lf 2023615))) (node (node (lf 120407194837147) (lf 1008911878707740736) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655833) (lf 116556286296104) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 1103472078054785036) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 6789167522324991524902) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 128649974824971) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 8633941017687197483062) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305041) (lf 1103492972131467326) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187975) (lf 117656804573208) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 981901273039798296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 918839883811356736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958125) (lf 7453223273088327909388) (lf 1958125) (lf 1958125))) (node (node (lf 116558702747780) (lf 963864887317676076) (lf 116558702747780) (lf 116558702747780)) (node (lf 11879686289) (lf 8634040082585348653084) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 1008923970986836054) (lf 123709085573325) (lf 123709085573325)) (node (lf 3383707) (lf 7674674279463350894614) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 981896878013235276) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279021593) (lf 128650914381864) (lf 66524279021593) (lf 66524279021593)) (node (lf 48934106603545) (lf 1103475377126588436) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440941) (lf 7453313361573549899818) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (node (lf 6778363941) (lf 85769960259608) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 981884781036519478) (lf 1613893) (lf 1613893)) (node (lf 128658095751330) (lf 7969660047360073564168) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 2214731789) (lf 819740903416971292) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 123152148201496) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 8265123235300205346880) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 7969930265536739541004) (lf 679987) (lf 679987))) (node (node (lf 963870386419851398) (lf 981884783653765174) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 169328146415636) (lf 954857684640038952) (lf 169328146415636) (lf 169328146415636)) (node (lf 5839167571) (lf 1053962166686498906) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 6789140497428692369440) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489084564) (lf 1008922874092453972) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104466155454634) (lf 837764096744439852) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 1103472078994309146) (lf 50033349713947) (lf 50033349713947)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564831) (lf 119855827943514) (lf 1564831) (lf 1564831)) (node (lf 106115691372703) (lf 8265105209906579554348) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1103512761596231716) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 100067236438150) (lf 94566053412888) (lf 100067236438150) (lf 100067236438150)) (node (lf 963883583311200390) (lf 8265060181606887161914) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962059) (lf 5534689831825006821388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 94567328481320) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 6863008536317934354460) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 981896877006602316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986667575) (lf 7231889370199221420052) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092911641) (lf 1053944574500093963) (lf 48932092911641) (lf 48932092911641)) (node (lf 105015642742935) (lf 963875879145439272) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 1103478674856214536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277083) (lf 7969759141945038684196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 1053965465221333003) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592305) (lf 8043618185729653817398) (lf 4362592305) (lf 4362592305)) (node (lf 1794255) (lf 1103489672657010736) (lf 1794255) (lf 1794255))) (node (node (lf 7527046286980976582794) (lf 85770966892568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 918839882200645656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613961) (lf 1008908577958264890) (lf 1613961) (lf 1613961)) (node (lf 61030076833871) (lf 6789077436038792790028) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190542357) (lf 9328967720) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 8265006121918684200988) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 1008922871475208276) (lf 16040730831) (lf 16040730831)) (node (lf 991297) (lf 6125057705276382412822) (lf 991297) (lf 991297))) (node (node (lf 102815008776339) (lf 105562445217856) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 117655797940264) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384919) (lf 1103483073171226636) (lf 14564384919) (lf 14564384919)) (node (lf 3211559) (lf 7010591501604692099110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 128651921129578) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 918834387595395126) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 1103496271069052996) (lf 15101206689) (lf 15101206689))) (node (node (lf 1302667) (lf 9060515864) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 1053958868151468056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 8043735284817523802176) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958065) (lf 6789167508031340363788) (lf 1958065) (lf 1958065))) (node (node (lf 47832447000599) (lf 1008900883859898412) (lf 47832447000599) (lf 47832447000599)) (node (lf 450611) (lf 1008892085149630492) (lf 450611) (lf 450611)) (node (lf 15101206735) (lf 117654590095446) (lf 15101206735) (lf 15101206735)) (node (lf 3260681) (lf 6789122479731647971354) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305586188) (lf 112159246549068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1515702) (lf 8043600165833586163756) (lf 1515702) (lf 1515702)) (node (lf 66526963769429) (lf 1103489670777962516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 7969849224932702535736) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 22541666230281) (lf 22541666230281)) (node (lf 94569074278532) (lf 105557411561496) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512599404548) (lf 1008906378935009334) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603336999258325028) (lf 6272586614173472079880) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 8053882904) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104516) (lf 981890279936835648) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 6789095454835348815892) (lf 2007251) (lf 2007251))) (node (node (lf 31337759301653) (lf 1053942377423388726) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638441930775) (lf 94564711235624) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430150867) (lf 1053965465221365856) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 7453250305681208459296) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1053958868151468043) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 8043645201829859950636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 1103500666297057306) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 4228112411) (lf 1008923973335646294) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 864785694508711980) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569931) (lf 1103500666699710496) (lf 14698569931) (lf 14698569931))) (node (node (lf 9740061028098951421958) (lf 3539307) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 56627600613411) (lf 123151745089560) (lf 56627600613411) (lf 56627600613411)) (node (lf 14295801989) (lf 100063612010550) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012121219110) (lf 6789140484234552836104) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731940489) (lf 1008892087498440732) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 864776894657396764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 105559962189888) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 31337759301641) (lf 864793387331960843) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 954863182198259752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134467) (lf 8053899364) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 7969822190140798730272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 1053962166686400523) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309471) (lf 8265123224305089069100) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101288655) (lf 1103489671985922086) (lf 15101288655) (lf 15101288655))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339370061863) (lf 1053942375476805656) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564335815) (lf 954865382295502906) (lf 14564335815) (lf 14564335815)) (node (lf 1071986469458690218) (lf 6272559594774731063308) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10403094675) (lf 105557411561483) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 819740900799725596) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 112158239932492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264353848) (lf 7674638249566820237332) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 50031738724379) (lf 918839882200645639) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 105561169854504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 1103492968507588616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 7010591500505180471332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079196) (lf 6845923339) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 7527136373262611120182) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 1103486374658949176) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 102263909990424) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 1053947873035026456) (lf 129204361732267) (lf 129204361732267)) (node (lf 972891882010476680) (lf 102262635266106) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1958123) (lf 7453178237092054122508) (lf 1958123) (lf 1958123))) (node (node (lf 117108525670547) (lf 819749699509993516) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 7896161312436369653788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 116556286427220) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7305649325995941199894) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 1053947875249963072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 1053965465221333032) (lf 4362543129) (lf 4362543129)) (node (lf 16577650887) (lf 1103500665357533196) (lf 16577650887) (lf 16577650887)) (node (lf 3457321) (lf 7969822193439333613606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 819740897712504856) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 954863184614424630) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695879) (lf 128652189450264) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 117654589980696) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 954868682172563520) (lf 129207314768067) (lf 129207314768067)) (node (lf 1712305) (lf 7969786150348663422988) (lf 1712305) (lf 1712305))) (node (node (lf 84023517546408279848181766) (lf 94567329103916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 1053928081826037788) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1053959968602800214) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 6494019610548032061466) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 112159246712908) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414164371814629418) (lf 7084387488397454164012) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900403601495457816) (lf 1103472078725873686) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3391797) (lf 7453376419664914595896) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 117654589980683) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893667069982) (lf 7896161321232462676012) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 1103483074781839396) (lf 15101305051) (lf 15101305051))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 88858040197222780681601030) (lf 837764092583575576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687883331) (lf 7822284280641524072506) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 7231871349203642138632) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 85771235917852) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1053947873974894656) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007253) (lf 7453223277486374420500) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188949) (lf 963872583899070522) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107957911) (lf 100063611633704) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 7010510435711887654948) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 119856096542810) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 8634085127377715462188) (lf 12819292335) (lf 12819292335)) (node (lf 1843415) (lf 1103500667102363686) (lf 1843415) (lf 1843415))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 963872580610506776) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253833) (lf 963872581684478010) (lf 14564253833) (lf 14564253833)) (node (lf 1941739) (lf 7231790286609372577804) (lf 1941739) (lf 1941739))) (node (node (lf 12013723795) (lf 117656804573224) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 7527109337371195686940) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 963886875201421396) (lf 7449747535) (lf 7449747535)) (node (lf 16376496348) (lf 8781478922788425629716) (lf 16376496348) (lf 16376496348))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 963886874261880872) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211553) (lf 7674674287159932289060) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 9060679780) (lf 1335331) (lf 1335331)) (node (lf 106115624272032) (lf 8265006136212335362102) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510223393) (lf 1103496270263746616) (lf 6510223393) (lf 6510223393))) (node (node (lf 647215) (lf 112159246352408) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 112156897542168) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979623499) (lf 7896125303430559924288) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958063) (lf 6125057699778824273932) (lf 1958063) (lf 1958063))) (node (node (lf 116558702747794) (lf 918828887084204043) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953460911) (lf 8634031075386093895708) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010252525584) (lf 981902373222563926) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3350935) (lf 6789194535126662774806) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 954875280248963148) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 8053882920) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 1103469879568367636) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (node (lf 3020234789) (lf 1008892084880637976) (lf 3020234789) (lf 3020234789)) (node (lf 14161633475) (lf 8634040096878999814198) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 5534689829625983565832) (lf 6913024035) (lf 6913024035))) (node (node (lf 7600842271574581133446) (lf 9329115160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 119853479051288) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058123378647646346) (lf 963875880219361344) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 7969822179145682452492) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 864791193341919286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825508373) (lf 837764092583575592) (lf 3825508373) (lf 3825508373)) (node (lf 1712273) (lf 1008926171352268890) (lf 1712273) (lf 1712273)) (node (lf 3162383) (lf 7453313352777456877594) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 981901276059746388) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 8264979109117012951084) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 1103489670912180246) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 8781623057767711047736) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 1302683) (lf 117657073287254) (lf 1302683) (lf 1302683)) (node (lf 106115691405471) (lf 954857685848326188) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 1103492970386636836) (lf 15101305045) (lf 15101305045))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 819750800901554310) (lf 1008900880973791256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504854511622) (lf 8633941019886220738618) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13355938164155175485482) (lf 7453277314084833198088) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027071633) (lf 85769960259595) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 774704904525938716) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 963882477154910284) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 6789149498030877360148) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846101) (lf 1008908580441292858) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669479) (lf 102262634922024) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531272257522516036) (lf 1103472077786349576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162395) (lf 8781397866791225835556) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 123154362843232) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356228145) (lf 94566053888044) (lf 35738356228145) (lf 35738356228145)) (node (lf 14698602703) (lf 1103492970789290026) (lf 14698602703) (lf 14698602703))) (node (node (lf 6346382602072256233604) (lf 9060024331) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 102261426962456) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 981886980059775034) (lf 14027366537) (lf 14027366537)) (node (lf 1941677) (lf 7969660049559096819724) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 123154631229480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 7527136358968959959068) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 8265123246295321624660) (lf 14027448523) (lf 14027448523)) (node (lf 1958079) (lf 6272586621870053474326) (lf 1958079) (lf 1958079))) (node (node (lf 102814874558611) (lf 1008911876090232843) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639543) (lf 1008923970718318632) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 1103473177566429196) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326241) (lf 6789194543922755797030) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 9060679782) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 864791192066850870) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1103500668712976446) (lf 15101304993) (lf 15101304993))) (node (node (lf 1302673) (lf 119855827861528) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 1008922871206674456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813212455107) (lf 918839883945574464) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040960209) (lf 7969732107153134878732) (lf 16040960209) (lf 16040960209))) (node (node (lf 47830433718291) (lf 981879285827190828) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460881) (lf 963856090218020892) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 1008923971121053782) (lf 14027448525) (lf 14027448525)) (node (lf 3178761) (lf 7969822184643240591382) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635348) (lf 981896878281670732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12886417590) (lf 6863008545114027376684) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769431) (lf 1103478675661520916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457325) (lf 7969822195638356869162) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 94560953106456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505150531) (lf 8634058111277509328950) (lf 55530505150531) (lf 55530505150531)) (node (lf 195719848542276) (lf 5903633718300100444168) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 3288473613) (lf 864776894657298443) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 1053965465221333016) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 981890278594658368) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 5903633724897170210836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 1008906381149601846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328549068820) (lf 963864884028997672) (lf 169328549068820) (lf 169328549068820)) (node (lf 6107603027) (lf 119854821326938) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 6789149504627947126816) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084556) (lf 116557293060180) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 104466155454618) (lf 7527136367765052981292) (lf 104466155454618) (lf 104466155454618)) (node (lf 190221619183690) (lf 1103475377529241626) (lf 190221619183690) (lf 190221619183690)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 119853479051275) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 963864884968865836) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 1103475378334548006) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800901554310) (lf 864791188308672536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027382981) (lf 918836585276473402) (lf 14027382981) (lf 14027382981)) (node (lf 131407411962027) (lf 5682263784414951669772) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 100064618266664) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 7084369465202851627036) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 1008918473428697164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023639) (lf 7453250299084138692628) (lf 2023639) (lf 2023639))) (node (node (lf 48932092846089) (lf 1053944576715079738) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505322647) (lf 981890277923356712) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 1103483072902791176) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 6789194542823244169252) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 1053965467436007520) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592289) (lf 8264979114614571089974) (lf 4362592289) (lf 4362592289)) (node (lf 1794207) (lf 1103490772168654896) (lf 1794207) (lf 1794207))) (node (node (lf 7527046286980775231620) (lf 85771235328024) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 954868679756480536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777873) (lf 8634085135074296856634) (lf 1777873) (lf 1777873)) (node (lf 13503516619794991923246) (lf 6125012663782550487052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677893637) (lf 128652189450280) (lf 1677893637) (lf 1677893637)) (node (lf 35737416605737) (lf 864776897073512476) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 1008922871609426004) (lf 13893198023) (lf 13893198023)) (node (lf 794689) (lf 6272631657866327261206) (lf 794689) (lf 794689))) (node (node (lf 120409073901723) (lf 105562176798784) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772715033) (lf 119853479051304) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441649815) (lf 1103489670241091596) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 7231952430489609371686) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 128650914381835) (lf 11476983971) (lf 11476983971)) (node (lf 6644359235) (lf 7896161326730020814902) (lf 6644359235) (lf 6644359235)) (node (lf 123709890961569) (lf 1103500669115629636) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433739) (lf 9328951320) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 116556286296088) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 8265096213702441074752) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040730801) (lf 7231889365801174908940) (lf 16040730801) (lf 16040730801))) (node (node (lf 47832447049751) (lf 94567060521004) (lf 47832447049751) (lf 47832447049751)) (node (lf 483379) (lf 1008892085283848220) (lf 483379) (lf 483379)) (node (lf 15101206733) (lf 1053959967663226966) (lf 15101206733) (lf 15101206733)) (node (lf 3293449) (lf 6272631660065350516762) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 112156897542155) (lf 88521223397525) (lf 88521223397525)) (node (lf 12886417590) (lf 8264961094718503436332) (lf 12886417590) (lf 12886417590)) (node (lf 53332287332377) (lf 1103490770289606676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244337) (lf 7453367412465659838520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3391851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11074289796) (lf 112155286634520) (lf 11074289796) (lf 11074289796)) (node (lf 14295802051) (lf 8634085132875273601078) (lf 14295802051) (lf 14295802051)) (node (lf 195719848296484) (lf 6789122469836043321352) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 128649974824984) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 1008911876358930496) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 6051252713483388846100) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 1053942377691824182) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772698647) (lf 1053936877918584872) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698586323) (lf 123153356193888) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 7231952427191074488352) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 116557293224020) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 1103472079396962336) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 117656804687958) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 8265060173910305767468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14698569883) (lf 1103473179177041956) (lf 14698569883) (lf 14698569883))) (node (node (lf 79174032212100) (lf 3162479) (lf 79174032212100) (lf 79174032212100)) (node (lf 56628003282983) (lf 6711214104) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747289221) (lf 1053942375477198902) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 7453223270889304653832) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10805715085) (lf 1008892087766876188) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907596) (lf 1008892084880736284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849541) (lf 1053947873035321408) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 6125057704176870785044) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 864793392365174842) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 1008906378532012072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 128650914381924) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 8781478929385495396384) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 1053962168901124186) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325111) (lf 981879284820557868) (lf 12819325111) (lf 12819325111)) (node (lf 1843419) (lf 1103490771497566246) (lf 1843419) (lf 1843419))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 100063611633688) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712327) (lf 954865383637680186) (lf 1712327) (lf 1712327)) (node (lf 1071986469458493610) (lf 6493920523659648335884) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013707411) (lf 112159514787880) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8633895967397272535068) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1053954471044661324) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 7305739396888977145876) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 918839886428602432) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1103496267042521096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 7231952429390097743908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 128651921014884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 7822284278442500816950) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510288977) (lf 1103489673193881656) (lf 6510288977) (lf 6510288977))) (node (node (lf 385035) (lf 105557411430407) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 105561169854488) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 102262635282490) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8781343810401557757964) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 837764098019508268) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681310224) (lf 8265096193911231774748) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1958095) (lf 116556286443604) (lf 1958095) (lf 1958095)) (node (lf 3252619) (lf 6789149499130388987926) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 105562176946240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 123153356161064) (lf 8120705081) (lf 8120705081)) (node (lf 14430036119) (lf 1103512759985618956) (lf 14430036119) (lf 14430036119)) (node (lf 3162411) (lf 8781478932684030279718) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 837755296490422296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 8265105215404137693238) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1103500669920936016) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433759) (lf 8053260295) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 1053959967663112216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 8043744292016778559552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723101360) (lf 7231952416195958210572) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 84023517546408279781031942) (lf 837769595577647158) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 85769960865820) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1008926170010091610) (lf 14027432081) (lf 14027432081)) (node (lf 3260685) (lf 6789167515727921758234) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 112158239719435) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629402) (lf 7527109346167288709164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622509781) (lf 1103473178237517846) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424565) (lf 7674755362948341383224) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 1319071) (lf 1053959969609433174) (lf 1319071) (lf 1319071)) (node (lf 11732412989545260630046) (lf 8043735273822407524396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 1103486373316771876) (lf 14832853205) (lf 14832853205))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 88859811084653856798556166) (lf 864785690750451736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 8043645209526441345082) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630363545429098538) (lf 7453232278088559411208) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 1053928081825431563) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 954875277900152908) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 963872584167505978) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 864793387331960872) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972369477) (lf 1103464381204840456) (lf 48933972369477) (lf 48933972369477)) (node (lf 3408153) (lf 7231871364596804927524) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 123154362826848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292319) (lf 1008900882584829996) (lf 12819292319) (lf 12819292319)) (node (lf 15101255839) (lf 1103478677137915946) (lf 15101255839) (lf 15101255839))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 31338833158153) (lf 981886979388424216) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630345) (lf 8634040099078023069754) (lf 1630345) (lf 1630345)) (node (lf 15906726093) (lf 7305577262904345001996) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 119855827861544) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 7896044218846057807900) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 963886875335639124) (lf 5302214727) (lf 5302214727)) (node (lf 2023663) (lf 7969885233938512265236) (lf 2023663) (lf 2023663))) (node (node (lf 87421711769747) (lf 981890281211904064) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543159) (lf 1008922871206674472) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 1103466580496564236) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 7969822192339821985828) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 8053882891) (lf 2617548835) (lf 2617548835)) (node (lf 106115624206496) (lf 864791190724673590) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401054597152) (lf 1103500668310323256) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 81605370723245044590002182) (lf 116557292929048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 112158239719448) (lf 129205167055019) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 8043699256020504772672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 6789140486433576091660) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558232961156) (lf 918828891312324652) (lf 116558232961156) (lf 116558232961156)) (node (lf 106114751766673) (lf 954848890963263516) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076880) (lf 981902373356781654) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 954875280517398604) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953443865) (lf 128649974825000) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348821) (lf 1103472078591655956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326251) (lf 7453277332776530870314) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 55528357437477) (lf 85768618082328) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 963870383869182006) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 5903624711100845686792) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 85771235426332) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 119854821228568) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 8634040102376557953088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7674737324360576057356) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 918834388870463542) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 169328549183524) (lf 864785690750451752) (lf 169328549183524) (lf 169328549183524)) (node (lf 15101206673) (lf 119853613351002) (lf 15101206673) (lf 15101206673)) (node (lf 3211535) (lf 7674674281662374150170) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 981901276328181844) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911211163) (lf 837764095402262572) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866687700) (lf 1103492969447112726) (lf 123159866687700) (lf 123159866687700)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 1008926172358901850) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 8634031084182186917932) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1103496268921569316) (lf 15101305037) (lf 15101305037))) (node (node (lf 1400971) (lf 3473779) (lf 1400971) (lf 1400971)) (node (lf 95668720124038) (lf 94564711235608) (lf 95668720124038) (lf 95668720124038)) (node (lf 98531217821735768159698950) (lf 864793391090106426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 7453313342881852227592) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027202705) (lf 85771236081692) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 8633850931400998748188) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 963882477289128012) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 7453232284685629177876) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188937) (lf 102261292744715) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015642841239) (lf 918839882200645672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 1103473177297993736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 6789167521225479897124) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 123708011454623) (lf 123152148201483) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356228129) (lf 1053936878858616876) (lf 35738356228129) (lf 35738356228129)) (node (lf 1794263) (lf 1103483075587145776) (lf 1794263) (lf 1794263))) (node (node (lf 7526974222789667537028) (lf 9060532235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 1053944574500093976) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 981886981401952314) (lf 1777861) (lf 1777861)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 6711214091) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 7822284264148849655836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 981901273710936148) (lf 14027448519) (lf 14027448519)) (node (lf 16510730430) (lf 6789122477532624715798) (lf 16510730430) (lf 16510730430))) (node (node (lf 120407060603027) (lf 105562176782400) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558569) (lf 117654455762984) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104419557713788950) (lf 1103475376589717516) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195173) (lf 7231916401692590342182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 8053899275) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8265060179407863906358) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 1103490773510832196) (lf 15101272273) (lf 15101272273))) (node (node (lf 1433745) (lf 123154362794008) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 116554944118808) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 918839885153534016) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960177) (lf 6789149493632830849036) (lf 16040960177) (lf 16040960177))) (node (node (lf 30238650343447) (lf 981879286095626284) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 981870487385358364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206735) (lf 8634085150467459645526) (lf 15101206735) (lf 15101206735)) (node (lf 3211529) (lf 8781478923887937257494) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635340) (lf 1008918475777507404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12886417590) (lf 7084369473998944649260) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348761) (lf 1103483073708097556) (lf 53332287348761) (lf 53332287348761)) (node (lf 3506477) (lf 7453313364872084783152) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541129293829) (lf 3408231) (lf 22541129293829) (lf 22541129293829)) (node (lf 94569074278532) (lf 100059182333976) (lf 94569074278532) (lf 94569074278532)) (node (lf 55531042086981) (lf 981884782378696758) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542244) (lf 6789077433839769534472) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 5435957261) (lf 918820094950866972) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 123153356161048) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 981890278728876096) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 1008906381418037302) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 981879282806915112) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1053962167626055770) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 7453232291282698944544) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 116554944118795) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104466155389082) (lf 7822284272944942678060) (lf 104466155389082) (lf 104466155389082)) (node (lf 190221619183642) (lf 1103483074110750746) (lf 190221619183642) (lf 190221619183642)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 35736342749213) (lf 119856096378970) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 963864885103083564) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1103478676869480486) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 954863182198259736) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564253893) (lf 918836586618650682) (lf 14564253893) (lf 14564253893)) (node (lf 131407411765419) (lf 5903624713299868942348) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 100059182333963) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 7822239228152575868956) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 1008918473562914892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023607) (lf 7674611227969055965204) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252200188107210772) (lf 102263642062906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 1008911876090232872) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237781) (lf 1103486371437723656) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326235) (lf 7453277329477995986980) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 123154362990688) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953509409) (lf 837769592960401462) (lf 35737953509409) (lf 35737953509409)) (node (lf 1761487) (lf 1103492971191943216) (lf 1761487) (lf 1761487))) (node (node (lf 139275) (lf 9060024344) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 963875879145439256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335753) (lf 1008908579166224442) (lf 14564335753) (lf 14564335753)) (node (lf 1648378493627121710) (lf 6272586616372495335436) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5704458261) (lf 9060679720) (lf 5704458261) (lf 5704458261)) (node (lf 26941055115281) (lf 8633941003393546321948) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695947) (lf 8634085149367948017748) (lf 1695947) (lf 1695947)) (node (lf 3162371) (lf 6789140491931134230550) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 105559961894923) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 119854821228584) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134471) (lf 1103490769752735756) (lf 14430134471) (lf 14430134471)) (node (lf 3260711) (lf 7305739406784581795878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 128652189565034) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1103512763743715396) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695883) (lf 9060532248) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 981902372551442456) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 954868680830386240) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941713) (lf 7453250294686092181516) (lf 1941713) (lf 1941713))) (node (node (lf 84022336846697872777953286) (lf 1053936877918584843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 8634085118581622439964) (lf 3959873587) (lf 3959873587)) (node (lf 1712333) (lf 117655798054998) (lf 1712333) (lf 1712333)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1053954470104891403) (lf 88521223397517) (lf 88521223397517)) (node (lf 1573049) (lf 819749696892747820) (lf 1573049) (lf 1573049)) (node (lf 66526426865689) (lf 1103496267847827476) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260721) (lf 7674728341350577111096) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9739988966106397196292) (lf 3441003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94569074278532) (lf 116553870016536) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289283) (lf 1008906380142968886) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 7969714090555602108424) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604689) (lf 963856091224653852) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 8053899288) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920055308) (lf 1008911876493148224) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023651) (lf 6789122476433113088020) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768329) (lf 100064618807350) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680295) (lf 94566053412904) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916739) (lf 1053965465221382240) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 7305739403486046912544) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 116556286296075) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 864785693166534700) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853195) (lf 1103483074513403936) (lf 14832853195) (lf 14832853195)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 117654455762955) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935570974) (lf 918828888695078956) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14698504347) (lf 1103475378200330276) (lf 14698504347) (lf 14698504347))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 128649974317080) (lf 56628540153895) (lf 56628540153895)) (node (lf 954875284410613892) (lf 100063612026934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 6494001586253917896712) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 85770967482396) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 85768618180636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 105561170149440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691))) (node (node (lf 48932092846103) (lf 918836587893719098) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104703966975552176150) (lf 100062269456424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698569923) (lf 128650914381926) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 119855828107354) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819325103) (lf 1008900881242652716) (lf 12819325103) (lf 12819325103)) (node (lf 15101288607) (lf 1103492970520854566) (lf 15101288607) (lf 15101288607))) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833174537) (lf 864793387331960856) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027382921) (lf 8265105217603160948794) (lf 14027382921) (lf 14027382921)) (node (lf 1062978719843958954) (lf 6789068428839538032652) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161191059) (lf 116557292929064) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 819740902141902876) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 8043744303011894837332) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 7453313349478921994260) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 954868679756480523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 112156897542184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 7305739405685070168100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 128649974808587) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115288670369) (lf 7896071254737473241142) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 1103490772705525816) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385055) (lf 105562176487448) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 963882476215304216) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 1053944575440011322) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 6789122472035066576908) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771907383428) (lf 864785690750451723) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751783085) (lf 954848889621086236) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1053958869091172436) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 7969741119849947774998) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539877081226) (lf 105561169854475) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 6845923368) (lf 3825541145) (lf 3825541145)) (node (lf 16577650839) (lf 1103464382010146836) (lf 16577650839) (lf 16577650839)) (node (lf 3195179) (lf 7453340380972290916390) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 954848888546885656) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 963870382527004726) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695903) (lf 9060679704) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 117655797940248) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634004080183119200394) (lf 8265105220901695832128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 7453313345080875483148) (lf 974947) (lf 974947))) (node (node (lf 100615985488019) (lf 864791193073483830) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 1053928082765594652) (lf 12550824083) (lf 12550824083)) (node (lf 1843409) (lf 1008926170144309338) (lf 1843409) (lf 1843409)) (node (lf 3293453) (lf 7453250302382673575962) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 112159515148364) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414162721943142426) (lf 7822257251347178405932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384981) (lf 1103478675795738646) (lf 14564384981) (lf 14564384981)) (node (lf 3473717) (lf 7969903268128231079992) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 117656804851798) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 8265096202707324796972) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853197) (lf 1103489671851704356) (lf 14832853197) (lf 14832853197))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 88859811120685952419553286) (lf 954857684640038936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106338197510) (lf 8265006138411358617658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545428901930) (lf 7453250292487068925960) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 1053928084040663068) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 7822194192156302082076) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 954875279242330188) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 7969732111551181389844) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 981886979388424203) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091735) (lf 1008908577555300392) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 1103466580228128776) (lf 48933972369429) (lf 48933972369429)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972785569808) (lf 123152013983755) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7084410014100092207262) (lf 94566053871660) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843407) (lf 1103483075184492586) (lf 1843407) (lf 1843407))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339370061833) (lf 1008908577555300376) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564335813) (lf 963872582892437562) (lf 14564335813) (lf 14564335813)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 119856096297000) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 837755299309240348) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8634040113371674230868) (lf 7449731147) (lf 7449731147)) (node (lf 16577847487) (lf 7674755343157132083220) (lf 16577847487) (lf 16577847487))) (node (node (lf 102815008792731) (lf 1008911876090232839) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825655849) (lf 116554944118824) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 1103469879031496716) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277089) (lf 8781478931584518651940) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 9329115236) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 864791190858891318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305049) (lf 1103512762938409016) (lf 15101305049) (lf 15101305049))) (node (node (lf 1187979) (lf 116557561364504) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 963886874261880856) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 7231862344203410636812) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 954857688062918700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953460909) (lf 963856088875843612) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791060496) (lf 981902374564741206) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3547567) (lf 7453313350578433622038) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 963882479503720524) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023593) (lf 8053899304) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 1103473178103300116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375405) (lf 7969786166841337839658) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 6778331173) (lf 1053928081825431576) (lf 6778331173) (lf 6778331173)) (node (lf 8338874188302428700867) (lf 8265123229802647207990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 6789068426640514777096) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 774704907143184412) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 123152013983768) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 963875881427320896) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7969903243938975268876) (lf 811059) (lf 811059))) (node (node (lf 963870385950048390) (lf 954863185621057590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 169328549183508) (lf 918828887084204072) (lf 169328549183508) (lf 169328549183508)) (node (lf 1728595) (lf 119854821310554) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 7969822186842263846938) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 1008922873824018516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 8633913990591875072044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1103496267982045206) (lf 1794139) (lf 1794139)) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 1302679) (lf 1008926172627337306) (lf 1302679) (lf 1302679)) (node (lf 106115691372719) (lf 954857687056285740) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1103500666968145956) (lf 15101304989) (lf 15101304989))) (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 100066766635142) (lf 94564845453336) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430036163) (lf 7822338323837052616762) (lf 14430036163) (lf 14430036163)) (node (lf 131407546245291) (lf 7969822176946659196936) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7674638256168252833928) (lf 94560953106443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 774704905868115996) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 963882478497087564) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 7969741118750436147220) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 102263910350906) (lf 48930482233353) (lf 48930482233353)) (node (lf 100617327796375) (lf 954868679756480552) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544182333624451366932) (lf 1103475376321282056) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244315) (lf 7453250307880231714852) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 1053965467167572064) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 7822257256844736544822) (lf 35738356162593) (lf 35738356162593)) (node (lf 14698602655) (lf 1103486374122078256) (lf 14698602655) (lf 14698602655))) (node (node (lf 7527046280383705464964) (lf 9060679691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 102262634922008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564237449) (lf 1008908577824047162) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 5682272791614206427148) (lf 1957999) (lf 1957999))) (node (node (lf 1946361877) (lf 9060532264) (lf 1946361877) (lf 1946361877)) (node (lf 1450033) (lf 7896071240443822080028) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 981901275053113428) (lf 1712335) (lf 1712335)) (node (lf 991329) (lf 7969714098252183502870) (lf 991329) (lf 991329))) (node (node (lf 120409073885339) (lf 105559827677195) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558553) (lf 117654589980712) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384967) (lf 1103478675124649996) (lf 14564384967) (lf 14564384967)) (node (lf 3162407) (lf 7453277330577507614758) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 9329115238) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8633995060882726027318) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 1103492972534120516) (lf 15101272225) (lf 15101272225))) (node (node (lf 1695889) (lf 123154631229464) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 116555078336536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 7896161332227578953792) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958097) (lf 7453232280287582666764) (lf 1958097) (lf 1958097))) (node (node (lf 47830836387863) (lf 1008900883591462956) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 981870488727535644) (lf 1466419) (lf 1466419)) (node (lf 1712335) (lf 1008923972329013334) (lf 1712335) (lf 1712335)) (node (lf 3227913) (lf 6272613645666841002010) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 1008918476045942860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886417590) (lf 7822239236948668891180) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882073) (lf 1103486372243030036) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522861) (lf 7969822198936891752496) (lf 3522861) (lf 3522861)))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (node (lf 11544076450) (lf 102258474024984) (lf 11544076450) (lf 11544076450)) (node (lf 11953868503918561476612) (lf 1008906378800791606) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603336999258325028) (lf 7969669054559328321544) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731785) (lf 918820095219302428) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125925) (lf 128649974808600) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 8634058116775067467840) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 100062269456395) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638441930791) (lf 1008900880973791272) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 123152148234336) (lf 5839151171) (lf 5839151171)) (node (lf 3178773) (lf 7674593220167616217120) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489035404) (lf 116557293076564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 102816283967642) (lf 7896071249239915102252) (lf 102816283967642) (lf 102816283967642)) (node (lf 190221619118106) (lf 1103492969715548186) (lf 190221619118106) (lf 190221619118106)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 119855827959898) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 8634040091381441675308) (lf 12953575583) (lf 12953575583)) (node (lf 8265136760400524181660) (lf 1103483074916057126) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31338833174565) (lf 963870381587218456) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630405) (lf 7896161328929044070458) (lf 1630405) (lf 1630405)) (node (lf 129207851638955) (lf 6051198665889813790732) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 102263909990440) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 7896026204447548293148) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 1008918474770874444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577650871) (lf 7231916391796985692180) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 102262634921995) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 105559827677224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1103489669972656136) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375389) (lf 7674638258362913259556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745649808) (lf 123153356161035) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362477601) (lf 8633913996089433210934) (lf 4362477601) (lf 4362477601)) (node (lf 1761439) (lf 1103496269726875696) (lf 1761439) (lf 1761439))) (node (node (lf 253969) (lf 9328459800) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 1008911876090232856) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712265) (lf 102261427306554) (lf 1712265) (lf 1712265)) (node (lf 1648378493358686254) (lf 6789095450437302304780) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5704491029) (lf 8053391371) (lf 5704491029) (lf 5704491029)) (node (lf 91880723694654925561987088) (lf 864776898415689756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714443) (lf 1008922872817385556) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 7010501420816051503126) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 1053947874981527616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136281) (lf 123152013983784) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430134423) (lf 1103492968776024076) (lf 14430134423) (lf 14430134423)) (node (lf 3309863) (lf 7453313359374526644262) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 85764591550488) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 954863183272247350) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 1103500669249847366) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1302663) (lf 128651921014808) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 1008923970718318616) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 954868680964603968) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941681) (lf 7969759128750899150860) (lf 1941681) (lf 1941681))) (node (node (lf 84023517438318590189256710) (lf 94567060668460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 1008892086491807772) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 1053959967663243350) (lf 14027432081) (lf 14027432081)) (node (lf 3178765) (lf 6789149501329412243482) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682651) (lf 1053954472319729740) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 8633895976193365557292) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1103500665894404116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 7969876246530466807864) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3457387) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11544076420) (lf 117653515862040) (lf 11544076420) (lf 11544076420)) (node (lf 14295867589) (lf 100062404050998) (lf 14295867589) (lf 14295867589)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 981870489734168604) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 128650914381848) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 8634085138372831739968) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 7453205263087864905748) (lf 2023635) (lf 2023635))) (node (node (lf 31338296188951) (lf 100063611633675) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638307581975) (lf 837769590141796392) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 123153356210272) (lf 14295916691) (lf 14295916691)) (node (lf 3326229) (lf 7453313356075991760928) (lf 3326229) (lf 3326229))) (node (node (lf 4228128799) (lf 116557561659476) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 864785693300752428) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853147) (lf 1103489671583268896) (lf 14832853147) (lf 14832853147)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p42538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c03f80072279458e1a880eaa1af04441204819819a435c0af476f819a1dac3b788ab11361d4c40c807d001212328b0c10722bd13b604b84eca2bf01bc19180eaa2bb43f411651598406022c8ac515b86fe1efa8acc11f22af0dfc87b514fa29e13b23b9c6810ee5455601d80a08ee703343b9886111121afa89dc2a52275454e293806308b2123a8a8c063091d44ee89d9098a297452c06647df90c21f7c1a2514f805203aa850d0a1019945362b280eaa2971dbc87d807e8eeb1dd4066514980c605f40af514788620d528a2c68909a1450e1fe8226a28343ec419511982fa446289fc76b019944f684d828ca27740bc1a24891915e2244379513984aa0c2289bc063054200fc03d5135869e1132899d0fb0fb544c60be80f7054a0c3c3df50ab886e0d123dfc06321be21843df828b0026001c85550df80c61d6c3c490dea1ab43541474803910e200a858c0cd216208b2897c2db06a944b686c8796a16b006406690b50e811f2e43087caa177025485d512b80da085c2dc816c901f226c407512984aa0c12893c1212139207e403881ea10f421c88347b78f6e0332892c05705ea448e12a82748edb1db406650b787c2033485b81a6a24343f411350c584a6431288fc06301de027403e911da1f61d8a88dc11f02b90ade1f082b68f87023415b42b185621f0c45247f5915e1fd288cc06301ee07f4113815d21b21eb288bc06b009e424288ac839100e1da2889c10705f60d52877c091020e0bec8774b4ba22604dc09e8b4aa2272b6409f8a6e85270c8c14947c3911a1f0a42bc8af10ad228645188a0a2231dcc066483d915e20f2887c35b06dd44361ad83e4a21708ec22651098ac21b92883c35b06d9424e08290928ef31de44568754a20b14e4075474b82061d2a881c1a321e942760368215213943d61ad90f48f8f033485a87c68f8b22ac3e25101843203aa87fc2510d020a423ddc89b0f7543f63d690fb91361d5a87cc17d044d43de03280cd21ae059287ac36d21060f923f9c8b10fe543ce089865d048d1d864568760a1e319d4851c6f32146219a877c057016543b645687c6a1ab43543dd50eb847611423c2c0670f0943a60fd81cd2197033404f87b78ed622ac3af474b812201340594749903e03343a587748e7f1edc3df873f0e921d4c40e90caa1cf1dbc06650cba19601fa872c0cd091e1dbc871c89b103143863df886110391e16128828c8e8b019407c82af030603343b5876f0e7e1d143a9878521bf01ec002815ca1bb013c04250db812e14cc07550d3a1a6033286cc89b0f09435e3c290d591361dba869c77120460572868c0cd0ee6433e1a190cd8e921f7a865c009091d424e04881e721251e064558780a193019401f80f702fa431e03d9095819a42543a950c5865e01bc1c682928f33221c3cc50c384e22f22860c26f1aa1429e85387b6a17f08040ae50bd91561eda3cac8ad0f2942ee12a82d8a1731cfc417854a902b22ac40a50b78f2a42d6456876ca1671ea411450a1a1421dca858d0950f51070e04981c2a15f034c1aa50ad820602123dec12102d51e1e3c388870f7942ae0ae807b21531e04853c8ab0ea542963d588ad0ef1428e458888e84ff025413f501b812e406a850c28b213f1d243df487b915e21ea84ec38f02d5426e3df80cd0e921dca13fc32b05a909de13b802104fd071e04981c6a133094414541c78252071a84bc33f019a1f6484ac8ab0ed5424e02a80b2a123042c042508f8126071a3f8c70b08fe18642d1474f8e9e1fc2841d0830fe5423612e825f0e11413630e904ca117029c29150898346074a843c89f0fc722bc3f15085a03a00da3f6c8b10fd9420e45887e0a10315cc2ca438582b20e1283fc359050e0e0a449c8930de541f62b286e4a0f71e8c41fc8a3107d215642a88b10f3d41e6317905a8f1f1b2439a474d8e9a1e3a3a8c75110aa17ca83bc5f507ca41d642e88650ff541ce41d907191622152837c11106a941b637a872aa0d7068c1f350698476197a833c5f520cb1bcc42c88a31125211e4588846a0c70fcc1fa836505a541868298708a0bf1e8c3f2c8a30fc94176226905b86a60d2c07550598aea17d282bc6d10e55415636c844ca0a700c40198670a0a31874053823903e5413e131832d05a5413611b80a703e5412e38c85d502b216d2824c6f72001411e19582d0a08b0ca416950438ae2164a820c25704aa0fda81fc3f307ee025412a832b05a540f620a83f2a07717142de8132a07301ac0868084a06f04940a3500588ca401281ac0970a76119427650338242051a818c147006209ea817c7b711561f62816c541042e171432047ff91561ffa815c0d701ce0902814d01320421722813c009000a000429485b1091a057c812c81b2047221c3c350218e36404a80fc0dd01c600da80ec25704b21c2280dc53d09d940662a280eaa02f185428f50158a6e404e1068640a023042c1048240a01f042c806c06b0109402e09081488493185429142438492034c12150098d6a1caa803c549102a22ac4175005812e14ec27250038ca21caa27fc09708be13fc29984e4a00318743954fff865a0b527fec25b05a13fee265868e90d322bc4344ff98d6a3fde30a872a8ad3132c2fc45558aaa15a40754ff5826207027f9c57d0afe00da7f8c35d07fa0f8a7f7c25b06520a6a7f6c5750be5) (q (ReplayFast.packedGroup 6 0x429e853828aa4a746b417352518a821262927c02b02d5493632c8246a49700c40a35249807613dc923c07d248b447404f524380fa1d74920c8390a9948fe36f872aa47b085c0b5523b8d5a1a9a91cc4f70a9548de30b92358d561caa919d09d2463007c80650b38f0242ca917c215064a11041c7842ea45b1aac915c6c30d49460e0369182a453039411f46e18dc21caa913c31921cd489610c842ea4470f8410181a6a4430d7c1fb521f8d660c1a90ec41301d5486e192821922f548663589000a033086480c52178bce15e43f852158c8e1522909c4550919484636280eaa41f16b40b6520d8d621caa905c12102e5482640386baa40f1d843d5520587360e54384501986664062901c77b0ec5480635586a6a3ff1e4c0d451fda1f601f28fdc35b07c547e627b809ea3ef191c11451f582be408c00c51f383d647ba8f8c105047d47be36e872aa3db04240f68511016947ae8eb828aa3d321943ba8753103e01fc8f3c0090919479643290b2a3c716440a051e188ba12628efc031003e09d28eed01d04f9476e87d807ea32b03e48ca51d98e8e1f828ebc37507a5475622a848ea3a7110c1e945138a2602da8e8c6af060521364268894a39f0f7c218842ea39b1d5c03d51cb83f6072c01e91b88e9f1d3c37951c98212143c05b51c7887e46e28e2c6af060945168a2875a88c707ac395446188c6118438451c380ae0bfc28b80b6a38301ec85490bea34f145c39551958a56152a8c6c7ed0fc145de17f872aa2d7013c8065159829a455630d81f2a2a344ec0b6514980a240328a2d0cd068144fe0be90bea27b01548d3513b8e3e0e821d3c03302d90e7e1cf8701074d4386870848ea26302248bb511f80ce44f286ac06721a943a607890e8a1ff0a948ca50dd8202152a3a4c52d0e914326187913a8e7f01a439f50ab83fa432215bc08d056d40c607d854891630c4485548af811e4512456c08f22d522ae18d9158914701a487f489b8112447a44cc05b2061225e0fe918c8a6b01c429a489383fa4522446c1fd2261222e2949150911302248aa407f80c601fa03dc06300f50206031808080fb018c03e408380c6020a0d3c08b034d0a2e033828a8143022405042b9811a0ae20d4c08b035106ae04581aa892301a4248448f80d2123a04ec0890139133e04784ce891b01a4246449580d21252249c06909250a460338290851b019c146428f80ce0a3a0b2c06502c9057e032815e82c301940b0416380ca058a0aec06502b9133604784cc813f022404f42bd811a0af2268c08f09a10aee04682ba910f01b486e48859146224a425c8a3109521ae451886a8f4322bc3d0474391361d0a428c89b10a11dee44d877a90cb22ac89f473d91561cf2410c8ab1109202645588208ffb20243fe47eb90121faa3ebc8090fad1e9e40487a68f2320243c8485d90ca2172426c8651099210e4328842905b219441647a590ca1e9243fc88d10fd21de446887690572234415486d911a21b23a3c8b10e8d21e6458887890e722c44394807900e222a41cc8071071204e403881290c321844444853910e214a3d7c8870f5d1d064568740901b22b440647b5915a1ed2379c8990de5225644b86f2911f22543794747911e1bca00cc74700311d0e3a180188e831d0400c473d8e7a00628dcc0f700c646e28dfc3e104060c5c20251bd86561b0c20a82d8a133019c84c50bf823e019485f51b583f646d2149c06f0525413e04a904ea08b02548225047812a411a81bc05b206d139604b84e48177024405d40b7812202da273c09709cd13ae04b84ea853701bc14d429780de0a5a14cc06f05310b6604a82d885a3025416842d3812a0b4a16ac09505a93ff604a8ffc85af025416b45a58e1616920b5c06d02d505c6036817082e701b40b940b5812202d2059c091016502e604880b882df01b40b7416d80da05b22d5c70b0b55169e38585a68b471c2c2d145a98e1616a27fac0931fe9070604981c0837f024c0df41c5812607127f7c06f1fdd469e0f391a6a12301b484851bb832e08a28dcd12100f546de10487bd80da1ef28dac08b023a072c0d351b38cda00da8d8c6ad0e551d5e3ab889b0fb60d128d7c2ed235b1f9c3e9c88d0fa546ae02a8146a3530a9485551a7820a024405a80b31ff209028d2c06d041205aa8d1c6b50605468618880fd086e0cfa856c04d00da42b28b9c06d041245ca848c04d2121467e35a8518a237080c033837f2235405632c9014a33b083432b8240a3370c441a151998cae090a24cc0710931465e2ce8150900b2184402519581f2060c3df519386f61efa413c807104d46462ae85188f2722ac3c9518f811203cc17180450139463608d817502b9462e0198486a313024c109917aa30f094c8c2c331052b01bc14a5183841203aa7ffc035090d1f1e3e382bc97d302547ff47718a6e1b92066c77101992f965f484cb17c94606026806b215945fe028900ea2fb014481c4535822a14d4075517b822a45e629b80ea810b009c0108084a2ef1edc0505173a2e605aa8bac06d02da45ce00f90908efb221c3be5171886e089a8b7c431048d45b604690f6a17320543a9476b819a42e43b5474980c6023c3a49152a277018c89d516b88b2451286ad0d50199426618a9098a2d3205c411c8ad1045459e04a832101d513a604b84e8a2cb018c066876b1156) (ReplayFast.packedGroup 6 0x3db61ec922b13be3db41de893aa76b1ca41ec8905276a183c50b81a326ce48ac51d5367812a024c15a93671ec94ed61ec9367120a275c04d89f1012200bc00e8a31090e11d47724943a72e25d44a1939713e225d41ae8713012e025446b83bf0bba3be4394861d0c22275c50b8573276a28ec15a84cb1fa14ed604b80950d4e28c433093b388ea4dae44a88430b253be6048802b003a024c4a6c14d03e9250e9cb870b0c36235c1df801d012a00b4518827d04e23e5415a872b0d5628ea48cc61d0a3d23be4a183d911de0ef448c48efa6d623bc39b93b31299255677e8ef9039a3a9a4a6c73712b225347b681a30c4a25527b6c0970122024c75f8f6b09e6159c7b653b392b24ec630a939d8d624e729b5d39726d54ebe2f585a2a75b19d49d5c86d0fcd4dde0488095069e4dda9d4c359026e0dba9d3c35906dd4e5e0488093272d4e9609a81f4a747184c2f29162a7432184888539f8c1609024e9c8f70346274a9cec09701224e6e2b0851ea73309b49b64a25944a243a9cbc617047607ca9cac66527270ad4346537f899617ca47dc5db2101233e04b80930c1a4dfa45dc8bb026e04fc46748bb917604f447d43858e320e129c8c5710ba216529c7c4cb1f2d4e3635886ab149e279c52e938b8cca0ad49c4c4cb0d214e1e2b985db027a4e162ca938386de4e063f58844a2b30244015801d012645640f7537f8af618229bec72903e5493e06c924ea6f7024400e8095005a4de613d8306a6ef1acc1825375856a0f9c346937390fe1fe29b8c86d0ce54dbe13692faa6db199433a4a2583462892915c097012a48aa9b5c73712b14da63fa87eea6cf0ef449948ed877a23b29b2c5810c114d8e01d807d223a22229b0c6c30dc94d7e194935d84b60a529add0a902b94d66191934ea6af016405b535584c2098c38453538e12098c1fb5351811a0c34888534f84a60a529a6c52d08b212548b484d0a69704442238354a69314bc22c868109294d1e34084929f3f03e407d8f9ea68b06140b15343820e0bcc05b534184220fb40df533f82224cf610580eaa677044499cc20d01d54cde19082f1266b0954168533384160c94222842ea663199433c532fa63203ac04983f6a65b13cc2788eaaa657198c3338c80a6534a2424653279d66061474c53258d521ab427253238226041475851d78886475a990c03b09e6027a896c11d02ee44b298fc05b02994c76100811f034d4c6e192842ea3c701248f15319812a0cac07547798b221de403e5317825e0fac31a908ea62b046c08f8e9a8ef31de40a0481980ca2062896c201034e44b40af531380be00da988c34d0d6a02a4182530f861a093c16e82b8a61b083c0948172a61708441f6832b085d4c261f69046a60f0bf4982c107016d4c0e207835f07e14c0630e80b103ed4bfe05a8304a5fb114490d865ea5f7198c33a52f98ae217342ca487390e6219a97bc8690ce943c633190f0a5eb184c39552f38c26168a0a8c123037d052e0a8801f02954bc62bd87f0a5df188c27352ed8af6168a975c67325d321ac43e52e78226091a972c6af0e554b8e08480b6a5c31fac1b652df90b620ac27d52dd8c1a15ec2d252db907a21a433986ed0b254b662bd85a8a5af1c7c1d152d58af2169a969c5670cbd4ad643f8690a2c715e42d24a5590f21f3a528d083221d290e16483f6946b08ec2254a0b8116023c9568573137b216441f85948d1f203441846518d1e194245ac34922c51946505865114a2216a328d2b5146a18bc3188a0b10b621fc52188b5010e1944372905b14aa26f2347ca0b10b621fc3474a0ba56a282c51a52d18d9603aa52ac73914a94b3e11c823301d54b36088823e94430bac3e987f89417022c04786250c56288450592cb8aea17ea964c13f03ad4b1e10d81d4a58b1f5c17652c385921a8a960c2c907e14afe1a786e4a57b042437252bb86b60f9a95cc25505a54ade047808d25614ad639b8a54a5671cc41f94a5190fe22d40438a4314a21bd452a87390e6e26f451a868f0e6a086420e85550c5e416c372468f811e023435b86c30d1d294643f872b1487023c04686ab14862944958c6650d214abe359872a8d1f1a3c52852ad8ae617e2955c067103a438c84f90e7001e0a32954c08f0a5e2192953c091020a03aa952c60f0c114a8e02c80b4881b0f8420652a189d213b422f8248a53f016c13d529d8ec2205a94dc48f253342e403f52978a82081c2de927f0c0a08e43205179841a044c8bc4897808601940789295112e1e043af529583a20272949c311086e1012948c311086e44444028404a51f03cc27a804701414a3630b81f6a51701042479289a17201f2943c04d01694a16049862f0c4a03ac01281c0a507083c09481bea5031ad4290527f8c0a3fd293ec71b0e69481e04e9207045149ee107816aa4f310dc0ff91b8a4ef08141bf815ca4eb048c10381db037d49ce07a804709ee0282850c08b00ce0c6c10190a0a4e300fc03f51b38cde46ca937c033093149b63388708a4d71b5439552698222424c0f3805505fa02d40a892678c324996385872aa4c702440fa44698c361caa233c46908ce1c22930c81f091942de0468317216d1f1e046831707c21f1a92fc6150a31446e1bf911b0f0e0a2a289c2fd0a254976442925b90b217ca92cc32506a9495e1928111088a0d5292ac24d226e))) (q (ReplayFast.packedGroup 6 0x175c69f545b88aa14a427b804724e644c43b1815721c61232a2cd45913de174c4f454598bb2173c50153cd8d024f32a2bc61d03ed515630c85a8a8a7077405a54518ae6164aa18c24d2861513e32a85ef0c81513630381c0a89707f407e8818a6a31f0c3e59350a8930dd49854ed78112023c76b54478a0a1caa13ac01b004e09d2a22c60f0a3d50b6a1689b0a8830744a205443811a09443a0544181e2027a423c04301e2211aa1fc6190af216a2446c37f111950f617180a0a34f14548d3543b849a0a2a7f8c2b51fe150e642287eb06e550de128911ea86b09c41b99433a75619ea3c2c3150f0949561509254a8630a749ec542f8e56009400d870b0299246e38e891aa85b1ce451e542b8e461d1c44e54299036438c81190e7001a057a874c08b21d1509e41187b8a84b0c6c8ad54238c32458a423c1d1108d508626e86a0a83f1cdc473541d8d6a02c4291541b88b213329fec71b27f950664af82711495505e39b873b138950561379106a7e309c433d520381be034412393f0908f027c90181408b2f1c642b888470b2d4a6e00b80072535504e2778486a823198c339540f869e11429f8c06d00d64fc24b7c96f124d50363a9881509194a7694e809ea81720e42a55137a26e1d4c1448864a5171154945540984de26d2a03d1d906d950161379403923e4bea9ffc06f00da01ac9ff540186b209bc33192fb0e2e428a9ffce7f030a3ce29fec07100da15e42e4496f93ee0a1c4b753fb901a11da9fcc97314660a1c49853f59ce6061c73d53f19de64fc49fa8e6f27ef05fc73553f580da01ac0c593f382ea39d29f8c06d1de601ac7398e6d02f239ea779cef3032a05f40c48ef49de74fc477e81831de54fc60bb818f1e694fbe148878702c94fb630881b703e14fae178835491f3105422648b991f222e29f4c6110e554f9e09e910f0fd2210c9c853e5a702443a48dc06f00da10941af83a8918f01bc0358e891f660aac7c448c1854a0a847cd48bd918e4f8446083b1075e22f2460c8c1078e246a463c8c7078e0f0c49048c7917a0f0446353e380de4f8c15782ad1f0d4f8e037806b1d0e0aa473f53e180de01b420d839ea7bf04f497c53dda01a008414d53db8eb2206c246800900f94a4e0ff9292a7b30c3c88f51938306464a9ebc73f05194f56381870704c94f4e16c93d186be0fca9e7c24d279b0c7414653cb829a051c30d85a2a79315248edd1db10654f1e07380d7048d4f1628493c388be13929e0c71d0e694efe18980f321cd4ef6302908ea777080408f8164a773110c1f853b78b0611b438453b58c0e40129d0c315052148260f081508f9b0ae490487cca73b4e8435d5367a6ce1c229cdc1f3251a4e36091908ea6cf14fc34c846d09cd4bae7fd92e190fe216a927d2a1202d48ae43c87e0a31705b41d44fd18fd622a43914a6d9fa229b409e8b469fa304dc09f8ad4917322e409f88cc91f304dc09e88f8920f27cc09c89069f4b01b40b6802b01d53bc60378295005a03aa777ceef1de21c8c278889f10d219ca7c6c35d0346419a7c5c5f510aa07527b2c5791e931c7c3844f418cca19ca374c6e90dd64e12799c20b26313b6e3948ed983e607c402a80b69d6f13742904a25905a21ba4f6c66525d61a2a4efc66510ce21e434549d78d6a02c418249d3803e462a4e6c26d06760bba4cbc059017525d67d88fbf0d123f124b2c665128b19d448fd2e110e124069bb88ed87b223b44d0896501b600b414d891f077a2404143899692032514048801d012a00b47d88ed505c209e47c4437986f23e2a423c83b108e16d2477c139272123b6477835d11da0f649278097012202544b189010e16233c515894313ce3db452e82b509963d2476e8fd106f2026c1f189150ff2186c395887f2719250e30c870b2419240647689ff1202250c4b188ef07b2493c04b80910d62157428f860f0c3a28ac48a81a312ea3db452e497586ba025404982b51eca3ccc1bc907692e30fec39a496d827e24524a1c097012615bc2b992a5145524be43587f69203493c1ec88ed11de24044a089e713fe258c017801d005a293c243827908ea09b47d28f4106f63e32492c7f707c92416048802b003a024c46786111299240606d88f1805a0a6a477c98111db0f644778737128623b44788975120218944b849018346024404a80931eda25ec15a8ebd01364ec44b648eda49e0f6447787371202250c49289050c2623b2492c8cf0e16250c492872b0c3224ba492c8cf0d561ac44924901a49e0f6447787371286025c0498ed9120227344e98f6d14760ad49b381a3142e182437c872b012200bc00e80950d6228c424389d708ea026c76d49d387b2493c312939d125f3db4492c92513da289415a892e924b025404989d3124a277c15a8f6493db036c048802d0126026c75b49cd81b60244016809313e24e7431289cd13da026c0d18eb785363ada487c55b0cbd23de04b809111ed24061ec88ed120923de356939a91db4e7431288f7120223b44878f6d8d5648aa476c097012a0ad44764ed987b223bc39b8943012e02549da860b0c2a3db415a8ed9120223dc476c4cb11da3f4276cc2b5012a024c49789d31eca24961de8924925f025c048809501363b7476c84cb077a24ba7b6c8ef0e6e0f644a193b50c2a182c3948f6c9d6f3afc75b837b1d753db67b6922b1449) (q (ReplayFast.packedGroup 6 0x3d02a91c05701752516332827106b20ecc4a2491f8766247ca44552186b20ecc1b6551f84de2ddaa8ec5cf0bb23542a8dc35f081e0fca4eec9dd2561546602b80b4aa1b5434a8bc7370e722ce2a8ad3ab06e1544e43788710fd6210ca888370a8870f14a2155118de21662a87c3af174553b6a7694798e6e51e2a86cb5f0e762cfaa85ccd50e76347aa84c60b0e55531629994c4aa0f09bc97d55058a66139aa54c13f2951540e23a9042aa03119429d84e6a9ff173c6aa54fd87e208440e054fb804e09ea42ac855255953ce06994f2a0f741ec97c54f98e361c22a7bd10f06de0d6461e4b8987660f245c454f589da14cc2914e8d812e00dc0a38e8ca9e7070406b803309d953c643e886b1e8141d683a83e6a9df50f4a3d54ed9a161cec6c054eb8066008c0a654e9804609eaa73d3810b2553961e283b31899538e1ee8e0aa9c31bc41b654df822607caa6ec8b50dc9420e84191faa9b71664a6cc84310dd535629f832d29a9535e97085f8a9ab0b6401a84eca9a7083ca68c1290381533e44f87e3107a0dbc3788594a99b15cc95690730b25532e3318d7ca99304043b554c787820f145e8485590aa4b2295ad2b510b5531629f86e4a9870f2c1e48a86a983009c07082d8a97f0d3418454bda576420c88354bb8e761ce46c054b98df21caaa5bc3ad274d52ce2af84810a4552b61d993a6a9531fac9d35497910a21f2a3fc207047d51f610380eaa8f734fc39c8cdaa8f31ce467f546b827a04fc5355465a1760c22a21c3b318a151061d983cb079229d2a1ec73b0e6e338aa0ec25b06520b629f1c3d908954f6e091814ea793174c56753bf840e09129dec0fb27914e6e30b939aa40f03c490350b7840642da3e3c2030f8d4ebe07d9482a73f03dca3c53798e4a4de29a3c0fb27b5464e1539192a67f02249df529582020d128ddc0f723754a1610c9316881b0c5c206527f84264a1288dc31b223549be2a1926ea1ff0c3c87f50dd8a5643723a4c0fb0e91432607c90c8a4f71c141f95279807a51ea924c207273d48ce357946aa3f30114a1e48c7a7c6231a460c2a7118147b60339442917b0eac45e4eb78c1e3ada7b2c70b1ec9472e2989346a38f03d48fc504f864a4cfa7fec04325293f3607a92489f8f06248e542b7862e0ada458c0fd116122be29788ae915b14b445648a38632228a44dc03b11353ede30993ae9f3b0974a4b4f9180be51fa7bac52728f93d8e109944c9ec3041ca324f5d808651027abc61d283923de30a88f69e2b08240b64ee1825249ea289c1090a253b760869232911303bc4444ed784264ef2762c21324fd3b0602a91ec9d771a6c8274e7986523ff2062c0c51cf202da05ec6ab01793a3e13b8ed09d1b117c2d44e8591c2265273cc02100460b4c07484e692971a049eb48e18116023495d40c581aa035c169803509cd02f64a587290116023c044808d017a52cc523827105da1f443e787d50fca41c441685f709f6288c238847513f215ec2d488e1026a52b452d40bd8d6602f406282770dbe02340478f9701123b744a586b309de3f3473c81031d1e0aac7424e79811202340478edd01163d9c00180c3017202dc0e481dd03c201347bc8f1b1d1e062415591c6818b02f435990451d1a035416982d50042095436f808f01123aec4a584ef0116023c08180bb1cf207841f680c49d1b1acc82280bd1d1a1b7c13b8089011e3aee7688ed71dc20a747424e938a8a0cb40754e8da08a252c277808b011e02e405b8021009a015c02a82d306560c840628e799ec23d7473c8e84818b07240478089011a07740628e79126a245ca548e85926a09c448b4e799cf23a141528f9c9cf30a741508e92818b3e447e38f151f6e3dd474682ab24f102f64a586b309de02f400180c501160224046853d09ce13a401a802308ca181c13e8ebb1d7a3d6c05b9307020a040c7b18f571cf20aac03f875b219a10fc1a24ebb8116022482282d301aa0cb405b8ec51d823aeca5ac6810ca152ce359895ca9630fb422654af84e20bb2a56c3cb06e552ae129829a9297252c35889da92971ac44a552c5a56e09c44eed2c51105252e3598089011a252c355827113ba52a61768a55256d529e1af83a0a72304f49c854a584de19d2a51c5e70b45528635b949f88364f02a4ec3fb2781526e1918298a93300c400f827a8edf1dbc00180112651525e1c48296a92b094c14b5325a64a1a8aa49c0f927ad5246854807ca4f3062401e9278a91f042405c51a185ba46829ebd29b27ad5236126829f05154e8612893a0a917016c0a7548988ea4cc2a43c6130b4939ae0c98e6aa90b351423a8d22a77b04c49de54838c8e1532a40c24d06360a2a943c103250d402e027900aa8ff0bc4891415184260542a3ec45709e21332822c25b208951ee0c7807aa8f308040be90b3227d136e356866d09b61a82a3bd47704d609bc5895477960209c4583539f83be4e7c0e05475822208fc123835528e7185c9575471812e01b41ce8397211a1c242368036a8df008c22f93caa8db51b466d85cf1a0151b62e685d319c551ae1648302a8d31bf437b8703211a519e1918294a8cb0bcca31c0590165518673881831ded1a3e27b804701ea14a422a868f2426205c871880d106611dc2ed85488d1f13dc02380f50ba2175423b868f0a91517e045811f040242d2a2ec5d10baa) (ReplayFast.packedGroup 6 0x31bc1388c7925f65864433568786b20ecca1556859a660994ae281b72a7657646c08d572bf231f4332871906b22254421939115e934ce13295c5036e54ecaec8d3d1a7e303c6948d3318ba1994ae0857504e2590e1ac83b3280d54ee13295d92b8a06dc0cf87372c8654ec6a78c6d2c6e2b9aa9dd5c5036e067ca9d8d75191258dc57f553b8ae21994b42905910b221acb2c953aad0b15c46128c750e320d643a38d7310ce4dbc5de56438e6e590c6315683acb22162132c26529da51ec33296832b625a1439c95c117f6339c62582710ae255aab42cd570ae25a02b41d5ab036e59f2b40cc7d2cbe54ca132d43d29da1cdc39d866519de300ca36857104e20994b3e8c5306b21c64379950f8fd6543c1b642658ae206dc13295ab19aa314c23a83592cff1c649b5567d884a1c74ad5894d8e6a06bc364864084cb486437d81b70c2218e4af795db207e0fdc1f9958d208a10a40108263129a0992b3dc5dd0b9e2b7aad0c7192b41590e6988d3715b65174b215679898a4ac2b3bd3810b3159d6b0c87e0ace747641b855a182b25682b38c6cb20b659beada80eaacdb132cb2a566b86b20ec49c15669a9b25222b33d3ab26615996a6c9330acab1c64b1ac5752ca956966218ccb0e3215d41ac91d92c691d463a888668b6b0dbcad285b4acc706dcae2563f899658faac8c35f2b22529aaedc0312bb554a613883590aea1c648ec9528acc309c41ac874710ce4db2b2fc7192cbb0d648ec514f812e453a2cbc1590b2d596e1ac96590ade56025bac26f16e959661ac87191109595e0cf81f0acab41947f656538cc62242b28c4710cf1593e332868ca6a74d4cac6564d85da592e3eb8870ac9309c44b256478d1a19943338d028f1b1f8c3c65645850e1a0ab21c1590e3215d4ad0d0592b4216d2b20c53d0c8158fe956963da5c21a2ab1dd16b098558e62cc94d91e8158de1ac83b1270d58d655c8bf318860ec4aa4c2712a715336265847528a25334420819f10fe55241fb55a38aea568c82c563388ce1262b18c47528a2536433d562faa1658b639c8ccea70b0d642b99384ac5707c40f9962980aa0532b13c7150ae24daab12c0e9065a588e93e8640ac4304b40b7561fab423fb2b0ec53d09d1586e29984e8ac3341c42fa561789ce008c0a69602aab70d64135955aac2b580cb09c05903e9412e2ba904aac234114b07c38d07e14e0e09e9382ab8b1054ae2560d8a7a139a47dc13d11f5572612a95c8ac171cf44058478ac13132c92e56079056210200cc799003158162b985f4ac0707c40fa8105016d58062b98568abff56fcad381af2bfb1c74212835f27821b2475d86412bf716fc38455f99ad615cc69f55f7878a0f2453c55f587822a22ad7c0d92b5d57ce1e283c9172d57c61e283c1178956c6ad895ca8597574c1f84265804e099416580eaabdf024c016958cabdb5734a87c3ad2a1d3f667a98fc31d2e3f5c7c1888d1fb157ae986817301ca418aaf4c16d073d579e10581f0abcb0fcc1fa80952ba5578e049809507e957862a29012abbf033c06c824722b15776ae980372bb706ccac655d9ab5606ccad595bf035e05b2aebc0d70c81575661290591841574e1b28367006d498e0499262aba31c4c3888c46ab8b0fd41f980950e0257121d6c3c50759573e20a844a875b0eb41e18aa4aa1f543c6294ac795ca132c56355cd87660f2c1e28a9aa9eb53d429055cb98fa0eb468055c986420b4aae3c57518c9571620a906307ea570e1968734ab831c443898c64ab7f0d7c212871d2b220ea2adec78f0c8156ee0748640ab730fc475d8708ab6f0504852822895430ecc1e58aa0ab6b08dc226518b881e0d7c8c555b384d60db2ad8c3b3078a312aad7c0e50432418aad6c3f107e641140d781b323154e9604c93a4ab570d7c21283f2ab530accad3c35f084a0fc2ad2c7e31091568e42c884b209556864258858ab3f015405954ad826e52b2a8fc2712a3d56766128cf92a4e31d2a99d5331a01566e137959997461cec5e255978dde0dc2acacd6b0e7633e2ac9c0330046051aac8d04507e1563e0f085a8ab1b0fdc1f9832b05a5562e3898fd106d956261d983c9170d2dd61388b74ab0f0d7c7b255858e0a0fc2ac0c7e510d60dc4ac08678ab0754dc998558188e204d42d4557fa75a0dcaabec35f08420fc2abdc60d24c955e609a92dcaaef172c2d255758c1a15ec02f805b0b5155ce39c8ce0aae315d460552bf8d664afaab7c2712a97552c9b6556d84de382aab5c359280d55a623a9546aacf15c46a74b6d84e209bc5b655659af6558e39d8d06aac31594845c61d2115557e39b873919f507960f28306aabb0ec457e555b875e0db2aabc5332aad4b6e23a92daaa4b11d4a9288410b2555662ae8f56aaaf15842744f1181ae03a41aa4f0981360762782cf051e221a04784555580620b4aaa9c105016555461e28b9eaa9f0ecca01554da4560db2aa5d3ab2a51552615992b0aa8f04fca899330aa8b11d47a0554388ea19caaa0c7e710da4beaa9fc35923b252daa9ec3590e2e1d1aa9dcbe104e24db2a9cc35906d954de9d58372aa6b04449148354aa6731f4a938c2c929b029c4a655318cca4eb29c1d38327211e460ac88450f220672a97c70707f154b613886672a574eb4a94c359075a0db2a93c359075a09c41b64a2589f6289433c552590da)))) (q (q (ReplayFast.packedGroup 6 0x35a62e98d68980b1cdc6024d698bbe2b82699c5d31a5530164a68265149e292c38595652b8a06dc90c8a411ade348438d871d1b06132c6ae8c830cce28ee1ac9654929b30143808d33129a28dc51d94ed14831054ae28735035e29024a6cd33180a0d9c1b283570e0e099430d894d0b9616942d18135028a11c4a03895712b211ec01b494d9e86099430d8d33180a0d7c38083570e0e35a4a1e84152b8a253493e8093035e18f49a98aa10b5211c4a52827112ae59c2a52d66706d950f67a187391ad209943328d33180a0d7c37d95b117f633c490c82712c5e543c265961d07ae179c7f34d699e8634cc0db95c51ad252927a1cc051a6630b4138835f18fa0d5c57a83b1280635fa699c7371e8629646028a5d0e0250f4a7684152b8a34cc4a6543d9e8606dcae294eca80f09c4a8a9330a6a70d7c20a95c503b64f8a986d05b08a13d0e39b866504ca4c347a19353082a571493e8093033e06bc31e86b7280e50f4ae0c68b2a674b842fb543d8c7a105493e84cb1286278cb385407944e59c29a9c635261b30147a196630e02253620a894d2b893d0e39d8c031ad330141ab827106be57b44b24c0584ca1c2c9a9930d1e863014615827104ca54cc6b48d811aaa15d438895d918f635f43319642980b09949a9870b261a501c3328f4304ca54ccaec95c1287a30646118bdb0aea0d644a1960918094ad695a8568a87b501c7a18aa104e209949a995330c3657bc20a903d07e206bc159962505a6009ca1e95a90fa20b9c19b95cb87b21122a1ec6ff14821cd2a03c26526a61c2c9868f43185a09c413295331ad619946ab85752bb231f438c8359280d4d4ea7682652a663d0c30d870b0cca572c39c8bfb19e24864138962f0996543c2bc871b287a4d4cad895d4aa1f1ce4678967d19ce15d4a8755cb84ca54cc7a1861b0e1630b41388d6b2432347c26595fd0af21c6ca1e93532b9657560cf95d4abfb35ac3328d572cfa15d4b4051918d6211fc8c855f98e265a1aa36d46d19cd57760db83f2ab7f11f42d44f438e6e3d0aaa6c6f10be950f648d8f650af2186c385871f2bde569cadf943d04c616e40a285a308c25772929c5d30bb2302a7a1c2650e1655342bc925304ca55342bc8f430bde1c2cafc871f2bfe4d4aafcc2652a9a15e47a1861b0e1657b4a76873b0e36486460193532a1609c40cf84cb2bab56a442c85f6ab5321ac3f2837306da04d437796510b515536aec95a91e8617bc132903d033e553461a8be11842575433285752d0555360cf82712bf2358c6368665082a0d644a183f11a2e0acc2658ae70d220ec4aa655f9a0b2216442d887f2bf23224ad18afeabf315d43329659082a250c1f88c5905664e22ad4cf430bde59f47a194ed04ca1c2c332873b243233bc629950b2ad70d64b364f4384ca1c2cab58f43261b15e4929c4150e3656e493e4f43aad60994a998d750cca353c5138c250c3657bc138903d082a57640d7930d07e231d415990452c4a0d64b2d82d324a621f412a82370d1a2bb407581591e7215047a186811ae55646212871d2b2155be67c83c1177955ae13295952a6706dc1f9870b0af653c63989352a2c7179c8b1543d8c3656fcaec85b922c5501e37987eb06da0ebc5e2525385660fb4225844d07560cdc929836ca0cf157450ac6b10a4509961328a15287a35e469c94f12b8a067c0db8d6520ce501c63b50678ae61c4c1ac8d770cce419aa78c2652abe2852a1ec7371429501ea7895d894831b24b384a1584ca35ec6a195652b8a067c0db8d6f2c0a216441f88fb15f109961328635287a2904a0395332b8a105493e8093033e06bc31e94f1142a30ac6118bdb0cca15cc389956a942b285451b9670942b1994b388a1512e628cc13885730e260d6485192faaad70d648335533948250f4a52943d280e2904132863529da1ce43328cf104e215cca87835f2b5656fcad395db157e06bcafe85b9027a177470b931f1bbd543e62595b10e2655aaa52c73917f551ee88a8548a80f0994a1e871b13de27c4a03943d28f529061328635287a1c6c5208c2d1ad657e4a52950f2b8a49f40cf863d29e217d41388c7d10b20d643f2836d07560ec4b23550f9b02199452087350d6e1b2c831819f0bea216442d87e510fe54ccad4868ca94b50f46c08c2d082a1094680956f18f950f639b8265287a543ca9d8c350cca18d461295c5033e581442c886b294a2df2a87d50f04ca50f4b42873b2c315a16a1e82652a1e5a142b995c529e249f4049819f035e18f42fa88590fca20fc13888fb2c8e0eac1b6835912fa59c2b23c44908960c9c473933aac335a142b986350e36272468587350d961adc831819f0bea586442d86fb10fe0fc41599646ad0b18d4aca86351456289c38d8d332b89543e20a953b0e76109420a8d0b18a609c41ac936d2a1e21c2a6cc47529125364a28563f8dce19d2b0cc66519f2486439a8cd50d6e58faa9dc73b180550f639b943ca9e31c6c31e84150e6a57140d78093123659c2a65d4f12c9d4d461869350a87b099438d89ff13f650f4a03d5c5082a34ce0d787350c7a59c2132c2652b8a06dcaec953b1a665a14ae094cb1aaa30646328d490cca09c41ac83b30ae6501aa65d5d92a765a14ae08d330b9e15c4b0c8c7b29965a1ab0cc2652b8a06dca9d8d332d0a15c42e795d92b82067c332968717b6) (q (ReplayFast.packedGroup 6 0x51442b88d489a4f0aac14e8e88999b349c666559d8c363fcc01b81430b49562eac58ce2923302c448c4e919f662304748476f80d21dbaac6d58d078657d2ac6cba3078e2b12ac5c3c11761545609281270e1153c61b183a0a9b318749404c3b86b60d6461d54cd879657daa21d5f11a020f245ce47c784a21f1a977cbc5050e35fa90ec0a503e5453e96780eb014a4e6a81fc3dd2bd1407e05283049fd31b0c3514fe7882248727ecc6af1edf185c3954eeb814a0d341824ccd999a338a693cd270b9e349c2ee8abc95a32b442e785dd15b934be00d802900d601c424384c295b32b642e785dd15c9349e66b85d715752b4656885d71a4d134e2699016999b33bc2e88ac48c4f00642e582650c2e1584313865e89a74a84269901a8c4f099490c86fb0c4e08cc11c86f50ac21ac4afe862f229e33340ee90169817302c2e785dd1521302e60585d7151d2b6669785d715b133361f9958d1fb20fda4a2cc171842174454c46d5a8660db22b1c3af07622a2200cc6d50ac600644a282650c2e1c1c66685a30b4a0d7c1eb8365028a573423f836703920f7c23d901f09ce3f9c2b392d31fd2076c0f391b70a4e3dbc7758f53263a03d4279940b0f393fae91e85c89fa705647a74945999a158c385826524323f4caed80190c5655c4ad681732b9a0f5c7a98739207e58744a28feb1fcd40fe6288ac302b233b27f5c665099656924a2c94517f13f7e0db86089fa709942bd81b72b1a00d47e94fd9804e4c627e9c61725de1822602c27118651b4e138826f16f900662b1870b04ca185c3958ccd00323014383870106ca1694afe873505a61b4ca2183f4980b099430b870b0e56006431595ef2bb60fcc1f895ad2bd6411460286ff0b4a168c0ed83d72bda197c37084b31fb130161f895ef04ca185cafe873505a618bc36980272a2900663858265243218ac212842900320d9c1f4862502e618bc39984e91fa5006613286170e1600642d2903f29e1006600c82650c56109421495db02e6301438592190afa166c27587331fbe0fb47e9c3d72bda3d4c7f58fe71fa61a246448d6302b22bfa7efc2650c2e563401096028033099430b862b084a10a4aed8173180a1c2c90c85a30b5615f427583d72bda3d4c7f38fdf011e115c00c903f83b64b4a00cc06503920f7c81f958d1ede3eb4125931d023e012c00c544383b6197a83cc65f0c5e4b3a666c2650bd6158a624c46f2ba530062ac856d265d2fd6332868a97ab10541f8491f8996345a2b1c5630dab099411d8617123e1bec38086d50e55247e1329397047655c420a83f1089a0d2c169802720f1158e2b1944306be3004a21835f0df60d5c2b18bf50e724864a66891f0ae656bc5ea8c4304e2536248fcbf918923334138891ea99b1bec90c95a0a887158cad68bf5299a300639c8c0118a209c4a2183592b15533639c95ad180a53345fc8bd50ae656baa66d5ad2ae2301413295ef128a15cca6695af12ce567462155af8cca57e24a2c945189155ce1ac964897eb158c5fa9572ab5b099438e84250c5656b25fac563180a199439c8bf4ab3b486435886f52bfa57fa5fac26519b22fd4138862b19ae1c442ba96432bb23112a93c89f0e4533962b9857119c9158e13286170ac61bec380872b2a4e08ec36ac415089a1b5439a55278df648641af835704ca1894b0295270c565672a93cc351a4a35d46448d0b08ea549aacec6652b3a15ccad78c21181258245f055af8ae6199413895af08ea316466a95d51a2d5816132862b2c09243e2f4890eab3b353c2b8959cac0b34c460b8d4718c6338c69b85752c09582623a967eab430d9c38382650c2e06dc30486232c2d549ea93938128a1158ead08562ab870acca6555afacca5142ad0c62b04c9165e38c8596a9cf06bcad74d1990d64db24afd64b05dd189e13281b70c4e009cac64627836e0fcc1fb90510c46189c98c488f904620c22cbc6652cc1158eab88c0504ca576caf78617111e08ecae284152bb211341f8832105a6008401380350ac64d0c0a681f68ac7067c11d862f01d613b4053856328ae11c409a8597287a17d442c883f28a234c468c8c628b2f34dc6a78c750b2e2bb2447c88f0e3a56844af943d29ce34c460b8d4719c6581463155a18dea4862ab8c429035e0fca447c88f12be50f4ab895d929cf568461a8d0b1a4a322423a94e72a4d568633294cd19aa302468b95d518b155c66988c171a8e338c33295d52bb2318a68cd5a115b5257e6028d751a6e30946a78d190cca15c423a8593108221b433c826d1779223e60295ef2b8650f490c8725111e55c40d795d904ca57f4aff8a5912be25f450796058cca5752affc5610c5e03ac053924eabfb109c3658734abab1c64b2e9526aae30994ac680272ae1223eae1943d1806342c67782710cca5764629871906b2223c43692fb1a11570e6028d751a6e353c33285712bb2567663a965f2b3955c61f983f720a210a43179318a3b315d48ec5515a59e197aa87c5732ae150f62b985751a614ad621395c307e1158e30b85510a36029c31780ea8aa3158c2a880ea980b18941324a418c3616924a6caef0bae3542132c94d180a35e45168a311af60994385955f2b8a105490c8a41033e06dc68d87010e3635dc6b284cb07e2354433382b30aea4ad29a9d2e10ad130164a68c050e6e36127a1c6670d19) (ReplayFast.packedGroup 6 0x452a9c9c03d023a072c07b81a92d2a01f27cecf9d093258cc01a8393052d4bfe29485b124254bb604a832901d54b0e29684590919491e27a9246a5670b5416882630d4134be0948f628ef300f43bc4a5988aa164423b4931917a0e0c4988737141d28de516910e94674e9c516d38125f124c61c18931283d255e07c807e9263255c0ac8375126228b4037806d00d60f6449e8e7505423d12516c15906ea01b400d802707b209ec79e49578706505c06f80e30c820e0c5198a2d0706246c51b8383283e255c037806d08360ea437d8357293e4f9c39b89fb0c1a47f4361872b08e229643598a4b2832529251bc737133928ce06f80e30c8217b43068a33146e527a51ec26f294928de385905694670e0c516c73712f9280e82f81d292af255c97649ef8e0206dc95949d58e020fca4abc3830e6e255a4d8c69d09cd2646957826492e703dc11390fd00f9255e4ab871b00de01b4507897313223d1438e897d02b2239a4c8c973127a26449f0897c93230a1c52949738e3a0f624abc71d12fa0ebc49e49318e6e0e0a46ac35b0e8d193625a85a8870724c451e89b125da0e0c36b86b711aa0d3c3598a33145a198c38780df01a21b0c51b890310ea227c341872327f2172c20d891b0c9a1134a6089d70481240e434887b25f6240cb27464d81a201c4035801b098634bc238870b29961cac159861b25fd0e0e46a834f0d6628b495f855d097612c44ea949f27f225cc519870f01c6037c1c1927d2c46113450191fd043627bca1484750c990e0e1fd841513220d741c187ef10d21fd497d83e31207099c159830291ab28cc516870f0036009c4ab827926de09b4433887110da21e43f588a525da240c39193f927fe2352481d49f1206246c35b8a3727262642481c06f00da106c38e891b0752264446a86fb2b5e443c09e8957026e27bc357872b0c36240a4d8c3ab079e0ef44d893e112e525be43182c92b09218e35792c28c9b151c03787110c9a410c4b784b11f951936421883d114e218c391864d12e60ef449854298b5a51644fd85cd14794d1e27486b12aae4a82995c529268d44f6392913ca52b0c4c94a440d8406103287fc37b21fd2f7e0ba8bdea65302c4a6c4fdf8c223f7a976d4172859464630c9190a5231a74a6a51f981e647e275bc6ad1d6d3ff60788ffca3fb1834976513782423c52882c46b28dd434e032945a98e7019c89b4c6b82f647f21b2c36507e1318603290d298a307fc948451d80ca50a228dc51d0e52146a61fc68121c24f325efc1fd2c8d2e26020807c912705f49a3902311260054002932892f7014484249799ede09921a6c34d068e03aa450c7110e4520ee5ef8c890c5e18c441d897b12f21ce4628841520b920ee5ef85670c4a31cc6448c3f10763184309862b0cbe31ac318862f0b96228442c85750e2217d40cf81a3164a07c409a8b8915473f4488748a18e2225ec4bc88a10e724cac628483b8c4a31cc41d862b18d520ee64496a30ae22a8c64485dd272218bc3188c890e2230fc5ef897b12f220ec42190710bea067c0d18b2520ba2f7c30b81f3114e18bc644897b12f25aa4083910508a15ac620a844d069a5712b57c13f221d4cae986910587561c8a777c11322093216844905f221d315e39a832d256a0fd409781c097bf32243178bdf12f625e462b87352d46320611e96a898af18c44bd897925a208f4b514bdf99125a8cb57871b18d6322455185d704762c9411a823d190a1c344bd89790c4a18bc32c86570e5a03ac1a592bf0dca2f7c358844918ae13a405c8c8126560eac04d8eeea5a31b2496856af847a25ec4bc862f2d515ab6b54873508961124b55c32726755aa620f841d01d55a9e193910aad4b08f422656a38e723142794d4611e523a5c0bb8f52ad430f2c1e48a7cad3f4c0c20782f1089952fe05294bead3b024404b8520ad37024c04b8608ad3305a41d25697820602dab48c6112d215a563ca8754a51b08ec94656938ae61662b48c6090c66084c075568f8af615fc847568d840e423ab45c1f703e6048c98f568980ba05322c1c363211d11be2c1846eab1b0c1c184834905b15336a66958cad0f0efc53c53938cce4e4ab42c3c917355a0e363967d0dc95a0615a82e6a7e73bcc73d93f31cdd585e15a95af1f9f48ac3464fa1842607ba7ccc093012a0fda771c0972c2d3b7e10c83f29da73b4c7e78ee305c23e82769ced305ba0b8c76f4ed39da60b7c7cc4f49a3923d22b3fc0cf01b60d527a4c5811e9159f619083270d45599619082d0acc70ad41f15661841e05b2857c0e5215d471e02391c685af095416b565faa360f62a30d461031e05e473b565d8db21a8ab2dc211211d595615a94bc923f353c48f8d62ac2f117c01b4f03ac2e3c0c738817d1ded59465d682871a75591e08d815eac5f0d3c18456198bb22aa2b0bd6171cee062479b561782ea05dc73e55c7ab8e31bab04c3d9281d581619582d8abff1a2415c55f988d61392afbc3a5074208540b64c498e0e1c1462455f5865e0a520d6c1ad03e2082409955f187c229da8a8d151073d57be3088589036a57aeb068608aacf50f4ab38d36abd353142744d27807a01f2460cd271d0623047c455db97720f0467755d9878a0f245cc55af84d6441aad6c3a52b4b04b438451c986c25692748c0592391349e6938e90ab4b0d8c01b55a18b26))) (q (ReplayFast.packedGroup 6 0x2b3c5a1820d2e7e08fc07490cf069a0c22867c13728ed2b3e8c0823b159e0f746dc84bf095a363e725868f1c8d18b63858d3904de2eb2314c10b2ada433a2c7c5cb090204ec2ee85df032206340bd8193117604d43858d9b1b1a0f741ec858f0c5218b469485c509865cf4365949e95e306dca8d4629890204ec2ee85df0c51163e24081930322366c1ee8447027617742ef818d026a163c314cb430e1604dc3158b448b1f1c2c3168d39175a09bcb37413b832206340bd8193026a1c2c57893b9027a2ec46a1826f02764ffc31482371b1e163c22390cf1b3e59be6c9827700be09ec01a825513ae121a867d00d22fe014c70746298e4e18a40fb4d8f88621c2c6a18bb104de55b46cd8d930886111c6ce90cf03ba44946c796e51b2d433e6cc83110e16350c5d8826f1b2609dc16d81c91b1203cc04e90cf0ecd55b68c0917f1b6212fc2568e150d1e38429ffc3dd1bd237f4b5f8d9aa77304d4385862d159e0f742c88dfd1b362ec46a1917f2ad92bc609e9736959f18b41ee858e8c5b08ec9468629a30236422c7ce450972366a240c8bb0e162b3c5448adb15ce04fc5388481299a0ebc55288e70c7a527c20d863f2ce1120609a85cb11761c2c56d85910b1e04fc538862915f22a2413788e715fa198c33b886710e21fac8838ab72e5e083431683dd278e1202316c6f70e4a18b429b853d0a8a1a84570d2bf04c918b611b86fb090203ac9ff93b88c532be4544826f11ce18b4393862909020f741ec905b0476197c22684170aa912063858e451c1609dca4c805f04f600d42408486959f1c2c5708af1159d53461a6966e95e31c2c39b862b15a52b862e587270bb22b84b4d8adf25a608ec39c8abc95c317642c7859115c218ac541826f15e21c3c33186770e72219ca68874706b62aba570c70b15c22b542ec862b15dd5cbe83896f527da067c2fa8aeca17342e496150a38e165cbc4f44673a14619cab9fc62901d52d0e385969b2e7e177409b8b42ae9b02a418445e38bc21cdc2f1574b902a202a803c529200e4b0aba4c509090d5d1e28792a2ae8b198ca9e529d81ea4b0c279929cae870814b23574181f62e22b96c2551dc500be017972c9c631c9437b86a31c62388c72b8e551cba1a243408d86ae7f1c2c698813f16a55cf6b979178ae7734ec2ef8ad6ae7309c457c57378e162b6c09b8b4cae6b17642ee8af0ae6704f45a648bb826a1c9c38588baae631cec6bf52638e76314a4b6c1350e4e1c2c931896d13fd5cbe37a86f900da01c42e4572d8e4e1c2c392801d012e147c243572b827a2b9ab94c5dd15c15c9e09e8afc9177498c45d569b8e1629a409f8ace94b3012452c54d78e4e1be406e969b0c813feeae084cb1ff61bb4a6b55c189965702b92c35b2e470ad41f3572185920b3c13c56458e2e5912a68cabf082a534439a93c10e021bd481e8edf082a0f64ae7844906a61b7c12081df0e55534620a88d707061b0c36497210db211241ec965f0e3a0d7cad3820726be59c41d496610c6a5342b90c415089a44d482d971f84265712adcc3ef1d8a56e2b8ec1231ec55c6e052830888d31c2c234571984de0ebcb8bc35912c95c56235860309d95c4e20a8448ae230fec1f149718d6e25c2b87c26f15055c3602a80baae171ce455f570982160902b55c5452d553b7e1098edeae0f00ec8a5529f84a64a7ab82ce97055644caadbc11b03fa56dab81c7290609516e30d945aad2f0134b4b570180ae4b8ab7fc05d20651d462b9866508ea19cc2658750adfb4e8c30985e52df701742d1537f8aea4dfab79c05d028d3d6635782c907ea0fc4382812f1ec61a9a75fd6f31d7e073c7ac56f98a06015497156f78c3616a2a51c5792945497e2b0925eadeb1c9c0f856f383a23afab78cd6115fa17446a256ef865e0a6a4a5c53112955bb62d88bdeadd703bc03f56e983fe03fc3ba56e7865a0b62b72c2b3033e0f841fa8ca4adc718642d556e19d563a8475696df8a62093422a8c3e9d7f3b1c0e58ebeadbb11541288531187d2f76137826b17b95b2e527827112c523c647880ea9d2f00fcb654e77807e01f20bfd6dd1cee06040bf8e969cef5b7473a81991ced5b760cb819502fa3d4ab6dc299052a0e4c84652658c264992b6cc03b01395b5e08f815eadab12c432f56d3aa2a051ab68d35505a14f0e29e860727855b3e29e93c2ad9b07f40be8972a08f4d548235133a2660cfa87ed0fd00f55b2e155807aad9316c42f056c7807601f2b62c09b15315b0e10b8170a7ef062c10d8ef327ee4fca75ec08d01163af2776c52b0a623bb284bc08d061a0b7484b4f399e7a0ddc79c56c190261da2b5fc10b0412091a8fbc0ff23ed59860949660ad7b013c0a656bb8a76119424c56b9a556123c88fc011002e447ab5bc45f2c195ad63598302ad6713749525695824205bab19c3310531555e1d983c51885536609f93a6a28b03e48a2807ea9ab0d641d99382a98b149c2a554c18e061824236960ca92714f42724c0b98162a4c2ec8a8e9817177c2ee8c0e928b302c4a2546f8c32148aa2dcff30b45516615991faa85b5314362c6c50d4144062b29100a83f16142e444818aba1ac445a89d71eae02c4240830904aa00da771c05f1dc550661879492a82f0fcc37d83f5012a400435686b520c54ffe16682c104c94fe67fb8240a7c307840e0514b80c6) (q (ReplayFast.packedGroup 6 0x1e4c70a82f31c0e09cc38586b3107214f47ff90f309de3d5c057854b029e3d8c2958dcd1be238648da873307c23832879c6f72cba13a27ffc5ef0c0e37c40fd870b272658a46e64ddd869e1b8c72a804108e209cc393870b0d66148c6ee8dc11b620bc472e976300fa1d7441c8fff0a8a428c6df84e50bde181c6d681f303f64e4ca458daaa14713c4a624fff8dee3714351852b2c1a152c2788dbe9bbb09cc1a782db0082377470a92730ec643ec03e8e63832a538a6eec0410e16397403e889b0eaa07240e88761291649cc6ee4e5d8e16062498f976e9cab0f74a668dfc92531c2c0108ffe8f6b0d4435988b522ce0244bab83068c535a246e64273869e0f741a794cd04e6428c00f802500560d443da88b50c5203ec07b80ef1c9637f46dc855303ce02d2314c02500561ed445a852504e604846f481231bea080404590a32932382c01f811900621c9c37d870b06a20d241a782db125237f40be8629029607cc17983f71c5e10bc36483751c9e0c6463049298a4a1c2c0a59269048e07246dc86430ab2027472592410ed11ed685194991c1600fc13981211bd2009401580310dea1bec385834905b6039c3da817d029637f40e4904f03ce0e8c7218db9053603bc04e8e1f0ec60a841bf87bb29011ed61398121024637d4a4c8e0b214600c41a482190c5337a437a86fb0746390c14d8e1f0542093488d4273804a00ac01887270dea1bec37c835106920d3c1ee94cd2ede1ed449481331bd209cc07581ad04220e8c721829b2e5e0dfc70f42738f6a428c1a794cd07ba526470586291c9a1b8c72580fb04e524a63da834f07ba5264a668e0b2ede04a472a8209125139566fa870b1bfa5bd40e58a6d04de297a494c34f299a0f743148e4d06a2195c12347b5a1460d3ca6683dd2ede18a4726802b06a20d240bb81891bd237f48c18657278d11ce10490f284e7428c01f8525023200cc00f80310e160d2416d84a900fa1d4c3aa875d217a20e42a584ef090e1b6414a82731c4613c429e8e2684e71ed401f80630e160a8412682731cba395423a847312521d0272ed3cd1cba13c429e8e62aee30f54af68e4c8c530d3c31485ad02765dbe1ee94cd1ba918a6851835106920d3c35986e30b960464019801f004a00ac39386290cbe4cec106853d2edd490e07d9242aedf1c2c1ee94cd047e392c6ea81c9123203ec0c88779090e3912314c7270df61be43148247035a090a316c62d027518a6a4c86290c5a38546fd86472886538a851c01f06a20d3cbb5462da14618b42e78d7b04de2f12851c70b0b9a174c8514629827637346ee8dcb0c8e18a2bb6c3d52bda366abb5d00d2ec95da688a854aaecf4d7c9ac8306a5af0f7496b576587ba53346cd5763806a008c9bc53f78e16052c11f83dd299a37f40c48dd4a28f03ec73b8b891c1d450e40c851d002a123283bd14320ed26f62b989bd0be5450e8a1822504422c0a8a1cb9d043e2c1283bca8314f2088c52f4ef3825e06fa739cb6d173d39b60d1907682f33bcc9f993f71cda05e47395119823e05f407b803b039a450c04e82db228e44628a1c11f0ec61d7c3b290d90f261ebc85f9143034d5d8628285fd2d9d590e3899642aebf026c09f81d8aebb15c42e78594aeb715cc09c859493871ce47b689c2a2ab02440499154aeb317ac96949338e6e24ca90fc091012a487ababc01d005a09eabaac5eb290d58f6265963d0be55d4e35a9000aea3024400e8095005a09ec180574fab5e5cfe8d69680ae7b036c06c88ed085d5cde3058608a44302540499220ae57025c04a9200ad43073411454b1a1c6123a93cc81f2dd148ceaf18900a1fb00dc0de95e4a15352c41824fc7859248cc53ac307020e02d24b6d35f28d21a8a1b5c73719cd063e87e822e831725b409d836b031e062c70184c11b210dae4b683ab2e5629d44b68fc707920dac09a87270e165a8409f8a5f03ee460493c4fc794ea0f244b681350e4e1c2c7e396a104ee04fc17d81f714bd3f1e0398a7507920f141d9836b12da04ec6fd8e171f8e03dc6f890a92d3716e4b3052798902364a53ac96d24f20dac09a87272d3607dcb9b81072dea067c4738af911760eaca66856314ea112c207841907f60c9455b80eb221a1fdc435936d15fe19ec57c870b15b61c9c392847108ea2b3426b8518ac970bbcb258678ae6f25b41d5972b88a2533293cc96d0756063c0c58d9106d60f0c6fd927922fa1142b4dd737027a55b609f8a70a4f31c2c562813d19c525b6b4d870b12da49e456d496d875655b4b4d896d2e5604f409f88e714e218ac57a873b158a112411b863d2d515caeb4d870b2e5634c2854cd932152378ab4dd69b29995cbe3858a9d027e298ab72c4d70d415afe1e48a84ad3755b4a2083ab08361122b37c05f04f549e61e38bb0a15349e408d90a902c155b6a6686d9088a1bd439a551f83924a7253aca7507922a929ffc6fb005a025400e80911f324de447653b98c0e404a867c0fb01f238fa860ce150dc63822851cd4304de2ec25a1d51f184e09ac5df4acf84de2c22314d0c11765163e39c8ce889030bec13b41938dde0db209dc5cb0e4e12040c9817b031a064409d85dd0bbe163c6fe8de11b220f741ec838f089a45f46fd862d097e197a2c7c5cb090204ec2ee90a30bbe06440c68193117604d4392858f230245fc08586290c5a) (ReplayFast.packedGroup 6 0x29448865113814a07da76dc6b11db51dc607592d10ee143e65338a6b0bb229c26dccdb907960f0c66a4ffd8bba177c69c4f378e762b1278fc7372e153c66aaf95649d7f54ec61649559d7e2552783cf071e320b7478f4f2f8b7a170c8464e7d9e5e39f47c181831e6d3cbe9fa818503363cd2587c0f721f12a3e6cc84371b3929865308137027a2c3a530ca8f027e2982722c5752c793866331963c9b732b341e28ab88f6b1ed479784f51d611ed627b84f11d5d156607d91db214509ce0be816281c70d3c0719765069e09cc2ac84c12ee115661a782732bda0f542ac8dfd22e637a46dc8dd500d604ec2d88e47041a1ed2139c34f07ba386413984c11c9909ce6dc8e191baa15646fe806b04e604ec2d68f150ab237f437a86fb1bd20e8c2d8820b1c8e1ed62a087b49b67385c6f18e111b6637326dcc2732259156607182730e160d3c2ac83752eda5af4371834f0ab20dd4af683d51baa0b6c8898db901c65db410d82731c9639149348de89c8b3ff43b488390eca1ebc0e880f12bda0f540fe817523ee5dc425584b71c8e391491cc5292471444e1a7855906ea038c88945598ab20d3c071835106925dac0108294a6c7150c9b153f784a609ea9b1d185006a12622acc0e3069e5d942ac821b04e60d441a7888724d344ac39383dd299a45f4bb78e4d25a618b4705524183fa16c40b1512d8e165af244bc529290515662ac834f07ba038c13986f50df61c2c1a782db074a57b4bb68db91bd2225cb5e8dd48ab3038c37a86fb069e15641d29113a3025db22acc34f07b9038e1a783dd01c511ce295924281c711cc179809101c609cc385835106920d3c889911b2ede533471792411bd2156412182470c5a07240ee820b1c9a37d472185ed07c216b489645598ab21b8c3218177007e392c921933b0a5201c472345598c8605dc01f85250ab2490c72552418122460c10493c70c5605b288dc1e71c01444e88d872725a61c2c13984732c520d3ca668dfd2ede038c88d864305e60d4435986e31c9644ac6f481fd031203dc73b87590eba1ebc41c82290a9e07242779112a23711cc07182730e160d3c70c8dfd2c525dbc3168e4d22361e0438585ed225616b45ef8de8a23703dc01f8753223639340cb8e76a2371d4c07b870b0bda01f40be85b91bd1444e37b92a3016a391401186e30db2392c351960d2146392270cc34f299911ce1a78fff1c320d441a782db1136072438583dd299a052c239976e9c33386407d86b301c600fc1a8834f05b60f74a668fff222602743b190fb00fe0a84bb38e1ea22753341ee870b03924fdc0a5976f03a205dc6fe82091bd138661a783dd299a1b8c7254dc18e6e2efa6d9c5b1027511ce0e881cf1bfa51fc6fa40e381c60d3c2398ffe8c53017c243447388e6038c6d982f12ec65d5c314827306a20d241a782db1c32370427b8e629b8303ec385936311121da41ee94cd263e370270cc0fb0e16017c24384ef26c622243b483dd299a5a246e0d76f107205dc2a58de90a4a460a239c0e31b660bc4bb1862904e61c2c1a782db08e6386402f848709de15746e090c181de4d8a70cc0e31c321b8c6e04e19869e09cc3148db308e60b6c0778e1926c511ce38583dd299a4c7cbb78e4b032205dc72684731bd13866071834f1c323ffe1ee94cd1b71386627780e31b660bc4bb1834f1c32583472e84f51cc70f74a668e449cbb0f74a668e489c330bc437b86b32cb936ce1a78daf87ba533470540e381c636cc6d782fb05e61acc72e80b10db2127c70c8e0e9cbb038c6d98daf05f60bcc3598e5d015e016470786d91c33381c37b86a31c3254042958e1308ae371272ec0e300e236cc2a38daf05f60bcc703808d0c52018c393835106921acc05a84ef0db2127c70c85190a560c6429d876b03f24a9a071c6d901c5380602a814e81c736cc17d8e110a5236bc1798e070c520d441a48e1901c63774709868908b238042778e559b7a152a700c929254612d40ee81e71c2e0a546f88dcd0322381401e811d00fa47b43aa4ddd80b21c2c7ff40e385f60bcc7038e190d661bdc3518db31c2214a42a38daf012218a41a88349069e383c22a8dc51c263774014806f01be038c70284e70d023d5c9fb928a9bbb14f499d4dc589e2428c3448dbd9062208c2674db385f60cdc8604daf85f60cdc07d90c08c530d241a7862901ee03bc6fd91131b5d18a66ee86e304e61c2c1a4834f05b618a470a8e591c02444c178805f1cba3704bb1941326c518a66ee86e304e61c2c1a782db0c52398c6d98dff1b76397444d81c903a2522c6ec4db385e25d8c393870b069e1acc02f84870a3e395402f827b04a6092c013870b05e25d8c24384ef04e60d3c16d8e5d1b7a522c9b18db51b6636ac18a803d00fa1d4c3ae87c510720ae42a5911b0d0e03246d6901b0bde4e4a6dec70b2ec6121c2778727069e0b6c0e481f3113636d46d9911b106643ec3dd8083054e36e436c849f07aa37146de83751145446e2a5852504261ed2731c70b1bf6383c6d88e63113607240e88dcd00ba053a314cddd0e160bec70780590c523ffe22f97488c53377417d8e0f069e37ec73182730e16384c7ff807d007a18a27ffc5270eba20e49d784b51c2d3776371834f08e2010472a8ddd05f63854731807d21f61d744198fff21e7428c7094fff869e0bec731807d0ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x96c7518e6704a65f3474f803f01ee01ec3ad90cd23434684bda57cd9d3e0aacbda5773af965dcc1068e9caee703940be81951d323a9cbb98ea107220a62bb9d7cd02fa3a642548ead01ee07e403182151d520c7c1078e9b0116439c87197d1096a5dcc24745a98c2616a2be8c6812f9f12a475657cdaf925f2e10b9326af9314c42958ead2f8f128c75857c586ea039414c4f9d81ca3e741ba82989f3b399c07b8ea901ce03946d597c11d3e0aac1568ea51d4e1b6475a97c51d5a0a547978f9caf8b07e418f853104263a6c98a808b18c15f0e04690e0af8303949a757bfa27e3a6abdecfef011a3a8abddc0fb22954c9630193252e295ee68068e66af6f150c24c57b3842a05cabb5c311063e3a9475a81150a72457a9fbc6e31d610e76086832301090d96a348529064603ec1b2976b007200fc9fb8e9e86cb01a46d590fb26be0a5414c8ea3006209741cc839d0e123aa4bca81f904063a6c3028365211d5daeba4832326b20a64bc78e9eadc304448c155fb8a4e523622b84cea2e7058474e80ff0912130425c8eb31d565b8444b804b08aa03fc2948069106620e487192ff24263a642d6935f042e3a8c046824f06321d0c3ba81192f6205ca0b0c4ad1d5a523475a97b5291a3ad40b085290dae3ac20b0c4b91d5657ec750948d1d6a4d74bb5921302c2207474c909f22e60dd4bd9824d05160a74bdac6d91d495ece8bf8e9ea7df0f840d553bb840a01941bf93bb21ce43dc3dd801305214eee006800f27dd40be080830b065e0cac7508ea31dba559474f8785205e5c2a3c3c30b06460c947508ea904a20dfc148878727755ec60fe81ff2f5f3a641cc8ea8ab4b04acad257ad849e0c54150828caf53149c2948eaf1d5a1714b5d57a7821a399c0888e9d022a3ac407680d52f523a84bd397ab05295e9e0888e9d021a399c0be81fd011a018c0768e770ea643ec432979506325e9abd5cdab0a4e14a47578ead1e5e5aeabd4c08d02fa07f418a82a12156509429597a79d525e963998eb4af4705f48e7c16b1d311f0e18682dd2e0a473c3e157a1894a3ac2bcfc4ad2f063ab221ac06b021a03aa203c37507be10947548435080d5e761ef979b839206fabccc1ff06222192bcbce9b07be06fabcac08d062e439abc9c5292f23149c75696bb1d5d5e3e15682a11d4e0e44750531388c24c4abc6c06f1b563a5c03d8e9f0072094c020803708c23aaabc5c19b2f115e1e21982051d4e0e4474c578381fe01a4293808f2f0e3a949ae97831066439c0fe81fb1d323a6c09488972f1344ac759578789724cb4755810d01fe149c260900d1d66007c90a883321c64b0c97f85ad1d325e1610b816caf07438c96185ad2f0607f40fd8e992cc23a6abc1d35d00d2023c29380ff10ca20bc26080ff0a4e3accbc19214a6bb0c2c186830f1d464d74750578389724cb2bc0c5451d695dfe75282ab02020c4c9af83412efb0b74751577b82164c8c73382ab2ef300fcba451db82e63a62807c52b1d690586afd8ea1061e01a426084b91d663aac22a81611d4e45fc8078e9f007212fc126829d1d6214a408092ff28be205c40e8e9b21da427c145837506fe3aa48ed844326163a8a0b0c30f030e0a8c1bd84bf1d624bfc40d881d2046427c0b08013051557eea468eb502160cc4042c0850529523635b948d1d325de4afd8ea4aef312e475585312ed6484c40e909f021645f48068e9f0042519c2448dab1d425b8418e8681049a0a7c1488ea706fe111c75483252eef082ca3a55fb8216403408584b91d565dac298806b0046014474f95fb1d4212fc9098eb1102e438c08090ed1066152c27787b5041a14f4b0692ed2eeb1a1c9878ea2abf70a749348681103a427c9e7548da9c63ad408584b91d5611548ba82092ed614c42448dab091a207484f97751d4a45f480791731d3e00741ba871f2eee03a4a3a8445088e3aa4753831f291a3a841cb94692bf55dde035915f22ce3a84b70822f1d455dd675a85312ed6042c25c8eab08aa12348718833041204048b9854d0c86527c123577388aa3aaabb5c5ad2ed63a648bac20922e95dae2d8976389823acaba4c0fb00fd5cbe196853f0d3a139c27480350c024abc169570b85ba0a741a047cd86321f32a1bc08d286d59761ba95ed9d464c2c74d5565853a0a9474f8e672a773b74a71c4bf1d613b7618e86810a620404a458e67098245fc7598e9d112e20cc41b90e310c2123c35d845308b23b743438eaf0a7a4fd427354c58d0214c487187bb091e005c9e6548b82020c74152894aa907181c81a547f9d3a045c0ff90191d51456e74c932722b54fd610d81fd03f63a6474d94571a5d47b66d5872a9dbb004418981010a5201a43ba876b100e3b7435e50e1a6be3a8a776c2ab1d3d3b7627784591d5e114c343960c987f10dc75440758a621a04128808d063a019c61f848f102e2074871909f11460dd403a83bb21cd01d607b80751d3a47b408c91a487773b8474d81fb04063a748e98ea8845f12e475584ad097e3ab4776868108aa438425c8eab011a0c740338681114614c422a837522e63a741178ea71dba3aa425f848f24f23ac2117c37522e63a7425c8eab08aa019c1dd83b5097e13047588eb3091e191c07f881b21c61ebc41990e7045e48540fd81c90f6a34bc74d52698d0211542988494a3b7093c16e87c3225b) (q (ReplayFast.packedGroup 6 0x43542d685c523963ab286ad7730066494486a8eac85230a4400b848ea1ab5b0cb8a8ea10d02019c0948e9b01164c541019111213e0fec00f803106ea4e8414890d51d460934ab293d31d3e3a94b909336aee704ac09485310a5e3ab4757903b2d755dae1f982d8a62b4c54185971580620a5298acea123730c6c754831d2f494386042816ca1bf05b474c4e979d2e36ac7974dbd8a56151c75787b52e2a1a2422b8dbc9d2f00d492848018d123a8a29ac52b0a6214bc7588ead1d5e025c29a44079d3a07f41ba80ed019e3a94198808500e605f408b84071d4e0e34754976b086e102c40090fb1d2d101e0be81fd06ea0cc404282af087a437c402840721c2057481187591d2f3a5c12e50e182fa07f408c8005262a5e6c8dc4273840a0194144817d2ee65ed43a990fb0f0209cc0ae85ad001a51fc75a93631d5a14a4bca90e0af6b0a2403e5773807e52c69ac8e9ea8ff14ac18f90e6987f3aa40ff8e9d022230fa850c06704a20a2415383772142426474d87bb2f2a081474c81292f16020a992c0671d4602347548753217a219461f8ea7054e0ddc84c4c3f9d52081474c82031d3604a40ff8e9d010a0eec223838b02da091c1f88621211d255e152895680c33aac75684550a5201a404b8289010a14f436c8eb5187e3a74030806b021a10d48af9167064a3a847518ea90d0207fca58979480c3025c29e86d91d6a30fc74e8ead1d56151c0428dab1cce130c1b286811d424d64191915f28d23a7c030935f29360a547518031006a5e9c99294711d310d9622a852900d20a24945848f032a05f440f8ea71d3216e41b296c32cc23a841c78e9b063a3aa404596e8987f3ab429482890a8e02140b081111cce130c8af86571d421a0418e93d7054e091c2238ea688e70a2423988971d5911ce7558647095a30fc7338eb50082065c2394c3f8c8e086c144854700e20cdc256849f1cce045c755819717121d643ae87af10725c5404b947f203230fc11657158512151c75787b50a4e1522affc0f7032e01f2a48c3192bfd49de3409241a6be3a828e0c0d50a7a1b4434e97150e5a4d5418482d28a3b14742464285a13e4e82042d7d51d620a249208ead010a3a8410b82190426083474c8ea91d363a741bf82851cce05f489f9165a0461d64af84285a4823ab4a4880851d425f54758828504323aa410b8e99041a3a74109931524823ab42938eaf08ca14ac75a82890c8e060493b878b1072153c27790050c6e5eda142d7d32faa3ac4144828522ca399c8e08e9d2fb6021475080672faa3ac4144977303f20c6c87387bb24823ab41bf8291002612ac63081811d655dce04582131d3552462558eb2a2cb470474e97d51d620a240428ea122ca022c001800d1d36083c1088e991d5205f4a489276a2cb021475097731d6a459418797b4a2cb5dcc75a97d51d620a2414280851d4207e48b282a52f695dcebea8eb10512490475680851d42019c0fc9773063a439c87d95f197125f2a8e0d7d51d620a2414280851d4207e40b08209040e082c7338e991d364c54754808b06360dfc8b28c61054a5dcc75291a18db23ad2144c0fb01fe4702142d2411d5a0a142568e66850b5f040428ea106360a241428ea92f9257c48d057c1a4823ab4be797c12f97127c75557c1af960214750806703f201045c497c10ea60a1c3c088650116003474d815d041e3a62be7d2412f9d5f760208eaaa4835f6cbea8eb10a52021475081f924823acc1068e9d01fe08641098ea91d364c5418d837f011631840be97bf8982399a920d7d51d6214a40428ea10b62490474e8161040e082c7338e9b1d5203ec4555241afaa3ac407f92410f1620e444b524183020214750924104325efaa40c37f29015f56bea84bf1ccd5f56be997d52fb7085c74c57d5afaa5dccbebc6d71d695f560428ea12faa0a94be657d5810a3a840fc94252fa303e4be6c6e31d495f2610582151d3a05f474c57c1af960214750806703f2431c0458e9b041e0844be057c5a6aa0b62be0d15b1d515efe1bf8ea8a7bb03f407c91c19d3a058473351a1841608541088e9d2f7e3a627cec0f908660c44b82840505b60b7475183df1cf1021610b80851d32058474e97d91f3a0dd4beb8e98810b021475a8e991cce5dcc8e091a127b957c68118759010509769a78e9e810b5f540698021201a02147338e9902fa5f42042c25304b63a8c12e80851d3a081c1058e9b07f23aa41f086d926b73a8c74f8ea506020b745b551c181ca0a5474e820b1d52081c74d808504ba096caf88ea2a343399c04280f702fa470475a97d504a6096c74f8ea3007e01ec3ad90cd0e66468475451c19cce5f248e0803f2f823a7a8e0c17d010a5f1407b81f9238201ec006935aa3835dcc031808503f203dcbe291c1218e3a6c18f82111d514f76733808501ca5f2c109820d1d363a7407b934f2f8a470401f8e9e9f3b034c07293dc810b03940428e671f3a5dcc75a934f2f995f660c09762810b034c0728084afaf058474e84c1097212b425f8eb31d563ab47589241204a4bfa7cec1f901ca399c9a7829526be0a6474f97cd1d460dd4155978f055a3ad404683191d4a3a64753838d0dc63e747588e9d2f5603ec103931518c15f560728294afa35f44be9c2191d515f4673382532f9a096c751825d07f65f4474e82071d3657c61fc95f0afa3) (ReplayFast.packedGroup 6 0x1b3c2764773845e3a840338e990402022c34d8ead262a1a0429887730f0e3a949ee87dd2076399c1bf87cb1d511e1e3b980e90d363ab41178ea10d02019c74c82010232021419083251d463aa43c383e106fe16b42d888a320763acc3dc82890f2a3ac4a2781aa8ee710140338e99045e3a8434d8ead0a62080498a808b00ca1dca81dc69b1d5a14c40338e9904024c5404580650eea207c888909f045e3a8434082909ddf44443ba909f103e0a42202c0250056021499b422f806208bc9ee94671d4908be20280312e2a0ca419783231d463aa4752822f1565101634d8ead00ce3a64012802b0062021429285310a523ad475883311dde45ec14d80eb021e101c73341a78d363ab40338e990116080408c931521ee16c47598065222220143b6879518a210140d38e9d086207248cc4ab38d363ab40338e990116080408c931521ee16c47598065222220143b6879524460f848df81c918a210c48cc8e9c8f970c941958ea51d464f7415294368f6b019c74c8025005602143da469b8d365e823dad21b022a3aa48af837f1d411a6e01985410932019c74c8547051216dc2568e67264e1a6c06482011d36127c7558b890eba20e42a584ef276a1ed23cdc041051215642a58eaf09de4ed234dc0330a8212642db8067095a399c99382890b5a3a6408c916502bd10ce9ee95f086fb0df403f4409854a255c1bec00705150ade87b822f86ea0a5a03cc79b100a1f2c3cb87bb04a20dfc15b828b067646fa033c03300f23ad403391a91d5904b61238e9c80cf04b403c8eb506623a841968ea304a2007c06a83271d4a03340948e9b06663aa41f0812b07f21a6c08c803126b6019c0d5879b0f9608ba033c01f025a035403c8eb506623a841938ea5262a4034733806727ba1a6c0948e9b011617bc1be87550eda14b42948eaf1d62255c27f97dc86fb04b403c8eb5064e0ccc0958129065a0fe474d8ea91d460f8400f80d51d4a0cc475080cd26b6094401890ed045f0adc16d8278819b0a94bdc407986fa1ee409680cd1d4a0c8c750806702523a6c1928ea906423a8c1f0825102560fe434d808b262a5dcc3b684091d5a1a049e6822f1cce01e45594409825a033475283231d42019c34d81291d36022c98a837d2ee61db414497a086fb04a474d812d019a3a941928ea906423a8c1f083231d42094434d80e9262a046401990ed0f2a0af40d586870d1217bc2768eae819b04b4074803300620df475080cd1d5a12640b48296819b04a474d812d06fa3a841978ea906523a8c1f0869b27ba022c98a903b1cce018c29880cd100643547538433081143560188391052d40ee09680d524610df61be82a52aca399c807c4ad1d591f769ee8681286254ec74f437d86fa14ac29897208d831294756437da7ba1a6c03381291d36022c98a90e7025a03a4019837d298a3ab234dc12d01d203540948e9b262a00cc012802b017e07ec1018e9d1d5240640b0904f065e3ad47338ea51d420a941be894b1d590df62e28498825b04b43608eac825b1a6c75a812d00560094042837d01d603b4b8a8ea102523a6c98a86810a621f7474e81fb2d711f76076879982c2252c73346c186fa00cc24c8129025640ea096c02b004a02141be80eb01da04b475497151d42019c0948e9b01164c543608ead093e129425684a91d563ac47338eb300820a94752904f1d3a07ecaff875310ca1ccc80746c180560094042837d01d603b40968ea92e2a3a8403381291d36022c98a811900661a6c75a86812aca14c47528435209e04547338e9d1d620a9c0fd8ea7019a44443a4922f0f32218475783df035617bc360868709d91a6e09683818e663aa21bec12d1d525c54750812902561a6c1be83810a823ab4bc08ea32aca3a941178e67054e3a9c1fb922e87030e042a08eac87035c54750869b06fa3a8cbc08251279a1a043e0881f070211643e3c53d1d5d1a6e1448eb10d365f44733469b8512538a1bec525025a3aa4b8a8ea102523a6c98a837d03f63a742a2854102c23ad47568e670d024f5c1538ea7081b0e3c1dd437d8a4a5c54750806702523a6c04593151b56033488890e70f32218487185451d6a0df429d8ead0d020e0422a8eab081a1a1c35d440d823200cc01882d905a60f7c0d585ef09d61ad4a2343818a4a123a1bec1291d36022c98a85252e2a3a8403385451d6a439c8718eaf0a823ab43408459091d04b686a85450056009404280eb0fba1e6486a853902523a6c10183fb2e2a3a840958119006600c4bd4812d1d5e5ed4bb5901b1d4617bc9f7412d8066435429c81291d364c5410197151d42019c095812d0056009404280eb2f521f74401879907f604640188dab0d365dac751872d07c242dc2068709035610241c0837d0cc217c444287a30876076234dc0671b561a1c39687090d361f1abdac0670d0e1a743e3c7c71d455ea68d48ead0a523ac4bd4852d1d5d5ea62b286c32c1946a62e297b68fbb435429c81291d36080cb8a8ea100ce022c98a80cd2f5243540948e9b0406022c98a97151d42019c29c80cd00560094042852501d61f74758932322f6043c74e8ea52352399abcdc72d0e115c86bd08eac8a730094015808501da0a2407585391d614356012802b010a435499bc0ed051203ac29b8eb0a1ab3ad40948e9b04065c54750806701164c54bb990e721c6))) (q (ReplayFast.packedGroup 6 0x3a742e28e9905063aa414290ff268a475c7534285819208043cd8e9a85073a64102915a836b14c418993dd036a3a8c04682831d4255944a542839d664314a4a8ea907223a6499385b1040a450a0dac31327ba06d49af95651d4106d64a5924083574d0474d407983fe01e20d3c3311de105963578308819711642978815091e1a0475092c30b5a01a440487c5011e019c04280cb1d4622b434485ef02ca3a94191829504960af41ef83e1211e3a6a0b2c067010a4f74432820521bd032e22c852f102a49dc2474079886e08b203bce9d1cce01dc03c86db1d4901de065808500ee0336193917a8197025c757852d0d8101e603780791d4101de74e8e671d4a01dc292808501d601e47508733080e3aa421b8e6700ee05f406080cb29563a7cb828fef2ef901e6446838080ef0cc41998ea1111a3aa2033cdab00661a6c75680791d3604bc09880670a4a14c42968eb51d5e181c27686992f35019e03c8e9b00ce3a6498a8119004a00ac0428077019a059475a81ab0a8a03ac0d38eb1264646240878e9d1d4a399c0be944a834f06d40d38e9c836b06d406681651d6a06ac2028077056e3a8434d8ead00ce3a640329315004a00ac0b096ab1cce3a948f48283103a207c84f875d0812055404142838d363ab40b28eb500ee1b442a280791d3600cc961848d1d5e115430384e51d5614148f641b582ca3ad415b8ea1004a00ac0d38e9d02c25aac73382a51d49069e06681651d6a06ac20280770d363ab40338e99262a04640fe889310325f647334165819a101403b80791d361a6c75680671d32007c01281651d4a462475881a71d3a224c81c8e66834f069c066802502ca3a9403b80671d320adc7508405262a1a6c756868127763aa4015816126761114733853d1e22472c1508eaf103a3a7c43082f110021aea0d3c0cd0d363ab415b8ea10d02101403b80671d324c540d381fd0f323a720b2c69b1d5a0adc7508681019a101403b80671d324c54012802b2aca069c0fe8e9d02c245e4733948b1d61033603b82b71d421a6c75680671d324c540668165036a3ad434093bb1d520c941958ea51d46559481787851d621f0440f934924d23abc27f8eaa82cb03a403b82b71d421a6c75680671d32046405f828927ba3ac475287b5064e0c840b28eb51d461e243408284836b01dc15b8ea100ce3a6498a811906660cb47548ea3040a0dfc8b640cd80ee0adc75080791d36019c74c93150232181c757808f019a06d475a83331d5208148ab41b5819a01e474d86071d5e17bc03b82b71d421a6c75680671d324c5434093bb269a3aa4344832b1d450336074807700ce3a6408c80bf05124f747588ea50f6a0c9c19081651d6a3a8c3c188230a7101de15b8ea10d363ab40338e99010a16b42d88eb300ee0a249ee84051d623a9407486550f6a0c9c19086411d6a3a8c34093a1284e14e203bc69b1d5a019c74c85b11d6616b415b8ea100f23a6c012802b00ee07f41028e9d1d52058432b87331cce3ad406691791d62522c752933b088a4f1a066c65701aa03a4809841d036a4efa03bc2b71d421a6c75680771d520334192832b06663a947518eb5011a0944340956527b1033606681ab051e3ad2066c0671d320adc75080771d521a6c7568065262a1dd440380cd0e661afc75a40cd8d025e9203bc69b1d5a019c74c85b11d660adc7508065262a04641bf80cd08163ad40d590e70eda318487d87bb0522122c03b837d2f7d01de15b8ea100ce3a64032811905061d0403b97be8523019c74c931500ca439c3dd90e3056e3a8434d82911d59102e15b8ea10d363ab40338e9900ca4c543408eef051f1a6c75682b7296a3a82066c2b71d421a6c75680cd011a3a8c19694b51d6903362058ea501aa0adc75080671d32019498a801f21ce1eec1478eb5065a3a8c0669098851f1a6c75693150d025594147440b856e3a8434d8ead00ce3a640329315064e0c8475a8ea30d02023484d93a0856f5c541948ea306623ad4046931506463a949ee80671d3201941978ea9040a1dd4413853910ca1ea4888880501d20464018808509a23a7421b82b7040a16b43208643045a0564205453980f23a6c34d8ead0bde181c4568eae89a35c541948ea3011a4c541918ea527ba019c74c8065065e3aa41028775104e0cc475a80e900f23a6c34d8ead09a216b42d88eb30cae12548098eaf0bde22b2268d71506463a949ee80671d320cbc754820506523a8c0469315023200c415b44958a7a4ee221ac6430a9106ae03c8e9b006600c4046808f1d4606ac757422f8d3a5b9a0d5c53f0d3a0b640de84ec834f4aac88f849480f301e43b98eb5045e3a840338e990402022c34d8ead262a0464012802b010a0c9c29c81a701d610d408881151cce3a74758817d0a5231841bf8380834f1dccbc0407980ce3a641178ea100f20dfc0d340799d4a01e40d3cea90ee65e9203cc07927ba1dcc75a822f1d42019c74c820101161a6c7568065262a00c404281ab0eda44444558ab3034e208c40285ad0b623a8c1ef8eb30a8a0b64343869d1d5e116426885ef0c82195c20584371d3906ae34d8ead00ce3a64012802b010a149429480eb1d62043c9918e67111a3a7203cd3dd0ee63ad41178ea100ce3a64100869b1d5a4c5408c803301d20ccc1968ea91d460dfc1f08079156606ac29685ef1d5e) (q (ReplayFast.packedGroup 6 0x18c096808d21ce1eec9d08375063a01d40388067010a0d94757809701d60c94239cea906fe473a1b2cea508d609cc75183152f9a3ac414480611cce018c1b2812d863a09cc751825100c2399c09682a71d4e3a9403a807108d602140648c3f064a110407586d906aa025c75a82db1d5e1a243e643658d1202349ce42739d4a01d4038808504e504b6752807500e2021409682738a82459a096c12d1d4e5f347588ea500ea01c423580851d461e143dd82731272150407542739d46023414480611cce018c19383251d6a3aa461f947e825b5f347588ea500ea01c423580611cce02140968e9f04e63a8c3c290bd0ea60c741b28eaf012e03ac19383251d6a3aa429590a086cb04b474f82731d463a942358785217a1d4c18e97cd1d6201d403880611cce021429390a11d520c9449c80ea863b3a942a0807484e75f347588ea500ea01c40308e67010a459c7c8853b1d563abc0d2c0410ab104b6be68eb11d4a01d4038846b00c2399c042812d0ea642f4bd693cf1d463ad42a19166825b0184bbc8e6680eb1b8c1398ead08d6018473380851d620a2429480751d5e454c8718833025a3a8c04a915f1d421b642a58eb5265a0c742828f9105423a7a096cead08d601847338eb100ea3abc8a9881d213e0d940d28ea1062a4e843c2812d0e920dd41538e9907770eec75341a586ca0acc756846b00c2399c75880751d5e454c40b882304e602140379469064623c40d3915f0d524c0c75a809306321a244568e9b0e9206944cd436580ea3abc7568eb104e602141b28ea106463bc21b2c2b308d601847339153103a427c40b90ed04a20c543c28749054e1b647538eb5187e5244192912e84eb0dd41bf91da825b14a40308e670512018c159831527ae0a9c75384411d5230fc1bf97950f764e8203ac273010a025c8af8ea11d623ab40308e670db23ad418e850505423a7c03a834f04ea416a03ac6d91d6a3ac436f8dab0e560184733831d0a0a0a8474f84731d460a9c7538529051211ac04297611d5611549458075264e193c1b2812c88e70c849f542739d5a11ac239872904e61b643718eb51d621344bb38ea089a30b6c29280611cce0c7428282a11d3e0bc4751825109a114160308e670512252a139c46b0a4a018473386d91d6a1b8c758828904e61cfc94d93cd1d424d6474f803f2e921d4c40a91530f8d09ce0308e670dc63ac41448f110a4a018c03380850a0a3a849ac8e9f055a3a9c22384411d3a3aa413981ff1fde5e8c7518e7721f65e52282c0611cce0c741538ea7088e110474e8ea903fe1d243e344d18f9a1a243e344739b5648fa235c6d91d6a11ac750868108e63ab2245d7a31d3911ce2358ea108e61b6475a831d094a12a424f8eab0a82021403891671d46018473380411d620a24759846b1d4214ac24580972d7603ac2e28325264e4c9403e448b9d6202146de86430c8e04b2239c46b1d42018473380850db21b8c1a58eb51d620c743408ead00e212a424f8eb31d5601042a0916701d63a8c23980971b7a11143238e9c88e73a8c75480611cce12942548eb11d660a242959325214257fc75384471d3911ae9fb935f1d46021436c8eb506320c8c77884051d5a1494a3482890a7a1b7c9008eaf08b21a2423597671e2111ae0308e6726b23a7c01f8323052a092ca4d935f00c636ac981834f08d65e3c1568e991d4e517cb6d8ed71d3511ae8618b7a880b0c8c2024341a11a0a520ccc2dd0681058618990e680c3403c0308ea526ba12fc758828902c23a740cc8e992ec60fae29481fd030216c41f5801122850fae0c0846a80c312e425f8eb102c23a742568ead2f0601847574199a9c610f40b08e9d00ce02146d5819903fe07ec7548e9b0b8a171c75697831d5e14f49fa860709ca423c1f593b6833310f40cc8ea5097211cc2e2806088e7058474e979f1d5d10f603390e08333403c0cc84b91d5510ce871920f09190666260845502c23a74294935d05123acc32384731d4e066421e8433045a3a843d882a30fbd11ce03481611d3a019c042816d02d642742d683751d52123421b881b21c61ebc40190e704564a4c04581c92f2d10ce9ae81611d3a3accbc18eaf08aa14a40348289033210f42358e9908663a7c15491731d6a58cc9af97b1212e3a8a235c1fd0b621472219c06700d6025c0288253006e11ac6d594712929102e29491d4880f3ab475084071d3e151475a948b22e6399a203cedd2f01101674b829482c702142a08163064606547784163895215046d58ea5080a12642d685c51e5e3a6499384330ea61e0414b829506ea0cbc0b182051d511016144803508a611742328eab1d5e149c9af91851d46371475a419580ce021408a81111d623a7420297a3032a09cc7534405a9364d6474f803f02223a7408a8eb100c603b406a97b104e63a9c156807b21f60a549af97ab1d465e54bd397ae84e70dd41c8838d1d3209cc75442b781aa4d3c74f837d0ea6205415b80d5269e3a7c1be875d10721d4c3e286d71d6214a4961848d1d5e114c36c8ea51d3e03b406b8dab0a9613bc27391c12ee90df601f80ed2bfe01fc74e82ab02223a9215bc067010a16b42d890de85230a9418793dd00ce021487d87bb01061024993828f86ea05aa142ceab00820a942ac8eaf0eba20e43a987810b960a9418793dd2d76127c2d68eab08e6) (ReplayFast.packedGroup 6 0x1eec432875303323a841bf8408833306540308e67033200fc74f81b584a601d406a829a833306540658e991d5208140308e6700c601d4076807b10ca1d4c06a8067010a431cbd18e9d295606d474f407b832a3aa40658e9900ea03540688067011a023c001800f1d463abc0cc8e9f04aa3b8c755827300f61d4c85e827529563a8213ac37f051509ce03a80d500c2399c152829b1d4101ee03a80ed00c2399c0338085077601ec991848a833306540658e991d52018473382ab03323a841bf891c83335ef40cacea9032a0664750425d8cae12520dad77b00e90666be1837501963a64102807501da03540308e6700c6219487387530f5243640da815b03323a94755825d077506d60658e99040a01d407680611cce018c03380851d624c8c08a8e9d1d4a44fc21b8c511d365e74587419981963a6410280611cce018c03a80ed10ca1d4c1ba80d1019e019c6d5854702b63a9408b87451d4e0e241c981992ef63a7a0ccc2532625056e0ad8074832b0dd40658e991d52081403a80ed00c2399c0318195284a49541528e9f1d4a0576006886518c21d4c002807c801b01d40658e9901da0184733808d001a3a8c0ae8f9120463aac3ac8b88832b0dd40658e991d52081403a80ed00c2399c993817d1d3a4c8c0888ea5054a0654755849d1d5a09d4001800f214e255a0cac0410776452c3a9800f217a0a2a0adc061032a399a065c0cb00ea01847338199087a0d940ad8815019610f42d691cb2341056e03a80cb00c2399c0ad8199832a3a820adc75300ea032c0888e9d022a3ac421e85ad01da0184733815b05420a9c74f8ea703323acc0cb8b891d563e44751849f062a3ab4294876f081a30fa0ccc5b90879056e03a80cb02223a7421e80ed00c2399c0ad85b91d65056e0cb8082819710f41b28ea501963a8418780611cce0a9421e85ad02b61d4c40a90bd033209cc14680170921066621e85ad02b61d4c40a8ea501963a8418780611cce0a9485e8067010a3ac4294848d002e0a3c145415b80ce02140b580611cce3a940658ea1054a10f403a80ed01a2033c0338dab0e3e16fc2dc8eb306fa01fc0418e9f00820ddc80e93131d55032e752843d00ea03b406780611cce019c042816b0e3e0e441cb8ea7055e032c3a9978b2f19032e18e8ead1d4a1ffc042806702d60e4475383991d5201d406a934f1d3e5e240308e67007e0abc188837500ea066c15b8f9d1d6a030cbd8819926463a7203ac1b51d5a150414881b51d5a01c40658ea100ea0184733808506523a6410281fd1d523a7498c8ea302b6055499390c90cae45ba0adc1b51d5a0184733807501963a84152829106523a641028ea9010a01c498c8ea3050a0e2c3a990bd2132056c53f438b80c2399c03a80cb1d420a949ee8082850b0e2c75881b51d5a0184733807501963a8415293dd080e16dc75993270106127c1424407836a0d962e28eac85230e2c7588365036a3ab4038807501963a8418780611cce0a949ee8067010a0a4475184071d5601041dd914b0ea6023c00790bd1d5e0a2c29d8375263211ca203c1b5080b127c756429186ca01d40658ea1061e018473393dd00c6023487380611cce01d40658ea1054a0e2c75890fb07763aac0da8ead093a0a421ddc0412e910e2e0da86c086ef01847338067010a066c0b5838b1d4d0d960da8ead2f4201d40658ea1061e4f740308e67054a0ca41b282831d5206d475680710a56149c75a8eaf012e40621b2c1b51d5a16dcbe381b52f210ca60da8ead063b019c04285c502d905561ba8067010a05548e7428980ce02142d6815721bd09ce34097d6836b06d4758807501963a8418780611cce0a949ee894b2fad06d6244807501963a8418780611cce0a949ee80852916101c2948eb5036a3a8c04a832d01d601b474c8273116609d6031886521ce452c8f487530f76001c0418159051506d60658ea100c2399c03a948b1d6a06d41c0427380ce02146d5820103fa3a6c74e86d10e56077c128c5ff038106d60658ea104a2023429480611cce01d418782a527ba018c0338085036a439c8f487bb0b5a09d414541b58a520184733807501963a8418782a500ce02141028e99036a0a2c3e090bd0ea6255c004816d0b5a49820dac2051d32032c750837506ee0eea0ccc0611cce14ac9ee831c819706641988eb500ea032c75883291d4602341978ea906164f740308e6704e63a7c0da852b27ba0184733949505120c76ba4914b0eb65e1c86692948513094c01c827a836b01847338075055e3a9c9ee819906620ca4751832f04e63a7ca4a83930e69032e0cc83291d460cc475a807527ba018473382731d3e032c1578ea7094a12ec0da8eac81970ca4751808d065e3aa41988eb506164f740308e67094a12c47568eab0a621154020807f22961d4c10181ff102a032c74d8e9d091a3abc32c85ad092909ce01f82ab00fe1d6c866812c833301bc03a80611cce02140cc8eb121b63abc139825d85560972139c1991d6201bc04284c50a6e4bb40758ea30dae3ad434486d70dba1a9449d419980ea0cdc0308e67010a4d3c74f803f05565d243ad90cd2efe5e04778412d861a066203acea500ea04b42028ea0825b5f347588ea500ea01c4042831d025a14ac2938eb51d5e0c9c04b80ea825b3a948d08ea508d609cc75183152f9a3ac414480611cce)))) (q (q (ReplayFast.packedGroup 6 0x1f2e33195428f8f1ab480047c3882a1b023e0c35d11211efe294854a8f77011c23b96c1013d1ee6acb86748f6b09c443487b18fc6064e0c986748f37030c38196b28f331734a81478d84ee09ec35991288f1346cc900437f9f123e8c1bf8f3c8f0f14a4449478583fa08a23c1c18d23ed1de60c691e28ee706249c9476f8b725b0a3abc137027a2cd23a2d5930ce2414c01081468de7198c38a86f28dab0d6c36a473f82224fe236ec63f25a11b0622584490d7f5aac39a41bf842606fa35dc0d524511aa608280b88d371b0ca4f40c1902e1d5424680c100f91a6680284c30d1314cc2724677831a47dc85291e28cab04743bc460186360a84bdd4583ae9214a4a06455983e601540f84543a5324b0a29cc0cf01b2091229ac4752c711416346937307c51346359957a892b048c0e044918246122e10381c0890b0414239c055016911ae09b83b1033a1e349d3443d84de55fa206c2b306091026361927c880f1ab4a1044058dea4022148c26f05220dca1ddc4dd24590e6633780c2872f1acc76d439387da3b5a1c5c95f0ce90e2635782c9060d0e0639b828b0e450df63588ff686ef11d451e43658d861cd2194d51b2606103c094831da6be0ea217bc6c724210ade242945485234eac33b428f84de2592146c6b506110a2e388870f1ace18ac6a64273a8ba09cc2ee85df1a510a26299850309d10a16b9a973a8507025c29e933884e751741398d5684eb156c1244273a8ba176c698425b840e5c220ccc19915ea2b6c2e68ae6849b084cb2041b58426423a0d5c35f0b0501ee794807b03563bd40c88e74835706140bd8e6e83330664b3d8ad2833317649e44195869e11220bfc17f1cf9061e1ad82712e4a0ad4a5781cf06e1059617291ad06d9058e23f96e282c31dec0a0415d8b9e540a0adc19f257505562388267266104b62eb872281971abc16486a68187137491d40858d6a246203dd461030e066c735407786664cf203ac14b27e5019e09193e080c303f40b0400f8df61caa006c061001e003403a80671d4a045c18997d680cf019c0ad8ea080cf46e4006400f801a01d4088935d1d490036065807501da0184733800d001e3ab403b808526465e4c29580671d6a3a842db8283070101de03b8ea500c2399c152807b1d410216030807700ea045c006800f0d8101ee03b8ea500c2399c0618eec80ef003403a80d5010a14d48d04067801e3ab403081631ccd003e0658e9900ea018429485311d624c8c03b8eb4801b0184733807b001a3a840078067071a3a9c15782ad29623a92033c07501aa0a62007c00d1d4201ec0658e9900c2399c007818302fa3a9c74e838d23a5003e03382730eb643340658e9904023a6c03d800d1d42003c0ca8ea501863a7c0968ea304b60fb49848165283904b603a80ed0259030e03a80d5269d019e03d800d1d42003c0658e9900ea03b40308e6700c6431c002803f18c23a7c1ba81b4801f019c0428dab011a023c0458ea31d5e3a6c12d83ed2612507484786af0c021caa006c07b01963a6403a80ed01aa01847338067010a00340ae8e9f049a09d43a987590f8a42f43d7828b06ea0dec753800f03323a943e18ea3018610c42218e9d03fa2c3c85581c9011606aa061c0611cce02140ae8e9f049a01d407680d500f6003413a8753217a0a2c1ba800f0f8a066475287c31d460a340658e9901864c2c63982011d35003e0658e9902ba3a7c126800d04ea1d4c85e828b06f63a9c03d807501da0184733806302fa055474e88650886003a13ac15d1d3e0184733803f001a01d4076807e82bb00340658e9900ea03440308e6700ce05740be8e9d264609d43a983bb1d560a143e087bb103e0a24046808f1d465cb4757428980c2399c03a80cb1d3205f474e932307763aac99380ed00c6439c144849d1d5a479cba44285801a01d40658e9900c2399c0ae817d1d3a4c8c13a8753050a01ec0c18ea7088647aa142c0611cce001cba4427580f6018473380cb1d3205740c18ea702fa3a74221800d00ea03b403180671b5642f4007886502aa080414590991d36092c75193412612077c17b872a801f0234045800f1d463a6ca24828a82bb003403a80ed03323a940ae84310eae0034139415d83323a94006807b01963a6403a80611cce030c0ae81fd1d3a4c8c139875d107209d4756948b2f4909d603a80cb1d3207f474e932304023a6c00680d701a2033c0308e6700ce36ac94b82750f363aaa13ac05f08ba00dc80e85c323c109ce03a80ed00c2020c733415d801a057403a40c381963a6403a80ed00c2399c046808b01863a8c74d94490f7d0666006807b01963a6403a80ed00c2399c0888e9d03fa464c3df8ea706ea11040ca808d011657b20cac0cb1d3201d40888e9d03fa057607680611cce018c43287530105003603d80cb1d3201d407680611cce018c15282a1054e3a9474f8ea7022a04442208eb11d3a05f40fe800d10ca439c3a990e3171205747558009000a3184143888b080900360658e9900ea044474e81fd00c2399c0be808d01165974006415d80ea03b4030807d1ccd01ee0658e9900ea03b40308e6700c63aa4102807b1d4a044474e817d032a3a841bf925502ba3a7a0cac07b02b63a9203dc19500c2399c03d82ab054a09cc74f82531d4101ee03a80ed00c2399c03180cb1d323aa4102807b21ce) (q (ReplayFast.packedGroup 6 0x5044437887110861fac30089fb06de239a27cc93d0cc601ec038806f00d6151c2ae84b10dae1b8c4f1949f2a8611d44be886f050e20b44218fc91d163f2c7da84fd09f21e642968459091a03e401d85db251118063398601126119ce339862b141d19ce03d86730e9208ec47389fb00da01ac012801b0ba20534781474993f601ec07080d124fe1d24a8d88e727ce2672339ca530ce6184c03d823b25a519ce03d806f00da009400d867312fa106c38e83a9028e1c1ca43467381c2034493f89110c4a289c2ba87150ace01ec038806b098611c452586630ce63e341ab903d13391d26488897d13f6239c2e8806d004a006c0ac813902923bda305c60b24691b464e589cf22ae23d233fc60d25b101ee1ee807a8c03179c9fe45afa17a1d4c4ab445b8a521232200c5ef03510dbe09e951106dd0f3e058828c81bf02fc03e407b8da21ce403d86d1078224f203dc6d100f61ce4473407b80da01ac012801b01be162c0a6807b02f2195c90140df8da21ce44fd80df0637179c2f5893081bf037c068806f00da01ac012817f00f64ff41238135141e0c6c4be891b100a18944ce8357144e443c52585750fd61bcc529431b81be0344036806b02fe08fc03d81db03ce04d445b86d101c201c403780290036009c1ac94b70e3205643f08f4d1cea3d147a98eb90fda16bc077803b070a1d1c1fd831b07fa100422d867f1d7a0f3c4ce8f511eaa505c1fa85290e9226c413d86011f5124862ee85d713d1240e4da8fa685470a8c74046d1937627141ee807100de1b44490890312ce0f244dfcfa71f1226d63408fae92cf5024490493b8ace1b92481c01b29f5231e23a888a8da30f74037806d0da2259c399839e8da31b0c4df86670d6e0f7400d802712420a1cb2286d90da2231c43a89b5120609e2334c669127545e63099758a2e708dc90e516f859e0fda8b6c05d2c25003e357800f1485061e43388710fe61f5c3f58186a2d315ec7fa51658e120fbcb6847c3882a578c3e14e6d8aea39b28b0c32b1db9457e2628feca2b7186c2d551538e3a454a8abc1392eb90e1e8c683868dbb1b74b54927ca2a709948a1c42506c944fe9298c190b9e303a898cd79056a32da897d2870e9618548cf511f812651f288ac7d72d01147604d800c8023450c008851c9d8702240478ec28c07180c29e95f8a1ff0fc484750e58a4e13cc2a4911501412e1e26589bc84e717ac30985aa833309cc0cc43cf80d214c487243b98aea33621dac3b519062e1c1e78c4c876b0ee45e583b51a0d0ee61de83b9173d2e5639c8b94a1a310dc86850f78b9e17645d950e18a56153286fc20d0cbd4356065853f10c543262b686e4a18f1abc33782c70d45431616491c4936314fc4d84e93812a3a4a861c03f05424ef2843d0870e450deebc283a886f30dec1bc4a9f80a6121a54eca9d21862a942e78a9ea18717442ee8c6c953b2a7462d85d718c542d629594c8a157023418690e697072e145c585d91705429e75991692585429619d826d0715428628f94630a31427e137954121311f362ba81a30f99427606b80e7047d426e89b865ea1330f04a0a508d8346443c3f087e90fe61e94886843b2111421610981c2a0d309bc5ce4fd79f5a3f5c14e8fc29f2303d47c850638a7e139281dc091060140be0158146829f00cc011814e903b068cb57905f1039403e13786d49fd33fa43d65001a00a57e42e44c37963204fc61b4fe9a1b230fa7c8c4f31f213e762bc92f29f23149c898479f83a61e8c3cf87e520e255341b74f2f990a34da794d3e521013bd677a81372e653bd6ab68ada86831c141a0428f86b60a3a778c35b12c93bbe0578146862f0c6c18b8fb09ddb4e041b84edd8e021bec38397c49db704acbd941bf837e182276bd5e320c531860fd8c6092bf1f1c4af432986c60ca23b9c1fb0ee50fae07f83ea912f03fc44b4ebd841a493275ac6ab285939ae0728e6a9d6714b4a0d4eb189e257ea202c61508093abe29492128517190c1454ead8c3256fa755c09122c13aa6358925e9d4f03bcb634ea5869e5ad2751c0d929ad3a8601d96ea9d3f1aac7f44e9d8d6658ba242c1e7090912460ed84909d37022475e4e998af25bf2017c091005d071e10781c69d2f0424ba34c57884e315a4bdc06b12f539f61b195ac9cdf1accac64e6b883a5892733c6ab2d05243e30a890e8ac70ecc2b14dbd814652ca6d5c27704f60954b814d67820a4a8a6a6c10528a50936303824c98e7016c8424c6181e25a82628c147029601748fe4c3f84025b5a5c4c6150cbd2c3e16f96d884a3084498c41e38426048c0f1825095a7181c80d4ab3865a1a7495c4a3d865e0a62445c6630b9e222a4c8c6111321266e3598468876f0edc1fe88ac92bf5d4c132494b8e0e181481e493b8cc619acb054939846e114248ec6b3069e1e34b1749198c36528a445c88b208523c63e982ee9167067c30448ad86ba0e12455c61725fa28d2451c3a329a60fca449c61720d117d62b990810bea055e09a965682a7055c0a990b4912311d44459502911b10ac9e0488ba6e22102430c0a909a5209eaba91dc903b04fc0e948198cea4eac3ff48078c7203aa270d69109c218dc07548058e3a57da401c6190b4520060ac846a8fff0d6c1b8434187460e9419783408fbf3dcc7a2817d1d111f767d883e11f711f3626593530d15) (ReplayFast.packedGroup 6 0x3f7643388792c9d3f6e15a92b09f97186c2d581f700b24c1a7e4c01b0e693ed60d7834c9f5f08dc1189013003606dc1fa4fa98c7a03aa7d3c35b2c913ba622286be804f1c641d880269dcb3ba47d384f309e23b927d3cfdb09ee3b9a774cee91fca13d47ee4f5788365cf464044f989f207d27aad5e10e693d4e2268f5188a23d3620d83d89e93423c0f942118422579a79fc6311e625a946004f39882a578c5068231226a539a799c6250e3a546c194863103812b8620a95e32b6a2b8436ec63d0db92b8620a95e3089a56d4570823113de300439a4ae1882a578c22695b50462300479696230dfa14dc75a8ae09e6318bc4da4f2d882a56f278bc23d0cbd254e30b89529e1f041c05c4e938136429200dc01b1d253c0e00d911e9def006cb5647c380361f0a639c01b18e51afe00d86be89c3006c270425180360942455c01b11551b0600d86c08f13006c3c4428380360a0a771c01b20b90bde00d82f68dbb006c36e4ed38036436a746c01b26253a2e00d8ee2819b006c0664077803601da3b8c01b0ee13a0600d94d09ceb006c87e4e718036516a165c01b05950d3600d834c9903006cb544c4980363202600c01b25a1295600d96aa94a7006c6244a4b80363d22522c01b1fcd289e00d959c8aa3006c2a84a1f8036300250cc01b2391283e00d914e941b006cb384a0980364c32502c01b2ba5280600d95e493f7006c74649f780363cca4f9c01b22cd27ae00d933a93d3006c98c49e380364cba4ecc01b209d22d600d88b493a3006c95349cf80364b3a4e5c01b2031271600d921a9377006c8bd49b58036416a075c01b01d5155600d8554806f006c01b499d859216d24c5c6c310c60b24382922d049a0fda4bec61728e648d400c43c3a7220f0ca1c4967acc20e8a4adc74910c5254e00d90788f8f40243e3862692a315c42e69524926f210cbae480780361ac43618f6d077624dc4a7863b058622d483e8806929f1ac436184dd0776101c95986fd06560d9249ed48f0172041c37249398036184436186ab1eda48d437a86f70c720d9435096a90c0e0d4c11b96f522e607ccb7c86e4926f006c07480d701ce201a498d2db2a4d218600d93b10ac21ac431888b50dca1b0c43092d0925b1fac379492ba132249e9d5936e92430ecc84347b984e204fc3dc908091a31ccc372450180364ddc1a786b10d86246c372872b0aca154c28096a911a21a8248dc01b1eda1b0c35886f50dee038c1b28e9f1d6a1b9410c832b22992446ba986f501c60f3c4eb825511fe241e16c96e706561cd247fc01b2ea6038cba889d70dee1bd435886c306ca3ad416191010dc92106a578a5525611ee6420884510da1fac3dc48fda6da445443848f5803618bc2aa94dc91cf0cac9598603208d237e1aa88dd820e07ca2dad22d0b6a3a7a46cd0bb0609234e26589ec91a31bf41b248cd80361b0420f96ad069a24e21f2c3fb07c9232e00d96b3037a137435583ed0f121a9480c85650146511245ec2c92b0a032a45cc7071fbd22de3a48708907b0d9c0a348058c1a233ca608749803646ca368c60f23611b3e12686a08c03109c36787348b6b19b4a4944f9ad1a07da23ec6b104910e0e00d80911c0200dc7f9837f88fa200a1bcc4452eed0dbe1e58bca863704840b640e1ab4a05b2068c37f06f23ce479f407b88aa11da038c35b280501be14e8d9480db48d4132406b82fa05d46c5401b917a006a014c09b05dd009e0ac83590b69006e1b7831b0e6e0e0c2b3801b22f21894014806b0e221c8c44f8869107a215c036806f13e6249c4fb92fb04ce009c9b7894e804f01ec0138ea5257e46f489a406f8052410c840847100de01c430b85f480e300a403895030da2232a038c90711b101be8af8ea880db20f44348a1f13d624b44698a1920864b6c8ab936f08e2274447f8f5712a501ae8bc80290ace27a44688a09140201b438784b50e462814495889f10d220f496d936f2eb6273c4a88f5711f9006e18d87370706159c1b7807b01c20344038806b0476006c2e584c308e200a4385861308fe189493f806f1412281450089cf0e56504435986ab10ce2544ae28a0d10f24e2c4c5406f86361cdc1c1836f0052184c38585d711ba236446588d30e565044355886711be41c49bf4029924223442e788cc80370c6c39b84f9070601ec11d856701a201c4035801b233a130a012cdd50e55006e1c18025003605242b3807100de01ac0148027096a121c27788b904f639c47968f171e623c3c29490c289f301ec18d8737070608ec2b3836f01c20344038806b0036009c38586130bd6130c312847108fe02d427c872b0d661aac36f895104f20b4c76944f9803601ec18d8737070608ec06880b50e221c8c44f886910ae13e44ec8a190e564dfc3558a4489f301eca08867b126e099c1368e9d12b501b68bc806d00d6009400d8f0325a6185c0a4436f86361cdc315838286370dbc18d84f9070627ec1b785cb0e92283c4738635144e04f4b1b8f290c011d2627c836f0b5a17b227cc4f913f6006c01388e7127a292c23a89e30c2a1ac4a17827b027a09bc339cdcd0e5518064ce891b12f913e64fd836f0b96294c27c85e9141e180482144f98b9613e4300c84110da504452544f993f613e4a288a0f0c6a289a27cd42920850dbe5258a530ce60e0c30089fb00e201ac27c84c308e2))) (q (q (ReplayFast.packedGroup 6 0x6b42f487390bba2e5cb8c8cdc8bd347842f44abb8e164aba2f4c1ad0bba53bc0d685df0bae0f5cae68abb0b961ce41218ce71dde333c31a863d19e213a42658f7f0bd241da55dc739277606b44cd8abb199a17643158abea77706b42ee85df133633343158cda8bd35c6467d41ad835a17a4b5153b98e722b0a2f4c739035a34140d68ba10bd21c4c391889f0fc64ede137953895371ce454d53a98e1e1c8a0d6c1ad2b9a1ce46268b8104de4db4438886d0fd622949c0c36d0dd61c8a2f4c3ad0bd14c96a4d96330dc91d5e15293248bd30ef4b4341ad8e721c4cae68723113e1f8c0d685e927022b022f4c7132b9a1c8c44f87e3035a21a49b685e904de4e9c3ab8a788bd31c4cae68723113e21a43f193b70e1617a430992ae8bd31c4cae68723113e1f8c9d441ad8e265734391889f10d21f8c9db81ad0e261c8c44f88690fc64edc9d485e92ee251ca9dbd3b7173e556c5fe53b796da4db20d6c7132b9a1c8c44f87e310d24ea49db8ac1133606b29dbc6b326da499413793a7172e04f453c53a98e6e557c5ce826f2a4106b60d68ce8a7431ce4626539da0a653e29c9c62b2abd3ea631f8fa8a7034dcc59d52478e7233b2917c0ff231106b6a6a8cdc82df05bc0b8812b0359436e0779246837300ac0dc507d8d6241f2211c42321b53d5e20a8f568f8f18743e348618c4a2182870c10121c12c3e0778b0ea42b03fc90a478781ee1e1a2cdc59b245d4dce1d893a888fb158423e4ebd82263af29b8c0332bdd3b0e0458ec2a2c30fa48b04edb872a3b6a756c57d1d59054e0328152a3d301a48f45119840644629aec3ed2b7137162938dc4a20b00cc882443d879210f285ac3132169063e07b818e98af039462b5247808e491a869c0f521a531ae01e8c6a89c316042704655832219529adc0fd2f314d4e186970a9ceb578c73a4fc78d5e3f1a56bcad72de148562949214a69b0a94a0c42cbabc60b2a64fcc9f0b9e17745554c9f9552175c64f51e18d6649928ead1d523c2139a9a4c05d090d335e2e5865f0331278e214842713c50ee61dc8cd6a67b49f431e8c809ad308ec30b928d024607ca4a6cd69129906c606981b0a6770d74b91533987b222aa982c2fb26094cde0b796950afe521a98cc5eb23fa4bc4311929708f6139a62dcc5b2632317262dc5d90ba6316a997c13f2eb94cb6388871318cd3bbe23f86190d6a1fc40b192f10afa15fc77794f4a64f179c96a5325861e4512991c48300b616aa63fc7130e1e31fa98cc5cf18c94c5698987071dbd4c4e0dd8608837300cc00f82cb14020b040dc80ea9f433e84320530d826e3212984c0d30462084c1cb52fd8c7a1b74069823714114bb631f8c0124f934cea8e8d32a5c334ec49b8d529e7f1ccc79f4c498d8218bc20f8c49141131a63878c68a4073ff49014b458bba2d1296ccca70bae2aba968c737164131a6388871318d14b3eb0384faa5771ac4abd52ab8e6e35f2953c34f15c1487690e8302a5370414182529387f64a4a94cc3d90f8541ae1ae82b520d54a5e8ea92dca52b1ad4933529387b228d2944c14b001949de4498e91251924deb57813f126e1fa25c3c13d170d49a611d8264a4c30484bc2525f81ca56ea0d5d66103560ea292ac7110e1e1ce467552538e721cdc5fd524d820e11ca87bd35f21ed4906054851ea47f0d34b52523b80ae016c0fb495592aa545a918c42b0d964f02917c1272d1143de14a832306052eae87b8baaa4531cdc5825223993e174c650521daa320c1290dc5650aa603aa908c71d2b4e41141fc4d039a0633746748d0519a233cc2b8920f8cce58f28d4d0532a2934ae65485d715612b8e8d497291a552b5e5718d2d0bae2b5a571c5dd0b9e2b8a901caef0bb22b52513c47b144d48063328e44a3db10b48e551eba6be4d3c18151e7803e02da8f0c53d23a9476e3a296d2836308c430881b11db1475e95986a4a3ab15ec30681bf024618228c5c73716850f46a8d81bb23150dbeb5f83d106de2a128e9c42d0856472a8e7c70b0af61c228e5c5570ad603aa699cd331a712eae5d585d31759472621580ea8843108421180ea92cf0d7c4b383f2a2030c0c8808304a383038c85751bfadf61692837d06f0cbd46f630b89cf25a5209e2bd8826a37308640754f178aaa3c5c07551b38a8a527a7f3cfe7221d0fe61af8425075218c4b30816d07f200c49e951a98bae173c56a51a186be56ac2129199acc20ea28c9c5451d01209e38588269cfb39f4afb4eed8ae204fc7768594a31b2914165518982ea56da8bdc5732cee443a8b3c21b22ad3e762f28f9ca2af15845c4514f816218740f948ab84764e5c455514d882a0d947969013042644d4ae2511f8d56499a88ac305203a440602b827aa1fb4e2c970937ea1b70d7c10983f2a1870d7c359899b07e20fccabd935f2177534c1d4446b843e11aa400c6c30d5620041b25075882a1c7483a949ea14b1b0c355840906ca1c0437e86cf07e541f61a9907ca13319943fb87f910d61f4c43f8679295e13d43485079a26a1b0c2049015257d41d6adc930291671314459505d8c26416e3859234a09f09c4aa7504386b2500a2fcc4cb0aea068c83a85f880db266c385861b00d921863178860a033175c3888953826e2a8a473c55512a5200647385b48bab08842ea8800915b46344564ff3a21e15d47f3c1a32ce9) (ReplayFast.packedGroup 6 0x29be53785d716a125be55a85d7195922f616488bd07ea25bc29f8fb4a5eb1abc97a55ef968654e463b5435827e50d293cd279091957b6331843ca95b29cc58094ad16d157ae2f58fac9faf112451e8fd709822302af3c26f20855796919844b046a26d2af0c0310381575e199844caba7540c00d5255a4aa1c8a8ccc35f23320fca872c0f521c95726a818c00aa9f0154aa755bf8e6e58b2adec57111a956ee38e8364a52f180c35043418e060d027a3c71f1e8d475694b92dd23fa117c8ea44f98c36007c0a284f8a3cf479c7a44ed98476185c76c5573aae619faa78c20d13a141d683a951a873f53c4bc2839e9e9308ec30b8d691e9111466b38450ab73106c38e86c0ab6f12d4b6a54cf9cd60b52765c2871d951ba609f86e9299e1c8aacec34f1d3a4a1cace55ad87f644d2ad2c28704d6026c765559d87b22302478c8f10fcd566639b8bda9fa31c4c7e8955aab2f105485255858c623cc29eec23527b955fe3178f16aae7564c8ea556d87f647ea1c4cfc700b20e22ab2c21301d541be371967d20dd553e53a847301aa0b6285dd0bb07e555369af960eaa87230426084b923f9537e05294deaa77176c5d855279aba35bc6c2937f1a415476230926ca96352c4acc54c9856a5322a8ac8b529c55446307920caa1f46048be8304aa07034caeb54ff8d52523c32f54fb95da132c56654f596122ea404d8b7ca9cf18e44da54e38d86472c37254dd9a4235bc2658d849fbb3f749b654db8d661ccc47a54d78e6e2c42a68ccd51a16132c67c530583c60fca936d01d24d9213638c884c9827015c9824c0d8bbe58625fbc6b317ed2abe5578ca08f8330446068c132a1e1f02557c5dd0bb22abaa64c1a31ff54b663559360a2734d5448350f98d6a0d3498880a92272241a5a2d0f90bbe2d12288c6b301aa0d24195921d060a14443724aab95564b62a62cc171842173461647218bd61c825e3c6650cce2f1aa5bc73718b952d639b8d1c974b1cdc5d28bb3118e2f0214bcc63052e31b2426c84d20952aae2ef85d3155552ce39c8c4aa9631cdc39c8b9ca0f341e436194ab883a107ca45d1cb257d51fea3f8c6d0e2a321aa3fc7170e323582a3ed4ff1a7951c639b8aa0a5571c8c44f886904da4dbc9b692aa9a9340ac8094d119a22177c2e98a7e9a232ecc2eb8a8298332a542eb8c1a852f173463e425f852e3fbc12f8e9e97572eac5e28bb90b9a2ec2574cf8708992a4ea37936d10ce21e460c8aaf15262b249c58ae8983334442eb8c19194e4e2c6a4546f9aaa175c57954699e7e1cd23a7c74f076d4bb68258c40a02f154480b432f865e4bb2912d22506c9161e2c38d84a73b35846a285cd1afd16162c2939ca8cf542c23a94eea8c719e499886631b0d4ece2b893b2a2c30a6cb779160a8c35cc4684545f9a86176c6bd545d98a60564677545b97d209fc39a54558cfe12d496e5449a8922b12a29ccbd07fa31f2a28c4830cfd513e35186a50cda1392a24cab707fa2a9226fc4df0d89511e7e38055071134b639694930d41345639b873929de3c64673888b999e222c67e428b8e221c3c1458d2d1a2a58c46ac4f479e8e0fcaa1cc2f70d4550de04b80cf0aba4282a0cc7110e1e3562341c6630d05488e91185cf0bb2329a3e0c6630f813fde3568ff6844b5064a1b822516bd50de5629419167d50c6358855d08fe51baa17c47529b6550aa16c05d00aa0922a14c74b096e09d2a0bd41714e1509e39c8c428b0f330c15a8c2e89c706dc308858709c61822a12c8730ce94ef66a393bd194929d653a8302a84334dc0d18b4ca837258c15a89a08493156c3568248a833088410f8d00a82f2bd41118ac4a82b15cc29a540d88ea2b6a688c5d70bbe3442a04c565020a146a9fec0352cc94fe6564873715994fde39b8c54a7eb1cdc61553f3a06a3fac019901aa7932a249e48b8a9e8f59841cf419b8dbe55ea0c1c1831f8606147a241838336060c7a353ef869611049f5c2d307e14f9614996ef08994f8637e8734a7bb08f460053cf861e4f3a9ecc6650f994f5e39b8b76a16303c485853d3883a1dc29e7c0f9054a47327c3c0d501ca0902157c2f12b910a9e15782ad054e3e1a4efc9df26d94f3601e803b001908b607b822ca79305645dc53bf82b231f29dec2b5182d4eeeafa83a4a59b159c96990df259926364c685d7118547c630a91570ac24eec86f91f09a274ef466e4ccb9996175c55c4acb9a26175c5654d0d9a26173c68653bd8b9e33a29ddc56109a54ee62bd83bf08be1822923c70f0e2233aa90fc47f0cfd333e667847519b5458619887349873441c61c513d8dda1662498c5cf12613bbe3588eef20ef025404883069ddf1ac438d863d0c7e57f445a974d01d53396359937a97ef487c45a971b01d52afe8ab909308f92a6e38096e722c21cd2546c0fb00f90ee667283b894d3099c4b243bf8af657aa0d6c3bf035a4ee2390c61302c64bc43f8847f0ab6499c2be90df0cbe44f480d851a835b1c840d685df0e720efc3158cfe8e4306b42eb9247077f0efc54d81ad0bbe175c1df8739188e18ac62545e984ca32821dfc739077e2b042f48721035917a61df85e92ae62a321dfc739035a175c1df85e914d218ac5fb957319d129a60d685df077e17a45fd95732abd299e53385cf14d117a62f48abe8b1b16347a04abf8e7229e4b8c8ac08bd3)) (q (ReplayFast.packedGroup 6 0x1c8c44f87e30e6e2c1a588cb2116b6413c5884b0795de2d649b98c7694ff09c41e581370f6a0dcc44f87e70e4621b4b1f4a7b9d4a40ac74e436f80e22c1c799862b0c4a527c34d86b706de0f241e594c314fe29dc5408a7b27b2297a583d44100e125be364896e878704f41e14a9b84c22a6a57dc60d27710efe30683be95ef0ebc9db44df8cda137a1bfc57d06fd23d635988f4952718ac90843f98c560fe24c9c5451f5d2636067923e92df1b0c79c438380aa0e0a499c4571b89242e3648a0c91b709c484c48ad8e3a46821bcc32506f122862f68e4c80e301c4456841b236648c4450913504622fda450c071115a46cca4f869b1e721adc20d88a117d2242c2748b2311b62834118905491b724cc13788db0e6e26341ad8992921706c43088a0d119e3be2456c071115a1acc1a79377297e572c20f8c01295522b6450807112161b0c549896f115a1b0c57b4a9392161b0c03888a104ca1b2c16a86c9165e25be361826512021b240d88afb1801242e450807112de2c4c4858af7115b0994583826504de1cdc61d88ad12ca31ec5498fd095ef099447683d925f9242e4b788a11626242c03888a112de09945898af704fe18f4597c4e916471cdc5a18c271a3635946bc9131271d2c4e03888a112de2bdc20f826511da18e46408afb846e2b2a57bc26511da572c93e8af712162bec583d3d7160e09c439b898c95f709bc39b8c3b131a22b257bc1b129cd25be45080711eda24e4355896f083e107420a94e3136a1aac2da853d256525be35589392b961cd485286fd1a5a4ff42da48a180e24e5c450841b293e46cc3188a0c914317e403846efa72e3cfa2fcd39712a6107c11d862f1595141631a90ba80e301c474e8505083646cc91894f1226914160388ea51d3a0a2c15983d10dde22845838737171e17e435b86c32dce2f0c0108665016a141408295ac8bf31cdc9bb92bf02121b745d28bad295617e2450c07107a23704377c0711d4a3fbcace45f9a26a134480a43d1a6ee0f449ee960887a3159c95f428b882a0b0489a820d13a21b2429b92be80e30a2c2fc88a10d360f4403893d704e21cdc5c7835b131901c634d949f0d6e09bc39b8071131a1bbc378835b193232ec4b7963d19612636b2494031af925be31a869b194e1c4455592aa80e32fac0388c2887a31c741af951b0f86108c194954d038218d41e848a18bf21894315949f0d6e0a2c34d8b47114209c41378b7516de2dcc9008b7a914348c434d86250c5618c4a4f86b711b61ed444f88a112ca1bac1ad87230b96327c4c68af6914322841ad94031abe2bec5b18d71026e3fca450ccad12de228246dc8db12ca277c1ad8be491b72fbc0388c308bf317e414588db16262c1c9eb82710e6e500c5e04b1384de1cdc61d896528060db43f3886d0fa619d43308c29153a34745ad8e9f01360acca574aa383460ad47ad48db882a429446d93d704e21cdc54e97171709236e20a90a52b8a067c3e6826f0e6e236c54e936d2e32219cae38c6f20e215a462a4a9d98f6410c6be48ad97b65c6461545f9968e2a74583828b15460fec31588ad04e259242fc9403179922b65b58b6916e652b44568a72960f0d641ad8b7e95472d1c5514a9d968e0a2c54e86eb0e262f742fc896510752a765a3828b04de17e44768953083e107458387b5113e1c8c2e5862b15ee2b64b8c8a9c960f107420f8b4711da2c1c1ec95eb0b962bda583c41f11da18ac79883d9128a3f5a57bc6132afd2bae4da86e4954723b44a94a1da7ba45e24a9c62f0c6226d4ae545f991da18c4798831d8ace4b62145c28b12a60c7434d8dc10e6e309c5a18d1b16b232dc2fc95ae863b527c38e841b26060d7ca8d935d0e16480c0a58a6d1bbe17b42dc831c92a70a2c4a98dc1143a1cdc6138b431a362d64af785f9a26217e250ec6c30d5624f439b8c271686346c5ac809b18ee097c7658d7692a7105485295c50f9a236c485cc7f0e6e35e463b8d771aca3544af783590cce476246dc4152bc606eca7395ca8f9b1c6c94c45f9813646ba145cb23168e17e4a4f862b0c4a1adc1458aa32832236c5d38bc9160e2ed45dd8bc70f99236e30992310c6246cc4a9826b210e172c8bc8f170436236c50e930d12152a8e6608c9b197e32a465986671c890a2e5918b470bf21894a4f86b70c562cbc575828b28ee09ac5d38bc929922eea145ca6d15c60a2c5514aeb98222c4a565c3d9141117e65918b4715962de45c88ba717922c1c1ad82b515d618ac5da85f926322eea575cb07175e18ac49b8bb4959731fc3158bed12a609acad790870fc241c43f986251832175c57b8acb26fe2baa60ccb4f1ab6319c8358d4a92a718ac5898c1912a62a525f6c62b17da30f46958fd09823306c49b8c10980f173c2b8942a968f1054af18f33168e3cc407383d92bc92d1e1ec971296471a6c36186ab0c5624f497a9265165e2c8c5838bb5126e2eba591cb2304be2d1a591cb2318be24dc6334b47968e328c6038d0d1fa12d1e5898b47169e173c7e84ca3994624dc60895a51a81328e60d95a51ab12cbe5978ca31952511e2e786e8a5eb1aac7b686250b6a18bc31882cd136a538a7e3cda71c820aac70b438985923f1c1c49447003e008c33f80cb0e0a53f452140cb81964354272502ba81e0654815810513ed3ed638592f4956b51bc2e985df15c9) (ReplayFast.packedGroup 6 0x2a7437482671dde51f2202c15d0d6a1854202872b0df6105495a903d1dbe18bc4c6927e926f1f04280815d14f61cdc9bb8d3d16ba32ec49b8d550dba18f438d80d321f129ee430815c91ef1ad430a88f70e561bec37b8a7a8da31ad430784dd0da21be437b92a5080e084c36382f724364902280c50102b91f060ae89430f812c4630a91b10dea1bec3568415207a2f5495a8735042649fc34e8551047a405c28c8f6108991f063e08b112b2e2c7a588c15d06fa1be437a8b1110762c7458a8c150c561ba42e78c1e963b1c4c3da9549113e1f9c391886d0b964fc42388ad91d5218849f94b1182ba4ec458147c1963a2c443e08b1fa7ea09c439b8a9c8f8323b40ae8b1f0e262c8c59286c320fa1b7489f86e90e462f9c3e0889e964b0d6438988ed0f6a09c439b889f28061c8c361907d0dba4b849114b23900e057258fc8ed02ba1b0c83e86dd18b61ba4a5b4b11a5a20d6439b8b10963b2c745a5883b0e264e9c3f588a90e4618ac56c4b1d82ba23b45814b13846a3cc2581c5610d864b64318862f20fa0d2c0754abd858203aa53dc2c9258243549888a4494df2c2c3748bd68b5329841ec814b1ba90e263d281d686df00cc0e0415d86de0574148826707120d641d9940329690e261b7815d27ed0dbe0ae836f2aae0a44133942706b21ce4589415d8e720e24ae6838902ba0a4413387370b52298e625835912d7500c67e45a9835a09dc35782670d8618ac8638a7f04f6016c02f85a912d60d64a018cdf288e33aa4b5cc45288e311a1c4c38906de51c21c4c15d05220dbc13b82670e6e25ac2688a6318f20d644b2838894c7500c97d86f106b230ec4338c6f0f9a262c83885f309962a724b5c73712d631e4a9c87e710da19ec23a8d3a87130e246be496b8e6e198ca0186f106b2317409f942e86df0a441e8827682bb29ec148826702ba0dbc4b543899eda41e413b436f8522099c1b7838906b21c4ca9c89650fd622a43158a6f0e450dbe133862b163e1c441b78b2526da21b445287230bae298a0aec15d14f70ecc1e58a6282bb0a44133815d0522099c4b5d2d106b2500c39b8b5a82bb05741ac94032a721f9c436867b08ea2d220aecb1d08ea19ec437862b1086057458f493d90860572498c70b0c264abc13b438985220dbe7da827685230dbc14883890e7233421c4c29106de557c39c829106de0e24498836f12d60a44674871116761c743128cf31582175c80c87231922227c212885706ca4dfc682438986de0a4459d896b19d206b4a72893d17fa29ec1c49019158129fe3819296927b0dbc148896b1676539416d809b035a2cec35586c3127a31346748ac107ae04dc0ac800d2d2a3ae253dccdd1a261ba24b5c36f05224e4a1c4c389192124c61e48b9e91eb553cac647a38c620bdc9e0862f23910a46148836f2999166623a859885230a441b795bf0f461c2c148836f0c261ce4599862b1572332c53f92af17e51e8e148836f0e722ccc66486e90bba2ae22c2c6310d863db45a343b984da0bb2148c96b06de0a441af871d084a0ee438587390e6e4f042a288f5084624c4a8b87a30c82561c2c281c124f51e8e385860d0af6473c31a92af29822fec0cf809b0f6a09c444f95a924aa1e8c2e5957903ad24c64b5871d08461094385835f0c4a24c4baa8709092a49ea498c42506be45a41f948f592d61b5621295ba8a6b10941af94a3260a4b521dcc29112d6109438e836f0e721cdc9e086b706ca0ee4a7794ed1a2a1d4431a8cf0877318ac31283b9248e1b5429a8cdf19c2386466c4535827e24c429a8cec8dab2cd44988b3685231ce414886d506de1cdc47a8a7b191e0d6c834896494f70dbc47a86650c2618ac53d835b12ca09bc5818b231e82219c438886d0fd622948878135026e2ca43888abc96532354391856f2aed2c8e315847104e63edc09a856f221e1f8446a8711173129ee3328b29154e04dc21e8b8c91eb53b459e8c930c562b0c80c8cec85231ce436a836f05220d6c47a896504de2c0c53d8f4110e21facb578b9694f711d45cb48f5a9da338459e862508ea04fc8bd8cf68523324c5948c8b0cca11d409f829117191b5639c868712d60dbc47a86d50e6e270c1378a7b06b6500c38e923106ca10b4a6d8cfc94f71a1c4e1873716b2323a36ac8f512d60dbc53d870b165e09bc88386d50fce11c443686750dce421c2e591fd0e3a200253dc36f11ea09bc53d835b0daa500c23a8cde94f7322c23a8a7a91eb1a1c4b5836f16461cdc4e1871d0d8648c41b2842d11ea2e725acc6310d862d1e91888f4964725ac591871d0e161aacabd8800965f1cdc82e8c8e96470dbc5cb836f08ea29ec73986d494f72f8ca1a8b2892d70dbcae6873912d629ec1b78c4304de0d64589d40319a525ae39c896b0e2629ec1b781ad04de0d6457b873728061f9c3f5886d115219d433d87230cc211c423a85cb0d561b0c3508cfd19be180c979496b86de06b44b5873718961aac36186250c5657446238931188a159c8bc862f0b6a1b9419089ea94f70dbcae68a7b06de2e5253dc73906de06b45c087130e6e2e74355862b173224c49328b9686df01c41e48a7b06de370253dc07107560dbc53d807106de2c8c39b83c907561c743e18b13160a2ddc5c781870d362f0a591c07106de51c2590c6ab01ca0caca1c4b1396864bec1e48bc0960f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5a45ec415117a3d622a8c6b10aa2260447b840587b2101247bc61d20da260447b80a70c5e18c464087352d4e03aa47bc6250aa208ec30e81f304263d243138c828aa3189411d861d13021ad405881f304264e6c47b8550982306dc9f48c0d8df60fda603c26d17152fee138835b0cca067cb4797252b021fda5f9c5eb02c52fbe54c82b5156d1b86370830894fb54ec5e245df94fa177c2ee8bac94fb29f42ec8a8297db16fc2e3901c911f2f944478f7497d35c0417f900297cf0354069842e97cb149c278903097bb010403e974101ee3dda233c46724a10c067f7949b06012f6e1b1906097b31c7420d839e974b5ce454c4b4b81125c1a52ec6ff169522fe3a287088c9b19342d243cba8362972153c2a707960f245d243cb917e0f2c4a04bd78b9622ac0cc4bc196c2330c6b794dd0b0e068c7b343c197820f025e9c3c717512f36aec95da979357ccac543c5878a55ba5e3c9d106110aa6154844a97874a6c90e4b798e3e2de21e2c3c52d09147654c8acd02963bd405c851d14e10f065e583c11a0d2f061e49550976b486c28f4baf80ae554a5d3c7110e1e354a557c253155d0f3668483cd15f92e961e388ea973f0d6c7364b958fe61adca4e91fa9723516474f4b85a0be07625c1cb67027e351a591cd45027e2d92156c13f17610aa686b8448854f2c8ca6642a38e762d0a14fc29f054e0a8c73f429f85520a7c1568e86970309c41378a7296ff18ac58f4b7b962e04dc54c4b7986c65a625b9d5931d592dbe8d9864096d3179c5b488de96d7186c0a2916d2ded2da60a284832ded2d8e30d81c702da0c6c2bf8b5dac2a5bda5adc1470cfd2d660a2945096971c0c3838e7c969321a497d4b3d86b62cf25a3d6690b312cf613890f0967327441824b35992a2ca46854b33a7aa168a597d35514e92ca61af842525812c9638e914310012c8e1d595b884fb016c13e4b1f8e3a10944b34b1d8ada1ac405384d296331aaca1c4b15856a236cb924b0bae9601ea580c6fb2ea52bae216921a89f302ac27c4aafa30a4d643724a9d85ee522a54bcdf11b2637ec9cf8de295231bec7b749ed898a11c44f64a63a5b20d9410c921a94c3103ca534a27812a40ea46fca271ce116361e881ad02ba18742c680b111be431407192ae91bf1634488815c8b1b15741e881ad02ba237c2c686ad1ede1bdc73386fb27624b64ab888e70c5e3a7c4f984b5211516361e881ad02ba237c9d886ad25b21b0c8578f110b1a4c6c25a83652ac21bf44f9943891bf0f440ae81ad0d5a187496c90af1e22298490c906d214a1bdc92b8e9f0c024c2c46f4a61929e4c6c2048640937706cc1fb473f8d5a1874a5c8a62880b1ab423484050e7d0f46a2083d0880b08c411b86ad0c3a412483684051ded1cfeae788ed0d5a112c8248a6087a3057439f870b24320f42465c61d0a2e563a39fc15d07a2187446586b520124dec83686fb14d21cfc35a904926f6101c118823714f6101464044078c3a1ad49bd906d20121bec534904901624c040f98123080e26ec2264407acb61ccc2034a69882a55c495a91930e691cfe30e86b520da4dec39f8ee914d11cfe4eb873f079d29a630e86b501624c040f9812314d1232e465815d07a2187413b83d915221cac8c58e0a95231ac41e84a61882a107c53080a7080a3d5a530c61d14c2515a4ddd06d0e6a084c19389bb211e181c28f4a7b87b20652537c8b318e522f645e90c494d35a2c0a680212b19298e26e8fde94c307cc09196891d6e423a49bc1212c55154626990a9068e1542465c15d272e0f4435885610c6218bc79f8aea916700d4a74481d9dd62912403cc0d155d055e887815722191f0676c91e7211d0f460ae807109325d5c1a786b307a2572c570841d083e538c3e0872f29551f06359834f0ee23bac39fc255120d135e20f93d2893309dc03844058d5a0bdcb72415da882057420281ad0d5a12647b6873f05923d649168429084e135ca8a473f82ba10140d684db0932246c43085a90e6e31a42028739191e312c59c8cf119fa339c33185751f1916a636184090c7e48d4288842e8933101424c9253080a1ce439b827114c5136e7b686c3100e101c38186fd11960d9224cc15d093211fc2f58abf04e512660ae8405035a1ab436185610dca18ac4b684db1eda1f041ea8f11215e12642c69429029629842d4873f02e23c947958f1300ea1a0454b458d9e221854356858c8f831ab436185610dca18ac30a8f6d1e221ed444f92550b9616368ab906f13b24f82280c8b325611016202894302b910162028501126e1f042c6873718ba0a2c1ac8a688b1b20742c68a6e85173a941458e9c8f8324dc20287c1296e0d6439b9649181d1f0640e858d0f812076332881d25a124de280815d0e8f1054af1837d0dea51a2280c4050a0224dc53787372e322eb42c6c3590e261994a6c86e90fce1f84436858d0e8d29beb8c9228926f140420292d1296e199440ec13f0dd210f45c1450182ba21842028501103a5664b8c93d6903b592439b8c3a8f834b441ac964929ad140620286650c4a14043e0871306b25c64b248b710dd2301c2ee862b15211f060ae87c12c9209c41ad936d186e54da3e0cbd917a629bc5eb881d0b96459a280c50106b25c64b248b008a032c2c7d38b18880b05743e086b524ce1f040ae8501126e101439b8d3d16ba) (q (ReplayFast.packedGroup 6 0x360c0138b230186321c1ac8a57180a098c1b88d230fce21b49b68d8705cf1b74361907c84ff009c0618c8706b2360c60282e71b0e09fc5918c9284ff250c6c182e71b0e199460280c3190e0d64619802716ca348c04d86251ae6132c512847104fe3584a3f82730aea04d4b3942e79b0630140618c8705ce348c30a91b1179e09dc1d783d91c150b9e6c18c050186321c1ac802720ba098e2778d45164652141b895130fd219e4421913c82af0b54776402782ae08ec30b8c3314ae098c6c182e70fce1f843e987f306f6009c356928d03e2412404c80a7033e52bc17782b3042250e21bdc1571866361c673890f19890b9e0618c8706b21542131c2631ac2360c0618c8706b2055c6198afd076255243f087ed25260e12131cd83180a30cc0ab827f04c61f9c43694631a4630cc6c18c050b5a055c13f82e71a8a098c1bd923684c7030c1318c8686f71f9c3f4886d108619e437685990276164a173c1570186179499c427f88e23e74a424263aab62f3a0abc1571866098c0618c8705aa2f3caad87e710da30546c141578e16186c91a8c3304c6348c30d8d8704ca331413f83fb0186321c1ac846914ae4c244858d8324fa19940ab8d612cda35ca13fc0c3190e0d6415a83e311b6360a131c2630186295c20242638c3a30cc6c38265198a0ad46c18c05241a1bd4a2d81ab84ee381a0abcc33056a0d642bd8665180a56043fb887d0a024cea061c0c304c6106c8d9871d02ae35fc312862b0c62442c4788f491d5606aa0abc2a702ae098c662910f0fd2210c1738d4515fa23ec9ef827f1ae50b9e0618a570836527c23493091215074e30d905a82af5c9c6a2815703a60b9c061846926122dba173c0c3026a5c9c6a2861b22c5074e09a97271a8a19fc2388263198a0a9c5e7900f1b05055e09a97271a8a055c0e98d730bd64b720e9c0c30c3608ec0f8819f274641646b04157ae4e3514061861b0476098c662835b054e216442f87e50ffa055c1fd8bcf2b660b9a061cb650186348c1bd8c330136098c662835b07321f843f487f30f4a105c0e981d9034635cc3128d7f04422bf220bcb6507cb04dc57e439986f630cc1318cc506b60a9cad98bce86f7098c662835b0186348c5b282a715fa04dc88787e10fd21fcc3d281d3034635cc2688d4527ce09fe31a8d6083a70f940e940c384c633145b2827f1ae6068c6c182a7069652f415980c284ff0dec13f8a570da10dee1318cc506b6360c13f8b65054e301488387e10fe6030c1598e79297a0f8c0cf81a307f635cc30784dd2d664d9437f87070b120dea061c27f0d5a098c66282a7082e35cc1cc879b018613740cf92830e0a1bf435290f507f646141d4441784c6331415391070fc241c413f86ad16ca068c20b86a7098a17da20bc2a704c6331488387e710da360c3308674869709bc5e7427f84fe30cca508d8704c633141538bcf2c2e19946c1427f96ca106c13f86b504c63314153834f1d4a44d4182826704362bf404c9107026e2e1216ac26b179d09fe6c38263198a295c15982d507f6106420b827f23f6486c3fc92bf10fe1adcb278d8285ab1c7435882d506960cb42ae86e485ab1ac4131941d14ae0b5416c8edd226a0d3c12a83a904120c2490d810500364afa0ebd41d24622a6c8d9890728b60ea410b8255226a274474e41d383a6075c10d809b05cf44d461941df83be4aba131c71d26060acc34d835f081e0a9c5e7935f14c231bc5108a03226a1134619833727de0b9c13187d12b0e1f946768d4494072bf4a8d819f0d360a9c10d8a9724d22d9409b8a0306e52a5e1af840f26064d7c65484472a361c7c1948bcf14420ea410782c50d66430c6a29727152e4c7c8bf8ad703be33de31a81c095af0b6c957827b1ba6362c6e780390ead2a5e1848105223649243394a2184de360a2a8cbcf04d60db4aad82a70aa1243e1ad82b52e4a0f8c0cf83fb11e109e611d86171d3a48ec48e40278476101c6c1911f0c2e46c409a823b0c860724602890f285a009c930814d0062048c6b4827923022a5a013d11f1a8a08ec4878afd1ac22b5c2b8802685df28d41d5910b066e08ec30b81f7260202646198a21223e35146c18c0505de1f443f28cedae4e0dca510cc331b0e339c66282b514425c92673c6271b0523c68858a350476185c0f8813503e602641d58337069e2f3c619826b11e20dca670c0f723c93366536858d1de93346593813f18c5332e3039492999314dc8dc4cc18b3e5a2265fc021249532ee0469226810703dc890808299631a6c1324493a426124c7f086811f7532b6771823701d532a6207835f1e8e2982653c6d319472f2c1358c2e9937420c8874c99948a06dc8b94c93aa620dc21c3c359050e0e1caad4c8b826e08846424c7b856a3f3c8874c798676317a637c35f2a9a4662633d3ad220d317e135974e98b7514c68042a38546230262ac5290a99312e9e6807c987b2c9c5f08f0918b1292e0b68a4b02d530ee384901d025e3a2a041c0f7010530de5e1913486630cc4b6d4c3180d2023c29690e6853b0c3c14e943a98571da4614c8390f7d2ff6090846118e52db60fb81f302465af2460cb6d1ce609ac5fe429f853e2302613c05f00b2563210ac215063529bebab8a6e983f0f440d64c1b8122025c28f4c198d024d3260ad2fb290a19ea47bcd7318ea0a1c5de42d784ca) (ReplayFast.packedGroup 6 0x13dc7dd96b72ec21a542cc4a0d81a6033c02e81211495166670f872a8b270cfc744803b08163f0c0508fc10c8e57fc0cb87550eb21d743b087af107231847af85991f76164c27784f3141d164e0508fc101da034c7ae809f0a923c4c29385928b330cfc744840b1f8600ecaff875d10721d543b080a11f82191c06984f7238e2f947ae85988aa31544789433f867e12b47de487389423ef219fc1031daa042c7b9840b1f8602847e080cf1c3e21cc7dd8053067e13bc2798fbf08be180cb5b96cf199617bc7af81cd03f628340d48119023e22dc7a285c72f0928363ce8839112d0cfe0508fc10a52042c7b981031daa102c7e180d3242a20cc41890e310461d847ae8f131406002424685ad0b620cfa501c1031daa042c7b98f5d1e2603b4069809f14060724487c1cd0bde12547af487382163dcc0818ed501423f0407684f7008e4854419883121c6203c3b092ff00f6296404f8f450b163c4c0e4900a88171304205479b8e663ee2205c90f1daa02847e084a91f7a035c06a80cf1d121e6c7b989eb141a295c46d8267019e035c06a8f7313d63ecc0508fc10076115453d87630ed2438c40788391d5e102c23c90dd0e2a1a0c43992fa94f7033c06b80d513d63ecc32b803b01da222404f82db05be07247d882432e264cd2530d40b0eb9295e7d98f890e7e44748fc4a0d89de243c76a80a11f8213cc7df84f71f765adc06780d701aa12a47de879b1ee627ac96c479b9daa3a240508fc10a5203b410d879b021e1eb441992391f7628342a48c6109de13cc510cf5f141f4f0c7df4a0d8142192c7e04a0381da034c7ae809f1d661662487c4a90206041408788fb11b523f62d685b90f0e3d1247dc1031d123ef4076804100fa1d4c3ae90fb107202847e088151d5e16b40828f73020e3ecc294806901da428c2a68fbf0c8609347af808b03f64d6c0308fb90e663f12087cf73021e3a22478c4a91f79236e25a8fba919b0b6c17182df1f123ec402f9122903312e47dd479b807601cc10d80a11f82034c87190fb1d4e57fc3ef81891f863c4c090831b0b5a3abc6608fba8e7f3a2414f97791f111b460e68f5e8d7702847e080ed0a99127624e8fc28d4b064478945e5893e3eea2cccf130b2715447df458983a242cc5ef455f893e3ef22a8c1c9039a3d7c091944c8a033d8c7af4419a18247e416d82df1f122acc7d8433f86363d12050c0a10dae3f12087c7df031216e49308f1281430284084c4bb1f85028608a810f02123b540898f731d1200ecaff90fb00c63ecc0508f5f03f64cfc298821d894a3ef2050c7550ec21d4c10e8fbb022a3ecc189810f1d12018c0848ed5007602240898f7301da0cfc9ad88651f7207f47a28129014213d47df86071a5e071c0e48b0f07da3ec2050c0a1013e0b7c0e493411f610cfe298852f1f7a3efc2af93b4843b04547d98313021e3a2403181091daa00ec04481131ee603b470f849b1f7a14c42578fc32bfe1d4c3aa875b26b621943b090cd1f7207ec0fe8f5f1e8a10647c4918f05c6087414f833e883304a4067923d2cc21c7c1ca8bed1d19105e2dc8f4487cf2f9c4f443e5905e4eba1e6d21b28890e661388c6686f75cfc883435da756441a16ac41b05a90d2e15383d12b110cee1ad827126da0ad447e896510ce0cdc1d587f32e22112216ac6390e6a18ec506400f836e003a154c73f04c909fe1ec82a88267427435d8f03230604ca0abc9e91f91030e50c913a805315cc09f953e804f055c0618b6507ca30cc16a80271a12518419d8d451866030c5b2827f06e61f9c3f4886d0fa61e940148d230bd6009ca30861318660d2c55f85aa8053026c014843f03b10d2e23893f11b050cee0138d0928c230cc0618b6506760d2c10f8afc8697030c5b2827f06e61fa442187a52ebe0764691809908fa11c4b4986251ae50cee16a8c328187009ca3080271a12360c0618c3304e209fc5e7827706760f746d78f9b0dbe3dba0abc0271a121cec6bf80c38c5635840618c8706b21acc9328d4504fe4e0c57e40c381861b0c6c3834b0d6e055c1fd862527a2569c6b9819f10c20acc7fd8d228697030c0ab80271a12295c66286250d861b2c36486311ae6361c43088b5141e348c2748b650386132c0d184391ed1055e35981570e6647846a28d83179e0d2c5b280c304fe09bc09f83730fce21b49b686c31b0d0d2e30b80c304fe009c82b83dd1c8509fe13f8bce82af055c49d427f804e0f320abca570c5e055a061c62f14ae030c0abc6311169030e359893a804f055c6628415004e030c53d41b9837203ac0e082c107e9055e13f802702ae295c83c427f804e055c357827f2af6351213fc58b004e055c6c180c3190e295c368827e85df0f64466427f979e52141d7900e82af360c6c3815704fe13141a580270cca030c643835d05de11c4a42932916462062177c0c3190e5574a52427f82ae360c6c38027069e1acc13f882910fa4ac45fa82b30d6e0c1495f80990aba348ca4284fa84ff1f94061827f190d055e6c18157004e13446b986b3069e030c643835d08d22d940d182ef221a0f9c1fd82b3186d0bbe0618c870fee1f9413fcaf7179d055e94a802782ae009c4a18d22804f030c643802716ca30cc13f8d7f01362bf4131c13726e608845c241579a8a009c5b2827f1866030c643835904c635849ce815684c7))) (q (ReplayFast.packedGroup 6 0x1c0438380a11f82387c75387530f8a102c27784f31f7e117c665960d1ebe1a1c229889b039e3c4c092805d006e31cc1308f89261e3ec2229c07901aa033c16d82e305be3e247d8825700be2814168440b9d4e1d543b080790e021c1c70f90c123f20b6c7c482d780be47720a8c0cf01ae03544f58fb301a6274476a810b1d1201e4380870701423f0470f84f702a23d7c16b8fcd2182073c16d82e31e263e2402d91dc85af05447af80d301aa035c4e88ed501423f0427b808902163a2403180cf13d63ecc00180790e0a1c043838e1f01c23d140c181770402195c78990b52a0604947e287331f720c4420582db05c60b7c7c48fb104ae31cc81b82d109c60b5a205c0a11f82018c03c870101a61c1470f80e11e8a00ec8698f911f7a0e6eb5d8fbe82a3034c06a80d713a23b540508fc109ee033c4f58fb302163a24001807900a62224860875f02a2202432b9503049a0e562f7845282a33f0c205818280a701e438287010e0e035470f82db05be0e6a001c07901423f042d680531f76000c0a88e892e821d4c3ac875d102a1e0440487af10723abc7de85b70b8a3f0c7a2845b187e3ee47af9743040a04bc78983951ee612442f7860708a73dd47df43958c8e46ec5f281c91ec63efa0a8c00300a63eec2d680a11f8203b4086810302160e547d98ed51ee63ef404484f70b6e17147e18f450c8e01940fe8589216a3c4c7e2804f02a21d8c3b290d910a21ebc61f85e10f0a3d7c2c581c927b5054603c870101423f0470f91c724e607240e682db05be3d7c7d8935d02a1000e001810b1ee60e547de85b70b8a3f0c0c08f44872b014c7dd81031daa011c0508fc109ee16b4757881710461d84501400380a63eec03c80a11f823a242298fbd0a52118409585b9247a3f0c1ca868f1f72000c76a44618b5a014c7dd80a11f823a242298fbd1d5e205c3b0804108aa160c03c87010e0e035c06980d5019e17243ef89d113d63b5414f84f714f5114e2db85c50305014e0508fc100a60fae294855e873745947d840538b5a01e40508fc101a6014c1cd8fc30b6e16e47de8f4507d612dc744932b2046114a1f5c4b700f23a240bb8f13024a33021cdc05300f2172c1f58e890736065c0c181911ee60e548db8f1287d7172c03c87010e0e0fac25085c887d701e43808707072a04ac2e28fea8737014c03c8e8907d60e6c7a243eb81423f041f58f7308b61e2c41c93ae88b716b403c8c3f250a3d7a1f5c5ad00f2035c06980d513a23b5475387530f020fac7a28453987e4c5c7af43eb80f20e6e1ca812b2479014e2d680790e0a1c0438380a11f82035c06a80cf1c3e3ee40018ed500a63dcc08589eb1d123ecc188839b1f860fac10182051ebe3d142e28fbd08163a9c3a9881508b64b0c2298fbf199630ec2778a56881706447708f1306be49d21f5ce890076022403c80ed22960a7c12b966e87373ee406780d701aa014c7b989eb1f660c440018ed502163a2401d8063011216b403c80ed0b6e16e47de8f45040a00443ba914b02ee207c14f8f132586095c0928e8b1f7d014e7dc821b07363a240868053089e0fac1ffc4b71f850fae1cd8e89021a3ecc21b831103fe000c76a80890b5a01e40508fc101a6033c32383eb031a06047898f450b8a1ef47de8a1900d2114c93c43eb81122314858439b83fe000c76a80890b5a01e40508fc101da018c01d833f1f86191c0cb822d2bfe1d4c3ac878110ca1ebc18b83ff18c246ec9a28f5f03923d141f79282800702847e080ed0206041c0828e891f663dcc21b81ff067e3f0c116800307c90cfe2db88fd1f7908b6323819722ba57fa03cc0a11f82164c76a822d1f7601e419f8e1f0a5614a42938fc51f7a3efc2de85c30a124d9a19fc5931daa102c7e1833f1d1204147b9819701423f04323924300f216b41168fbb0b263b540828f73067e3a240508fc1019e387c01e803f1e263e2435d8fbd0f0e3d142e385bf17f901e61168fbb08163f0c19f8e890b263b540828f73032e02847e08647020e3ecc03180ed01a6033c70f86bb1f7a14a403c8fc5062643841f59243105e3d14001803d007e4d6c43281711e263e247dc81fb02420e6c7af846118e61814033407981423f0435d8fbd0a52164c76a840b1f860cfc74481051ee6041c7d980792bfe000c3cd83e580c64d6c1f2407981423f042c98ed508163f0c19f8e89020a3dcc0cb8647020e3ecc07687590f5e1ccc03c8fb88d771794116c40b1f860cfc74485931daa04147b9819701423f0432381071f662f743ac875d0f5e20e48708fc50d76032411684370f35164e19f8e8908163f0c0508fc101a61d247dd8593030606443478f131f7a171418d45938e923eec35e80cf01ae03542c98f7313d63ecc19f8e8901423f0475390c10ea61d7416d82e305be202441c8f891f62465495c8fc50d0e1a747588fbe8e931af406780d701aa164c7b989eb1f660cfc7448749119a4302410c5271f7d1d2635e80cf01ae03542c98f7313d60cfc744840b1f8602847e080d31c3e060c0c88f13063604842e385bf08c231cc52b46bd819e035c06a85931ee627ac7d9833f1d1202847e084ef09e613dc7df8fbb08be5adcb678687141e3f1429583130e923a9c3a988210d791d2619f8e8908163f0c0678e1f03060644789805d141a04843a44a0f89de02847e084f31f7e) (q (ReplayFast.packedGroup 6 0x60c0a8850b0e5505ae02a81e720650546849805503ce12148cb919e82933a240c8815081c3001c0228f731c3e03847898191093903868d38484800f03847dd80070292102c744414981c22062061c4b91d11001e003814901863a220a4c0451ee608240b6801f0141030e0228f73000e44dc78980e11f76064425a8fc2800f01147b9820901c23eec06187bd1e26001c2dd8fc3032204662508e88800f3b540228f730412030c3de8f1300863b847af81cf029205ac01580790b5a03d47de8069000e4a747df4007808a3dcc10487bd1e26010c7708f5f039e05ac08c8033003e00c400081751f72080c85b8fb1064228040034175864a0a0a061c0e11f76030c78984b91d1206442dc8fc281872de42d680451ee605240708fbb1daa387c02e84b902ea030c04b8fbf039a07240a341cd9d1203d4990876321c6127c9618fbc82eb3a2401d805d0b5a117c22e8fbf1f7a547c81940c380ba0de4061414981c23eec76a80451ee612e4744803b029207240ba8fc3030606447899137039a16b4882845d1f7e4a747de41cd808a3dcc0a480e11f7612e474481751f8606447898183226e46dc38f85ad00ba04840e48ed50076127c7de929d1f7e025c50c859b012e017470f8c73116e295c27796b6831b13cc293810e82eb038446d414981c23eec25c8e89096a3f0c0c181912dfe3c4a087c0f52ed2027a070ced509ee11c42a380451ee6387c070810f02ea0de40a44175808a3dcc03c84f701ea05d416d976924e505d60228f7300f213dc07a817503925da48e34175808a3dcc70f83791f7201e4744806309ee03d4a9a854b105e20e40ba823500f203d404489b514aa3f1418f8865040a080c7a28f5f0c46534a0bac0451ee6387c1bc8fb91d12018c04490d703f21dd418f86d91f8905267dc8093012a025caf18f5f1f62146c1f08986821f03847448ed51f66052440780e11d123ecc76a810f029105462548fc2829313dc3b18825106622248fc90dd05b60b7c7c48fc51f620954559832d05a63efc34395fa821f3ecc744806309ee011c2388089008a3dcc87190fb1d420a7c155810f1e26016c0a881491f7a05d489b85c10b764f2a0bac4a90305052678980451ee61154294848f00f63abc23c87150b1616b43318149226e4bdc0ed8f4510ea3d7c10090b50d0505467898063023204840918f4503063d7c10090b509523ef422a8529091e3abc23c87150cd25094341410f808a3dcc0c881771f863d144788eaf0b5a526478a40e19daa13042568fc30d1e3ef203cc52b14aa3f12022c001008a3a2403c8f4502ea45ac78940a18002403204ec4f70f7501e60228e8900f23c4c0c684c11f8501e60228e890002221a022c21b00e6065c0878fc2800f0224168822f05b63f1404e831f0f6d000e27b947b238d000603c80a11f8203b400181511ee616240008fbb008a3a241308bdd00821d4c3aa87590f261d843d781cd1ebe001c8e3897304523b5432181072a063ecc2f7843703523ee408f8582800f038476a81511ee607347af81cb1e26015403c8125000e051a0e6c0011f7602840a8804504c23a245ee87531012001c03c8fc101a604bc0e08f63072903860008fbb0142054402282611d122f743a98809000e3dcc03c8fc101a607342a88f5f1f7e04bc0e085ef1ee9011600381511ee601e406981031daa01140e681d11ebe3c4c779804f107901160008fbb01423f040818ed509ee04347d991c70ed220e486e8fc50e6602847e081031daa00047dd91c70eca1ebc0868fb3000e01e400181511ee61624382870101da034c70f8fb9089e10dc59b822701c20e7c7a281591635001e0008fbb00f2000c0a88f730b1202847e080ed0392001c7af8045021a040c7d98ed526fa011c27b91c721161d943b487af107243747e287331f72113c21b8311134608ac87486470a523f0c029c4ab1f7901160038f5f039200047dd8079000605447b9858901423f040768e8904c22f740208fcd0ea61d644b98ed50f261ebc08382291f66190c21b95031f7217bc76d81a9023e3d12003c1c900023eec03c800302a23dcc2c487050e021c1c0508fc101da035470f80071d1209840318bdd1f9a43ec76a810711f602940538fb322ca4ed47d88fbf0a4e42aa003c1c900023eec0a88f7301423f04076810d02063ecc76a84f7238e014c3b38769219a20e486e8fc50e663ee421b919a8003116c74483ff08b63a240818ed5021a3ecc03c800302a23dcc2c480a11f8203b40698647008a07240e685511ebe3efc0298ef30a4e43941ef83ef0002001c9a88fb0808b157c22d8e8902063b5403c800302a23dcc2c480a11f8247dc3d9883908a6011422e845f1f7a3efc279921488a702847e0855f02a23dcc03c80030b1247dc3d587610c8e116c74481031daa04347d980ed240e027c22984f308be3efa2c4c1ff03fa3ee42c1cedb1e8901160818ed500f21c0438380cf1c3e01140218f891e2604944bd455f82a23dcc00180790e0a1c040698e1f030203847a2445b82a23dcc0508fc108b63d1425a8fc308c2157a2a8c1d10aa111862d8878688b7000c03c812b2f0909860a8800300f21c1438080d31c3e03843ef4151800601e4382870101a6387c0858e8902a23eec13080e1081712d40c1426182a23eec06780d701aa27ac7d980d313a23b540858e8900f2) (ReplayFast.packedGroup 6 0x30fc04f8fb31ebe13bc16f972f1f6101ee75380ef2489004616881c90012001c0088ed5097e1b8c7448fb311360b6c17182771f1100461688149001300441138fbb00ba0bf47a28fc105f23f0c00486471ee6089c7dd8007072a3ef42d884b91d1201ec99585ef204630fc7af86071f7e429c07084ef04c10e7e2a280ea8013089c7dd8fc100220e7c7a283eb00110e7e02e82fd82420532004c2271f760be47e180090b5a16c41cf8fbc801300241138fbb00ba00441ca8fbd05fa08047af81db27b50e5611385e485fb0be47e18fc1000e409c0af875305fa2a3474442fda22e00261138fbb097200220afc8150f02123400a815e80133f047b982271f76017417c8fc31d120e5400482fd1da9002607f800700020244acf847309de14247df808f0a4e1524419883121f6208caff8e7700123e2426790ef05ea25d47d989cb07ca3ee21cace891f823dcc1138fbb05f23f0c00381c907363b540f08f5f03f647dc3d690d9072a3d142308c3f1f7a16b41cfc45d24a10e6e07f800700763a9c3aa87590ec21ebc04f932118c213bc510439583923a2417c8fc31f82001c0f08f5f03f647dc3d687ab0f5e43ec3ca95ff000a06a42f7902d1f7a4cac0fcc5ad03f10bf6008800727b61b44535422785fa3dcc88b800105fa3dcc1068fc11d12089c12042fd88e20be47e18fc10002191c17e8f45110e3a24261902d0b8a17bc447839a85fb0bf41bcce89067f013c05042fd9f820be47e1864701fe001cba087590eba1ebc41c878503920c842a742f99f82000417c82fd04690c8600084ef09ee11cc76a42fd9ee6004419f85ec85f33f0446d82f9222e3a2217cc0110296089e00381c903ce089a168c0110295089e7e68ed4829307b40a4407b800e4cac23090231ee630fc2488f5e802301ec7e180111f82162c11382f91f7647f41908fbd03f20b4417e8ed48643001c2568e892e821d7441c832117ca0e6a17ec07b05f247f47dd82271f8600447e0858b000e0bf47de84ad1d125d043ac88530bc20c863238f730a82404a17ec2f91f7601ec7e180111f82162c00384891d5e130c40d88530bc2191c7b9820d03ce5c2217cc22700f63f0c0088fc10b16001c23f847b0972127c7448fbd03d23b542428f730c8e07e456f41e9800e3a9c3ac875d0f5e20e40f485b11e8a44dc7b9864718c248547af84f319963efa0f4c0071d4e1d6442987530f0203842f08fbf0c8e3dcc89b8ccb03d23d12113c07b1f8600447e0858b000e387c2d69217044e3ef417c81450286246425c847b1d124cac81188530bc2191c7b98485041a076c76a8f5f01c230fc7df8f45012e524c4028a4a85f3004403d82271f7a485c2d68fc31f82162c003800108e63b541688fbb09723a2499588530bc2191c7b9820d04810b46757804709ee2c2a113d2171f82162c0038001095a127c7448fbb23fa24640209741200a11cc3aa8fbf1dca203411341f98b6249847a2407b80223f042c580010b3e3eec0fc84ef00f608d68b58e8880f7001c02097410eaa203403d88f083f300447e0800727f2167c7dd800109ee3b54242805508e63dcc0e481e11ebe07e48068e8883f307ec07f80072e821d643d7864b04510116ba084f108ae4fec3aa4011846a0b447df81f9097647f47e18fbb008a001c00882f905fa3b5427a8ac90ba62b3217ec04500020154239899b25c50be65638adc83f33eec22b858b000e16b4a518ec11daa011c27a84771016204c40a875d25863a9c7de84a71d1100467e18fbf000e12fc2528e891f7a14b429b90150c8249847b981f90dc63d1436180f71f6616c47e2831300210b4608480450a6608d42e591fd09ca57e480280330b463ef416885ad0b625e147a242d19d823b547de8fbb000e12fc36b8e891f8a3a9c2988753102a484a130c4851da908d62d08148844f115c23b41e9987e3d7a0c1c5b101c342e475340458c320522003ce1f000201147b980071f82089c74480e1030608247e181911e26159c12081e923dd038600380e0844f001c0634175a22e3dca0b5c14b028e049c2d141499c3e47ba070c4bb1f81031e25f8fc0800f001c06391811d11031e0638149000e01147b9800101c2090432d86151f8611cc35240e18292001c0228f730416082411a8f4502d6090a063c14901c23ef42948007008a3dcc0008e1f044e190c11a823f045e05d474480bf04c200040a480451ee6089c11a823f02ea02fc06384311c3e001c11782db0e5645dc17e8fb3053e44cc39f4235800e46040228f7304123d140a48e89030605dc78985eb029505d61138643029203847de8529000e01147b98e1f046a08bc74480fb02ea098684986a92aa63c4c277801f00b205dc2a48fbb1e8a20cc22a843282eb387c0038149045e3a2407d843101c23ef4294806922ee1cac7c482f905fa05d2117d28720121d2a113c007230201147b98001029209041048f450416090c0038e8902d705dc78981952125052600380451ee600040f38f1302923a240bb81911e8a3f0c104816b044e091a115cbd902e1089e2dc8bd90edd07362188e8901f6387c39580590002470c28b8f8926ae4c1c17c81759f660a7c84b8fb082d7001c0228f7303ce3c4c0a48e890322195c7e14151809a02820a4d181000d03860039181000e151c0228f731c3e3a2407081491e26121484986b502d6)))) (q (q (ReplayFast.packedGroup 6 0x6a42f780011da607e47e2800701fa08a410d8fc300c2128c7de406183f6022c034853100c1086e32184ff1f76000c789811d0a66001c06191e30eee2054320902d0b5a3ef4298921283f3001c19383331f66027c7dc41e980063c4c0fd87831f8203dc32a8fbb09fe17bc3b940c383f6000c789811d1e8a030c74480f718d619543cb8fbb035205262f784fe8187000c7a28f13023a001c2598fbb23c61ddc3c096ed0143129c7de409f81fa45c203cc0031e26001c10b820d04263d147b98f5f03961e12008d74122822f92001c011000605240618fbb01423d14090809f1f820c840f4900b1d1201e40fc41e98c263e7484d409f813e0872050c09f1f7a098419f8e8903d2048c7af809f1f7a030c7dd800701425d0429587531f8a1e0493785ad187d07a60f48f5f04360de47b980c31f7605247e180030022190c00381270eb21ebc63091ab1da9086e0618fbb0292000c00880011c3e083432c86531f820c8488b8e8900f2028476a852b2b3e11cc7e291770036446c599838283f3380476a41e98186052400180111d8a4bcc0a54127808257fa04fc0c302923f0c00180110c86001c04f858b0c26168c09381e91e8a16c4b64884f102a1e049618c3f0a023efa0f4c011013e184c06181490b46049c7ce9784813f027c00080110292030c244855b2c75027e0618fbb0006001c00084731daa027c7df84f503d23d148058e8921b63a9c07087530b5a202489b8eb31ee6085c48741e9813e3efc000800308e63b540a48fc3000e16c40708234813f000400184731daa07a47e081491f8600443218007013e3d142d886591ee607e4b8e8f5e83f33fa4630409f83d23f040618fbb000600448058e890cb2085c6978f730aa2027a0f4c1491f86030c7dd80030022190c0008529064203d405085491d1220cc44390e325fe3d12061c0c309623f02061c49f1f7a000c0038001018620cc87d81e91f7e07e476a8ea7046907e628484728187127c7de80c303f214a402e80110c860cfc74480fb282615220fcc003029d07a60a48fc321c607e496140c38292000c00081e90066117c1bf8fbf25463b542798079018507a62c58fbd0006004400380011c3e0b4425c8e8903d220cc87d8ea71daa567c7fc847283d303ec0a48fc30a520044321821b0a923b5427781e885a3162c7de81491f8614a40088643000e16b42f0884f10a2205441992c31f7e188429e9493278a13bc76a80f50a9101e60038ea70eba20e43ac87af0eaa1d8407780030022190c2a4852b0a4e3f147df8f63012e10647af8fb318c201e47b9421b80063a5c7e0800108e6004432180fb02e9079e3718fb2829300442f580030295028600180110c86001c1909741228240c2001c0110c86001c0e480031daa01540f381e11ee63d7c0fd821b1f7605247e080ff04521eb487d974101423a220a4c00302923b5210dc0031daa079c7b981e11ebe07ec0e4801104360b4417ec4b31d110b46321800701ee08a43d690fb05a239dc7c442d18a1e387c5f4421b80063b540f380110c2e086c74484b70cbd086e0018ed503ce3dcc0f08f5f03f60044321800703923f0407f82290f5a43ec0008e1f1cee3e248e18f6e82eb13bc28488210a91000e00881c90c86000c7dd81751d12086c7b982d107363f02168c2d11ebe086c7b981751d12004404980ef0392190c00380011d4e1d543ac87610f5e08a40ff8fb90a6e09444e282f99f622c3c7d942d1843602640088617033e07ca10dc1751d1200ec0018fbb0392004400381db046608ec7af821b1e8a44dc31086591f8201ec27784f32d9e3efa10dc6591d1203bc03180891f82086c1f5821484373a2400387531d4d085610080070f021e4c43290bf263a0c2c201837507be10bc7dc417582ea085400880031f7612dc30b821b0cbd089e0fe87850b62057c3d442158006047e2598fba808f12cc7e04003800603bc07881751d11000e0e480110c86011c7e1811f1e8a085425e84ab1f823ef42948002842b072432180071d123f347e0865d1ee61e143d690fb1d4d047e00886170392001c0008e1f110e3a247e691ef1f81011e0e48001023e3d140238215013f3d7c0088643000e3f347538fc10eb21ebc63086591ee5011e08f8f45024211c40e480110c86001c0008e1f041e076c7b9809f1f7a011c27784f709ea3f047df8ed3110e3a2475387530eb2400c30388150f5e423cb0d8229059a1a54064957d092616b49054047808e001c000807b042b221c744409f83b63dcc08f8f45008e07240088643000e089c277809f0eca1ebc11481ff1f72171410a422783b63dcc049804703920044321800700020b4404f875f0eca20243d78229019207fc7dc8541276a09444e58fbf12ea523208fc5cb008e07240088643000e089c2d88fbd023e076c7b987850f561d8404f84ef09ea4ed47df411f808e11c404c81c90022190c0038e1f1ebe080408f82f909de027c3af87650f261ebc0d487850bde3dcc32c8ff7206a146a17cc0111156001c17c8acd0e722ae217cc4f704c312947e042278022011c0e4826110361d94113809f1f7a13bc168c4f51f7e540480280111c3e182a130c1c90022190c00390230f5e30fc3c28f5f03b63dca113c455008e190c0038e1f25fe12349618fc1019214c47df86591f8a3dcc3c292070f5a1eac86c87610db6) (q (ReplayFast.packedGroup 6 0x3efc2a089e91f6224cc03d40b591624d6c3ec409d80063c4c0e8801480c312d425d8fbb002e3efc2548fbd000e3f0407f84f109823a24ba08c290eb9005e00b8ed5016e3dcc0018f1303a2030a00bc0610a7a02fc7e080b71ee602d47dd801700063c4c04e85ad0b6e16e47de8f450a52484c8128bde813b02dc7b9801700063c4c04e8fbd200a4ed42f784ab1ebe1dcc744409d816e005c0018e1f013a3a24943969701de193c0f892e50c0e5872077c09d1d125a5c16d92870392013405f8fc10a5201a405b8f7301fe000c789824d1ebe07c4045811d03f6184432084e904323ee485b8fb10d3a4d0c7e28fb3063e434204ec0bf1f8214a405a8fbb08aa01a405b8f7301fe000c7898049098a001cba0928b0ea620543c98eaf0e2a0274321824d1ebe022c08e81fb039606a48da873d1fda15d41ad866b20c9027600380bf1f8202d47dd97410eb21ebc2948069016e3dcc07f809700063c4c000807901d60c2c0778f5f0c0e332c2748033004611b404e40ef811607ec0e58ce0817f12ec00b40b7802e12ec00b8fc111e2001c05a8fbb01de3a24ba0875d107243ec07d806301fa02fc76a800102323d1478a80b7041205c400f8f5f0116047c1018fb908560a0a08fc529012e0004873830b01d614fc7e28cbb06263ec43df8fb309de4d0a08cc529002e03f400380b51f7603bc744974121f603ec03180010cae09341418f5f0616022c10090e681fb02d47dd800701fa1d4cba080ef1d1103f62d680b51f76005c40a8eaf0b6e3ef2077c0bf02a23b5205fc0b51f76005c0018f13017e16b407780fd1f7a12f47e0801501ea13dc75785290392073c8718f5f106610d412d40fd81de12ac00b40ef817e026400b8e8901de12a474485ad016a3eec00b80031e26001c7de8c4b0ea620543c092130192591c20b40c3802e12ec00a40bf8006005c05a8f13017e3d7c0e78015097a08a205fc25d002d02de0948f14816b12d400b407b89423eea00bc01700f63b54030c50d0a16166200bc53d00063c4c00b8f5f023a01ec76a8fc3000e000407e8fbb00c202e405b96970392008c74491e30caa13943bb80bf0bde47fa030c0031e2603f47dd80490a7a005c7af811d011601ec76a800700020b6c0308023009a015c272960d1d123e242f7868700c61dcc7b9828306160b0c7d8824f05721f2487d87432e82115410e8fc080c303f47dd86030a7a000c78980171ebe047403d8ed51f86001c0008e1f016a07248f187770f2601847b981eb023213a49b894c10bde06a410082031e8a3ee490291a480c3000c7898fc3002e3d7c08e800723c61dec0fd86771f82018410b80c28233387c97240fd80f63b540008e1f26ae5d8497296b6802f01ec76a8097000214f4303821301d6005c0e48f63038600c400f8033025e02d40598ad32582143416083252201005e07e8fc11f8601ec76a853d0c0e4f147dd80031e26164402482130002025c075800702323d1408d91e30eee1dfc3e2881510264bfc7de9005290613bc23b8017023e42140ee8f730c8e48ba08fc68706160f7c16682bd1f61046610986070a7a025c0008129038e48f41af842122a1043e4078833242903f6000807b1daa140c04b86070426332c1448033004619b404ed08f016e0bdc431407b9f86000c789800700020264021807b1ee603c40e880150a6602747af8607042613fc7698fbb0b2203f47a2811b2312211c32184ef049a1c6c80040fd8c0e14cc08f81c709d20b342da409d80f63dcc0018f1303a200547e1811d03f6030c10b80610ef61de407e8fbb0f5613fc3ca840080c31eb4030407b9f86025c0018f13000e043c74480ef1d4e01ec7af81cf0caa086c00a81491f7501ee0878e89000e3f0c753875910a6000c789860700f613fc80a8fbb0b5a16442f1407b8c0e01ec106853d002a07247fa8d2f013a40a203dc10f041a0004141853d1d12025c001846500f63d7c3039483023200540e48ff50382070c00f812f059a46340994119a906083404b8659049a0bdc99e8ebc80f711940018f13039e01ea087c10f094e043c250853b0132000c7898001002a07240e78f5f1e064ed4a418607049240843009084821f12fc0018f13002a07240e78f5f1a5e0274303853d1d8a40a204ece1f0c0e3d8c3298033292646c480d4053a17201f200acfc101ea000c7898043000e014c7e1810f1f7616448e3809d0ec600540b0410f9f82000c7898043021e06347df410f821e014c7e18fc1046a3dcc323839b023108d6087845d023201ee04b80031e26010c0038ea700f613bc8028ccb0bde086c7af410f80a63f0c7e080f500063c4c0218099000e3ef4294810f09de13cc7df809708be08d47b997611996180cb678f5f0b4a17bc1688e890436312a168c45f153d08d629480031e26010c08784f31f7e13bc0038647112e20d43d78c6119963d7a029c23500a63f040018f13008614a41688fbb09ee043a168c4b7046b3f040038e891f9a236a10dc0031e26073c08e87530eaa1e4c3b0821b035108a60018f131ebe073c74480ef000e3eec7e6865502123f0210dc0031e26073c00082031f7214f44fb89d905f107a65ec8246823f515ca6940fd80063c4c0e5811d000e3f0c0f491e3023e3a22030c0011da614cc0018f130f2e46d40308fb313e60c943ee406180063c4c08e81fb0f2e) (ReplayFast.packedGroup 6 0xf400880010086005c7df8fbd08b201a40058f73011e001c70f80e12586030476a881f03ba1d747af80811a4e047407c87411f6609a42318f8900ae144a008c00100163dcc0e480151daa3f04009804701f60042023c0171f7e010c7de92c3103e1d74000800b1ee6072400a8ed50026000c78980071a4e00468488e888003010c0098fbd00163dcc00b8fbf00063c4c00380011f8200448088e89007a03ec029401180023f040218fbd002e3efc70f86430022011c76a80f509e6401a023d287045e1454897401180023f0400b8fbf1f7a14b40088e888003002c7b9865900163dcc009820900020902021c00b1ee6004c10480010086090402380430b5a002c7b980130412387c0b88a5d009900460058f73002e3efc0018f13000e00f407d801100fa3eec3ae88390a9213bc2798d671da9013600194871f86002c7b98209002e3c4c0038001047e05c4b30951b1ebe5cdc77a8a6715a2068c64f40478086002c7b980012339010e2d6800b1ee6004c104804302e2195c0058f73000207a2021c5ad0026010c00f9784808716b40058f730026082411585ad0086011c0058f73002608240008246808f07240058f73002608240018e1f0c2e19640b8816d002a130c52e80331daa19342318517090d010e2d6800b1ee645d4009cfbd00163dcc0008f450086004c2d88fc3233a07248c08ed5097a0052009c0131e8a005c7df8fbd2586000c78980171f7e116429680070002387c40b881b1046408c2678c3f2e861a1c7af8fb90126272c4ba839307da1cc489c40439e8a3ef400b8fbf00063c4c0038e89007a010c02692c280873a240098f451f7a16c47e180031e2600f400b8fbf1f7a14b400384bb1f8203ec530807c8027000c7898f45002e3efc7de852d000e13bc0098fc100863eec27a8ed5008e3a2403085b1021101860249213009b206c40f90230eba037cb23404780063c4c08d80171f7e14b40058f73000e01349438d4d097a07247af8fc3040216c48f1815f0eed010e7a280131f823ef40218ed505fa005c7df8007095e060c7e140439e8a004c7e0800b1ee6387c8f98e96802713bc0018f130236005c7df8fbd08b201a40058f73011e001c00084f309e23b547dd80591ace4d5c6a681c903d63d7c100801301f604047448fb3096e0bcc17d8fc31f623e242d89027049e47d2009c2011f7a002c7b980171f7e004c86c8c31061608344e885451f8a0c4c18c8fb305e63ec2009c20100063c4c00b8fbf1f7a14b4034800b1ee6023c00396470b623f0c10684b71d1200f403e81cd042a1d4a005c0171f7e002c29685271f7a3f04009849b1f75004e03080171f7e002c2938fc10a5e3f147e180031e26004c744803d2bfe1d643d78755101a1d4c3e280c90a4a00042c8845708ee13bc27a84c9098e3b543b980911ebe084c00d80eb019a3ec40fc8fb303924c3ca8c8f888027005c7df800b0a5a3ef429380ee8017004c7e2807b1f7207fc0308fc3002e3efc04780031e2600040058e89007a03dcaff80b70eb20c4418b87af1f66006c021807904263b543238f5f05e63f040e586551d223eea005c07b1f7202fc005804706223ecc37180031e26004c7e2800100f63ee405f800b008e0c5c00d82131ebe072c08e82171e8a07fc0308fc3000e3f043238677044e21cc7dd400b80c23f0c00b8fbf00063c4c032800b00d23d147de809d1f8212847dd859109e2030a04ec0690141011e0098fc50a8a01ec7dc81ff00c23f0c00b8fbf011e000c78980012222219486687a900863b54048804d008e07240e580b31ebe0b6c10980eb064e3ecc21b8342808f07fc00b8fbf011e21943d4800723ee031a021c1ff00063c4c00381d1013a027c36d8fb2802701ec7dc81ff00c23f0c00b8fbf011e000c789831f00263eec0238ed5008603c404e82fd016f018c05b404780f63ee418f81ff00c23f0c00b8fbf011e000c78980471d12018c01e80f7016f4254aff404780263eec03d8fb9063e01847e184a11f7a01a402381ff002e3efc0478007000203fc32396e923ca20e40e481752545004e03d8fb9063e07fc0308fc3002e3efc04780031e26164405b8e890026019400580691e8a3ef406184f101df129c7e040c3802e3efc22b80031e260124003847710162044404877d099a05042f781c90396534c7af4013802e3efc04780611f8601ec7dc81ff063e02dc7448013017f03fc0634013802e3efc04781ff063e02dc744845700063c4c2c88049000e439c3b692a90ef6203c87687a908ee13bc27a8ed5009a4a1cb4b81c905b6027c8f18fb300264d0ca488fb0816f018c07b9095024d01ee0308fc3002e3efc0018f130002086403d853713d23ec405b8fbb0092164422b80bf1d12018c07b81270ea61d5487d8809101a11dc27a8ed50122272c7e28cbb115e07ec0fe85ef1ebe3d140e38129084248f205fc4bf00f502de03d82fd00063c4c01e8219000201ec29b89e91f6201847e195ff0eaa1d8405b8ed503a22c3c0f340b78ea61f1487d80f700c60864000853713d23ec41fd801701223a444e58cc9138a0b6c7e2897506163ecc65d82bb261e07ec87a407b80c23f0c0018f13000e3f04323807b1d1200f4921407b813a3b540308fc31f8203fc00b8fbf00063c4c03d8fbd09723eec278810f09e2296203dc0010122272c7e28219002e))) (q (ReplayFast.packedGroup 6 0x39b442f8b5f0ffa266cb318c2c823f17ac3328d7a8233179c08f85ef0d0e1cec677811918da0d6448f802728fe199c92e856f02ea1adc0c384bb257d061e2f386871842061c3f387e110fe41c434885f7056a067cae28cae830f02dc1d885e72a9235720bac0b70bce17bc343811918da0ec468b891f0d16570443e819f0fca4dcc9d38b53026a186c4cd8b5c82330a9ca4f86b7004e05bc08c41498d6e483c013411f8e7605d40c385750bd6047c0368b4126fe009c42c8667241e596435b949f164d047e39d8175030e17bc05b85eb0bce047c64e8b3126fe11a442c930910962dbc976411f86b61cec0ba81870aea02dc08f899b008a05244268b26823f0d6c39d8175030e1a1c2f7818d1682047c58b937f056a216c43f92b116c106362ba86870bde02dc2f585e708d24c245b7818d26fe549c62c86651099063642c885b109621fc8258c5917c24e2c64141878d0e17bc2f594d1167e3fb44cd806d10b6300c6838c9510fe3f6a0bac5750e7617bc05b85eb0bce04dc11085d502ea533462989c91fce1c7464a84250846572439a4175816e04dc0e485750e1605d40c38bd318b23f9c83a8c9c830f07249bf885f0f4e07648448c3d013641d45f841758d0e17bc359834f2bd217bc2f585e70e164abc2ce816f18b2132c6a48efe82df4ddcadc871d083631bc02241498cce009a05bc5eb0bce02dc57a8ae7029205bc57f84d1252a009c333817082df052405b85eb15ea1344475873b20f22b120a4c0b70bce2b9c57c8ba502ea2bfc0b7847f232205242628aed1fda21644358183a5f6009a0b7c0b702ea2bfc5d28af9153205bc07b81830cc6009a0c1c4bb07160cdc96c4175816e2e9457c8a9902de29c42f585e715ce2bd43438665030603dc0b8817508e22bec33c964b033e1cec4378187066e2b143d28ab7258e23e20c1c687016e2e9457c8a9902de50c48c88b73013213140a88bef13b905d63438a7101ee05c433f81352b2605841df87e9033e0e220b8cacd0d0e2bb408e85751c8a3fb435b88590e765964562949f154905be4cd80b715f2179c57385eb15ea3cdc54c861b0e1601b491a8ab715fe05c457692bb036205ba0b8c61b0e16483487e8acc82df2adc1ad86650af62a645f78ba517f65604304887d2cf105861b98371054e0d64552415f854e0f44a6640b78e6e02da0a8c0c7203502de2f580b715de050478f40b78bd62bbc2f580b70bce2b7c38885cb0e46227c4348af32e1e4db20a4ceb70af619fc03296b282831a6c1e84133808a09da014c719005104a65a78b2d1de22d42084c2a702122f42093ca45084206b208fcb6716ae132c5a0411da9f62bfa08dc35f2175046648f8d171a9e2ee46b18c21241e199c378868b245656ca087c2a7288104261d78c8881fb18c4918855481f7199cb0b409d813e027207bcacd2d8a29c2064c71f01c1031e0638277019103c65b38b61164e5c6458440c981920eec078860f0d6213645698c0d0e5503c606386b101920eec07881090c1e03f407d856501ca332407b41098d62183ca1b40fb81fa486c06483bb0c1e1ac4063872b2afa03ec20894cd07aa06b407fcca71c1500565c0801481fb031c35880c9077603c4307851f2142041c372873301f71cac37d83f081ef06eca97931281e306dc606897881df301c64140e187ba0e82064c0c909ba183c3588607018e1cacae295ab299a0f540708e0a81931ac430780c90e55038665387391181032604a86b10c1e1be437d86f526260324070944481931be430793130dea1bec04a80c901c34ad490d40df9b16364c3168da681931be47ef870b254a06f470080c70e960fb430786b1214214640768107020a113430784b52b6e0a8c7068dcd1bf6364c7048e151c2e00f40ff84370459031e358860f018e4c543958ce501c60324184830301520b0400d921b0dc9032606386b10c1e1cac672931501920b0417a83cc8193038c37d8ce50d620c141f880a913961b942a989e2818f1ac4307860709aa032439586fb01c63b7c1f983f713d202a42b280c68193136426a8607012e1ac4018801f06ce39d476f83f713d222d405494990611031e3588305061228541628e8a818722e41fb40c184ce3f7205fd6952c4205ba05bc2a715422bd2050cef52511027e1e382a72882158c5c5409d854e51042b18aa481035a5c5b6407b858210441fa40798d6e3f72032c055024607840a340618dae48c435886e515d64f02029c15d0769013635786c4808753bc69f804307a234e2021d4ef009a32841af9303081e010c60781950e3a4a9c9af850518dd01360218c0f07be01161a786b3083646cc38e92310d3644d410681d71671010e0218cdb008a1a6c69c83d11a7d011669e8bad1a7e09ac1e4804506b6259469c40459a7a010c66d82db13e232842f484152b8a34ec333804518ba56e438e8423008f0ca467b8c6e808b34fc0218cdb1a761c3c5d683c904d60dd4aad9651070e590c3e687e71a5221dc2d98684808710c4a774017876e4da47f8400f8c22003a00aca9504d62a12009c6150c2e0a42008d4cd178a34046c08c2d18f232f2005cb7d17a22e4c6539654800f0a64a4f83312b71000e741817d1ee1000600085e500223f0c0018f1300163a2401e8001002e3efc0038591008a0982008c4a90001002e2568001802212fc74480031e26) (q (ReplayFast.packedGroup 6 0x48e0918ab502de307c31886130b9604a42eb88e30c5e1ce456192311e2d04a60918ab502de1c843098c1f0b960334572815f05222d441339323026e05ac1b984712865048e0948c1f0246057c15c8aab06b625941378d1085731c74ad584252b4e084cae987348253307c318816f0c261c8409480cd8b960ae420d949f0476033215cc6310e72172c91888e71192175c4d44129983e1c740b7870b02be048c2e5829104ce4c8c4b2816b06ae0d6c238847b2b0649b47fa95ab04c2175c09b812882df172c0cc8ad905722b8c60f8739199a159c0b78893128a3cccb24835b193d0ae60af8ae282470ae409186251299048e2e591fd25ba0af457d812308e204d41608f4102be21c43f5862518a206dc8878aaa8583189455a42bd8b964bc415cc6250331047ead1811f0be2213210dc21b0dea0df210dc21b0df60df2151c0d50c5e18948de82bb1639086e1be862f0c2a156c3928c1b043618c415c82a30577035453184b5020e11f2151c6150ab618c43928c1b04360ae45f9862509a612d4151851885731c9414e42a38c5e18543928c1b0c4a035406980a7020e298c37284ed0e663cfc01a80332ede0f7414a915119b1086e30a855b0c4a2e2486f862f06fa1c9460d829d01aa08f4088823914c6086a14ecc0101d61cd419286e4850731f41e894b283cb1ca40f240c3836e030a13cd39903ad09a631e863f246203aa130c8c315622adc39b8739024a2a9c31283d1155a0984a4f841b0c5618c40b78aa9193e242c54587b914c9098655888c3156e1cdc39c8125154e0f4450e949e84bb198c57b826f2759096e2bd87f123a905ae0b585aa82ff05fc127c29f03af075c544809d150a1cdc39c8a8314f201c41e882770c5605ba124d59704c9075e0eb8a790e722a220ebca89150a09240ae8a5f0e3a106c34d8a870e6e2a0c31288610e8e075c540908514e6005413b8aa314ed0926542824915121a6c2c64249950a09243138a7714e60cec54342498162092413c8a8284931cdc544415182a25832029c2a700a509067b682e6846b5254180422f81b62c82116d72b163108ae063894e845356fca85422798d251fa10ec2a70759086e35891f0842b18c4a6d42098dfa34b20fec71d07f107ee11d899283f33ff4a2f41eb81a626320f4c13f0ae63f9a03dc6370c6606dc03d8e8083cf00fc2d7829c83b3199cb1341d1a5de31f20e7c63d0d860d9431f8511116a298a0e6c42d1169072e15383d12b6106ee2bc8b68809309c4332835b056a441ca5e94a50fce1f8402487d310fe1fcca5796810d1a1a448fd80f3039e13d418f852f0406432a0d8c2b5054e443c63d8b950fc106768899173026a067c896418da5d64dfa0b1d39512e2598a092c18d024a323c0228cb71972198c5c78125191e32f41538beb04ee067403885cb087a04d40b188068353099c148419d854e1ed444f87230e1e32e20c6c175197a0f4465b4175991e049639c8cbc823309bc5a440cda2aa186c38588931ede442c7e580cd028a084c28981f281a315ec30686090a0e2bea051c3dd2775004654c813d182d002677a815d14d9001e17b895a800702dc2f585e70e1604640018d6b1a9e56540038b570baa31d4153869b293e05bc83a8d75177a1adc0138c2501f632d2003c5e71a9e02dc2f5870b0c3601b44cd84691ade32d46128943246a4c241388b631aea533c5b782b518ea056413b8f3a800717ac001800709a2004435586c30d36009c25d84a928aa4c9404e8277194e0f644818008802313442f5870b002218ec20a907504fd0046268857b0e160044a18921f2b3e028c0a3907d024a1cb445f4011896a55ca003c5eb000e566c78c400787ba17ac05b8225048653342f385cb1ee255d4003873b16be04dc1b98efd0fd240dc0a3874d02420674068871d24624d3c1d240078bd602dc1128243299a233c2f38d0119de2cfc09b85d506e63bf462987e90b3e48c43d28f7b0c76472c0ec8f81013213dca18950a800715ec2f585e70e1601b44cd8b590c7605d400394cd00061c7491888272da20f747ca818d00220d0474f4011a9da004439d8c95056a300a0c6c63b06365152001c0b70bd61dbc00140d1a8ba1cec9df8d5680070f5ca6682771e7a000c06a8be705323e8c068926318b5000e123900d0005001e2bd863b1336233c2f3870b08d224e495d937102da027413b818d07b23cf49e486df2b96550c20e8006831b1c7416a41759336329a077c0ef17c104664a18118823f587c82541198bde17ac2f38119023e05d40c68c8929da358c153871d236615d48a6802702de2f446638c352b5e0d6c3f586f31b0906362f385eb0e7617bc38586c3004e06346778c53164a4f044cd8b3507f62e7c59f418d8bde1b0c7b69079293e565c6368c4117c2320ca3f8575167905d605b83b10bde179c0ba8d63209617544248b670fc6215c4cd95392a4e09c461a41758e7617bc05b85e70d563db401381750aea33bc68b907908d230845a9809b04c505d636186ab06b205d40c3cd5d28022ee20bad04b109a2124330885722be1a8208fc119016e17ac2f38d571b0215d46bd811f18fa0ec46bf86632a7a1f849b9954916be266c616411f8bd635ec34d86d51afe340465e909f178904662f585e70232347c6ab84cb023e55ac63e81750d6e39120bad3c107f6109465e8fed06b6) (ReplayFast.packedGroup 6 0x29340b2861704da0b9487583ab0116023491a82771c0e52f46f883ed133d0b96526896104da0224046833705d21f44435936f0ca10596131823b226a0bac4cf8263146a0eac88583370116023c044808d12c224fc13582e502ca1f3c378835720e257742fd8a2885d7098c88583370112023447087f90fa60d8c175896086c7098c11d913484c723a451f8363145202f41bc89fd04c608841bf426386c628fc514837913fa02f4045808904c628442ba8f8b06ff11a44894379827a176c5054263813e28fc1b18a29017a02243858469022a244c1318c8b12fe41d44cf437194a223821b7c0bd08d10dae05e957a859b06dc30880870116023c044808d0e561bec6f98df71b5a14f416689b1020e4af21b1c08b011228fc1b1899f11c21fec3d2836b12264b2405e957b13f90dae1b1899f11c21fe443f8a4d256e24e452d4363882a252c31a8a1106c6244c0db8fdf13de18ec1fa8735003607ec34e96b086c7022c04480bd2af627f409f907b25910d8613894bc868726ac31289b2867f1c0c2bf857b0afa015406584f9006d0cc62c683d10e720cc419f8737111653ba19fc15d07a20a0c4cd925286630f44198873906d50cc62c68c1f07a20cc419f83418d8618f431a84090c7e513c4ce83e6867f0f4419dc28324a50cc63558c1e83971cdc0e542838e6e08ae14183d105b608ac0e582710f6a227c198869b019a18fc20d949f04ee01c419d85dd242e010a19dca6b11ae242a141c27103960cec14183590e7225aa19dc271039608ac39c951706761b54092835b12d50cee4d789b305b6099467f81250cca0a1602481b084570b6c0e4815d054e1ce439b8b4304ee1ed4148889f0662172c1428b9d045633fc0668665087a04d409f9423008508ae38e82a706ca1b5411583fb024a440c67842858392057439b82db16860a9c3da889f066209dc14881c902ba1a6c06692170086177c142813f2bd90cc6153872327021b9c9d643219e5e2d32173c2e719590bc693286e5029600243298dd520ad0b6600e902e858f1ac488442b7803a0ada0ddd115060504ae165836f07e90456095834f025604542419217009e266c1ec8451123906d689483088257478409541458a4e1532095cf191336485c0dd84d1022a3394359804f07b65334241847b0bce15e43858243044a3e0c55d85a11dfa06d438d85a927e644e40a28a7502f64074a8e8f35025600da0dac6b3140a1c6c4ce81b529f106ee67286b3242e013c385815d035a186c0dd82c7218e1b1c02a926b203e13820bfc2f12c0a2ba416c41159232045444c9326828b0f6ca668243035a04741128f7e822b013ca518729242e4c9c48c8145249a0c1c7f78f9d02fe179c8fe9593292653349268291062e0c8408a916a82ff0d3c0a2d4a30e5241dc48c9217264e013c2bc85e723fa1c2c18183091fde4a1c239848501a61ef40bf83db20f20c24242847301a61254b58871b02890c5ea6683d5004e3b945d4815f18b1015601a8054856f00b405140558d5e19bc02a4259812a0cea0b4c6af04f6096402ac2c70675013e0b4870b009e015415b871f0af2547215bd32712321d147b24169933605a42f38579062e168c8df82b6862f05a42f39217009e1c7c2bc870b0e52168429a814482d3179c90b8055009e1c7c2bc870b22c605a47b28a410e5206d20a2c14511e90ade18b8146836b19c4936814580422cba02ac05506620d8c1b0835f009e179c9938919028a051a02ac33106c60d841af804f00aa186435a969d056e50fc01b814708ca4ca202ac33100aa0d8c1b0835f0e0a013c30c86b52d3a0adca1f8037028e11bc8a784d903690cc6198836106c60cfc048847b006d0cfe1b0804f06be39bc13d833186c20d7c027805f00b239ba02ac04f06be0d8402a82b70bce051215bc5790d6a02bc15b805b2b1905162bc91bf0e52186c61392d5206e23d202ac36306c21c2c02a8037028a4e8ca399592828b4a541b0835f009e1acc2348f871dba09ec53a4055a3c24ddc02a40a38e52017613d907680ab577c29c404f809e028c1b186af028a11a40a3404f828a1abc385805d00b6015402786190dc2148a027c14500b6028c02e86af0e0a01541988309009e008c38586d90e561a842ce869886771a8c83186a6828b0514241932686631abcabd43258d5e11a20dac36306be06d20a2c0a306c20d8c357814520ee00dc0b4c47b264d0516051836104f5028e2f380a30af24b5438f870b062e120c67288b68147179c0b4871f1eca19bc05186af054e15e43858a6f21ee41dc45b805d009e015474c814510060c1c34f83218522090c1ee822500023dec7b88e7b1efe3b1c15084f5175105a6051871f0d5e15e43858a6f20ee22dc02a8e9c81473d9433786af0e3e05a4051841b07524a7c87b431f97462c241118bc486333bd477e431782d21c7c25a849f283d028e0b4836300621c7c05192d6844b0894a0b4313a20e0492180cc1f24050bf606980d5019e0d4c17dd1cb25b10be61e8920285cf08c422642d5841a0e7a168c25704aa53f482042cd948a0fca160c33b04c10af60a59181222e2db203dc61100f618cc64c42b9993609820b7d499263d05ae18480511b55057e14383af000104a651e949b0891048e4ec86be819b048c4a6816f0c261c2c957816f0e4209dc148816f0e4203340d6823b22f1))))) (q (q (q (ReplayFast.packedGroup 6 0x39b457341bd8e762bd4312811d02862a941ac8af915fe1994576870d0e3658d457341658e762bd431786310e762bd431284e9023a10c40a183db011e1acc042821d11d603ac45a856d1faa10fc1788f7e82872bfc04786b30e762bd457c862515da23ac91886310c5e03ac45a856d0dca1adc0a08acd11a611d48f08ada828315b435980a9249d023e043873b15ea2be410e843111ca2a645d2808f15fe1994aa58aa5017a0a1413040bd87ba2dfa047c73b15ea2e9457c862515da18ac0a08ae70daa15d455283590e3243c401340858e762bd457c862515da08740428a99174a023c56680bd0d562bfc33280c504c218ac57385752baa2a94093d2311525023e39d8af5010a2e9430b821d0862049c0a08277011d050639d8af50c4a2bb43158ae70aea2e9457c821d04c20d6c883892d004d049e0438085174a2a6457c821d11ca2bfc313826117de01241bd8439057102f639d8af5010a2e9454c861715f21894576821d11d62b3405e8aff018a098400c906d1522172cafe957111cd0316883922b271502f639d8af51ede1b0c566873b15ea02145d28af90c4a1c2c37b8adb0d4211d4b6782771c1d021639d8af511d61acca3986f50dee038c04280bd0d860d9496c90c9045e332205ec73b15ea038c359862508620474af48e5c810b51cc31786b30c4a1584058891b25420212047c6d5246a0f6c705408d8296090c112831881172a645f7964d2911021e0b28739010d02260a18a0522de00da043c1650112022c043808f12ee031438981bc810f059404580bd0466021c1e8826d293e1cdc79f8a38811708cc0b2814102ca023c4bb8713018a1aac05e80890466022c04694bd132a565c932862b13ea281c2e78722817b049c0b28233017a0f444bb8713018a02240dec7230e6e03343158a2e824f059411980bd07a2031413380870e6e28bc5818070817b049c047c0bd0466022c047808d1436527c34d86b7148e194433395330d25049e133826f04e208cc48b828b008903160b28977077a24d205ec0c502ca08cc1e880bc818b0594153808904661a6c31a80cd2752194205ec1650e6e189451740898466227c0de836b10f61fd43d080bd256e02240b283d10fea21ec95b869b05c902260b283d1011602245788141121a4b244fc40bd82ca021c045808f0112023474289f5018e4b244848611036e02f43958dad059a1bec6fb8df30a7a138caee80c5024e0bd4a5f41bd913e215c0b2808b011e0bac18e82e903be0f440de8a1a83bf023c044869b2606546c2079125055e09dca4c88b3089a05441038dbf03be070218ec89f10ae21ec0b2831d06c20d0c1e843618116023450d8a471286276c2b486ed27110d0e15382eb10f61fd495b82e50f6a546c4ae94992d3e266c245431d913e0bac13387e30d3605941e8952112ed0bae43d885705d50ba642b87f50116023c18e88e105d10c763fa88e113110bae0b2808b011e0bac1e892b702820a9c5118071255a250c4fc42eb82ca022c0478a1b255a27d44a1836f05210ba6956898e85cb23844cc423385d2059411988f305d6185c4db82e5035a25a41a1894725ca038c18e434381120234a5791ad2a910b9617282e905d626dc045808d0daa16144c18361128d0b9617589b70c8608cc479808b011e270417292b7128e22044cd885d134e4ab41a142eb85d60592136d36d25d24ada119c08b011a0ba41b18371297a260c11986d5138108ce119894705ca26da119c26d011a0ba40458371297a260c06389ab04664a544d34371936e09bc4914363839205940ae89b685d71cdc4d942e982ca0a9c1d9896884db05940e489b702ba0a9c148826701160234a5e8983084a1b5438e873500f22702119c08b011e022442a41d58bfe56aa0b2c165138e09b41b18165138e08cc489808b01120ba442f87a703aa087c47442e98116023c2fb42338116023c174861704661f3c838887905d628a495689fd0e1648d452692b714b508ce119896102ca271c0448a4d139a24fa119c23305d718941744233846627941b882e9010e023c0448a2905d6216c415887f06fe296c1648055149a0de405584fb08ea27f42f588de86ff4adc526437985d20224046837884670dc41748089011a02c4526823314520bac42d887f256e296c16483799b6a51ca119c0b1010e06dc828914f1d863a6c11984d515790dc64cf82e911c21fec42e82eb06c7189451442eb8116023c95689fd022a4b2c50842e982ca271c136c73b147d098e47f899c8423140c97141bda55a27d20ceca4305920d9c1fa8429000d059652681bd02ca296c13192b71102067493289fc837b293449f816514b64adc44187d7037a1acc4b041bd811202341dc4165817a06f44b0821102ca244c131808b011e022439595090c2628a442a89fc84230224046870b13fa29340ce87d5295d06f60b2891304c602240468fb50d5e27f40ce87fb11c2267c16482112a1230346da81bd1c0204fc6e842119226022c047808910aa28a20cec1651226022c04487a525910596136826305d2296c7ec86f702ca0fec30b823b010e503c1a783ab1d6a0bac4cf8371033a04d4117821101d50bae35782c910390ba6136816504c6185c52692b711061ff4470899f0826104495786b3069e1bec50f88d084db09b452d8961149a0b96044808d258909b649f896104c6) (q (ReplayFast.packedGroup 6 0x2f2a0b8c71d013a04a4000815b089606540aa828717c209ac13b90130e5a150448140bb98c602ec0b0ca2d06e5056e39b809d0e3a04a40aa815b00020a1c1e88c7682b71c741e88dc082ab1c7401383d1004e1cdc6bb411d8252055408e802682ab000409581550e6e2eca0aac2870e6e3192095cc6d02be2ee208ec7371aa503de5de82a7075e31d2061c5372ac902ee09e8032816f18c4a4f841b23661c74981869b06be4ad400d81eb152502663128d7a811f578c0dc408b8ca64aba042cddf1b1606146e3407b8386070400f812a80672be403d814315fe023c5d28033016e4b748fe813508e2599c0b0403382862bfc57c866500662bd4045811d02e20214573408f82862bfc57c866500662bd4045807b09a204540b88ae6810b01ec0428ac511d6045436e8099016e023a04cc0d315322be40a18aff011601ec0198085158a026407b806d0c3608dc1308bfb03e5023e0a1807b022a2e9454c857915fe2be43328085158a022c5668841144a2fbc23895c525aa078c2d1408b928601ee03d8ef501762a6404588450fd65ce40b0408b80662bd4045807b02963bd404784c515b6021456288eb25f22b9c36e85650c6a2bb4b49908108e2192432294091e0102ee0198af500f63bd456d80bb04ce05843f4884325f22b9c04586b5011e13140428ac511d61b740548565288a146c57684712d2502ee045807b1dea2b6c0198af5010a2b144758ea51d3a40ac14580a90756098436e8a3715cd028602283d88117050c57f8acd00f629c456d808b04ce55a457c408b81162a640428ac50142030c05d80991d39030e0428ac502862bfc2a392bf1d4a1adcae18af88177050c57f8acd15b613f4414886b2a8a2be2050cacd15b611d457c408b959a01ec0a58ef514e2023c0a182db0136147405080d5020e265ca479523017600841698f0709e23c3479182dd1e3901ee0478adb0066050c57f807b15320994130835b01862b3408e861115f22e9423a8b150116501c0cf93a4818701ec0a18aff006609945f7861d0d6241b4a2d920d174a06aa03dcaf9010a2b1404784c500662b6c57a81430d660d3c0aa886f10e220b442187eb00f60acc4eb96b5060a2b3408e8267013211d43cc93e9018613f413085470ffe062c883407b95f20554437884310ce1fcc0428ac5011e131456d803315ea050c475818f159a04743cc861115ce01ec9b2815b04c1063e1a786b30c3a02c41e79281036a59ba0aac085158a0d3c04784c515b6050c57f9545159a187405883cf02aa4a02047c03315b6050c57f8085158a023c0c782b3037a4a9c57c891125622b3443e886b2a8906f677a8af900662bd40c782b3011e2b6c0a18aff010a2b1447592b110fa1f94435883f02c2551497c8267159a2b9c74e80a90db9063e0428ac5011e063c1338ea4831f023c57c8085158a050c57f86b31d4a0d3c04e910112ca095c1ad8bd504c1023e0198adb15ea050c57f8085158a2a64047818f05662fbc170930304ca3bd40b087e910864be43e68ae6831f2a64b9c8a9902862bfc0428ac5037a09841ad8af9031e4ac20dec14315fe00cc1328ef502c21f9c43f92b115f1063e43e88830fca1f5c3fe836d2d0247ec1d5833707f61122047ca9902862bfc047818f028600cc0428ac504ca02845d790ef11f1023e047814315fe2a640198265031f2fbc4208af8811f2a640a18ef5029602840c7808f0a3a02ec78780d70046139c78582dd1e41023e0a58ef5011e14342858ba50ce5063e77a8a99174a46bc0b0408f82963bd454c97391e1500ce0a181bd040e063c312811d011e2a6407b80331dea052c28e80a101aa035c05d810709d200847908f0b05a60b7478d40338286081c0c786250c2600cc04780f7023a2b340de8aff15f22e943328a251da25c340ef408fa3c2023a019c4eb006a00cc011857d13f5023e57c8adb031e081c5668a7102862bfc0479568831f0214562823b22f2087409a8af9010a2b1411d8617040e2b340a18aff15b611d40c7809903e6067c3128aed2d2641ccb00418f843a081ca75934915f22b3456d8475026a0214562823b039206f43218143045e4dc4b1496bd029a3b247348ecf007209bc0c7422f959a050c576811d259e5a4a10ec14315fe2be40428ac50476185c1038acd251a07c404c819f043a266c56d862515da047423a92df2c0108760428ac50c2e08ec0f8819f251a02640a18aff15f219941038acd15322e9458a826127da006408e85cb144a49dc8ad940c840f06f40428ac502862bfc103821d15322be431382c0843b0d3c1e742078c2a06f41038af9045e402494a814b043908be0a18aff15f2081c54c8ba502c21f9c4368278843b023c6e6420792863bd20dec085158a09dc1038135037a1ad410e80b1251908769328ef4837b099c10e88710fd606f41038277045e478477a422f843a219c8388acd040e04d413b8085158a050c57f861704764a340f893ed05fe067c57684692c022b6a10ecaf904ce050c9b68afe840f050c57f8af904ce54c40b041df88e209ca0dec26102cb0274883414383ae0214562869b04be2a941ec815f004d023e1378a88810b1cec57a862515da2be404780850c5616145738aa50aea009ca008a88810b023c39d8af510c2050c5528359010a29c439d8af50c4a2bb421881bd02ca57f431582612892) (ReplayFast.packedGroup 6 0x111422397571dd21c6c05c42d9864e575a13ec57905ad03860a5870b2b2632fc16c80bb01aa034c07095030c264abc2aa823d04fa4b6432f82912036167c75440e1829632fc08a827d12860a4205dc63b06c60d0c46784d101761b0c3968c01104e0a44358860d0af61c2c3268dbd23b502ee1a188cf017618d407085cb019a47f41aec4b125b103861a18635293e0f4499684d101c2189439b8b4306b90d0e1b183430522099c312863501c20dbc36180cd0e6e04945d3834b210d0dbe1b183430522099c312863501c2527c1e8932d1a660dae39b835c86870d8c26d8635019a1894a88814b0bda0d0c6ef436386c60dac11b8f512b690dae1b189050c7618e464080eb2462572a1b1c90501750d86357937b20da0bdc640873486bb31dc490812481c31054af1863502520d7439a83d90d364c0c1af91a101c20b148c2435d82521b021a1c73728d6010a194c7152b790c7e36b873480c31b8c030422384460c7a18ec3512e9907369e081cd0dc9088e01381d1050e314c1118b2686330c7418c8cea863b356418e80271ab20f44023889f10d24db434d8d5e863b09bc5db43198e72009a18bc73903632e5c66e826f19c606c46228047113e21a466e92fb19bd06c60d88cdd2bce337a0d8c22f172d012602481b083b330840ec8c3485ff08bc83f412b87aa04aa178cf551f410bae91880eb0ee246cc7884273a4a63afa046d4cd07ba0232130c1ad062d03a607280e9083a1b2cb11422b992e1ba459540e1ac224662023c04704c21cdc11582a701c21ce41ad8cfb173a501467e422b81c20a9c315925500271c7431785cb019a1b0c2c286ab1eda0d943d190c913b209dc00992d281c3011c153869b008a038406687230dd61c443878c1d1abe5924a0c40e1808e0114a4f841b0e6e18ac31f822b12160382115c959050628c2070c047008a011c13087370c560d6c31a822b054e12645a1836d0fd2210c90b80430ae651ac0f48b450b29011e1af871d084a1cd407087c3207a108c4b7804684c31cdc09282a704c204b413987230e1e18ac65542738e6e04943158273193d04b6388812c85af1c2c80e82d704fa169a174c2e90c5653ba174c62b13fe1b7417e82db1a8e021c65293bd05d21fdc3fc87e510fe0bac20d8c632ab62ec2175d27d0d6e3d0c01342e986b627fc36e80d301aa18f4b31972507f618d46569420810f1c6cae284150c6a099462b863f0382555403d4049810e012205ac0870169054e043815285cf021c8f442e5810e512a170c0870ed50b7e043876c837306e472642b982f200ca151c6af27d21bdc367412b8256009a13cd08d026e00ca135c26b2ca901dea07834f00ee27dc35992bf0aba2f0a117c10f075e0f1c1538aa483bf09c4a9540f783be0ae46b780f7045e56547b680270d360bf463a86dd2ace0a8a117cf6d0ace4b64ac28bbd004e33e411785850daa30944958cb481ef35bc82e80f72b2908be12f827881ef2ef413780f71eda009c83c869b2b2e3094493822e8573077c6ba8d6f004e2ef407b826f2a0e21c43f59107196a0ae438582df2b2a5c6420a8c750e3a430c0f142df8e1603dc5de826f220e32d43158613255e3094aa48c75016e0b361ee8b1e857303dc5de826f004e541c43887eb220e32d415c862b2ace500463a80b701790ae607b8bbd04de009ca8388710fd6441c65a82cd0c7a1c6c31f82b92b2a1f3457095ab06520702166cd6b1a6e541c43788431a9e4f7c01942c1841a23e215cca2b136a5652151d401177909e60138bbd07aa057c63a4233a7ce00ca0efc23304f20a8c0ef83d10e3a106c91882b9069e011408d86b323d50ae639b822a85471cdc50b82a32366106ca4f9231055b1b6417342a387a2077a13cc27904764e5c79f86310c5e527c565427984f20a449d88b03050b086c390814a84f318ac133828504f204cc1e8428584ce09e46598b551a960d6c4988d350b9e3bb213cc62b016e0f446388b551a960ecca9087e90fd6210c454932f070234d4139d05d019908ce119826d84da1ce4646426d878a0d6c39c8cf319ea500c1378b9a84af48c438e86b10aba187460d86310c5e0a8c075422b9aca08ac61142338466095c07081ac84af1b5412f858d07aa09b2119c23304ae06b41e286ab04ee0f5412f829104da2dd41988e0b1edd09b66388d6d02be2eea12bc2570e7233ca12bc6d5078a1ce45fc82830f6a18ac44f80cd070108ce11980e1ab4e0d7c212871d26be0382119c99d035908bea9c8c38843b52640e04207851a0a420f5c71d06be29a20f1c0b7196241d20efc7371ac905d639d8174838704ec6ed41bd837a0b841718e2c837b381c16f8e08837304ec6ea41abac56052a0cdc2ad1611063e1378d8482e31c6c094415b97722c245d8813f146e4be462094a9108904a638e83d9017102ee31c863b136902e608e809d0e3a04a4000844b0892044437a80bb02b605c4395860f032a02e413b8071004e329c14394f51d9905c636f844882b71bd436f93e882ab009c6418b8b188209bc1ae950681770474312809d0e3a04a4000844902aa07446418b8b18da09bc0cd80ba82ab189438e83d10e6e055208ec71d0892112c9198b13023905566bb8bbf050e31da08ec15b02e2027438e8b8b025206545be811d02aa000447b818f2a922f2a0c7c71d17160d642ba87eb0de6))) (q (ReplayFast.packedGroup 6 0xa44133934f0e6618ac08d80130e7206c4681910725b608aa06ac625011604c41b2862f1eda18c410a88610b6a03544f4408b811603bc026871d0e3616342c780ef02521c74045858d0e7201340a18c4c811703bc0458129014e1c7438d86f502b63f64148826702a9056e077804d02521c7438d87391182055639c804d02aa056c6218c47118e313a0adc73907660d64a9094030fd2334c49e831882ab01346268ce90287535456040ef8116029c31280f70d561b0c37e86a1098a03bc0948143027a17444de40ef8e36029c3129567004e1c740c38c6c81171c7409880270172029c312871b2ace1bd40ad80f70116320c6ae94dd2cb2496a045c0a702aa022c38e81310c4a1bd40ad871b2ace04a40b880ef130220ec62c8b4702c233420b8c08b0dea056c38e8131004e02e4a9e940110ce329c5e894891751022e2b386f5257e0d3c397808b0899058637a8f6f261208ec398862f1dc5056e14286b11edd05560ad871d02620584641815504de2e2a0b0c0a70dea51cc38e81310c4a009c05c871b2ace04a4a9e87e1299a5364078415b8e3a04c401380b9014e189438d9567194e53340aa953d0fc254e20aac71d02621c6c0948c6d18a60f0c0194131809a06b2094c0a70c4a1c7438d8129004e559c6318d4328022ec2094c04d062d029e38e80a701c30cc406ec04d1e3102b637e8701015902ee04795ce8173198c3338d84815b4b043978862814f029c0568d4301721c6c6ae85710e3a320c1ac80270e1a02ec4c58d850cce22544219391006502ee38e8c8306b21c6c6ae8ca71dda2d841248f1881732f2c117871b1aba08cc66140ad815a02741ac80270cc6029c38e871b0e1a1bd405c8bc517722ec42b880bb02b62e4c194936b0fc211d41b68ba92ea61b4a05dcbb10e362ee45e28359014e1bd405d8ba90f8e066c51940bb804e198c38693b28173097401340ad804e198c053871d0e361bd45c58c6318fa31b4117826f11223164056895f02a902b66318cd102c1029e38d8198814706c42e68cee811f1054af1808f0c4a08ec11e80a30e6a315c16a40a3811e105405b80a2811f083403d808f0e36021c31a87c3014e05c414540a7811e01ec20a95e30e363ba404381eb2b95023e20a808f0e3a31bc4b3408f882a023c0fd80a30e69023e20a820d04fd020e340800080f701ec7b682fd0dba020c3558f6d0d36105499984d6810702e41b2407b88863db41b282fd0dba04a2033c5ed09850136047804d083e01ec11893e2809b013402e807b0c3a019c37a920c80cf01ec033804d011e038406e826511da3ba405d80a70d6203a43b84067817601ec070804d01ba0994053861d011e23b408e806703e2423c098808306020d2c358872b0dba17b41ec8e4c8107232c2344067817601ec070804d01ba099430e811d00ce250cb144067817601ec070804d01ba099430e811d00ce02b4053808f039200c48ef812106964834218900d27ca0f640008dfd1bea37a46cd8e0b054208040be8082823b07cc9c681f6814f08dc82680a7271a515a06ec04d011e01ec06e861d23624ffc20240dd809a01760878498809b01ec05d80dd023a1abc026841d00ba1bd437e906d0e5e5d4c35082b70d123b4c299834d004602946d594be80bb047406e807b0a6e017430e8407046e0d8202ec08f00f6047435780dd0a6e02ec02a82ef003a017208ec0e1011e0f4403d80bb023a081c4cd87370435047603d97530dea1ad49bd8b0114d2244206ec0e1011e0f4403d80bb0352013408e8237040e0374b1182090036266c39b8a3104361afc4eb421b9aca346c5778d79170e010a104c1a9011e0474051d5cb0e36111c05c404d80f602ec357804d01461134203834d0d9a137c1048734809b023c1ec807b069608dc3578449068e0d0c03890770c3a013407541a9823a1054047807b046e03744808c8081bb01ec08e823701ba06a2103c99b05f1047603d80a3023a035c0d4404da5ca1bdc29e804c8353300495f40a3812600b400e8091014607ca08ec34d1ea5038604785f900f5023e03d949f0dde023c03d80e10462527c11b801b2b4e0112070c08f01c201eca4f841b23661c7415380bb22b2113416c8e810c7e084c8a7807129324c7c60982f0811f011c44f87e300f60a9c04740e1808e227c3f182a700f6266c047ccb1023901ee03d869b0696023c03d85670d863db495f8b030931023e1a583d100f60bf47b68c7f0dba2534583407b811e01ec1a58207011e01ec1e88c7f043606a413e8291242e462c070427d84ce038438d85e704f906a61e88c7f011e01ec0d4421b87a20d2c17c80090e46227c3f194f68353045494a81a901c1081e0238045113e1f8c08ec73716860c4a070c0cd06d5023e31580cd011e0f4463f82850522099c498834b00121c8c44f87e306e5023e03d91b3026648c431882912762086c07589b501c101ee04784150176081c16095c5023a0eac24c836300f6070424a803105a6086c7354363811e0b04b8f411d882a0472160c207082a02ec160811d823a1f0a160c3ab011e1054af184991622565a103c08f082a18ac93e86c3010d023e047863d082a578c31f834d089a02ec38d8c571f52041410387c302e30874b2f408f8176023c20a95e3069e4afc89a82c127ba05c2047c4150a6e0d3c2b582c1011d05c60b88f2c8687) (q (ReplayFast.packedGroup 6 0x5edc9b196bb11660074037807f0eba20e40948bab0012433c00e806f00fe1d7441c81290c86050400a81451cb1005600490cf00de01fc3ae883901c6428c7148e151bde0c3c3ab8185020e0b6c00a41419bda06140eb41299cb639948518e608227002439282170b8a12943728111874e5eda086c43107b9041e07c91cc81cf0a9417340e5801238841528e3681c7002471f8d99034a38f2070c0131771036e0048fc681b3002486781011b3101be06c806f1b260a94702406f855601ba06cc0091b3238241508e1c81671c2c066405d80121c94129805c814b00240de8db71b620b746da4091822627da035c0091c1203e403f895700fa08bc70281851c160f641c88de28097367c6d08d932dbe365200ec01d1b3e012c6c9405da20209da015c05f00121c2c3928277116609ec243850f0369009638583c1179211d46dc401d808200fc707400980121bec7cc80db01b2033c048802b003a0254016809300ba1c2c9bc967f11da0dd40128447088222ec81c816d029a375c6e58d8b1b8e003488c8dc8804b007404a802d01224de437d8f992cfe23b415397570e4e1c9407f86e3183601c200ac739194d002602e86f50df602740048015004a0394223844501c20e841d183232e2a05b2012c111238208fa00ac00900d60054088805d23825d9412383dd013a1c2c32b8e4d01661c9c3928185032237a489b802480d7027402e870b088e039a00ac09d00ba1c9c385917d0972130425684bf222e46040fa96611b660054035844717ae3932035c09d07ba398c7ff8d8f1c990056071801480131c9c385800900d646045b6406b801202940e4809d00ba0cdc37a86fb00d60f741ec84310882041c6fd8d931c1a07fc08d810d12e60a0401e83a902ae373208dcdfb02860502083c0dd01c6329a035c09d00ba1c2c03580b2814b1c9c38584812d1501ae035815480130024385814b014a004c77a40a580ba1c9c3858d8b098212fc66b8dde80e702741ec80e080131c2c0a5809d066e01cc14080a503ae041c0048a6d04de0432083c1d700660a0404e805d066e1c9c38587251b960094bb783d9072210c40868dc704de00fcb668ae30dd22b52052c70b029602743938725014a372c012817d07b20e446e340a5813a1c2c0048177031202946fe407380e61c2c059c013006501ce039870b0296017408380b30bda066470181891bbd041e37a86fb02f2046c1ee40b38e4e1c2c0a586e30cbe12a4adb809d00ba1c9410b978502aa00c400f827b07ba02cc19385451f4a0d34083827500e23bd408e40b38e16052c04e872501c60d4c059827500e204a20abc7270e16598449b406b9b3637f4393870b0e4a01ac0c4820f004a04840d541559bfa1c9c3928d9b00d6062418d802481cf08ec5eb88a081cb039c07286f50df6111c22296e104620e8c07041439bf60f64393870b031204946e6820f02ce06aa0a0c12503120c6c6e641258e1606240be8dc702de378a035c06b1bd1043601981d70562011a07fc27701fd0386393870b0e4a052c07040cd8026329a040c70b24060a0c605406b9b3605f46fe405d819a043403580e30b5a1c9c37a870b0df21b8c25c86d904ee130425685c9110e04940dc90ad07ba2854223805d010204a60138ca71dea3c12092c277021e062c08ecca71b99046e22083a907b103860048024819b01ac06694cd01c609dc6d7976507ba329c00a80e1022237f40be81971bd216e472640e18dee1bd437d872506aa4964b3e83a10359033607186f70df60d4c13b804d0dba329c04a972b1f320f2c703406b81c60e749ac83230e160a6414a82a7004200c40a680cd1b26366c00a8391269636340358d90819b033406ec70b0025033615380e3194e00cc6d78e0b1b9a06240bb8447014b0e446f04019819a0062021c1ff05c1004e0268013008653b40098043014a04c4023889f10d201349b687370e7241a2021c04d0026557c02694cd01c2004c0ae8047113e1f8c36a87370086049418996af04de2c12052c01301b9001e04880a5015606740d981af000d0386009811b01c1003e00782628237004c0458047113e1fd408e83650daa0fec08d8911028216d41598737025105061b2842d0d563db436192310c6a184431c82a301d6537c0e64129a3f60492091c8b50d66407c3b840d58d6648c406a411d8236011c44f88690026013439b873929da557c7a084712ab2333a08dc013009a03f692982832abd0356134863d0c7e0d4405288d917ed004e06a8625009a022c08e8047114a21fc091873900264ec491089c3130a26e44a489a5271626b2009c04d0116035408e804702461ce40d888a71086227483892310c6218bc30b86250c56273c075801301fa046c09485f5009a09b2094c0190bea33ca091d2310c6218bc30b8bf728e6339407189cf01d648ec052878c823b18bc30b8625009a04c436183651eda1aac091944f0c624c2c0ab823911ba432208dc6d525b2041c08e40d5809a0c5c0948047113e046c06a804d02821ce459d87b51619050631581290236004c37441238d5a1b0c2b082c70c620a7409182bb171104a60ae811b009a189439c81b1189a2cec679862b027e344c9c2411b809a014a077c15d2741035606a93b12eae0a4206ac6b301aa48c4045862f0b0a011c44f87e30c620a9c312804d116a03ac86481410d6e) (ReplayFast.packedGroup 6 0x131400487250dca151435b800b005a1bec385801325b21ccc27683f311664a44037830317962f4465389de8017002437a87250126084c005853d0c0e00446ee8025049a159c00e40258022002c30380930e4a00942b585670aba030c3448289246203a401183410421009600580111bba181c29e82130126002437a8725003b4b6414e961d2ac253ca008c00b0c0e14f400487270e4a00740088309036a22cca4c84e51d16419a00ec00b0c0e14f4004824d0ace4b649a340118016181c37a80050df200442e481c71a5e084c04980090c5657f417d82648023002c30384c50e16172c00980f7003a305c00889bc803b1c2c00584c50c0e03dc00980330b960ba409e89bc8017084c016800500121c940058025005600ec037801d00821b9486784c3003601fc3ae883901c60b6c021803f022e012c2d6854301663842025c6570e1617b2021c025001600ec015801d000a0104261872500121b94016806f219e01fc3ae883901c61514196821313a2010c2d682db2d3601940eb80b3023605e2021c02d00de0b6c38580e1005a01bc2dc81d7016604946fd404180161bd4020403b801600ac10986f50076010629b856b0dae094439a403ba24a002439286e50036045c96c9499000a130c89580090e4a1b9439391250a42095437a802d0df61cccb7383a9011e0982015c00b09621c9c3858725007600b4037847100160acc004870b0e4a12c437286b70082004c015404180120d7201fc02d00de002471e8e271c2636fc187803f05c64512012c00b0426024c00287270dee1c2c3928da11b4614b422c80250d0e1a8417b80ed0ad6369472a84ef09e613c46c48d9f00b244946a684b5090e197c06f81e1029d009601682b300121c9c3858725004a11c425886e50d6e004c015806f007722cc892851f0c5100ae5e894cb17950096002802d1b461c9c38587251b3e0094037804b1b521b5c28c8da5002613c45d44025800a36840048d99224a09dc6c4878d05b603cc94784f500b61d8c6158d8b101e369452c84bb1b4d002e1098005005a002439386fb0e4a1be4012873307e2002c6cc8da11b2a368c6ce8069061e14b401586d704ee52640358da5060a43fc0df8d9f01b2077427880431b2100ae00487251b260c0c059400b8df6009439983f10082002c049856b01860c2c2ae8929095e159c109802d00121c2c392802b220201bc01d8e91014a45145bb8b7116fa1764720400b80821bdc39286a7004a1ccc109800900d60c0c00580b31c11002e10986fb07e200ec005807c807700f401d803f1b6248246e6400b861e00243928303005a01bc867819f00fe1d6c86683450862533439c800a80fb00b40378e211c360c44702803f05ba4512035c6fb07e20024393870b0df2017c459827729321e3431480b1037e43fa020c0630df6001401680250e660fc41098009008201ac86784c300fa02047128e231c5238847138529062213c417082052d363792040c2a5061e1d5c4ab82db0eb609dc8668345086202cc6d7407d800a130c01680250e66002471f8e3b1c7238dc7168e3d1c3a14a418a84f105c20814b4d8de680d71b5c0124041807a010401d8dd9241236ea012c093000a00b4004870b0e4a1b94258856b0aba030c19a8013111a1074718976d07aa009402080ff1c6a000416d875680bb14c460c4039800a397c0e19127013a391a016c70b0072159c2ae80090dee1bd4392805d002600b48b08fef004e00841298e9f06064b8c0528be1182e302461794c506b211d40ec402d80ba00e42b586f50c7e4584016832f2395017601c85670ad6002437a872500d64d7c02e830300fa3a8c17582190e6901f6004872526be0174181803909760a9c2b380050dea1be42e483911c9a020407f406b8dae00e600280090e161c943729187230a4c949af8303004200d412582a70166364c70a8e091c223e7c7038e0b00c614a41868391071a378c706820521560b8487190fb09de121c00e8e0f228e3abc22a8152800b00243858725000a12943728039230e4d7c6c98303019900e600284a91b4e12946d280090e4e1bec38580391b22197c323806b089a2a3cbb680c928d901ae25280090e4a234201cc039000a0274bb284431b3500e610680090e4a129437286f50df600e41d485c5022100e600280092b965db2002c4a5000900561ea8e42800b12a424f8107092e001472d8e65008200e406d81a5002a398201cc0091c821c9413b8aaf05b61d5c7154005800a041c24b8015802a18d480d401580121c949b04005820e16b400487250dca127c25490cf02261c2c002918726be00e400e8303106643ec0098ca700d5001609d8009219e1c2c00a883321f6001403e807f010a05bc0374005800a007201cc009093e1c94372870b230e4d7c1818013194e38548798e0e802b0024867801504ee0b6c00280390252002471f90a31c7900e60048140800b1c9439385190276002401c800500821e3471c8e591c46395c6f58dd9090a149c187818505ca37fa071c00901c6050671c87571c45038e00490cf01c604a63ab8e27214638a200ac009219e0074037812901c60054037807f0eb643343a990bd0f0237b47098e27030a30fc0f3935329024f3c6fb83751c663944218930a825300248678e591cae149c322854c820f002424f84a9219e1c9437281130e16)))) (q (q (ReplayFast.packedGroup 6 0xe4361807b295644d201cc0451906330c01f8a4f1b0a021c6ae80270cce00e46a1808b065201cc3f0826701be54e201cc60d0c2600e407b40739d4a0acc74e835b120e01cc15f856f2cb21fdc1f183fb226a1cd408282d4810f021c06dc63501ed021e3158687007317bc78c803901b2030c043800529ba009c6ae8c83017228ea01cc5ef1e3203a46c28a4f19860d6c01c86b100362d840d18027017201646ae86dd06a641f435b9375185e4c44054946480b315d402c90588073009c661835b0bde02e401c8d5d2a4e15d402cc71520c900e605c85ef29ba330c1ad8d7b1e3203a46c2871b0c7a13a406d86b7293e320c38b925d0ade15cc02c8d43022a00e48428bc081b7348490795c10ae6068c6a18b61022a036a044c13911de17443c8400d801a341c39d8098801b003421880dc801b02d46bd86110066293c006857b01c2330c15481b704ca2dacb0184e3011103866bd801b01b5037602e80dc81bf08bc5e540dd8c2e014402980d081b7190c78c843101a20f7c028861b0c22022c03540d19a0e293c01c823b00824c2406d80d11985036e79888f881a3341c01c80412612189411d8d85185e293c1ef82b50f82035c50483ab01c100e65278d7b01b6330c2c3835b0072357406f930901ba2be404e80e1046e3004a4f8c83004e02e408f80f700064b748fe927501a1038639480e1033e07cc0f88559072e04d498395b507f6326a070cca72979037606e8d7a81bf34846c2846900d2022c07b94dd1fda063442f86b70ffa55b439a40399af600e423480dd801a2be201cc0db0b0e330c52793090c7a4bf436e89b5075656d41fd841b23f6320c3fb87e5194e54e2006cd4301be2d8409c8221001a190c0fc95630186027466193e701ba00e206fc01b001b190c0fc8d43013a04f400680db19863ca49f380f701bb18d46ae400d9a8630bc09e8d2116c2052c04d8221001a1aa4a918ca71df5036e003826481b3293c0648f190c4a21848f0805d133a03dc6908d43011636142b98c57042a03360a4873481931054047913481871054063894300a6022cacb878f010e453205ac6b300d1001e00380b5185d001e5278007165222f4013823519060f540af8bca816b02d435580411e3102d616d824901671aac02040b184e20dca03ac075049d02965cc8ce904de08bc18c8cef28060d6462380470232227a002c00503c5027e00291a8812f00140dd4093800a119a042c00517b502060028b2480ff0014537407d800a3f62039c005227101be0028ff680d700144004069800a4fa2033c00520e90196002899080c700144be405d800a51ca02cc0052f89014e002837c80a3001491a404b800a411a021c00508c501060028f6e807f0014957403d800a51d201dc0050e1100e607b8013013e3ca41904035990635ec6ae85d516c100be002872a805b0014906402b9f3223b2012c0052ea5007645981688037001490c4015822a262a005c35f114500260098009084a4f0438e84230d92250c148800b002a1904ac381151d76569a00ac0050c1a4abc413400ba4621b549a781fc801303bc1ba873902ba2cec0049373158100261ba873902ba014c0048ce90fd622a40968ac080130dd40ae9392800b002c00487250dca12fc0024011a4fa0cac7d4400b800a1c94005805104ee09ec12a950e801700142608011002a04ec2d6813501ba002c3858ef5033200148c0928d07b9005606e800500121c9470b8ca723020c22008c0050e4e1c2c15e87250012004418480dd023900468c080048017027400580050dea1c2c37c84ad098239340cc85ad0b9206e409096bc80171b5c00284c1000a1c9c32f90df0216151400d8e2f0022391c00581a70001004625680048017001408580091c6a392c08086430a52153441b90cd22924d4c70540058016007400280090dea1c9437c80110dca12ec2e48015071e0f6200ac009004a005404e8e34804b002c10c80090e4a1b9429b856b13d212c401680051b4236546cb8d9b1b3e36a411796dc802b1bd400e80050df2002439286e50976172400585ad005a00e400a805d013a000200ac09d1c9d0046399800b8016007401686fb00220324a668014802300240058e37005a38841878d9d01f203943858431068a1f6c87d895724e200f4706816f1bad002e37d800b07e6007401680090e4e1bd4392863d0c6a18ac93e863f0d96027436b80110056113422489d10a3e0f641d480450b720092015c01d0c6a49f436b8011013a16b4005802d000a002437d80c92eda0f548678e4b1c6a37d40008e471c92149c188820301cd0096016870b04ee1264653806f006629f470b401d8dea007418f801d0ace3a8c2ae856b0a6e002c00487270dee1c2c39286f90432474c9e989e90c8208b400986092a0a00d41ea94cd220203fa00ec0090e4a1b94399801d004a002422694cd005a3974bb283dd00c6392c71a8e43000237f429382a50169007639386f90016009430480090e4a1b942a2802d000a1c2c10690130cae1b2c39984c313a200bc28f89cf27ba0072012c0090e4a1b942a2800b005a0014385809700221b2c399863b0c4a03ac076802513a206642f68e651b4e38ac7208e5f1ca6370c6fc82a5061e14a41018b4a804b002439286e5012e1514008863b0d9603ac31280050e16045c6ee8066803b01cc4e9903e8023) (q (ReplayFast.packedGroup 6 0x10c17e800a80ef040c0b54043800a0d3c35980430aba1b9435b80772622030418e4077869e010c359855d0dca1b241a786b3008615743729377190244d403b832d05a901de1a786b326ee32040ca8ea5060a015c45982cb02660f62021c0a101ae4afc2b5855726ee0d3c3598195281e01dc04880430609035e050949f07b102861a780a11ea2028410586b3069e1a1c9bb80d71801030615980c081af0ccc06b823d046e0414003808f178606d40bf40a1a26a065404780a080130024567400580120012039c00900e5033600480cc8173002405c412d8012088a095c009052d04a6004812a811b002404640a38012028a093c00916f5049600482b880670024019412180120742001c0090005047e004822481e3002407840278012009a08ec009194d046e00483ca82330024a6841138012519a088c0092acd043e00496ca821b0024a1e410b8012279a084c0091301041e00489148203002450940ff8012272207ec0091a6103ee0048cae81f300246ab40f380123252077c0091a1d03b60048c5881d3002460440e78012345a072c00919a9038e00489e081c300245a040df80122d7a06ec009162d03660048c5281a3002463140cb80122f12061c009128102fe0048c16817b002460140b78012258a059c009193902660048bf08113002462040878012329203dc009134101c60048be080cf002459f406580122cc202dc009172501560048ba8809b0024610404780122ee2020c009174500e60048b52806b0024593402d80122ec2006c0091699002e0048bd1031e0424002800b198e441c3f3886d2a0e009a005c0090016342c0068415011e009c89a825d00ce3222005c00b2975008638e842508460d7c1f9803f1d8a075404281c08017531c010802d084a1c740068625021a002a016c009298e00345b38c89005a351c5c194d90fd2210c39d8d810c4a03dcb498009000a11d40298d24805b10c4a76800919121894315861301ee358c2ba803f000a30d4aea80b9004d00860048cc7001a2d9c39d8d810c4a09e407b400d801200d4006899b1a8d003600480211b0200b40068cc706b600cc9c3938301ee18d46b14035801230d4002827100120034663802d220e1f9c4368183000900b60048108804300240068cc7013a017461a800504e2441c3f580090c4a03dc663835b0c56358c2ba86f3004d00360168617007e002401080f7005a18ac6b18575186a00d46858005004e02e4aea800d191100d6004802d004203dc02e823b016e571431595cf186a32240cf8d6307560d645e895b30fc241c482c402d84ca4a9ca7640218c4a0192009c6af05861b1ca274009804200240e980128013013400480130042266c0988047113e1f8c08783dd2b221ce446091071921008600980210c2600b4498829080430134004955e803318ec07540178c3e00ba004c009002e0a9c0e58035183d005e00b8047113e21a400c802100820a42010c0090d6611a400940178026005c2bd857d0e0600640048c1f02ba1abc12c833e802f002401c80130012013c02a83dd163e008409a801700e20154023889f0fc609bc88787391719008600b807100260064010829100aa011c44f88692dee11c47a0826f0e722e8200bc0130032008400b829080430154023889f10d2004c00c800904ce526445986750cf619842388fb700e201ec010827b00ae55d402d824307ba032c0e2895480f75264b7b871d00fd01c6023889f10d219ec23880131f6e4db4a3c8055803201c4023889f10d2010613387b0804300840188b5b00a900e660f8331006b01f40ae40199286004a00bc3250013013400b801901fa1ce40044019913e011c60f80b306610026312862b299a03dc05292470aea00243da8be317fe0d6cb2940178676014c0ae8047113e1f8c43482a70522099c0c94009867618ac004861700a20062006c0412b4e109445690450d2e4f02003c20b13b22f1a002c00d0066001c5b08137000a341c10f83c10e763c6404c80f7190a02f4661400d8066001c5b080051a0e087c1e08c8307b60d649b987e10fda00346ae803502b202241c2846b1a86172c30996c308724b347a5400d800a341c39d862b1af5001e00b8cc3000e00e41328005001a049c1ed400d801a005c66180070036587401c82650c563574a6e8617006600141e08b1f190602fc7e94039802e036466140178072017401c862b0072005c12b8c8300663574b3589431a85005e0028c2f00720d6c1ef800d1a0e293c00b871d0c560204918945b0c5e58746c2858729ba273ca938f7910be10ec3fe9662802f320c00b862b1ab9005e0028d0707fa30bc1ef8033002e0edc6c287ef00d61fd437e8b9080e7169496e856f0dfe033407b40399e320016002869b190600e46178bcb194609dc0398d5d0e3618d412087cd00d501ce1ac822f2b661f843f686ab0d8616b438c802704be0a1c17f83871f260fec1b286fd0d425aec7c785b30cfa54f2002c0391b0a021c6ae80051986161c03d8b61179608bc039802680f700e4218801b01a101ce38a866706b630bc5248bcb194656cc62f80fb04d61f9c3f08339067a1ae40d081a30fa621fc46a82df05da1a442bb882301361332002c039185e10c406180051a42023c0688c83004e23e45b08f0f2936026c5e58ca304ee3b2a01cc34f0072023c47c4039949e) (ReplayFast.packedGroup 6 0x1adc0068027001602e41148e45005100b60e08ff5025e00b201ac0270016001405b80ff2a5a0422016d053007500ae13891070fce1f8443f87f306b6058a014c0a50e7603e2009c00500260474137801d001a52c2009c005004e55040028029045e2bdc009402982ca016a009d107011100360298029000a004c0058665001a189407b80e301d218ac073802b016600b41538048805b15d42cb80ec8057189407b800d0c56039c2ba802901d20014009800b0cca00ac07295d5059a03b2015c00d0216023cac288f880530014009800b0cca003431280f7003a01740298db901ca038431580e723c203bc0f48029016600840764013802621840028013003a1614013866300fa18ac006862501ee039c4ce80e501c203b42ba80b306b259640d183fd1249004e355926500de18943158111001a0014073808101d203b4138871906b243c4013400d8c4a13bc006808b0c5e00ac35586c3002629fc1b2944f003a1054025402b8c4a03dc00584cb001a18ac08885f310b221ac002875126da09bc016400d8c4a03dc00286130c56003435b86cb0d921b0c013800b0cc645e42f587330e5a58f472280730ade040404f91bf139e051a006d2650d5600ac2f5800d001500ae93286b3005618bc39a8f57019e3d34624402ba93e4994359870100561cc44a9401389de00d401e8012806b1b0c31584ef0c4a020482e808b0e6a01ac2da842707d20b3c14d8093004e0096a668277023a0f544df40138c4a26742c292250c5e004a006c0050022189407b86650ea20034012803501160444066805f00ae021a01ad1e1004b00340e480050022189434380f70ea20094265866509de00d430994ff2c3a00e40268071017a15d438c81272a7d00e6138809b1d1d00d6002811101fa06c406895d5017d003600280110c4a1a1c07b8751004a199401a811101fa06c4068800d2baa017405f4035800a0044312868701ee0094265866509de190c8f08035013a00cc99b83db00720f7cb0e80631e9e05ec0c081851e4e3dfc74a81db21263dac7738567263a3f94772879d01ea128441c8c551fc500e6332801100fe15d401c809900e202f41ad87190e9d00e62ba866504e2031407995d5011100d60338039006a54a406e405f86b6068c2b4885910be22143fe870d221a0fec066402581ee017c0058079004a040203cc1c900f2109491882a700160854012807f81f6013413880c480f31c7400580cd0ade043404292f32de6521a02fc63124621c7400580f70996017c06685750202239c01c405f8016109402f80530e3a5874318923100ba239ca2d810f02365d5c7cb405f884a48c4153810700ca0d6c10a964901b9009638e8575019a0fec5cf842524620a9c03d8033042a04dc9bf809910b21f94058401f804a007a008c0db00f218ac00894ef004e017c97d94cd10e21fac1b9801b027e543203cc62b002253bc013866300be044c33c80792a250046315871b0af2045400182d7128617bc02f807f0d863db42da808126be00441ea809d000215ac7d580919f5a1914090407f8c56250c114802700be002c26592fb10ce21c483887eb299a53842f94079827a00ca02fc62b04de52c200fc0150452266c05a808b29de017c005801f000a510ca77801506b608a41bb80ca80bf0d9401380050b6a0fec15987cb125e47ea00fc73b133653bc05a80f70ae600541ad8229001604640138667003e036438b925c803f002c07f80270cce266c06a80a501462244002401582ea03ca003c007003a1acc02b807900be00540058429084a266c08a9295045201fc181830714ea4a1c926801f07aa5ecc092407f8d6655ec07b84cb003a266c002826701421c1c1ab870106ce0244238800300fe169a048d33110ce52948388fed1799005602b801500bf015c00e805f01221acc21280ae81231acc03c809106060c1c83b805f00ae001c00e803f085210941ea88b50c7a18e4b0e85410c3e02540f280ab03da05cc1fb81250972294a048c05f00f2015c00e8267007e10a421384250182002c0028097003a1acc11494ef0122030c608875101ed030e01c895101bd025e67280a70d6618f409188b50c3e160404b40c18d6602be1a0898a812b0d9c4dd405f804a025201bcce5018e526445982d102a200dc057805f0a35028610e83f6812b015c00e808c80f301e400383ed229e025203cc07905e60b2400583ed00ae001c00e8005012a07cc0f7861b0c2204d407b8229282a53ba04ac01d0592001403c94cd055e0b1402b8007084a0f541498001025a04847b8873b04de010203cd35f05920cac04a82b300ae0074359803f0852472c37280791802099c03b94cd084a0f54000829f02421cec02040578d66015c399893a80af10a43178ce5116900f68f0808a800f0074003820b069200f2021c28f0185001e00286b3003a082c02b80070142010c96c842b0dca002c35b86c913a203041338bf704850306359840d1fb9028621786cb0dc90246089954729dd01e600586b300f1001e213975100ae010c105801d0d66091c9e38105000e0c1486282670566002c03cc6e500f2001202bc0430416007497340438d66194c017401d8086002c048801d0586015c9bb863b20f1015e9bb8a9c803b0244021800b00a24ddc1a786b3238a474402b80a1243a02d400e40a180ae142ca4c87888123))) (q (q (ReplayFast.packedGroup 5 0x947d580010952024200cc0150012000c7b68034802f0024009800d214a005c004801313aa005c0048013000657f476b40178426005c01680170012004c10981c106ce00c4001800d0e36497c9f54017801a1aac361836508121bf436740158012004c001800d2b2e1054ae28015011e23e436c86df005e1cd42ff8701042657849f74015801202ec00940098012000c153800d004e002c002811d25f621c43f580150d6e3f7415995a7220e0dcc019813700c9005615393c1293e10940244009800648c438e800d0d561b0c7b686d50d360d948eb82190a7a014407585fd007a540a001c003002a1a6c006800912860232004c003002a00241b28f6d0d861acc00b863923a6073200bc0170006005434d9231054e00241b282190d863db4359800d2a0619043b882450a8225b4013811f07ba3e140418f7c802f0054359800d0c6a005a00ac00300123db4359800d002600fc4c59597039e0d02004c71d015a004a001c6b3001a000c380871d0e36029c0098007004e002c00e800501720fcc1f8957b033e3fbc07b809d02520f540788001025a416402c879f10b20da468c40038006004c00480070e69002600180130012250c0638ce50d661adc36b86d9006e468c777831d056600ec1ab80388013000c00995fd0532339401f86b3001a002430f86390192005400c87350c6a027436b86d90c7617fc07583f307ea01dc08b836705ea05cc1e980748033000c0038012802b000c00980c9001a090a004c6b30006004cabd80f7022a001c00e80290e69000e00682a7004201140058027000a000c31c801900920024011957302260054a08402388e212d4a08825b002b21c400a94ef0fd65aba00cc00500420a9c021860f24621acc0308019039a034c05486b7142a27b45da40038006003401082a7008a0014005804904ce008c36c828d0152013407b80270172011a011c003001603dc01380b9000a008402282a70d6600342ae8043039a18f40254003801a00841538045000a002c0248267004e48c4011847100061b5c3718735144e47b2011c0f728220054a86822910ce068c26590710bed000e00686b3002e002c00280270042011402a80530046130c2e5800302225494a77402380420114002800b001a1acc00b82a70092099c928809300462a6c53a4017809e005a02ad61d00420a9c0229287000a009c02983dd1dc9014e0598055213e0392026cce504d1012e0248047801200541ad81a3051e016402340499de2005200cc63924620062015c00b000a02dc015807a808701ec0058043000900f6008800480773b7c60040398016009c00280b9044e0444a4b964e8053) (ReplayFast.packedGroup 3 0xc355800500d2198c00b94ef01ee15cc21884750f96219c43780110e765d14421812b2b41001e0138009002a001c00180d9000a0974020400780120004006801500da06c4045801b01ca02d4003800f01ee002c2b980cc802b0024000800d003e004c153800901e6009c05e80050cc60e62004c001001a00741248013054e1c74918841b293e46cc34d802b0559000e000800d22a5000600c8009002600040638003002a00340138005023a198c97d88710fd65434139822915ee3a4c06c4019801a0054a58401781d2077c07640018032005c399800d004e002400984270852005400191cb147a047404e83d504ee)) (q (ReplayFast.packedGroup 1 0x6001800708620004006801e8007001c2188001001a006c0368003016a003c00280f7001653bc3a8822880070004006806d0036009c003843104ca) (ReplayFast.packedGroup 0 0x7001a009c001801300020014153843104e61cec13895410625)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42538 : (runProg 6 (evenMask 217) (s42538,get4 s42538 0) p42538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h26 h64 h76 h84 h90 h94 h100 h111 h116 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s42538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),Z4590,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,Z5243,Z1559,Z1559⟩,⟨Z2330,Z6330,Z2330,Z2330⟩⟩,⟨⟨(R Z165 u36 36),Z3808,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z917,(R (R Z4760 u76 76) u84 84),Z917,Z917⟩,⟨(R u100 Z1751 100),(R Z5495 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),(R Z4904 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1952,(R Z5636 u124 124),Z1952,Z1952⟩,⟨(R u121 Z2957 121),Z7077,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R Z4364 u124 124),Z553,Z553⟩,⟨Z1359,(R Z5089 u84 84),Z1359,Z1359⟩,⟨(R u121 Z2121 121),(R Z5848 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,Z7448,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R Z4631 u115 115),Z771,Z771⟩,⟨Z1590,(R Z5283 u124 124),Z1590,Z1590⟩,⟨(R u111 Z2428 111),Z6414,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z973,(R Z4806 u76 76),Z973,Z973⟩,⟨(R u100 Z1848 100),Z5544,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2766 u125 125),Z6888,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4138 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z4959,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,(R (R Z5741 u114 114) u124 124),Z1975,Z1975⟩,⟨(R u64 Z3090 64),Z7122,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z602,(R Z4416 u124 124),Z602,Z602⟩,⟨Z1389,(R Z5123 u84 84),Z1389,Z1389⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨Z3452,Z7518,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z806 u76 76),(R Z4668 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1637,(R Z5429 u124 124),Z1637,Z1637⟩,⟨(R u111 Z2449 111),Z6518,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R (R Z4832 u76 76) u114 114),Z1051,Z1051⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5573 u114 114),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2851 u63 63),Z6925,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z462,(R (R Z4184 u84 84) u124 124),Z462,Z462⟩,⟨(R Z1205 u56 56),(R Z5010 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5774 u114 114) u115 115),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3319,Z7207,Z3319,Z3319⟩⟩,⟨⟨Z647,Z4455,Z647,Z647⟩,⟨(R u26 Z1405 26),(R (R Z5173 u84 84) u115 115),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3506,Z7592,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R u65 Z854 65),(R Z4734 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6658,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z328 71),(R Z4035 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z4870 u76 76) u114 114),Z1082,Z1082⟩,⟨Z1911,Z5613,Z1911,Z1911⟩,⟨(R u120 Z2920 120),Z6986,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z517,(R Z4247 u124 124),Z517,Z517⟩,⟨(R u121 Z1276 121),(R (R Z5045 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2070 120),(R (R Z5809 u115 115) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨Z683,(R Z4545 u124 124),Z683,Z683⟩,⟨Z1461,(R Z5220 u124 124),Z1461,Z1461⟩,⟨(R Z2264 u36 36),Z6174,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3563,Z7747,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4602 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u63 63),(R Z5266 u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2346 u125 125),Z6358,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R (R (R Z4766 u76 76) u84 84) u124 124),Z935,Z935⟩,⟨Z1765,(R Z5504 u124 124),Z1765,Z1765⟩,⟨Z2735,Z6808,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),(R Z4099 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),(R (R Z4919 u84 84) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,(R (R Z5645 u115 115) u124 124),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z7088,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z557,Z4383,Z557,Z557⟩,⟨Z1369,(R Z5098 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7491,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,(R Z4643 u124 124),Z780,Z780⟩,⟨(R u127 Z1595 127),(R Z5293 u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2432 111),Z6430,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨Z981,(R Z4816 u76 76),Z981,Z981⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5553 u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2771 u125 125),Z6892,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4151 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z4966,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5754,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),Z7133,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,Z4436,Z621,Z621⟩,⟨Z1393,(R (R Z5146 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨Z3469,Z7525,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u76 76),(R (R Z4685 u114 114) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5435,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u64 Z2473 64),Z6546,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4000 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1058,(R Z4852 u76 76),Z1058,Z1058⟩,⟨Z1874,Z5598,Z1874,Z1874⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6938,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4204,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u120 Z1212 120),(R Z5016 u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2052 u36 36),Z5789,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4464 u124 124),Z652,Z652⟩,⟨(R u26 Z1409 26),(R (R Z5179 u84 84) u114 114),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2239,Z6106,Z2239,Z2239⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z866 26),(R Z4742 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u65 Z1701 65),(R Z5476 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z6723,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4043 u76 76) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1099 u54 54),(R Z4876 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1921,(R Z5619 u114 114),Z1921,Z1921⟩,⟨(R u57 Z2940 57),Z6996,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,Z4319,Z535,Z535⟩,⟨(R u26 Z1296 26),(R Z5058 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u100 Z2074 100),Z5819,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩,⟨⟨Z691,Z4554,Z691,Z691⟩,⟨Z1484,Z5227,Z1484,Z1484⟩,⟨(R u100 Z2273 100),Z6194,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3569,Z7759,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4615 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,(R Z5271 u114 114),Z1581,Z1581⟩,⟨(R u126 Z2384 126),Z6374,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z4775 u76 76),Z943,Z943⟩,⟨(R Z1789 u36 36),(R Z5515 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6829,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4114 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5718,Z1965,Z1965⟩,⟨(R u57 Z3021 57),Z7094,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z561,Z4394,Z561,Z561⟩,⟨Z1375,(R (R Z5109 u84 84) u114 114),Z1375,Z1375⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨Z3439,Z7495,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,(R Z4652 u114 114),Z787,Z787⟩,⟨Z1606,(R Z5303 u115 115),Z1606,Z1606⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6462,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R Z992 u52 52),(R (R Z4820 u76 76) u114 114),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5559,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6896,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z4977 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5759 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7163,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z629,Z4442,Z629,Z629⟩,⟨(R u26 Z1397 26),(R (R Z5155 u84 84) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z3473,Z7568,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R Z4695 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5439,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2482 111),Z6578,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4014 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R Z4860 u76 76),Z1070,Z1070⟩,⟨Z1897,(R Z5602 u114 114),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6953,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4218,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u120 Z1224 120),Z5025,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2058,(R Z5796 u114 114),Z2058,Z2058⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩,⟨⟨Z663,Z4522,Z663,Z663⟩,⟨Z1414,(R (R Z5188 u84 84) u124 124),Z1414,Z1414⟩,⟨Z2246,Z6122,Z2246,Z2246⟩,⟨Z3530,Z7646,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u26 Z882 26),(R (R Z4749 u76 76) u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1712,(R Z5482 u114 114),Z1712,Z1712⟩,⟨(R (R Z2556 u114 114) u115 115),Z6744,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z336 7),Z4064,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R (R Z4884 u76 76) u115 115),Z1103,Z1103⟩,⟨Z1925,Z5625,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7027,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4340,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5063 u84 84),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5828 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,Z7401,Z3386,Z3386⟩⟩,⟨⟨(R Z701 u94 94),Z4564,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5233 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,Z6238,Z2313,Z2313⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z4626 u114 114),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1585,Z5278,Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z6398,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z4782 u76 76) u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1817 u115 115),Z5535,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2757,Z6884,Z2757,Z2757⟩⟩,⟨⟨Z387,(R Z4124 u84 84),Z387,Z387⟩,⟨(R u7 Z1145 7),Z4952,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1971,(R Z5730 u124 124),Z1971,Z1971⟩,⟨(R u57 Z3034 57),Z7110,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z565,Z4407,Z565,Z565⟩,⟨Z1384,(R Z5118 u84 84),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z5986,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3446,Z7508,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z799,Z4659,Z799,Z799⟩,⟨(R u64 Z1615 64),Z5423,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6502,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z297,(R Z3974 u76 76),Z297,Z297⟩,⟨Z1046,(R Z4827 u76 76),Z1046,Z1046⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5567 u115 115),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2837,Z6907,Z2837,Z2837⟩⟩,⟨⟨Z453,(R (R Z4172 u84 84) u115 115),Z453,Z453⟩,⟨Z1183,Z4984,Z1183,Z1183⟩,⟨(R u71 Z2013 71),(R Z5768 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7202,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z637,(R Z4448 u114 114),Z637,Z637⟩,⟨Z1401,(R (R Z5163 u84 84) u124 124),Z1401,Z1401⟩,⟨(R u111 Z2222 111),Z6062,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z4714 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5462 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2489 111),Z6610,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4026 u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R Z4864 u76 76),Z1075,Z1075⟩,⟨Z1902,Z5609,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6972,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z503,Z4228,Z503,Z503⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5036 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2064 120),(R (R Z5802 u114 114) u115 115),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3355,Z7297,Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4530 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5214,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2254,Z6138,Z2254,Z2254⟩,⟨Z3545,Z7737,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z158,Z3801,Z158,Z158⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4755 u76 76) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1735 u36 36),(R Z5489 u115 115),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6767,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,(R (R (R Z4892 u76 76) u114 114) u124 124),Z1112,Z1112⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5630 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7058,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z549,Z4354,Z549,Z549⟩,⟨Z1347,(R (R Z5067 u84 84) u114 114),Z1347,Z1347⟩,⟨(R u121 Z2112 121),(R Z5839 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,Z7428,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4575,Z705,Z705⟩,⟨(R Z1499 u125 125),Z5239,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6278,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),Z4594,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,(R Z5245 u124 124),Z1564,Z1564⟩,⟨(R u111 Z2332 111),Z6334,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R Z166 u36 36),Z3809,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z921,(R (R Z4761 u76 76) u84 84),Z921,Z921⟩,⟨(R u100 Z1753 100),(R (R Z5497 u114 114) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2635 u52 52),Z6796,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4094,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),(R Z4908 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,(R (R Z5638 u114 114) u115 115),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7078,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z554,Z4371,Z554,Z554⟩,⟨Z1363,(R Z5092 u84 84),Z1363,Z1363⟩,⟨(R u121 Z2123 121),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,Z7449,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,Z4635,Z774,Z774⟩,⟨Z1591,Z5285,Z1591,Z1591⟩,⟨(R u111 Z2429 111),Z6418,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨Z975,(R Z4809 u76 76),Z975,Z975⟩,⟨(R u100 Z1849 100),(R Z5545 u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2767 u125 125),Z6889,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4139 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z4960 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,(R (R Z5745 u115 115) u124 124),Z1976,Z1976⟩,⟨(R (R Z3095 u52 52) u58 58),Z7123,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z609,Z4425,Z609,Z609⟩,⟨Z1390,(R (R Z5125 u84 84) u124 124),Z1390,Z1390⟩,⟨Z2183,Z6006,Z2183,Z2183⟩,⟨Z3454,Z7522,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u76 76),(R (R Z4675 u114 114) u115 115),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1638,Z5432,Z1638,Z1638⟩,⟨Z2454,Z6534,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),(R Z3996 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,(R Z4834 u76 76),Z1053,Z1053⟩,⟨(R u100 Z1866 100),(R (R Z5575 u114 114) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6926,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z473,Z4196,Z473,Z473⟩,⟨(R Z1206 u56 56),Z5012,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R (R Z5777 u114 114) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7208,Z3321,Z3321⟩⟩,⟨⟨Z649,Z4456,Z649,Z649⟩,⟨(R u26 Z1406 26),(R Z5174 u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u111 Z2232 111),Z6086,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3512,Z7593,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z4736 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5471 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4036 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z4871 u76 76) u115 115),Z1088,Z1088⟩,⟨Z1914,(R Z5615 u124 124),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6988,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z518,(R Z4248 u124 124),Z518,Z518⟩,⟨(R u121 Z1277 121),(R Z5047 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R Z5812 u124 124),Z2071,Z2071⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩,⟨⟨Z685,(R Z4546 u124 124),Z685,Z685⟩,⟨(R (R Z1469 u30 30) u61 61),Z5222,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2266 u36 36),Z6178,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R Z4603 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u63 63),Z5268,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2377 126),Z6362,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R Z4770 u76 76),Z938,Z938⟩,⟨Z1779,Z5511,Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),Z6810,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4100 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,Z4922,Z1129,Z1129⟩,⟨Z1959,(R Z5648 u124 124),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7089,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨Z1370,(R (R Z5100 u84 84) u124 124),Z1370,Z1370⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨Z3430,Z7492,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z782,(R Z4644 u124 124),Z782,Z782⟩,⟨(R u127 Z1597 127),Z5294,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6434,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z982,(R Z4817 u76 76),Z982,Z982⟩,⟨(R u100 Z1853 100),(R Z5554 u115 115),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6893,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z4968,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5755 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7136,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z625,Z4439,Z625,Z625⟩,⟨Z1394,(R Z5148 u84 84),Z1394,Z1394⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨Z3470,Z7526,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R (R Z4686 u114 114) u124 124),Z811,Z811⟩,⟨(R (R Z1655 u94 94) u128 128),Z5436,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u64 Z2474 64),Z6550,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4006 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,(R (R Z4853 u76 76) u114 114),Z1060,Z1060⟩,⟨Z1879,Z5599,Z1879,Z1879⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6946,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4211,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u120 Z1217 120),Z5017,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5790 u114 114),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3328,Z7238,Z3328,Z3328⟩⟩,⟨⟨Z653,Z4514,Z653,Z653⟩,⟨(R u26 Z1410 26),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 Z875 26),(R Z4744 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u65 Z1703 65),Z5477,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),Z6731,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4044 u76 76) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4877 u76 76) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1922,(R Z5620 u115 115),Z1922,Z1922⟩,⟨(R u57 Z2941 57),Z6997,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4320,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u26 Z1302 26),(R Z5059 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z5821 u124 124),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩,⟨⟨Z693,Z4558,Z693,Z693⟩,⟨Z1485,Z5228,Z1485,Z1485⟩,⟨(R u100 Z2279 100),Z6202,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,Z7765,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z4616 u124 124),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1582,(R Z5272 u115 115),Z1582,Z1582⟩,⟨(R u126 Z2386 126),Z6378,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),(R Z4777 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1790 u36 36),Z5517,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2745 u61 61),Z6833,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4115 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R Z4931 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R Z5719 u114 114),Z1966,Z1966⟩,⟨(R u57 Z3022 57),Z7097,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z562,Z4396,Z562,Z562⟩,⟨Z1376,(R (R Z5113 u84 84) u124 124),Z1376,Z1376⟩,⟨(R (R Z2157 u46 46) u58 58),Z5974,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3441,Z7500,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,(R Z4654 u115 115),Z788,Z788⟩,⟨Z1611,(R (R Z5305 u115 115) u124 124),Z1611,Z1611⟩,⟨(R u111 Z2438 111),Z6470,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z294,(R Z3903 u84 84),Z294,Z294⟩,⟨Z1023,(R (R Z4821 u76 76) u115 115),Z1023,Z1023⟩,⟨(R u100 Z1857 100),(R Z5560 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6897,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z436,(R Z4164 u84 84),Z436,Z436⟩,⟨(R u71 Z1175 71),Z4980,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7176,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z631,Z4443,Z631,Z631⟩,⟨(R u26 Z1398 26),(R Z5158 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨Z3475,Z7578,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R (R Z4702 u115 115) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨(R u111 Z2484 111),Z6586,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4018 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R Z4861 u76 76),Z1072,Z1072⟩,⟨Z1898,(R Z5603 u115 115),Z1898,Z1898⟩,⟨(R u120 Z2907 120),Z6955,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z497,Z4222,Z497,Z497⟩,⟨(R u120 Z1228 120),(R Z5027 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2059 120),(R Z5797 u115 115),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3351,Z7253,Z3351,Z3351⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4524,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5208,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z6126,Z2248,Z2248⟩,⟨Z3531,Z7648,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨Z887,(R (R Z4751 u76 76) u84 84),Z887,Z887⟩,⟨Z1718,Z5484,Z1718,Z1718⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6749,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4071,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z4885 u76 76),Z1105,Z1105⟩,⟨Z1928,(R Z5626 u114 114),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7038,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4342,Z545,Z545⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),(R Z5064 u84 84),(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R (R Z5830 u115 115) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7413,Z3388,Z3388⟩⟩,⟨⟨(R Z702 u94 94),(R Z4566 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5236,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6246,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z4627 u114 114),Z758,Z758⟩,⟨(R u127 Z1586 127),(R Z5279 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2393 126),Z6402,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R Z969 u115 115),(R Z4800 u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u100 Z1845 100),(R Z5536 u114 114),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2758,Z6885,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R Z4130 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z4953,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,(R Z5732 u114 114),Z1972,Z1972⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7112,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z566,Z4408,Z566,Z566⟩,⟨Z1386,(R Z5119 u84 84),Z1386,Z1386⟩,⟨Z2171,Z5990,Z2171,Z2171⟩,⟨Z3447,Z7512,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z4660,Z800,Z800⟩,⟨(R u64 Z1616 64),Z5424,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6506,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z298,(R Z3976 u76 76),Z298,Z298⟩,⟨Z1047,(R Z4828 u76 76),Z1047,Z1047⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5568,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2848 u56 56),Z6919,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4176 u84 84),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1193,(R Z4985 u114 114),Z1193,Z1193⟩,⟨(R u71 Z2016 71),(R Z5769 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7203,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z641,(R Z4450 u115 115),Z641,Z641⟩,⟨Z1402,(R (R Z5166 u84 84) u114 114),Z1402,Z1402⟩,⟨Z2224,Z6070,Z2224,Z2224⟩,⟨Z3501,Z7589,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z4715 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1675 1),Z5464,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2493,Z6614,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4028 u76 76) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R (R Z4866 u76 76) u124 124),Z1076,Z1076⟩,⟨Z1903,Z5610,Z1903,Z1903⟩,⟨(R u120 Z2914 120),Z6974,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z512,(R Z4234 u115 115),Z512,Z512⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5037 u115 115),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z2067 100),(R Z5803 u114 114),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3357,Z7308,Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z4531 u114 114),Z679,Z679⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5215,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2255,Z6142,Z2255,Z2255⟩,⟨Z3547,Z7742,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3803,Z162,Z162⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4757 u76 76) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1740 100),Z5490,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6783,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R Z4894 u76 76) u115 115),Z1114,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5632 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7068,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,Z4356,Z550,Z550⟩,⟨Z1349,(R Z5069 u84 84),Z1349,Z1349⟩,⟨(R u121 Z2115 121),(R (R Z5841 u114 114) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z7445,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R Z4582 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R (R Z2321 u47 47) u61 61),Z6294,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z4598 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5261,Z1574,Z1574⟩,⟨(R u111 Z2334 111),Z6350,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3818,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z924,(R (R (R Z4762 u76 76) u84 84) u114 114),Z924,Z924⟩,⟨Z1756,(R Z5499 u115 115),Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z6800,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R Z4914 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1955,(R Z5639 u114 114),Z1955,Z1955⟩,⟨(R u121 Z2962 121),Z7082,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,Z4372,Z555,Z555⟩,⟨Z1364,(R Z5095 u84 84),Z1364,Z1364⟩,⟨(R u121 Z2125 121),(R (R Z5858 u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,Z7452,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,Z4636,Z777,Z777⟩,⟨(R u127 Z1592 127),(R Z5290 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6422,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨Z976,(R (R Z4811 u76 76) u124 124),Z976,Z976⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5549 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2769 u125 125),Z6890,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4148 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z4962,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5748 u124 124),Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z7130,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,Z4428,Z615,Z615⟩,⟨Z1391,(R Z5141 u84 84),Z1391,Z1391⟩,⟨Z2185,Z6010,Z2185,Z2185⟩,⟨Z3456,Z7523,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,(R Z4678 u114 114),Z808,Z808⟩,⟨Z1640,Z5433,Z1640,Z1640⟩,⟨(R u64 Z2471 64),Z6538,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3997 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R (R Z4836 u76 76) u124 124),Z1054,Z1054⟩,⟨Z1871,(R (R Z5579 u115 115) u124 124),Z1871,Z1871⟩,⟨(R u120 Z2854 120),Z6931,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨(R Z1207 u56 56),Z5014,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5781 u115 115) u124 124),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3322,Z7217,Z3322,Z3322⟩⟩,⟨⟨Z650,(R Z4462 u124 124),Z650,Z650⟩,⟨(R u26 Z1407 26),(R (R Z5176 u84 84) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u111 Z2233 111),Z6098,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3517,Z7596,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R Z4737 u76 76),Z859,Z859⟩,⟨(R u65 Z1698 65),Z5474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6674,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4041 u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z4872 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,Z5617,Z1919,Z1919⟩,⟨(R (R u120 Z2928 120) u128 128),Z6993,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z519,Z4316,Z519,Z519⟩,⟨(R u121 Z1279 121),(R (R Z5049 u115 115) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),(R Z5817 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3376,Z7333,Z3376,Z3376⟩⟩,⟨⟨Z687,(R Z4547 u124 124),Z687,Z687⟩,⟨(R (R Z1470 u30 30) u61 61),Z5224,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2269,Z6182,Z2269,Z2269⟩,⟨Z3566,Z7754,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u111 (R u71 Z740 71) 111),Z4606,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1579 u63 63),Z5269,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2380 126),Z6366,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R Z4771 u76 76),Z940,Z940⟩,⟨(R Z1787 u36 36),Z5513,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6812,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,(R Z5711 u114 114),Z1960,Z1960⟩,⟨Z3018,Z7090,Z3018,Z3018⟩⟩,⟨⟨Z559,Z4388,Z559,Z559⟩,⟨Z1372,(R Z5102 u84 84),Z1372,Z1372⟩,⟨Z2138,Z5962,Z2138,Z2138⟩,⟨Z3433,Z7493,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z783,(R Z4650 u114 114),Z783,Z783⟩,⟨(R u127 Z1598 127),(R Z5296 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2434 111),Z6450,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z984,(R Z4818 u76 76),Z984,Z984⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5555,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2806 126),Z6894,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4158 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z4970,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5756 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7154,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z626,Z4440,Z626,Z626⟩,⟨(R u26 Z1395 26),(R Z5150 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z3471,Z7527,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R (R Z4687 u114 114) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5437 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6554,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4010 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R (R Z4857 u76 76) u124 124),Z1064,Z1064⟩,⟨Z1893,Z5600,Z1893,Z1893⟩,⟨(R u127 Z2865 127),Z6949,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4212,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1222,(R Z5019 u124 124),Z1222,Z1222⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5791 u115 115),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3337,Z7250,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4516,Z654,Z654⟩,⟨Z1411,(R (R Z5183 u84 84) u115 115),Z1411,Z1411⟩,⟨Z2243,Z6114,Z2243,Z2243⟩,⟨Z3525,Z7637,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,(R (R Z4745 u76 76) u114 114),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5479 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6733,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,(R Z4052 u84 84),Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4881 u76 76) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z5621,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z7017,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4328,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z5060 u84 84),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨(R u120 Z2076 120),(R (R Z5823 u114 114) u115 115),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3384,Z7357,Z3384,Z3384⟩⟩,⟨⟨Z696,Z4560,Z696,Z696⟩,⟨Z1487,(R Z5229 u114 114),Z1487,Z1487⟩,⟨(R (R Z2291 u76 76) u124 124),Z6210,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z4622,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),Z5273,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2388 126),Z6382,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z4778 u76 76) u114 114),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1791,(R Z5519 u124 124),Z1791,Z1791⟩,⟨Z2748,Z6842,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z370 71),(R Z4116 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),Z4933,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R Z5720 u115 115),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z7101,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z563,(R Z4399 u114 114),Z563,Z563⟩,⟨Z1379,(R Z5116 u84 84),Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),Z5978,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,Z7502,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z794,(R Z4655 u115 115),Z794,Z794⟩,⟨Z1612,(R Z5308 u124 124),Z1612,Z1612⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6494,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z295,(R Z3955 u115 115),Z295,Z295⟩,⟨Z1032,(R Z4822 u76 76),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5564 u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R (R Z4167 u84 84) u114 114),Z440,Z440⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨(R u71 Z2010 71),(R Z5762 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7192,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4446 u114 114),Z632,Z632⟩,⟨Z1399,(R (R Z5159 u84 84) u114 114),Z1399,Z1399⟩,⟨(R Z2212 u47 47),Z6054,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3489,Z7580,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R Z4703 u115 115) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5457,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2485 111),Z6602,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4022 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,(R (R Z4862 u76 76) u114 114),Z1073,Z1073⟩,⟨Z1899,(R Z5606 u124 124),Z1899,Z1899⟩,⟨(R u120 Z2908 120),Z6961,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨(R Z1229 u84 84),(R Z5030 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2061 100),Z5798,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3352,Z7256,Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4526,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5209,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨Z3533,Z7691,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z153,Z3786,Z153,Z153⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4753 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1729,(R Z5486 u124 124),Z1729,Z1729⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6754,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4078,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R Z4887 u76 76) u124 124),Z1108,Z1108⟩,⟨Z1931,(R Z5627 u115 115),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z7043,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,Z4344,Z547,Z547⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z5833 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,Z7417,Z3390,Z3390⟩⟩,⟨⟨(R Z703 u94 94),(R Z4567 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5237,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6254,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z761,(R Z4628 u114 114),Z761,Z761⟩,⟨(R u127 Z1588 127),(R Z5280 u115 115),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),Z6406,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨Z971,(R Z4803 u76 76),Z971,Z971⟩,⟨(R u100 Z1846 100),(R Z5540 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2761,Z6886,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R Z4131 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z4956,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,(R Z5733 u115 115),Z1973,Z1973⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7113,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z569,(R Z4414 u124 124),Z569,Z569⟩,⟨Z1387,(R Z5120 u84 84),Z1387,Z1387⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨Z3449,Z7516,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z804,(R Z4666 u124 124),Z804,Z804⟩,⟨Z1623,(R Z5425 u114 114),Z1623,Z1623⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6510,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3978 u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R Z4829 u76 76),Z1049,Z1049⟩,⟨(R u100 Z1862 100),(R Z5570 u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6920,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4182 u84 84) u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1194,Z4987,Z1194,Z1194⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5770,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3317,Z7205,Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4451 u115 115),Z644,Z644⟩,⟨Z1403,(R (R Z5170 u84 84) u124 124),Z1403,Z1403⟩,⟨(R u111 Z2226 111),Z6074,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3503,Z7590,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R Z4716 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6626,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4030 u76 76) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z4868 u76 76),Z1077,Z1077⟩,⟨Z1905,(R Z5611 u114 114),Z1905,Z1905⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6976,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z514,Z4239,Z514,Z514⟩,⟨(R u57 Z1248 57),Z5038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z5805 u114 114) u124 124),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨Z680,Z4539,Z680,Z680⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5216 u114 114),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2258,Z6150,Z2258,Z2258⟩,⟨Z3548,Z7743,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3805,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4758 u76 76) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1743,(R Z5492 u124 124),Z1743,Z1743⟩,⟨Z2625,Z6789,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R (R (R Z4896 u76 76) u115 115) u124 124),Z1118,Z1118⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5633 u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7072,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z551,(R Z4362 u124 124),Z551,Z551⟩,⟨Z1352,(R (R Z5071 u84 84) u124 124),Z1352,Z1352⟩,⟨(R u121 Z2117 121),(R Z5843 u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,Z7446,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R Z4583 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z5241 u114 114),Z1554,Z1554⟩,⟨(R u111 Z2323 111),Z6310,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4599 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1576 u63 63),(R Z5262 u114 114),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u111 Z2336 111),Z6354,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z926,(R (R Z4764 u76 76) u84 84),Z926,Z926⟩,⟨(R Z1763 u114 114),(R (R Z5501 u115 115) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2719,Z6807,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R Z4098 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),(R (R Z4915 u84 84) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1956,(R (R Z5641 u114 114) u124 124),Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z7087,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z556,Z4380,Z556,Z556⟩,⟨Z1365,(R (R Z5096 u84 84) u114 114),Z1365,Z1365⟩,⟨(R u121 Z2126 121),(R (R Z5864 u115 115) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,(R Z4642 u124 124),Z779,Z779⟩,⟨(R u127 Z1594 127),(R Z5292 u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2431 111),Z6426,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,⟨Z978,(R Z4813 u76 76),Z978,Z978⟩,⟨(R u100 Z1851 100),Z5552,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2770 u125 125),Z6891,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z4964 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z7131,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,Z4431,Z620,Z620⟩,⟨Z1392,(R (R Z5142 u84 84) u114 114),Z1392,Z1392⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3458,Z7524,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u76 76),(R Z4679 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1649,Z5434,Z1649,Z1649⟩,⟨Z2472,Z6542,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z314 7),(R Z3998 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R Z4850 u76 76),Z1056,Z1056⟩,⟨Z1873,(R Z5582 u124 124),Z1873,Z1873⟩,⟨(R u120 Z2855 120),Z6936,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4203,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1210,(R Z5015 u114 114),Z1210,Z1210⟩,⟨Z2030,(R Z5784 u124 124),Z2030,Z2030⟩,⟨Z3323,Z7223,Z3323,Z3323⟩⟩,⟨⟨Z651,(R Z4463 u124 124),Z651,Z651⟩,⟨(R u26 Z1408 26),(R (R (R Z5178 u84 84) u114 114) u115 115),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u111 Z2234 111),Z6102,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3519,Z7599,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z4741 u76 76),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5475 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u76 76) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4874 u76 76) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1920,Z5618,Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z6995,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨(R u121 Z1280 121),(R Z5052 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5818 u115 115),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3378,Z7337,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4548 u124 124),Z689,Z689⟩,⟨(R (R Z1472 u30 30) u61 61),Z5225,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2270 100),Z6190,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3568,Z7755,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4614 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z5270,Z1580,Z1580⟩,⟨(R u126 Z2382 126),Z6370,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z942,(R Z4774 u76 76),Z942,Z942⟩,⟨(R Z1788 u36 36),Z5514,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6823,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z4927,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,(R Z5715 u124 124),Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z7091,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z560,Z4391,Z560,Z560⟩,⟨Z1373,(R Z5108 u84 84),Z1373,Z1373⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨Z3437,Z7494,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z784,(R Z4651 u114 114),Z784,Z784⟩,⟨Z1600,(R (R Z5301 u114 114) u124 124),Z1600,Z1600⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6454,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z987,(R Z4819 u76 76),Z987,Z987⟩,⟨(R u100 Z1855 100),(R Z5557 u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4160 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z4973 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3255 127),Z7158,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z628,Z4441,Z628,Z628⟩,⟨(R u26 Z1396 26),(R (R Z5151 u84 84) u114 114),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨Z3472,Z7530,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R (R Z4688 u114 114) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u128 128),(R Z5438 u115 115),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u111 Z2481 111),Z6566,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4012 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,(R Z4859 u76 76),Z1067,Z1067⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨(R u127 Z2866 127),Z6951,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z491 u90 90),Z4214,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u120 Z1223 120),(R Z5023 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5794 u124 124),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3339,Z7251,Z3339,Z3339⟩⟩,⟨⟨Z657,Z4518,Z657,Z657⟩,⟨Z1412,(R (R (R Z5185 u84 84) u115 115) u124 124),Z1412,Z1412⟩,⟨Z2245,Z6118,Z2245,Z2245⟩,⟨Z3527,Z7639,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u26 Z879 26),(R Z4747 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1706,Z5481,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6738,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4056,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4883 u76 76) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z5623 u124 124),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7023,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4330,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z5062 u84 84),(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨Z2083,(R (R Z5826 u114 114) u124 124),Z2083,Z2083⟩,⟨Z3385,Z7358,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u94 94),Z4562,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,Z5231,Z1490,Z1490⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u111 (R u71 Z749 71) 111),Z4624,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1584,(R Z5275 u124 124),Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z6386,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z4779 u76 76) u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u100 Z1793 100),Z5532,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2749,Z6844,Z2749,Z2749⟩⟩,⟨⟨Z386,(R Z4123 u84 84),Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z4935 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5723 u124 124),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z7103,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,(R Z4404 u115 115),Z564,Z564⟩,⟨Z1381,(R Z5117 u84 84),Z1381,Z1381⟩,⟨(R Z2160 u58 58),Z5982,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,Z4658,Z798,Z798⟩,⟨Z1614,Z5421,Z1614,Z1614⟩,⟨(R u111 Z2440 111),Z6498,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨Z296,(R Z3967 u124 124),Z296,Z296⟩,⟨Z1044,(R (R Z4824 u76 76) u124 124),Z1044,Z1044⟩,⟨(R u100 Z1859 100),(R Z5566 u114 114),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2825,Z6901,Z2825,Z2825⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4170 u84 84) u115 115),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1182,Z4982,Z1182,Z1182⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5766 u124 124),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7198,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z635,(R Z4447 u114 114),Z635,Z635⟩,⟨Z1400,(R (R Z5160 u84 84) u115 115),Z1400,Z1400⟩,⟨(R u111 Z2220 111),Z6058,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R Z4704 u115 115) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2487 111),Z6606,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4024 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z4863 u76 76) u115 115),Z1074,Z1074⟩,⟨Z1900,Z5608,Z1900,Z1900⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6965,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z500,Z4226,Z500,Z500⟩,⟨Z1235,(R Z5034 u124 124),Z1235,Z1235⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z5800 u124 124),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3353,Z7295,Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4528,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5212,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2252,Z6134,Z2252,Z2252⟩,⟨Z3534,Z7693,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4754 u76 76) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1734 u36 36),(R Z5488 u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6760,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z4080,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1109,(R (R Z4890 u76 76) u114 114),Z1109,Z1109⟩,⟨Z1937,Z5628,Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z7049,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z548,(R Z4347 u114 114),Z548,Z548⟩,⟨Z1346,(R Z5066 u84 84),Z1346,Z1346⟩,⟨(R u57 Z2097 57),(R (R Z5838 u114 114) u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3412,Z7418,Z3412,Z3412⟩⟩,⟨⟨(R Z704 u94 94),(R Z4570 u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5238,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6270,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R Z4630 u115 115),Z770,Z770⟩,⟨(R u127 Z1589 127),Z5281,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2396,Z6410,Z2396,Z2396⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨Z972,(R Z4804 u76 76),Z972,Z972⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5542,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2764,Z6887,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z4957,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,(R Z5736 u124 124),Z1974,Z1974⟩,⟨(R u121 Z3060 121),Z7120,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R Z4415 u124 124),Z599,Z599⟩,⟨Z1388,(R (R Z5121 u84 84) u114 114),Z1388,Z1388⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨Z3451,Z7517,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z805 u76 76),(R Z4667 u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u64 Z1626 64),Z5427,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6514,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3980 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R Z4831 u76 76),Z1050,Z1050⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5572 u114 114) u115 115),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6922,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4183 u84 84) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1203,(R Z4989 u124 124),Z1203,Z1203⟩,⟨(R u71 Z2019 71),(R Z5772 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z7206,Z3318,Z3318⟩⟩,⟨⟨Z646,Z4454,Z646,Z646⟩,⟨Z1404,(R (R Z5172 u84 84) u114 114),Z1404,Z1404⟩,⟨(R u111 Z2228 111),Z6078,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R (R Z4733 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5467 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z6638,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4034 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z4869 u76 76),Z1079,Z1079⟩,⟨Z1909,(R Z5612 u115 115),Z1909,Z1909⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6978,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z515,(R Z4246 u124 124),Z515,Z515⟩,⟨(R u121 Z1274 121),(R Z5040 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2069 100),(R Z5807 u115 115),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3372,Z7322,Z3372,Z3372⟩⟩,⟨⟨Z682,Z4540,Z682,Z682⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨Z2261,Z6154,Z2261,Z2261⟩,⟨Z3550,Z7744,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3806,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4759 u76 76) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z1749 100),(R (R Z5494 u114 114) u115 115),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2629,Z6793,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z4090,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,(R (R Z4899 u76 76) u124 124),Z1121,Z1121⟩,⟨Z1951,Z5634,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7076,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z552,(R Z4363 u124 124),Z552,Z552⟩,⟨Z1358,(R Z5088 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R (R Z5845 u115 115) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3420,Z7447,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z713 7),(R Z4584 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,(R Z5242 u115 115),Z1558,Z1558⟩,⟨(R u111 Z2325 111),Z6318,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42538 ok42538)
