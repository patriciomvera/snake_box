import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s39196 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7453340364479616499720) (lf 286725)) (node (lf 127005875298467) (lf 9150503880653881835548) (lf 7674728328156437577760) (lf 127005875298467)) (node (lf 44535120453701) (lf 981890280339488832) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603336999258325028) (lf 1130514567211335702) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479126669) (lf 3342703) (lf 738667308461096972) (lf 112710479126669)) (node (lf 12819226795) (lf 8412679162496524402732) (lf 792726996664057898) (lf 12819226795)) (node (lf 130306155323595) (lf 1026932872743518284) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076801099) (lf 1130507971215212582) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5838921751) (lf 900822189384204346) (lf 1044916484390191124) (lf 5838921751)) (node (lf 855784546461073558) (lf 8634085131775761973300) (lf 8560289157077627813956) (lf 855784546461073558)) (node (lf 8043744303020015894674) (lf 1035947769519194202) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 119856096477274) (lf 8191246163922941165590) (lf 1318945)) (node (lf 106115691323553) (lf 9150611981338590085174) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224362949183415074970) (lf 1103492968507588616) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 675614714654539784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3195211) (lf 8191291192222633558024) (lf 1335443)) (node (lf 127554490237064) (lf 9150593952646429409308) (lf 8560054952304818077732) (lf 127554490237064)) (node (lf 13490512069) (lf 1116998269160849472) (lf 13490512069) (lf 13490512069)) (node (lf 56631493189671) (lf 1130511268944838682) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 3219847) (lf 882782497342423052) (lf 1433735)) (node (lf 106114751766673) (lf 1035922479812231212) (lf 8560289142783976652842) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 8634085149367948017748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 138000118251562) (lf 15906676941) (lf 15906676941))) (node (node (lf 87970997764232) (lf 105562176880704) (lf 8191291198819703324692) (lf 87970997764232)) (node (lf 1414164371814629402) (lf 98964503134260) (lf 8781695128555888640080) (lf 1414164371814629402)) (node (lf 12618104422856248672278) (lf 1053965466563592288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523800679) (lf 1103496271471706186) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 125353654616164) (lf 6125057707475405668378) (lf 2617548835)) (node (lf 15235342531) (lf 9150449853951027707962) (lf 15235342531) (lf 15235342531)) (node (lf 6510338139) (lf 1103472078054785036) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 7231817306008113594376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 7453151215494289850380) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 6715425585324827770924) (lf 765703199876530214) (lf 8633913991695816810634)) (node (lf 8560226109437932765320) (lf 8486511190180933402696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 135805726941383) (lf 1103489671583268896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1543675923) (lf 963864887586111532) (lf 7231799298206673846292) (lf 1543675923)) (node (lf 12550824099) (lf 8633895980591412068404) (lf 1071961172301299768) (lf 12550824099)) (node (lf 62128917192781) (lf 116556689178708) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877774) (lf 1103490772168654896) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 8043618171440365453450) (lf 109960223506504) (lf 8781370837496880168982) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 8633941017687197483062) (lf 12685107357) (lf 12685107357)) (node (lf 14430150857) (lf 1053968765098475622) (lf 14430150857) (lf 14430150857)) (node (lf 16712130793) (lf 5460866824533992112136) (lf 16712130793) (lf 16712130793))) (node (node (lf 29140078338053) (lf 9329164400) (lf 936833390257569818) (lf 29140078338053)) (node (lf 125908377182403) (lf 8265123232001670463546) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338129) (lf 1130525561656688652) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 7305649318299359805448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 145140366778372) (lf 3539301) (lf 6051225687487578062860) (lf 145140366778372)) (node (lf 97318390243469) (lf 8633913990591875072044) (lf 8191210143922015158310) (lf 97318390243469)) (node (lf 129207314768067) (lf 1053952272424058952) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642341) (lf 1103489671851704356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 837769595577647158) (lf 7010483405318030360596) (lf 1220629)) (node (lf 1098981675319459988) (lf 864790092957876276) (lf 999913472794427448) (lf 1098981675319459988)) (node (lf 941365585509941392) (lf 9150621006130030886998) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 134704133701688) (lf 974947) (lf 974947))) (node (node (lf 6936696433977169445004) (lf 116557561708628) (lf 855766396733685782) (lf 6936696433977169445004)) (node (lf 106115691405495) (lf 9150539923744552026166) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117015867253227720) (lf 1103469878763061256) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125906229502117) (lf 7896026204447548293148) (lf 7453232291282698944544) (lf 125906229502117)) (node (lf 1468220762355195970) (lf 1053944575842664506) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15504023779) (lf 1130491477466808342) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 8191120055436793167880) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7674728314962298044424) (lf 1106053)) (node (lf 11208532105) (lf 954848890426392604) (lf 8560181050895361425440) (lf 11208532105)) (node (lf 44535120453641) (lf 1008911878103760960) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132933) (lf 1103509462121775126) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552966797) (lf 3391859) (lf 8560027917512914272268) (lf 112711552966797)) (node (lf 16040583343) (lf 8634058105779951190060) (lf 882798990016839722) (lf 16040583343)) (node (lf 112713566560397) (lf 9150639015030982262860) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630361895557480490) (lf 1130514568285077542) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 118209782145171) (lf 1035930178205564986) (lf 8560145015501272629268) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 8486529193584326639668) (lf 8781560015069509140550) (lf 1107989974220062870)) (node (lf 1531270608053633044) (lf 1117012562409291866) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 1103503967650562116) (lf 1859763) (lf 1859763))) (node (node (lf 10805813393) (lf 1026943869671735392) (lf 8781559988681230073878) (lf 10805813393)) (node (lf 106115624206496) (lf 9150620988537844842550) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832853197) (lf 1103503963624030216) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 7453160220494521352200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3457357) (lf 8781695088973470040072) (lf 1089541)) (node (lf 32438613270563) (lf 9150611967044938924060) (lf 8781442902787499622436) (lf 32438613270563)) (node (lf 128107132035271) (lf 9150503904843137646664) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214782563847118798918) (lf 1130517866014703642) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940489) (lf 3441023) (lf 999876089398886412) (lf 9731940489)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 936845484885475376) (lf 3691421747)) (node (lf 14027448519) (lf 8486529211176512684116) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 1130512369530224682) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 918844284206678088) (lf 8781695095570539806740) (lf 50031738724379)) (node (lf 105015911276715) (lf 8264979114614571089974) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967038151) (lf 8634112179761805312100) (lf 14967038151) (lf 14967038151)) (node (lf 7986798647) (lf 1103509465611436106) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 1053968765970890854) (lf 7010510430214329516058) (lf 11208532131)) (node (lf 1613893) (lf 900822188511789114) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 1130496974353940492) (lf 8523604059) (lf 8523604059)) (node (lf 3178773) (lf 8781343808202534502408) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8781316788803793485836) (lf 13221601413)) (node (lf 26941055131685) (lf 810742498443296812) (lf 792724797640802342) (lf 26941055131685)) (node (lf 1486246156249423938) (lf 1008916276150272072) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 9076870068535266394278) (lf 1103496268653133856) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 1035922481624170540) (lf 8559964871516177481748) (lf 1812127763)) (node (lf 31339638579237) (lf 8264979113515059462196) (lf 999906875724562488) (lf 31339638579237)) (node (lf 1513271053890756684) (lf 981902374027870294) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 131407076245678) (lf 1103496269726875696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143888236557) (lf 1026932874555457612) (lf 7674584207470803320854) (lf 18143888236557)) (node (lf 12685058221) (lf 7527172402059630149686) (lf 12685058221) (lf 12685058221)) (node (lf 16711950551) (lf 1117021358502314090) (lf 16711950551) (lf 16711950551)) (node (lf 2056379) (lf 6051162634893771505672) (lf 2056379) (lf 2056379))) (node (node (lf 10773348923200854310916) (lf 6862963500321660567580) (lf 7305766421785276301338) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 8412724206189379584058) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321377) (lf 1130488178797658132) (lf 15101321377) (lf 15101321377)) (node (lf 3326247) (lf 747672308692598792) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187977) (lf 3457383) (lf 7231817308207136849932) (lf 1187977)) (node (lf 130303739076749) (lf 8633941012189639344172) (lf 7674728331454972461094) (lf 130303739076749)) (node (lf 8634058123378647646346) (lf 8486457149184428113996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282160193960349040712) (lf 1130517866685792292) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981059645083369476) (lf 963870384875814966) (lf 8191075026037589147668) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 918833287546896436) (lf 1071984262045827128) (lf 31339772698647)) (node (lf 1728595) (lf 1053959969005453398) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 134705744511032) (lf 811059) (lf 811059))) (node (node (lf 8117414155484147122316) (lf 1026938371845161046) (lf 936831191234314262) (lf 8117414155484147122316)) (node (lf 105565935583414) (lf 963870384271835190) (lf 105565935583414) (lf 105565935583414)) (node (lf 1558297154224275482) (lf 1130494775062216712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040481) (lf 7010429355525432049672) (lf 1040481) (lf 1040481))) (node (node (lf 56628540137507) (lf 8633913981795782049820) (lf 855771894291824672) (lf 56628540137507)) (node (lf 127007083520195) (lf 900825486107148352) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 1130494776001740822) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 7305703361494888349704) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7453376393276635529224) (lf 1597573)) (node (lf 15637733513) (lf 8634040082585348653084) (lf 8781559994178788212768) (lf 15637733513)) (node (lf 57729259970569) (lf 8634112159970596012096) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003056068993060733092) (lf 1130493676758532122) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046286980976582794) (lf 3539315) (lf 7010528436916257636364) (lf 7527046286980976582794)) (node (lf 1369155863667154988) (lf 8634085127377715462188) (lf 1044928579018096682) (lf 1369155863667154988)) (node (lf 114912724033677) (lf 8265105231896812109908) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234498250) (lf 1130525563401519142) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1237141) (lf 102263910547514) (lf 8560172037099036901396) (lf 1237141)) (node (lf 66524816023607) (lf 1026919679543509044) (lf 8560289158177139441734) (lf 66524816023607)) (node (lf 14832804037) (lf 8634103170363527299168) (lf 14832804037) (lf 14832804037)) (node (lf 2007269) (lf 1130534361507938372) (lf 2007269) (lf 2007269))) (node (node (lf 123705863938193) (lf 123154631360608) (lf 8781695096670051434518) (lf 123705863938193)) (node (lf 5033730115) (lf 1053942376819408950) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 1103512759717183496) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 8781325793804024987656) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 6051198665889813790732) (lf 4630585349)) (node (lf 1342130966965354539) (lf 9150620974244193681436) (lf 999889283538419748) (lf 1342130966965354539)) (node (lf 14027399365) (lf 954873080621727816) (lf 14027399365) (lf 14027399365)) (node (lf 135805726957799) (lf 1103472079396962336) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715081) (lf 1008892087766876188) (lf 7674728317161321299980) (lf 10805715081)) (node (lf 3959840787) (lf 1116987274044571692) (lf 7674728336952530599984) (lf 3959840787)) (node (lf 14966972619) (lf 8634112170965712289876) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 1103503965905731626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404369013426366930962) (lf 1008916277022687304) (lf 7453178242589612261398) (lf 10404369013426366930962)) (node (lf 9224227824150620029098) (lf 837769594705231926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430036119) (lf 1053967664647323748) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 1130531063778312272) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476983971) (lf 126452897923174) (lf 7010528444612839030810) (lf 11476983971)) (node (lf 55531042054213) (lf 918836587021303866) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162959) (lf 1130507969470382092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 7231844327605877866504) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 6272568601973985820684) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 7084369473998944649260) (lf 882796790993584166) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 1130534359092019232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 837768496066019380) (lf 7010456383720266088468) (lf 12013707411)) (node (lf 1387137825643986964) (lf 7822284277342989189172) (lf 936857579513495608) (lf 1387137825643986964)) (node (lf 123709085573325) (lf 8634085150467459645526) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 1103509463866605616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521223397517) (lf 112159515197516) (lf 7453232285785140805654) (lf 88521223397517)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 15101239497) (lf 1103458883646619656) (lf 15101239497) (lf 15101239497)) (node (lf 2007277) (lf 7231754255613330292744) (lf 2007277) (lf 2007277))) (node (node (lf 125905692565667) (lf 8264916049926136627228) (lf 8560181047596826542106) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 9150593969139103825978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1103489670777962516) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375405) (lf 7453232278088559411208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1269899) (lf 3359083) (lf 720652909951582220) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8265042159511796252716) (lf 8560181054193896308774) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 1103512761596231716) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537312389) (lf 1026920779659116598) (lf 7305658332095684329492) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 954862085505450036) (lf 8781650082664010203198) (lf 93696104730988573316399126)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 1103490773108179006) (lf 2056437) (lf 2056437))) (node (node (lf 516129) (lf 117657073221718) (lf 8191210135125922136086) (lf 516129)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 1130500272620437512) (lf 121510733373595) (lf 121510733373595)) (node (lf 991297) (lf 8191020976244990836744) (lf 991297) (lf 991297))) (node (node (lf 161635054829607) (lf 9150449837458353291292) (lf 936836688792453152) (lf 161635054829607)) (node (lf 127008023044291) (lf 954868681635692608) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 134700241190934) (lf 15772442787) (lf 15772442787)) (node (lf 3178809) (lf 882780298319167496) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 8781541966586139164680) (lf 1597575)) (node (lf 15637815433) (lf 8634058096983858167836) (lf 747687701855387684) (lf 15637815433)) (node (lf 12101532526851584983048) (lf 9150639008433912496192) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 61029942616135) (lf 1103478676064174106) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3449251) (lf 792710503989641228) (lf 1433745)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 8560172049193664806954) (lf 11879702701)) (node (lf 130305886822541) (lf 981901274516242516) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444022773874507946) (lf 1130534359494672422) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10805747849) (lf 981890281211904064) (lf 8560181044298291658772) (lf 10805747849)) (node (lf 1405189058732695604) (lf 1053941276368257076) (lf 8560289160376162697290) (lf 1405189058732695604)) (node (lf 52232641470535) (lf 1035951067114553440) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523817079) (lf 1130525565549002822) (lf 8523817079) (lf 8523817079))) (node (node (lf 15101075617) (lf 123154631475296) (lf 7010483408616565243930) (lf 15101075617)) (node (lf 14161584323) (lf 8043645209526441345082) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 1130485979237498892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293449) (lf 6272586614173472079880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 666609714423037964) (lf 2483200005)) (node (lf 129204361715875) (lf 1053928083168247836) (lf 7674728330355460833316) (lf 129204361715875)) (node (lf 15638077641) (lf 9150548940839411433544) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 1130500274231050272) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 837764098019508268) (lf 8560226075896518934540) (lf 14027071633)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 909831583300042808) (lf 12148170899)) (node (lf 16040845519) (lf 1053958868554301524) (lf 16040845519) (lf 16040845519)) (node (lf 1648386740367253606) (lf 1130534359763107882) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 120409073868947) (lf 1035937874786959432) (lf 7231844335302459260950) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 7896071254737473241142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976533143) (lf 125352782200932) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117028512710705334) (lf 1130531064717836382) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15235113123) (lf 128652189614186) (lf 855768595756941338) (lf 15235113123)) (node (lf 112713432342723) (lf 954865384040333370) (lf 112713432342723) (lf 112713432342723)) (node (lf 123160269373646) (lf 1130514566540247052) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 8560009900915381501960) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3391845) (lf 7674521151578461880332) (lf 1630343)) (node (lf 103915728511147) (lf 819749697698054188) (lf 999890383050047526) (lf 103915728511147)) (node (lf 129207314784459) (lf 9150620998433449492552) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273498697) (lf 1103478676735262756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 98965375549492) (lf 8781343814799604269076) (lf 14161207443)) (node (lf 1098981675319574692) (lf 8486367063997741006900) (lf 936859778536783928) (lf 1098981675319574692)) (node (lf 123709085556881) (lf 1026938370301657174) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584161841) (lf 134703328297016) (lf 7584161841) (lf 7584161841))) (node (node (lf 103914386186381) (lf 1035944471856726100) (lf 8191120063133374562326) (lf 103914386186381)) (node (lf 69823350956087) (lf 918834387998048310) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950537) (lf 1103464381204840456) (lf 16711950537) (lf 16711950537)) (node (lf 1941693) (lf 8190984947447971807240) (lf 1941693) (lf 1941693))) (node (node (lf 15369347237) (lf 8486313007608072929308) (lf 7674584212968361459744) (lf 15369347237)) (node (lf 1630279) (lf 1035930176393625658) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 1103509461987557396) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7010528434717234380808) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42334217805837) (lf 3162479) (lf 7453205258689818394636) (lf 42334217805837)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 8560226090190170095654) (lf 11879702695)) (node (lf 1495237412451287052) (lf 1008918474234003532) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15638241481) (lf 1130500274633703462) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295670933) (lf 1116992772475125814) (lf 882786895388934164) (lf 14295670933)) (node (lf 105015642742935) (lf 9150548929844295155764) (lf 7674755369545411149892) (lf 105015642742935)) (node (lf 14698602707) (lf 1008926171754922074) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1130525565012131902) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 1008926172358901850) (lf 7674728322658879438870) (lf 778267)) (node (lf 35737953509409) (lf 1008906380545622070) (lf 35737953509409) (lf 35737953509409)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 5903633718300100444168) (lf 3162371) (lf 3162371))) (node (node (lf 15503515811) (lf 900805694897848348) (lf 7305766425083811184672) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 963875880890449984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 1103489670912180246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 999873890375630856) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8191210127429340741640) (lf 548869)) (node (lf 127005875364007) (lf 918820094346887196) (lf 8560172043696106668064) (lf 127005875364007)) (node (lf 57729259987013) (lf 8634085138372831739968) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727093284) (lf 1103496267982045206) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112711552868493) (lf 3457393) (lf 7231862344203410636812) (lf 112711552868493)) (node (lf 16040452267) (lf 963864885774172204) (lf 7010555475006696325162) (lf 16040452267)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 1103489671985922086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1252047979033059346) (lf 981886982677020730) (lf 1071938082557067284) (lf 1252047979033059346)) (node (lf 1107989974220161190) (lf 1008905280094470196) (lf 8781695121958818873412) (lf 1107989974220161190)) (node (lf 1744981) (lf 1053962167089184858) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1103490773510832196) (lf 2056403) (lf 2056403))) (node (node (lf 6509830173) (lf 1117012563684425818) (lf 8560181045397803286550) (lf 6509830173)) (node (lf 106115624304816) (lf 1026920779055136822) (lf 106115624304816) (lf 106115624304816)) (node (lf 9224371956382669815962) (lf 1130514566271811592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 7010438362724686807048) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8560226073697495678984) (lf 1597587)) (node (lf 127555161342088) (lf 1008892086894460956) (lf 8781415881189735350308) (lf 127555161342088)) (node (lf 128106595147973) (lf 8412634141893413404744) (lf 128106595147973) (lf 128106595147973)) (node (lf 65428391780423) (lf 1103490770692259866) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695879) (lf 3416479) (lf 891789696731381772) (lf 1695879)) (node (lf 12953460881) (lf 9150620983040286703660) (lf 855780690384846896) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 1008922872280514644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130507971483648042) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 105562445316160) (lf 8560226080294565445652) (lf 1269787)) (node (lf 1414164371814563866) (lf 1116991672091082804) (lf 8781695136252470034526) (lf 1414164371814563866)) (node (lf 12618104419007622332438) (lf 1117015860944175200) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 1130517869235929162) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 8560027925209495666714) (lf 2885984291)) (node (lf 14161633475) (lf 864793391492759610) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701911) (lf 1103473177566429196) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 7305604282303086018568) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 7674512144379207122956) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 8412526040109193527340) (lf 7305676356389798494246) (lf 8633913990596238000266)) (node (lf 1663051) (lf 8634085142770878251080) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1103490771094913056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 981879286095626284) (lf 7305586274501646270484) (lf 1812111379)) (node (lf 12550824083) (lf 819754095744565300) (lf 891820483057057848) (lf 12550824083)) (node (lf 62128917192777) (lf 1117009264277127252) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 1130512369932877872) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 981886983751221386) (lf 109960491941960) (lf 7231862349700968775702) (lf 981886983751221386)) (node (lf 12953559221) (lf 864791191529979958) (lf 12953559221) (lf 12953559221)) (node (lf 16711868629) (lf 1117019159479058534) (lf 16711868629) (lf 16711868629)) (node (lf 136905708437736) (lf 5534653800828964536328) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 55528894341157) (lf 136348502573176) (lf 999883785980280858) (lf 55528894341157)) (node (lf 125907840344261) (lf 8634058113476532584506) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 1103509461450686476) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7674584199774221926408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 145140366778372) (lf 3359079) (lf 6125012663782550487052) (lf 145140366778372)) (node (lf 130304007577765) (lf 837764096207568940) (lf 8560145025396877279270) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 1117002666804641864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227529) (lf 1103490771363348516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801187861) (lf 864791193341919286) (lf 7231844334202947633172) (lf 46732801187861)) (node (lf 1499191) (lf 8412616116499787612212) (lf 1044949469739221048) (lf 1499191)) (node (lf 1008921229322190992) (lf 1035945570495938646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 138002668585016) (lf 974931) (lf 974931))) (node (node (lf 8117288054694580748428) (lf 981902375571374166) (lf 882787994900561942) (lf 8117288054694580748428)) (node (lf 106115691405487) (lf 8265105215404137693238) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 1130491476527284232) (lf 1794139) (lf 1794139)) (node (lf 14093884494345342271550) (lf 6272559592575707807752) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125905692565637) (lf 819740901605031964) (lf 7674593220167616217120) (lf 125905692565637)) (node (lf 1468229558448218178) (lf 1116994970223247418) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15772459235) (lf 1103472078725873686) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 8560054936911655288840) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8191237149027105013768) (lf 1138821)) (node (lf 15637733541) (lf 954848891365916700) (lf 8781541979780278698016) (lf 15637733541)) (node (lf 57729259986953) (lf 8634103152771341254720) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 1103512760656707606) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 747674507715854348) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9150566939844758159404) (lf 891806189405798442) (lf 1450033)) (node (lf 130305886871693) (lf 1117004865827897420) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407546245323) (lf 1103496269055787046) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 963870385950048390) (lf 1053944576715079738) (lf 7305793440084505690132) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 8634103146174271488052) (lf 8191291226307494019142) (lf 9076653868811560468630)) (node (lf 1531270608053633044) (lf 119855224062042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 12953329821) (lf 1035951068658057312) (lf 8191291199919214952470) (lf 12953329821)) (node (lf 106115489988768) (lf 1035927978309894198) (lf 106115489988768) (lf 106115489988768)) (node (lf 14832853149) (lf 1130525561388253192) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 7674521149379438624776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3178833) (lf 5534689831825006821388) (lf 872488965)) (node (lf 58827831877675) (lf 1026906485403975708) (lf 855774093315080228) (lf 58827831877675)) (node (lf 114912455614601) (lf 918844283602698312) (lf 114912455614601) (lf 114912455614601)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715085) (lf 774704907143184412) (lf 1044912086343680012) (lf 10805715085)) (node (lf 3959857203) (lf 1053936879261270060) (lf 999895880608186416) (lf 3959857203)) (node (lf 14966989007) (lf 1026937270790029396) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 1130514568553513002) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6107127827) (lf 954873081225707592) (lf 6272586621870053474326) (lf 6107127827)) (node (lf 105015911276699) (lf 8633913996089433210934) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577716439) (lf 1035953266137808996) (lf 16577716439) (lf 16577716439)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 126452897808486) (lf 8191102050933888303130) (lf 11476967587)) (node (lf 55530236715075) (lf 8265060181606887161914) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523604055) (lf 1103478675124649996) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 6051252706886319079432) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 5682272791614206427148) (lf 11074183301)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 8191147093527231856678) (lf 26941055131661)) (node (lf 1486246157188956235) (lf 8486529204579442917448) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8781695141208057757862) (lf 1130517866417356832) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 82814444134824463330082835) (lf 1053936880133685292) (lf 6051225691885624573972) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 8633913994989921583156) (lf 1044942872669356088) (lf 31339638464533)) (node (lf 1513271053890756680) (lf 9150566962934502342742) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1076488969238724782) (lf 1130517867491098672) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 15944730714125) (lf 1035940073541779532) (lf 8191093041535610290198) (lf 15944730714125)) (node (lf 12685058205) (lf 7822320307239519846454) (lf 12685058205) (lf 12685058205)) (node (lf 1843415) (lf 128651317084266) (lf 1843415) (lf 1843415)) (node (lf 2056429) (lf 6124949611188743929864) (lf 2056429) (lf 2056429))) (node (node (lf 11611185315) (lf 7084324429206577840156) (lf 8781505947684724785178) (lf 11611185315)) (node (lf 125907840311429) (lf 8486511182484352008250) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025113761) (lf 1130491477332590612) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7010510420318724866056) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490069641) (lf 3228009) (lf 7305604284502109274124) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 864785693971841068) (lf 7453376409769309945894) (lf 6936768500368374268044)) (node (lf 8634058124478159274122) (lf 954875278705459276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044872) (lf 1103503965503078436) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10537312403) (lf 981884783653765174) (lf 8781370836397368541204) (lf 10537312403)) (node (lf 65424767508503) (lf 9150503893848021368884) (lf 8191246185913173721150) (lf 65424767508503)) (node (lf 5839167571) (lf 1117010363386036310) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 134706147213368) (lf 679987) (lf 679987))) (node (node (lf 8117414157133615890572) (lf 1026938372113596502) (lf 999881586957025302) (lf 8117414157133615890572)) (node (lf 105565935583406) (lf 8634058111277509328950) (lf 105565935583406) (lf 105565935583406)) (node (lf 1558295504352788506) (lf 1103475376321282056) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040449) (lf 7231790284410349322248) (lf 1040449) (lf 1040449))) (node (node (lf 161631833481250) (lf 837755300114546716) (lf 882793492458700832) (lf 161631833481250)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7674638242969750470664) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 7674737322161552801800) (lf 1138823)) (node (lf 11879620745) (lf 963856089681149980) (lf 8560226086891635212320) (lf 11879620745)) (node (lf 57729796874249) (lf 1035933474928508992) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074083391570215076) (lf 1130494776270176282) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7231889365801174908940) (lf 7527046286980775231620)) (node (lf 167133284016172) (lf 1008900882047959084) (lf 1071950177184972842) (lf 167133284016172)) (node (lf 121510062301325) (lf 963886876006727764) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023324234498218) (lf 1103509463195516966) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10805764233) (lf 900825487650652224) (lf 7453376399873705295892) (lf 10805764233)) (node (lf 66524816023605) (lf 8634112153373526245428) (lf 8781650087062056714310) (lf 66524816023605)) (node (lf 14295802005) (lf 1026943867859796064) (lf 14295802005) (lf 14295802005)) (node (lf 2007253) (lf 1130514570432561222) (lf 2007253) (lf 2007253))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 6051252716781923729434) (lf 123708011454621)) (node (lf 5033746499) (lf 1116992771199991862) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 1130534357481406472) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 5903651732698609958920) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 6124985642184786214924) (lf 1409392645)) (node (lf 1342130966965346338) (lf 1035913684658733084) (lf 1044925280483213348) (lf 1342130966965346338)) (node (lf 128107132035269) (lf 8043744296414825070664) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 1130493677161185312) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 8560172032700990390284) (lf 11879456905)) (node (lf 12282405043) (lf 7379517383576880857140) (lf 7674737344151785357360) (lf 12282405043)) (node (lf 16040714443) (lf 1035944470044786772) (lf 16040714443) (lf 16040714443)) (node (lf 13503584177088541573222) (lf 1130525563669954602) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 102814874558611) (lf 1026930675263766600) (lf 8191048005539336503318) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 7379562420672666271798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631495) (lf 9150639028225121796196) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 1103512764549021776) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 126453166358630) (lf 8560054946807259938842) (lf 12013854883)) (node (lf 55530236715013) (lf 8265096210403906191418) (lf 55530236715013) (lf 55530236715013)) (node (lf 122610245099727) (lf 1103489670241091596) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 7305631303900850290696) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3514795) (lf 7231799293808627335180) (lf 1122439)) (node (lf 1351106279510458380) (lf 8264961094718503436332) (lf 891803990382542886) (lf 1351106279510458380)) (node (lf 129206509478091) (lf 1026930674659786824) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 1103473179177041956) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 900818890580885556) (lf 7231817312605183361044) (lf 14161191059)) (node (lf 1387139475112755220) (lf 7896071253637961613364) (lf 999907975236206648) (lf 1387139475112755220)) (node (lf 123709085573321) (lf 1008923971792142422) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210993) (lf 1103512762401538096) (lf 7584210993) (lf 7584210993))) (node (node (lf 86322065875085) (lf 1008922873824018516) (lf 7674593214670058078230) (lf 86322065875085)) (node (lf 35738356244535) (lf 9150485880549023481910) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843413) (lf 1130480481410842632) (lf 1843413) (lf 1843413)) (node (lf 2007261) (lf 7305541231908302716936) (lf 2007261) (lf 2007261))) (node (node (lf 125906229436579) (lf 8486276978811053899804) (lf 8560226083593100328986) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 1008908579568877626) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859683) (lf 1103490770289606676) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7674593206973476683784) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1400971) (lf 3391851) (lf 7010483400919983849484) (lf 1400971)) (node (lf 8707709974640019669132) (lf 900814490990870572) (lf 8560199068592405823526) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 963882478899740748) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 1130534359360454692) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147990677) (lf 1035927978913873974) (lf 765693304271880212) (lf 12147990677)) (node (lf 105015642841255) (lf 8265105214304626065460) (lf 8781695118660283990078) (lf 105015642841255)) (node (lf 14698586323) (lf 8486511200076538052698) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267))) (node (node (lf 778273) (lf 1117010364392734806) (lf 8560145016600784257046) (lf 778273)) (node (lf 35738356228145) (lf 8486511180285328752694) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245066955) (lf 134699301666824) (lf 122610245066955) (lf 122610245066955)) (node (lf 925793) (lf 8559955857719852957704) (lf 925793) (lf 925793))) (node (node (lf 1324114369164140578) (lf 7822320292945868685340) (lf 999887084515164192) (lf 1324114369164140578)) (node (lf 127008023109831) (lf 9150539929242110165056) (lf 127008023109831) (lf 127008023109831)) (node (lf 8634112179769926238370) (lf 137998776074262) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211577) (lf 891787497708126216) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 7674755336560062316552) (lf 1204363)) (node (lf 96768164659336) (lf 8412724189696705167388) (lf 8191102056431446442020) (lf 96768164659336)) (node (lf 12101532530700077023240) (lf 1053947874377547840) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 61029942616103) (lf 1130500273828397082) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3473785) (lf 8560081960708442816524) (lf 1695889)) (node (lf 106114751783085) (lf 8634103141776224976940) (lf 7674737340853250474026) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 9150566961834990714964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726117) (lf 1103478677137915946) (lf 15906726117) (lf 15906726117))) (node (node (lf 1319061) (lf 1008911878707740736) (lf 8781541973183208931348) (lf 1319061)) (node (lf 1531963) (lf 9150639001836842729524) (lf 8781650089261079969866) (lf 1531963)) (node (lf 52232641470487) (lf 1035951068054077536) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 1103509465343000646) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454609) (lf 1035953267681312868) (lf 7231844337501482516506) (lf 123708011454609)) (node (lf 15235326147) (lf 8265006138411358617658) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6493947543058389352456) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 7010429357724455305228) (lf 4630683653)) (node (lf 129205167022243) (lf 1116978477548830748) (lf 8191237164420267802660) (lf 129205167022243)) (node (lf 14027399305) (lf 963880279876485192) (lf 14027399305) (lf 14027399305)) (node (lf 131407143526599) (lf 134700912279584) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 864785695783780396) (lf 6124994653782087483412) (lf 14027202705)) (node (lf 12550856883) (lf 8043600170231632674868) (lf 936853181466918968) (lf 12550856883)) (node (lf 1712209) (lf 9150639019429028773972) (lf 1712209) (lf 1712209)) (node (lf 1648386740300103782) (lf 134701986021424) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 837755303000948874) (lf 109960223391816) (lf 7305631311597431685142) (lf 837755303000948874)) (node (lf 12953559227) (lf 8043645207327418089526) (lf 12953559227) (lf 12953559227)) (node (lf 135804116066455) (lf 1117018060370149476) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1103512765488545886) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 136348502524016) (lf 882790193923817498) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 8265105217603160948794) (lf 125907571876035) (lf 125907571876035)) (node (lf 123160269340878) (lf 1103496267310956556) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195173) (lf 8781370829800298774536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3424613) (lf 8191029985643268849676) (lf 1122313)) (node (lf 97318390292621) (lf 9150404810258172526636) (lf 1044926379994841126) (lf 97318390292621)) (node (lf 120410416439491) (lf 1035937873914544200) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528037642343) (lf 134701180715044) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 1116991672963498036) (lf 6051252713483388846100) (lf 12013756563)) (node (lf 1098981675319574676) (lf 8633941016587685855284) (lf 999910174259494968) (lf 1098981675319574676)) (node (lf 123709085524113) (lf 9150611998930776129622) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 134703462531128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223348365) (lf 116557293158484) (lf 792716001547780118) (lf 88521223348365)) (node (lf 8523358271) (lf 7896161326730020814902) (lf 8523358271) (lf 8523358271)) (node (lf 1843401) (lf 1130485978969063432) (lf 1843401) (lf 1843401)) (node (lf 1810621) (lf 8559919828922833928200) (lf 1810621) (lf 1810621))) (node (node (lf 12148056197) (lf 8633886960198017777692) (lf 747685502832132128) (lf 12148056197)) (node (lf 47833655337027) (lf 1035930177333149754) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181492323) (lf 1130531059751780372) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7305676339897124077576) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1206988891270258692) (lf 3244399) (lf 7674566187574735667212) (lf 1206988891270258692)) (node (lf 12819243183) (lf 954857686519414828) (lf 8781587019075087368230) (lf 12819243183)) (node (lf 1495239061920055308) (lf 9150593979034708475980) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712016073) (lf 134701314932774) (lf 16712016073) (lf 16712016073))) (node (node (lf 7822230220957683957892) (lf 100064618856502) (lf 891794094777892884) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 963869284760207412) (lf 8560199085085080240196) (lf 135802505322663)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1103509464806129726) (lf 2023651) (lf 2023651))) (node (node (lf 516119) (lf 1008926172627337306) (lf 8191237156723686408214) (lf 516119)) (node (lf 4362543153) (lf 8486529194683838267446) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956933029675210) (lf 1103489669972656136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 6051207670890045292552) (lf 3187075) (lf 3187075))) (node (node (lf 12282355879) (lf 9150485866255372320796) (lf 8560145022098342395936) (lf 12282355879)) (node (lf 8486466157489772093574) (lf 9150548936441364922432) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603338648727339076) (lf 1130511268676403222) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326265) (lf 1044909887320424456) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 548899) (lf 3506491) (lf 7305793433487435923464) (lf 548899)) (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 7453376406470775062560) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425541) (lf 1130517865746268182) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112710479093893) (lf 3482023) (lf 7305649320498383061004) (lf 112710479093893)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 8560081977201117233194) (lf 12819226791)) (node (lf 121509793849541) (lf 1035940071998275660) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630363545429098570) (lf 1103490771497566246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12282159251) (lf 1008908580441292858) (lf 7305766418486741418004) (lf 12282159251)) (node (lf 1107989974220161174) (lf 9150593965840568942644) (lf 7674755370644922777670) (lf 1107989974220161174)) (node (lf 186922681647172) (lf 9150639022727563657306) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056371) (lf 1103492972534120516) (lf 2056371) (lf 2056371))) (node (node (lf 6510092321) (lf 119856096591962) (lf 7674755344256643710998) (lf 6510092321)) (node (lf 106115624304800) (lf 8634112154473037873206) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101305051) (lf 1103496267042521096) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 7231799291609604079624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 3260747) (lf 8781587002582412951560) (lf 1597603)) (node (lf 127555161325704) (lf 8486529180390187106332) (lf 792723698129174564) (lf 127555161325704)) (node (lf 110514274869385) (lf 8486421118188385828936) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 1130512368456482842) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 3359103) (lf 909804095509299212) (lf 1695919)) (node (lf 864788446912544912) (lf 1035922480751755308) (lf 891809487940681776) (lf 864788446912544912)) (node (lf 8707854109071898083468) (lf 9150593983432754987092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1103489672254357546) (lf 15906480301) (lf 15906480301))) (node (node (lf 3959660571) (lf 1116998270033264704) (lf 8781587009179482718228) (lf 3959660571)) (node (lf 1414162721943142426) (lf 7527109351664846848054) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967038163) (lf 123153758945376) (lf 14967038163) (lf 14967038163)) (node (lf 8523800631) (lf 1103503968053215306) (lf 8523800631) (lf 8523800631))) (node (node (lf 2886000675) (lf 125353654730852) (lf 6272640667264605274138) (lf 2886000675)) (node (lf 15235375299) (lf 8265042167208377647162) (lf 15235375299) (lf 15235375299)) (node (lf 8523620447) (lf 1130494775330652172) (lf 8523620447) (lf 8523620447)) (node (lf 3326221) (lf 7674539163777948139528) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 8191020978444014092300) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8486313016404165951532) (lf 8191120071929467584550) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 1008916275210747976) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 1130512368859136032) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422724115) (lf 1008900883859898412) (lf 7674521155976508391444) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 9150404814656219037748) (lf 909834881834975288) (lf 6863008549520194945170)) (node (lf 1513262256791060552) (lf 8265123247394833252438) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1076488969238724782) (lf 1103492971191943216) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 1008918476045942860) (lf 7305649325995941199894) (lf 1286173)) (node (lf 12953559213) (lf 9150449851752004452406) (lf 12953559213) (lf 12953559213)) (node (lf 1761493) (lf 126452293828710) (lf 1761493) (lf 1761493)) (node (lf 2056427) (lf 5682227753418909384712) (lf 2056427) (lf 2056427))) (node (node (lf 55528894275589) (lf 136348771008632) (lf 1044919782925074458) (lf 55528894275589)) (node (lf 125908377215173) (lf 981886980865081402) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510223393) (lf 1130534357749841932) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 8191093033839028895752) (lf 3260711) (lf 3260711)))) (node (node (node (lf 17717329929) (lf 3408231) (lf 693631312187310092) (lf 17717329929)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 8781505954281794551846) (lf 130304007577741)) (node (lf 8634004080183119200394) (lf 109959619412040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 1130514568150859812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182836931262867980292) (lf 900819990092513334) (lf 7305631310497920057364) (lf 10182836931262867980292)) (node (lf 34638441930791) (lf 8486403092794760036404) (lf 1071971067906097208) (lf 34638441930791)) (node (lf 1008921229322158224) (lf 1053959968065929302) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974899) (lf 134705073340472) (lf 974899) (lf 974899))) (node (node (lf 8117414157133615939732) (lf 1008923973335646294) (lf 891795194289520662) (lf 8117414157133615939732)) (node (lf 106115691372719) (lf 963870383332311094) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 1103472077786349576) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040505) (lf 6493920521460625080328) (lf 1040505) (lf 1040505))) (node (node (lf 8412526040113556504708) (lf 9150404801462079504412) (lf 7674611234566125731872) (lf 8412526040113556504708)) (node (lf 1468229559387750471) (lf 102263038017594) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 8781415865796572561416) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8560172030501967134728) (lf 1204357)) (node (lf 11879637129) (lf 8265105201110486532124) (lf 7674755349754201849888) (lf 11879637129)) (node (lf 57729796874309) (lf 1026926275673751616) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229124) (lf 1130534358420930582) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7526974222789667537028) (lf 3473779) (lf 8191102043237306908684) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 8412724198492798189612) (lf 936842186350592042) (lf 62126769446957)) (node (lf 121510062301381) (lf 112158642667596) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411962059) (lf 1130517866820010022) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805764245) (lf 102263910432826) (lf 7674728321559367811092) (lf 10805764245)) (node (lf 35737953558581) (lf 1026919678603984948) (lf 8560226107782356140102) (lf 35737953558581)) (node (lf 186922681532436) (lf 1117012562812010586) (lf 186922681532436) (lf 186922681532436)) (node (lf 9224480056518695862450) (lf 1103509465208782916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813469) (lf 1053965467436007520) (lf 8560226081394077073430) (lf 15100813469)) (node (lf 1597507) (lf 1053942375879884854) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 1103509461182251016) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 8191029983444245594120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 5682263784414951669772) (lf 1409359877)) (node (lf 1342104577746755618) (lf 8634112140179386712092) (lf 909817289648832548) (lf 1342104577746755618)) (node (lf 15638012103) (lf 954873079682203720) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777123) (lf 1130531060154433562) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456909) (lf 864776899690758172) (lf 1071933684510556172) (lf 11879456909)) (node (lf 3959873587) (lf 1116987273641852972) (lf 1071953475719856176) (lf 3959873587)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 1103496269324222506) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6107389979) (lf 963880280480464968) (lf 693636809745448982) (lf 6107389979)) (node (lf 105015911211163) (lf 837769593765707830) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967038103) (lf 9150621013826612281444) (lf 14967038103) (lf 14967038103)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 126453166243942) (lf 6494019610548032061466) (lf 12013838499)) (node (lf 46734412161093) (lf 8486421110491804434490) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195735) (lf 1130500272888872972) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 6125039683181291503624) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 6051207673089068548108) (lf 13221666949)) (node (lf 24741897609229) (lf 810742499382820908) (lf 8781442903887011250214) (lf 24741897609229)) (node (lf 1486246157188948034) (lf 8634103157169387765832) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 9076843046387410583718) (lf 1130525562998865952) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 6125012668180596998164) (lf 10134659219)) (node (lf 1387139475112869924) (lf 837768494254080052) (lf 1071964470836232248) (lf 1387139475112869924)) (node (lf 12396716473473078755400) (lf 8412724221582542372950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211049) (lf 1103503966308384816) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143888187405) (lf 112159515082828) (lf 747680005273993238) (lf 18143888187405)) (node (lf 12684992669) (lf 7896107283534492270646) (lf 12684992669) (lf 12684992669)) (node (lf 1761481) (lf 1117021358905032810) (lf 1761481) (lf 1761481)) (node (lf 2056413) (lf 630578718380752904) (lf 2056413) (lf 2056413))) (node (node (lf 12148056227) (lf 7822194192156302082076) (lf 7674728324857902694426) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 8634085135074296856634) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 1103478675661520916) (lf 15101305041) (lf 15101305041)) (node (lf 3195179) (lf 7231871349203642138632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1646729) (lf 3309929) (lf 6051252709085342334988) (lf 1646729)) (node (lf 8707709976289488486564) (lf 9150449846254446313516) (lf 7674737338654227218470) (lf 8707709976289488486564)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 1130525563267301412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12147925139) (lf 1008906381149601846) (lf 8191093040436098662420) (lf 12147925139)) (node (lf 34638307581975) (lf 954862084565925940) (lf 8560181067388035842110) (lf 34638307581975)) (node (lf 6107603027) (lf 117656200806486) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 138004682096696) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 270363) (lf 1035945571099918422) (lf 1044917583901818902) (lf 270363)) (node (lf 105565935550638) (lf 9150566945342316298294) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610379350219) (lf 1130496974085505032) (lf 122610379350219) (lf 122610379350219)) (node (lf 991345) (lf 7305577260705321746440) (lf 991345) (lf 991345))) (node (node (lf 161635054706722) (lf 8265006121918684200988) (lf 891800691847659552) (lf 161635054706722)) (node (lf 127008023060679) (lf 918839884616663104) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007331) (lf 1103478675795738646) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8781442887394336833544) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8191246156226359771144) (lf 1204359)) (node (lf 15637815461) (lf 9150548916650155622428) (lf 8781587015776552484896) (lf 15637815461)) (node (lf 12101532530700077023300) (lf 9150620994035402981440) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9003074085041038983332) (lf 1103475377529241626) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187979) (lf 3375481) (lf 8560054939110678544396) (lf 1187979)) (node (lf 167133284139057) (lf 9150593961442522431532) (lf 8781505956480817807402) (lf 167133284139057)) (node (lf 130306155323533) (lf 9150548947436481200212) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1130531060959739942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1319063) (lf 900825487919087680) (lf 7674737328758622568468) (lf 1319063)) (node (lf 1405158271937331252) (lf 1035926877858742324) (lf 8781695123058330501190) (lf 1405158271937331252)) (node (lf 9003002017000365523092) (lf 1026943868799320160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 1103496271203270726) (lf 2007221) (lf 2007221))) (node (node (lf 12953329809) (lf 1117015862219309152) (lf 6125039693076896153626) (lf 12953329809)) (node (lf 13356277955) (lf 100064014762038) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 1103463281961631756) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 6051225685288554807304) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 6272559594774731063308) (lf 2483134469)) (node (lf 129205167038635) (lf 1053928082228723740) (lf 1071946878650089508) (lf 129205167038635)) (node (lf 15638012101) (lf 8265105225299742343240) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 1130494776672829472) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 7674737324360576057356) (lf 14026940553)) (node (lf 12550840499) (lf 7527091336166825705524) (lf 8781541988576371720240) (lf 12550840499)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 1648379043718709350) (lf 1103509463463952426) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 120407060603027) (lf 1026930675532202056) (lf 8781343815899115896854) (lf 120407060603027)) (node (lf 9224227824150619963546) (lf 7527136373262611120182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118211661586583) (lf 1053967665586847844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235080355) (lf 128652189499498) (lf 8781415875692177211418) (lf 15235080355)) (node (lf 55531042086981) (lf 8634031091878768312378) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708973774) (lf 1103490769752735756) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 7453205256490795139080) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3309923) (lf 7305586270103599759372) (lf 1237127)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 909818389160460326) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 8634112164368642523208) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 1130494776941264932) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 918833289358835764) (lf 7305604288900155785236) (lf 10403111059)) (node (lf 103915996995749) (lf 8043645206227906461748) (lf 1044943972181000248) (lf 103915996995749)) (node (lf 123709085556937) (lf 9150593984532266614870) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 1130534360165761072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103914386186389) (lf 1008922874092453972) (lf 8191102048734865047574) (lf 103914386186389)) (node (lf 4362592315) (lf 918834387058524214) (lf 4362592315) (lf 4362592315)) (node (lf 1745097) (lf 1103463281693196296) (lf 1745097) (lf 1745097)) (node (lf 2007229) (lf 7453115184498247565320) (lf 2007229) (lf 2007229))) (node (node (lf 12148121765) (lf 774704905331245084) (lf 738678303577374752) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 8634103149472806371386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 1130514567077117972) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 8191102041038283653128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1663115) (lf 3441003) (lf 7231844329804901122060) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9150485875051465343020) (lf 8781559997477323096102) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1130496976098770982) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295474325) (lf 100064618741814) (lf 7305676346494193844244) (lf 14295474325)) (node (lf 105015642841239) (lf 8412679166894570913844) (lf 7674737355146901635140) (lf 105015642841239)) (node (lf 14295916739) (lf 8634085152666482901082) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251))) (node (node (lf 221207) (lf 1117010364661170262) (lf 7305793441184017317910) (lf 221207)) (node (lf 35738356228129) (lf 1008906379606097974) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245066907) (lf 137997836550152) (lf 122610245066907) (lf 122610245066907)) (node (lf 925761) (lf 8781316786604770230280) (lf 925761) (lf 925761))) (node (node (lf 11745419427) (lf 7896107269240841109532) (lf 1044923081459957792) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 954868682575216704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1103486372377247766) (lf 1876069) (lf 1876069)) (node (lf 3227961) (lf 909801896486043656) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335435) (lf 3490121) (lf 8191264170624869285896) (lf 1335435)) (node (lf 127555161342116) (lf 8486511165991677591580) (lf 765702100364902436) (lf 127555161342116)) (node (lf 12101532530700077006856) (lf 1116998268758130752) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273252903) (lf 137999044509722) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 3539321) (lf 8781442889593360089100) (lf 1433739)) (node (lf 12953460911) (lf 1026915280557473836) (lf 8560181056392919564330) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 8412724220483030745172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 1130500274902138922) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220745) (lf 1035933476740448320) (lf 7674755343157132083220) (lf 1220745)) (node (lf 34638576050203) (lf 1053941277307781172) (lf 8781695125257353756746) (lf 34638576050203)) (node (lf 52232641372183) (lf 1053965465624068192) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1103512763877933126) (lf 8121147479) (lf 8121147479))) (node (node (lf 1008911880453062800) (lf 1035953267949748324) (lf 7305631313796454940698) (lf 1008911880453062800)) (node (lf 13624729795) (lf 8633941019886220738618) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 1103469879031496716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 693629113164054536) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 7231790286609372577804) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 85770363600924) (lf 7674737337554715590692) (lf 6862972516324592599178)) (node (lf 128107132035209) (lf 8265123239698251857992) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526567) (lf 1103486373048336416) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7674638256168252833928) (lf 918828891312324652) (lf 675621311724306452) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 8264961099116549947444) (lf 999903577189630008) (lf 12282388643)) (node (lf 53331750395977) (lf 1053958869493825620) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411994831) (lf 1130507971886301232) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 981870491076804746) (lf 109960491827272) (lf 7674566193072293806102) (lf 981870491076804746)) (node (lf 12685107381) (lf 8265006136212335362102) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 1053968764158951526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 1130534363252768862) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 136348770959472) (lf 891797393312776218) (lf 1351717)) (node (lf 117111747289283) (lf 963872582355566650) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177982670) (lf 1130517865075179532) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309861) (lf 7010501413119470108680) (lf 3309861) (lf 3309861)))) (node (node (node (lf 17716813828) (lf 3457381) (lf 8559964867118130970636) (lf 17716813828)) (node (lf 103915460059301) (lf 819749698637578284) (lf 1071947978161717286) (lf 103915460059301)) (node (lf 129206509461699) (lf 1053952271484534856) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454243913) (lf 1103486373316771876) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 98965107228724) (lf 6125039689778361270292) (lf 14161240211)) (node (lf 1098977826827436180) (lf 864790092018352180) (lf 1044946171204288568) (lf 1098977826827436180)) (node (lf 1008921229322191048) (lf 1026938371241181270) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7583965233) (lf 134703730999352) (lf 7583965233) (lf 7583965233))) (node (node (lf 103914654638221) (lf 116557561593940) (lf 7010555464011580047382) (lf 103914654638221)) (node (lf 69823216705591) (lf 8634031089679745056822) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040033) (lf 1103466580228128776) (lf 2040033) (lf 2040033)) (node (lf 1126034063100707004) (lf 5534689829625983565832) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 15369412773) (lf 810733702350274588) (lf 7231871362397781671968) (lf 15369412773)) (node (lf 56630687899719) (lf 1053944574903140410) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024067) (lf 1130534358286712852) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7453250292487068925960) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1207006483456303108) (lf 3285391) (lf 8560009903114404757516) (lf 1207006483456303108)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 8560289140584953397286) (lf 16040468655)) (node (lf 114912724082885) (lf 1008918475173527628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 137999849816102) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 100064887291958) (lf 936830091722686484) (lf 1237015)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 8191291225207982391364) (lf 135802505322647)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1130531062570352702) (lf 2023635) (lf 2023635))) (node (node (lf 778263) (lf 1035947770123173978) (lf 7453376400973216923670) (lf 778263)) (node (lf 106115691421873) (lf 8634103147273783115830) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224371956933029675162) (lf 1103490769484300296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 6124994647185017716744) (lf 3195139) (lf 3195139))) (node (node (lf 15503581351) (lf 900805695837372444) (lf 7305793446681575456800) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 8634058116775067467840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339044) (lf 1103490770423824406) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 1071931485487300616) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3350935) (lf 7453367386077380771848) (lf 1161964990027153412)) (node (lf 11879637157) (lf 8486457122796149047324) (lf 7674737335355692335136) (lf 11879637157)) (node (lf 57729796874311) (lf 9150593972437638709312) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909316706469) (lf 1130525562327777302) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552835717) (lf 3359091) (lf 7674584201973245181964) (lf 112711552835717)) (node (lf 16040452263) (lf 963864886713696300) (lf 8781442906086034505770) (lf 16040452263)) (node (lf 130305886871749) (lf 9150621000632472748108) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545429098538) (lf 1130512369261789222) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14429905047) (lf 1026922978950807610) (lf 8191210134026410508308) (lf 14429905047)) (node (lf 1107986125593821334) (lf 1008905281033994292) (lf 8560199086184591867974) (lf 1107986125593821334)) (node (lf 186922681647124) (lf 1053962168028708954) (lf 186922681647124) (lf 186922681647124)) (node (lf 1859795) (lf 1103496271069052996) (lf 1859795) (lf 1859795))) (node (node (lf 1297089473536073756) (lf 1026943869403299936) (lf 8560199059796312801302) (lf 1297089473536073756)) (node (lf 869299194305052832) (lf 1035927977370370102) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14832853205) (lf 1130517864806744072) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 7305586267904576503816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 8560289124092278980616) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1026906484464451612) (lf 8560081973902582349860) (lf 1400875)) (node (lf 14027399367) (lf 918844282663174216) (lf 14027399367) (lf 14027399367)) (node (lf 65427854647335) (lf 1130514567479771162) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 927837190414745734) (lf 3383707) (lf 936825693676175372) (lf 927837190414745734)) (node (lf 1466419) (lf 1053936878321745964) (lf 909823886718599216) (lf 1466419)) (node (lf 14027448523) (lf 1008922873220038740) (lf 14027448523) (lf 14027448523)) (node (lf 1067481769849749676) (lf 1103490771766001706) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6107144219) (lf 105562445430848) (lf 8560289130689348747284) (lf 6107144219)) (node (lf 105016045559979) (lf 8043618185729653817398) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134471) (lf 1117015861346893920) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 1130525565817438282) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422871587) (lf 1053968765702455398) (lf 747682204297248794) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 8633977048683239768122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 1103475376589717516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522835) (lf 8559982879317617229832) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 8559955859918876213260) (lf 11074117765)) (node (lf 1417261) (lf 8633886968994110799916) (lf 8781415882289246978086) (lf 1417261)) (node (lf 1486237360156401730) (lf 9150593976835685220424) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9076870068535266394310) (lf 1130514567882424352) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 8191029990041315360788) (lf 5570207763)) (node (lf 1482805) (lf 819754096684089396) (lf 936856480001851448) (lf 1482805)) (node (lf 1513271052884082760) (lf 8486484176279750525014) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 131407344681134) (lf 1130514568956166192) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 18143888236565) (lf 1026932874287022156) (lf 7453223278585886048278) (lf 18143888236565)) (node (lf 12953559197) (lf 864791192469504054) (lf 12953559197) (lf 12953559197)) (node (lf 15101255881) (lf 1117019159881777254) (lf 15101255881) (lf 15101255881)) (node (lf 2056411) (lf 5903588682303826657288) (lf 2056411) (lf 2056411))) (node (node (lf 10773132750418740527108) (lf 6715389547731715719196) (lf 1071941381091950618) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 981886981804605498) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321425) (lf 1130485979774369812) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 6272640657369000624136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3424615) (lf 7010456379322219577356) (lf 1122437)) (node (lf 103915460010125) (lf 837764097147093036) (lf 7305793449980110340134) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 1117002667207360584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528037642313) (lf 1103496268921569316) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981046450943836164) (lf 954863185621057590) (lf 7674566191972782178324) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 9150485879449511854132) (lf 1071978764487606328) (lf 34638441930775)) (node (lf 1008921229187940496) (lf 9150639020528540401750) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811091) (lf 138003608223800) (lf 811091) (lf 811091))) (node (node (lf 8117414157133615939724) (lf 1008923973604081750) (lf 909809593067438102) (lf 8117414157133615939724)) (node (lf 864796144299327662) (lf 9150548930943806783542) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1558297154224275530) (lf 1103473177297993736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040497) (lf 666607515399782408) (lf 1040497) (lf 1040497))) (node (node (lf 1368103) (lf 819740902544556060) (lf 7305703374689027883040) (lf 1368103)) (node (lf 1468229559387742274) (lf 1116994970625966138) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7010555456314998652936) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8781532959386884407304) (lf 1335429)) (node (lf 15637815463) (lf 8412679153700431380508) (lf 8560199065293870940192) (lf 15637815463)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229092) (lf 1130491477735243802) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 765688906225369100) (lf 7527046280383705464964)) (node (lf 167130062790700) (lf 8486511174787770613804) (lf 999892582073303082) (lf 167130062790700)) (node (lf 130306155323589) (lf 1117004866230616140) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 1103503965637296166) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659209) (lf 1116994971498381370) (lf 8191237155624174780436) (lf 10134659209)) (node (lf 66524279136309) (lf 9150611980239078457396) (lf 8781587036667273412678) (lf 66524279136309)) (node (lf 14295916741) (lf 8486529217773582450784) (lf 14295916741) (lf 14295916741)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 106113677893777) (lf 123154362925152) (lf 8781587010278994346006) (lf 106113677893777)) (node (lf 4765294659) (lf 9150639002936354357302) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 1130531058946473992) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8559964864919107715080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 5903624713299868942348) (lf 2483101701)) (node (lf 1342130966025822242) (lf 1035913683719208988) (lf 936838887815708708) (lf 1342130966025822242)) (node (lf 13490512009) (lf 9150539933640156676168) (lf 13490512009) (lf 13490512009)) (node (lf 128108608643271) (lf 1130534358689366042) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14026940557) (lf 900805696441352220) (lf 7231979437793722482700) (lf 14026940557)) (node (lf 3959840803) (lf 94566456623148) (lf 7305766433879904206896) (lf 3959840803)) (node (lf 13893198023) (lf 1026937271729553492) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 1130517867088445482) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50031738707987) (lf 1008916276754251848) (lf 7305604289999667413014) (lf 50031738707987)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577650887) (lf 1035953267077333092) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 1103509466014089296) (lf 16712130775) (lf 16712130775))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 765696602806763546) (lf 15235063971)) (node (lf 55530505183301) (lf 8633995063081749282874) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195727) (lf 134699570102284) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 720650710928326664) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 6124994649384040972300) (lf 13221798021)) (node (lf 26941055082509) (lf 6863008545114027376684) (lf 855775192826708006) (lf 26941055082509)) (node (lf 113813212455107) (lf 1026930673720262728) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266164902) (lf 1103509462792863776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 94567329153068) (lf 693635710233821204) (lf 10403094675)) (node (lf 1387139475112869908) (lf 7527136372163099492404) (lf 909835981346619448) (lf 1387139475112869908)) (node (lf 114912858317001) (lf 8486511197877514797142) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 1130525564072607792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521223397525) (lf 1117004867103031372) (lf 7305658333195195957270) (lf 88521223397525)) (node (lf 7084401006900703232156) (lf 8043681236124437119030) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2040023) (lf 136347898544240) (lf 2040023) (lf 2040023)) (node (lf 2056381) (lf 7010393326728413020168) (lf 2056381) (lf 2056381))) (node (node (lf 15369281699) (lf 7895981168451274506268) (lf 8560172040397571784730) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 1008908578629353530) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101206689) (lf 1130507970007253012) (lf 15101206689) (lf 15101206689)) (node (lf 3244331) (lf 7305658325498614562824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155211) (lf 3342697) (lf 6125039685380314759180) (lf 1155211)) (node (lf 8707655931444491223180) (lf 864785694911365164) (lf 8191246172719034187814) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 963882477960216652) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 1103509463061299236) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108525670547) (lf 1008906381418037302) (lf 747678905762365460) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 9150539922645040398388) (lf 8781541996272953114686) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 1117010363788755030) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1103489673596534846) (lf 2023669) (lf 2023669))) (node (node (lf 270359) (lf 117656804786262) (lf 1071939182068695062) (lf 270359)) (node (lf 105015844192430) (lf 981884782781349942) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610379350171) (lf 1103478674856214536) (lf 122610379350171) (lf 122610379350171)) (node (lf 991329) (lf 7674512142180183867400) (lf 991329) (lf 991329))) (node (node (lf 1324114369164140578) (lf 864776897878818844) (lf 909815090625576992) (lf 1324114369164140578)) (node (lf 127007486173379) (lf 9150503900445091135552) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442819) (lf 1130500273559961622) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 855758700152291336) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 8560181037701221892104) (lf 1335431)) (node (lf 15637717129) (lf 8486484144393913319452) (lf 8781695102167609573408) (lf 15637717129)) (node (lf 12101424440460528091144) (lf 1053947873438023744) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3408249) (lf 8781415867995595816972) (lf 1187975)) (node (lf 1369155863667154988) (lf 1008900882987483180) (lf 7674728333653995716650) (lf 1369155863667154988)) (node (lf 121509793800333) (lf 963886876946251860) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224435015574619766954) (lf 1103512761730449446) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1237129) (lf 963875882702389312) (lf 8191246162823429537812) (lf 1237129)) (node (lf 1405189058732695606) (lf 9150620987438333214772) (lf 8560226109981379395658) (lf 1405189058732695606)) (node (lf 1761367) (lf 8634112177562782056544) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130517868967493702) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 123154363039840) (lf 720660606532976666) (lf 15100813457)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130484879725854732) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 6125012661583527231496) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 6493920523659648335884) (lf 4630618117)) (node (lf 102816082649251) (lf 9150638988642703196188) (lf 7305793448880598712356) (lf 102816082649251)) (node (lf 13490495625) (lf 963880278936961096) (lf 13490495625) (lf 13490495625)) (node (lf 135805324288199) (lf 1130496975696117792) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879587985) (lf 85771236130844) (lf 8560181039900245147660) (lf 11879587985)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 891817184522125368) (lf 12148170915)) (node (lf 16040714439) (lf 1035944470984310868) (lf 16040714439) (lf 16040714439)) (node (lf 1648386740367253610) (lf 1103512761998884906) (lf 1648386740367253610) (lf 1648386740367253610))) (node (node (lf 120409073885339) (lf 1035937874518523976) (lf 720658407509721110) (lf 120409073885339)) (node (lf 9224218816401005428890) (lf 7822284278442500816950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804653068487) (lf 1117018059967430756) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 1103509466953613406) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 1117021359777448042) (lf 7010555466210603302938) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 954865383100809274) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160269373654) (lf 1130512367516958732) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 7674566185375712411656) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3375461) (lf 7453160222693544607756) (lf 1368199)) (node (lf 97318390292645) (lf 8633895976193365557292) (lf 936839987327336486) (lf 97318390292645)) (node (lf 129206375243971) (lf 1035937872975020104) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 1103475378200330276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 8191048004439824875540) (lf 12013723795)) (node (lf 99517816152213) (lf 8265006135112823734324) (lf 1071965570347876408) (lf 99517816152213)) (node (lf 114912724066449) (lf 1008923972731666518) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584161873) (lf 138001460478008) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506572230805) (lf 1026937272333533268) (lf 8560036930209727168534) (lf 121506572230805)) (node (lf 69823350956091) (lf 9150503894947532996662) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040021) (lf 1130484879457419272) (lf 2040021) (lf 2040021)) (node (lf 1941725) (lf 7674476113383164837896) (lf 1941725) (lf 1941725))) (node (node (lf 11611185285) (lf 774704906270769180) (lf 7305649331493499338784) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 8634112156672061128762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181475939) (lf 1103496267847827476) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 8781397851398063046664) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155085) (lf 3457387) (lf 7305631306099873546252) (lf 1155085)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 8191291208715307974694) (lf 11879702699)) (node (lf 1495239061920104516) (lf 8486511192379956658252) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712016101) (lf 1103478676869480486) (lf 16712016101) (lf 16712016101))) (node (node (lf 12147925125) (lf 100064887177270) (lf 855765297222058004) (lf 12147925125)) (node (lf 100617327796375) (lf 963869283820683316) (lf 8560181070686570725444) (lf 100617327796375)) (node (lf 14295916691) (lf 1008926170815397978) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1130517868430622782) (lf 2007219) (lf 2007219))) (node (node (lf 516123) (lf 117656804900950) (lf 7453367393773962166294) (lf 516123)) (node (lf 35738356162593) (lf 9150593966940080570422) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 794689) (lf 5682272789415183171592) (lf 794689) (lf 794689))) (node (node (lf 12282290339) (lf 8486403079600620503068) (lf 1071944679626833952) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 8265105220901695832128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139264581) (lf 1130507970141470742) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277113) (lf 936823494652919816) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 8560199052099731406856) (lf 1597579)) (node (lf 1044931881714614408) (lf 1008892085954936860) (lf 7010528450110397169700) (lf 1044931881714614408)) (node (lf 114912455614661) (lf 105561572900928) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808365639) (lf 1130507970409906202) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695883) (lf 3187075) (lf 855760899175546892) (lf 1695883)) (node (lf 12953460909) (lf 8634112148975479734316) (lf 8781541985277836836906) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 8486511196778003169364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 134701583368234) (lf 15906726061) (lf 15906726061))) (node (node (lf 1319049) (lf 1053947875249963072) (lf 8191264177221939052564) (lf 1319049)) (node (lf 1414164371814629418) (lf 1116991671688364084) (lf 8560289163674697580624) (lf 1414164371814629418)) (node (lf 12618104422856248672326) (lf 9150639026026098540640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 125353386180708) (lf 8781370839695903424538) (lf 1335331)) (node (lf 14161600707) (lf 864793390553235514) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 1130491476795719692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7010456377123196321800) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 7305577262904345001996) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1116978477951549468) (lf 8560181053094384680996) (lf 8633859947400709554314)) (node (lf 15638012041) (lf 981894678385999944) (lf 15638012041) (lf 15638012041)) (node (lf 127008828350631) (lf 1130507970812559392) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 954857688331354156) (lf 7010438369321756573716) (lf 1204243)) (node (lf 12282388627) (lf 8486322028001467220020) (lf 1044939574134423608) (lf 12282388627)) (node (lf 62127843418185) (lf 1117009263874408532) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994799) (lf 1103489672657010736) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981886983818403978) (lf 1117002668079775816) (lf 8560009908611962896406) (lf 981886983818403978)) (node (lf 12685107373) (lf 8486367065097252634678) (lf 12685107373) (lf 12685107373)) (node (lf 15101255893) (lf 9150639029324633423974) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264484920) (lf 1103512766159634536) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 29140078338083) (lf 9060728944) (lf 909811792090693658) (lf 29140078338083)) (node (lf 125907840311491) (lf 9150548933142830039098) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1103503963892465676) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 145140366778372) (lf 3506533) (lf 8781325796003048243212) (lf 145140366778372)) (node (lf 95119232770189) (lf 7084387488397454164012) (lf 7305766428382346068006) (lf 95119232770189)) (node (lf 129207314800843) (lf 9150639012831959007304) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 1130507971080994852) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 98965375664180) (lf 720657307998093332) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9150449850652492824628) (lf 1071967769371164728) (lf 9002857884217955877012)) (node (lf 8265082710607389065360) (lf 1035945569556414550) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488242360368) (lf 138002265882680) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 121506840682637) (lf 1117009265149542484) (lf 8191147084731138834454) (lf 121506840682637)) (node (lf 8523341883) (lf 954863184077553718) (lf 8523341883) (lf 8523341883)) (node (lf 2040009) (lf 1130488177992351752) (lf 2040009) (lf 2040009)) (node (lf 8523735135) (lf 5682263782215928414216) (lf 8523735135) (lf 8523735135))) (node (node (lf 15369281669) (lf 7379517370382741323804) (lf 7305658338692754096160) (lf 15369281669)) (node (lf 56630687883331) (lf 9150639005135377612858) (lf 56630687883331) (lf 56630687883331)) (node (lf 106993846205060452603936802) (lf 1130488178931875862) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326257) (lf 7674611221371986198536) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1207006484530044932) (lf 3309935) (lf 8781370831999322030092) (lf 1207006484530044932)) (node (lf 11745452199) (lf 954857687458938924) (lf 8781650069469870669862) (lf 11745452199)) (node (lf 121510062301387) (lf 8486529206778466173004) (lf 121510062301387) (lf 121510062301387)) (node (lf 1925227) (lf 1103486373450989606) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984211) (lf 864793392365174842) (lf 999880487445397524) (lf 47832446984211)) (node (lf 135801968320663) (lf 8486511179185817124916) (lf 8560226106682844512324) (lf 135801968320663)) (node (lf 14698569875) (lf 1035947768579670106) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1103512763341062206) (lf 2023603) (lf 2023603))) (node (node (lf 778303) (lf 1053962168901124186) (lf 7674737329858134196246) (lf 778303)) (node (lf 106115691421857) (lf 1026920778115612726) (lf 106115691421857) (lf 106115691421857)) (node (lf 9224371956933029609626) (lf 1130512367248523272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 6272568599774962565128) (lf 3219847) (lf 3219847))) (node (node (lf 15503646887) (lf 8486421093999130017820) (lf 7453367399271520305184) (lf 15503646887)) (node (lf 1646665) (lf 9150566950839874437184) (lf 1646665) (lf 1646665)) (node (lf 13134550210374361710628) (lf 1130512368188047382) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 7305766411889671651336) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f46ef4df382ea05e4703406380c6000c1f14a4d8352011c037874f0e961c1438187010de2023c9e682db01be07949b2820b077e1832522c28500de2094098874f0e961d2438286f104da0dac1b782f905b23c441c593ff279a50149ef8a45149a0b2c6f98dc782ea3872526cdc702ea3722522c745149a291c0ff86b1148950169ef94010492500e70d81751bdd500670b81751bd54f7e6f281751c214f36037815b27993cf641084488f63227c3d84f118e9e1d2405593c4904b1d243a293de82631d3c3a587490e8a04c479e806f104a39cc1428f1104da4f7e0d882449d3300bc02e4e73904a39cc74c81a10262091c3a7874b0e924f7c72893fd1daa09b4140836f06d64fe6171837126dd4fb69ba828ea7ab09ec3a48eb9853e0daa6eed3ed0f7d209679e93df1ca24ffc71793f905c604c412f8eb91bba1dec3df93db1d320be44124ddda7f23cf409882611daa4f546c993df1ca2091c3a487050df21e443eb8ddd051e0dc41b58285060d4ffe0a893f4a7f33cf409882611daa4f546c993df1ca2097c75c82470e920da41b78371050a3bb474c81a5051e1f5c3ed877b0f021efc3ca81eb05d2377470653d7805a01726eec10d00ba00b46ee53d5a7be047c728536f851e4dd40f5534f913e1efa79ec1311b8a3c469fe93f89b8b1d3c3a587490e8a09c413a8073050206ac1224131a7ce3ae49eb93f927fa3b541258dc501564f9c75c93f927fa3b549eb824b1b8a01bc1248e73008e022c0a88e2f028a04c4412c1751c1904c69eb93e71d724fe49fe8ed50496371403782491ce6011c045808f0262209479585651e7a14b43a487470b7a16dc052819306d5209623687470e8a321c24484831e3e3c4479a838f080205e479e84b10b7216f42df8517269d1ed644f880c826304c479593ff0e8e12c43c2c5c90b7104c676a824b1b8a056c6ee80c308da01bc3a3874527aa3cf49b788250f0a1ed4098822b1a06062c1468bfca6df1d1c22383931e3e06349b753ff82f23cf29fec74927f709ec1c0836aa7f34f7c72853c78e9e1d249e353f7821e05929fac7490e8e4fce038813ea7e30dbc13d838aa7971c1437c805500ae0c1c9e553ef8f624fb644f8790a7d722843d553e9914e221a9f3c7490e8a4f6603993d8a7cb120c23353e3859600e40e353e18f121f1a439c8a310e54f4e3a4874727a54f661408240a7af1d249ef8e5127b20dac1c093d71da94f7e3a4874702da05bc7178e0d27bb01c49e953d78e924f641b5837106de0b8c3a787470e8a0a2c147838b0fae1f643bd877f0f7e1e7c9eb809f04824f5475c8f3d095612c479a8f2b27b63a6417c8e0d02ea38bc09f814f02a237746e28471006601fa9edc1a503d54f5e3a393d71c5e05d40bc8e0d1e7a14b42de53d78e8e01c49eb93d50b723cf29ecc7490e8e027405293d51e7a16f42dc93d91c5e050c06a8e0d02de172472853d982ea14b470653d78e921d1c09f814303260354728816f1c194f563a4874702fa05e47068e2f27a703540a153d18316022a9e7c21507154f36022808aa7971d24050836ea7931d24441c09906dd1e363c68882a7874ef49e153c7813202cc9e2c38b06d54ef63b293bca7872ac43b38aaca7831d243a393bf80e2050a9dec76d155d4eee3a4828906d54ea69d487fca77306cc0da870ca7170d1c2cb938aa76f041c18347e391461f8a9d9c71527654ed639383dd0a3d4ece15982daa7630dac05285baa75f06bc01353ad868203cc9d547ed914e1fb29d5c70f056a0b6a9d4c8a70fc14e9e27685069117222c3764839913220e23c5c56910921e2c4218520a74b02e41c553a386424e86427885310094e7e41a8847914e211a9cec51f273720d4420c8a710814e663a48333066a0b0411f5397859e1e3e3f4878f107a141a9c7d38f0e191f9644c87e4a72b1cac290539389de15a29c8c5490b794e3e01080230be54e362cb80810322059a9c5c18f0102059a99bc7010de64cda9c4c3470eb94e1e140823ca70b09fc11f44e78d3a162422c849a89bb137404d84e6a70713ac2825381801a008c1e7537f86664dc49bec07303560a0411f537b8356097411e5379896a4de29a4c39d26914de629485b4990f01d4257839d08d5321638a834305b132066408c850caa19846434c859916195c6424c819906320432d8c7ea6ef0a4c9bac7bf26e7227c3eb43378e920cfc19b53718e920cda9b7c4b50a7216d29b6c3450eb94dae02c83f70e660fd23d9c87d0f654da61fb862f8c5e18dc3865367867a0ad416c5365813e028c01341af835a06bc386536380b212bc1fa53618972029a9afc58f09414d7625585b4a6b7163c2525359812e06729abc74917cd2e8e537833f17454d562e59353895613929a8c7450e922f829a7c3e1098a4d36406889f10554d2e13e86c8a69301d42578462a68f360c2b28d8aa68301d41cb9340a68b12a402c841f072a0fda99ec4a926794d0e2e584ab0b714d0623e84a708c54cfe254842b07e94cf621584e4a677165c1a6875ca6731c0c37a9337868e4cd62cb875ca66706c411e485991462162998c58f0eb94cbe38586fd03fe0c1a26dc4450ad5134e26984db014d229645388a4a65b037409e532b89ea13dc01352f1855a0d4c18f52eba5e24bac3129260a65306c413f8204a64f1674992c4ef0acd31ee25f84c318f5) (ReplayFast.packedGroup 6 0x38446cd80471e7a340c6a585a70a62339279ec06f048e1d3c3a286d50d5e0a347148c1b085202bc2548f3d09c950be0d287491d8f08bc3e587cd0ef61dfc3eb87c127b60b8c1b48371051d0a460989417148a232476386d30d061d1c3a28d030da61a0ca1982310ef61f5c148876b285d08c63e5812d046150ce36986830e921d1473e837b052a1f5c3bd943104522f72763c131282e1a0c35d8a450e8a069476394310ef61f5c36982950ed6352aa18c7cb025a08ca763c7470e8a3b1aa17c7451a954fa637693e910ad509e3af8d06a82f503c35d8131119239d470b8625284e3aa2765c04701151aeea0788c91d961aeca0b8e17284f38e4a1953f7a7ee50faa0bc7490e8a4f16039828104820914a1881cb043a1d3c3a58749042e09b4089828127891aee7658e39281e04c452288c90d7650a434194271e170694a0e8bfd845e1f043c0c8a10f991aee71c87450e8e321ca0782470492092ca1786d50da20a34a0b86831e161d3c3a38745288a01bc35d87810f8650747468e131caa3a5405784a90aca011c21484e517fa3cf60458cf583260e2a35dc06f0e8e1d1443d86bb02f216940b985a91c2238a467a8e0f17fa011c057819301153c2e6e08e6d1d223cb40378047015e023ca0e846d09221f04785877f07223cf2a17ce39281e50a434186b510f61e043e1942f283a3a42a17c7470e8a340ca0e85651c2550a671c87450e8e321ca0794179c4e05e47934e39896a38e2765d40f0262291446487010df21944a2194171d96508e3a787470e8a1b545ed828d045630446a08cfd284604b42d48e2b26860e2aa11c12d1c513b2e3a487451d9634f2a0bd4472886232437c87010ca2503c0988a45282e384c0d2941d0f7e1f043bd877f0fae1f3411786831c4e4f4c71486d52851505ea219417288e232437c87010ca204c4522874728965134a1794230daa2f6c74681a5283a1f043bf87cd025a08bca1cc6ad1a01508e03787490e8e1d14a1c8cff17b2022423380a5284550be3a48747285e3c8aa25d443288e232437c87010ca204c452293d3289a3a240d2941d0f821dfc3e6822f045a512c3a386ad025a3402a26c7450d061b4c69e544b9d124ddca0e541791921be43808651282e04c2a23d44311921be43808651281e04c45228dc5022a511c6cd944982da367aa23c24b282f1d1454f8aa50d5a505aa22cd9b02f23702a21c8c9281e045ca1881151c2e05b471b54318e921d140398281048250c46e25441849e0a4aa1fc06f007e022aa1ec9d313b2070c512543b8d5a28ca5edc7490e8a2f6c3568bd6a8731d243a38cff17b204a451753f78e9e1d3408993f6a86f00ac031806103da1e44002877b101a0f8a9e9c4a727a5507ea0f941d0f8e018c3c48d83102a4f92a0fc7490e8e1d14709941f1d11018e3df87c70ef61e243c8881500c550d600081eca86705e4759543180de1d243a282810482097c10d542f8daa33fc0968bd8a85b224c4085423a81e1d241b5836f06e20b8c14a87d70ef61efc0f89422a8571f1c4288814a8531d243a28d3d17b208ac14954279c2650960bc8e90a84704b47095421833e0912a0ec1a503d94f961c983e2a7a701bc3a3874527c93b2e1158bd89d871d3c3a487050df20c1c1c583689bab0e4c28e83e6948b29140378ec3014a37547654ec79a0e1abc6814e398e8e50626ead40f1c364f4c0bc8e391baa3b3a761c8c91cf204c4522941d1d3a01bc3a487470e8a1c1438086f906de4f2c7888307014e503c70d81791d9e12d425886511d863b1c312941f8d062f5c0968cfca83b01bc3a787490e8a1c1437c82810482097c1b5836f060e0e2c089821aa837008412254038e921d140f593db033e3a7414082449d9701bc9e9940327fe38e2522c131119239e43a487471b8a36b49f38e9d148a0da41b7809d014a4f4c71c8ecb1bde500c0be93f51d9e3cc60c985b89d9706943a3940f2836386c76181790c4a3b3c0f693431e623b2a9e9c16d02de386c9e98deea8371d1ca078e1b02f23b3ca0cc5390b79504e015805c948b232409894131d961d1c522940f1c3605e40b68ecf268638e2a09ce791b8a4f9c74e81a505c607ac6d68a45281e386c0bc816d1d9e3cc471c540f80e24f4a798c7c10efe20846ea84b1096a3b1c761868308e239a61c984489bab1d1c3c24a458e0a1be418348c982621d3c3a48285148a3714a09836b06de0be40ff838b11925054a0148c98e9e0e2c1b880570e8e506412588c9051e1f5c3ec877b0efe1f2c3cf8e69268602e49ef80a727ea053c253814500f60004019822f0d063752734d4170daa1b447028f3102ea082c7148e6927ea0514a0754178e8a2a84a0b8aa6a8331d3c1c58d9902ea50546cd48c98e8a233c46586b11191505e3588aaea82729146e293e7050a1d241b5836f05f2504ca00941583164fd2a09c2850e9e1d249e254118d063b7aa07c035281b01ec147940b8f3e502645087d8a80b01d425380a698271d243a28b2d14b208ac5c64a4d8e8a307c60b86b1182529161428f11148a01bc412805702621d3c3a4836b06de029c1b8838b05f24ffc526824728091f763c487dca80b1d243a387452802500c14787d70ef621e49ef9343096a12c4a0281751c0a380436a8683280f2f740968d02a80b38a47138e250daa1a0c35a820b0c3238b29efcdf31c56)) (q (ReplayFast.packedGroup 6 0x1d3c37887050e021be43a587451c2209241268e1b1b360b64a1f830303fe083c3a18e2d0c1e37245858b130cae2c6a6e4ce1d048e1d3c3a281c30596302c6e48f31070950fe70e874f0e8a2d04560838505963cc46e4543186a21d145c894311c22092470d874f0de21c1438086f90e961d1418182d9041e50ce58e860f038634d2a18c3510e9e1c1437c8745060638741038e1b07060dcc60d540198261d141ae835318365004a03c3510e9e0e0c70e820705ca384aa00c6f10e0a1c043a587451c22321458e81c31a6a183c33b8e1d061e3532609c3510e8a304c1ae835318363b7e038874f0e8e1d246e3c385031604fa609c35113b7503c19182470e0a1be4182876718250c8e38286f90e8a0c145c842b18e9e1bc4382874506420c8c15882ad0556276c58e82db05b2372c3a48e1f278a371ca008d5e9b8f4f14123874f0e92084c70d824b06d6366c798838a93b7501ca188dad1abe3b7c9e2824713b64ff470d824b1b3650cca1f49db9dbe1d3c3a686f10e0a1d14a21816505b650fc6e389daa8874f143a787050df21d241b7836b071608340878306a8671d240c5836aa863091c70f8d79284636c4a078df7015250fc0a8942582de38faa11c24d0496397c1098ebca80f501c70f941500ba1e443c9889f11421efc3d593db1d02505c6d8824d0496397c1038ebca82f01c43a387492812373c0728145027d502603887470e925022a0ac0710e8e1d24015802d1b62373ca04c0cf02a60502a03c749278a36b4a00c36b27a34f141b88e1d27a20c543fc87f710a221f43cc87c500ba4f6c0178e13040e38429e8c2471c36092c1248d9b1c22011c03793cd8e9e0e2c78893d09b5b4f143a7874d0e8e1d240388dcb027e37ec1b58dad00ee4f1e0c5816aa78b0a2413d82289b5b503c6e5874f0de21c1437c87450e9236b414e836f05b60c1c0ff8b190d862c4c9a3c6af026136b63a78dad27fe0e2a6fdd40f0e0a1be43a28749051608a4144836f1bf60c1a79ec2ad06ba0c82798c0ab27993c5e25686c69dcf385c3418e269dbf02c49e34e65a68e357a702c28b0e9208a4144836f1c0a0a2c11482890e0a1be43a482e3060e0dac1b88e649d8f12dc3634eab8e8a1b1a744c4ad014d3996a07828f0fb6224c3e187451cca07c4743c6170d8539963a28e130d8e12e4a124e55897216e2702c28b04520a243a2874906de37ee0ff86c29bd302a4a1f4dcb819e4f026e3cdc71b96365c0a38d9a9b9705340a48dc89b8f372c707814b1b3d3696723816f1c0129161558de88f9b36946ef816d1bc11e2671b816d02de385ca078dea8eff227c3e5477b91261f0a2d4c8930f2908a646482291caa1dfc1148131148a23243a487470e8a1c1438086f9060e3b0c1b486bb013a029414085a9190e11ac3288023071a0e5c9e0877b1bfe37ec6f58625283a1f1c3c4881507c6101408f8d5a8ef7371c3a28747190e0dc4174877b1d5218945c586ad170d16a646482290e921be4382830706d20dc43bf85a9026229147008edf0f9a0ba43bdc1a503d61efc3bd87d70e920a3c14a822b0d5a2cc26f4c2cd27520c826dcc8a70ff936de1248f0a8eff2324114877f0df21c143a4830706d12a263a4836a8eff08a4464877f151238146f54a898efe16a411488c902621d1c3a287010df21f3464386511512381473a4a898e8a1d1c64387050df20c1c54482811d523a8431282e917092a263a4836e8f9b3814755477f8b5208a452288c90e0a1be41838ec327921aec04e8db71c023a2476f81a505d24f6c3e0877f0f9a08bc1238249049639945448db89b6f23241148ec30d76029404e8131148a1d1c3a2846b00464f047438db71bd13a1e37c87010e8a1d1c64386510e8a3a1c6ff86251a7a508c7854e878df21c141838e9505d2371a526c745182229343578c1a9c0b0a0435d4da582de05d47074d998f9a50241494a89808e4f422d4c1310452232476186bb050236946f58683014a1d2437c8705060e0da452287470e8a38149fa93ff032637146cc85b90496381c55585a915113816098822911923b0c35d82811b4a37ac3418a450e8e377c9ef93431d8e38126d2c8c904523b0c35d8281014a1d2437c8705060e0da47438a4502621d1c3a2817502fa3694174941528024f7c34193431c521b545c64da58e8e38746d28ee69d8f1b54a034e958e8a2e445c686af17093a1e11488c91cab1d2438286f91bd20c1c76183690d7602946dbc74702ea05f47098e911b4b3cc49fa46bb8e921c1437c830706dd08a646487490e8a4f1411442919d12189478942298d76503c09888c9282e0a4479e8db71d123c5c114423191421e7a114c8c9148a04c43a28747190e3a1c30c8e951d8e23243a28747148a08a414987d70ef608c468142298e8a1d1c6438e870e9209241258e551b4a085c9e98d691d1a340c5ee8409045250c43bd94298f220192763c7450daa1abc74693d31b8a36941258aaa9b6f04c4464940f0d760a4479e9417285204c431281a5148a1d247898db71d8e04c478bc6ab0d621d243a38d0b025a2f926dbc1310c4a29143a4824b1b6e4f4c78b86d5280e1ac41158be4a80f1d243a38745280d50be0968bdc9e7b1d1c3a28e131c4e18946438e248523505ca0786bb148a232409887470e8a1a0c1488e130c3618947168e251c7238aca1782490496) (q (ReplayFast.packedGroup 6 0x387c38286f90606242a3fec7450e924f6c0f594211c2d0bae3e182af05d6381470d42eba78a1d3c3a3874900e20baa3e1c2af0e0a1be43a287490f864f143fe8a89281e0c8c1b58307053e07fc55386c3268e2a7a544c2af0f864f143a4836f055e1ff43e193c50de21be43a28a89053e4f9c5538e171536083c0ff87431c5a2a7c32d8aa895371d147098f0b0c2e1abc3618e7295130abc3e18a4da78a2a223fec7c3278a1d143a48eb915551f0e3e186f10e0a1c0437c874b0e8a1ff470f8a9b053e242c52683571a960c0c103820f03fe38b43078d410caa34d2526c7c30ffa387c54d829f12160a6438286f9149a07fc1814a4d8e8a1b0c5268e2e95371ff470f87c30de21c1438086f90e961d14555835d14ae2a9c1818207041e07fc716860f153e195454d490b8e8a242c1a9835d1835242e3a28b9106ae2d023fed40f00e21d3c3a387491b8e1c1437c83050f861bc4380874b0e8a1ff45a08c1718360d746fb8ed705d23a04103820f0e86183c77e8c190cc2302a3fec7050df20c143e187450ffa0d5c1a98b908ffb1c1437c83050f861bc43a28df71216295c3fe821503b21d0c77e8b7d171e19845c647fd8e8e1d145b58ed70e9e1bc438282d91cbe2b0416582c906260c845c787fd0aae229c5ae8acb906a4e9a485ced70e9e1bc438286f90e8a0ba418683111d02081c10782d928611f0e3a786f10e0a1be43a2874926a2298414f8299173a2a243e1940f060a2cac1ac8df71dae0ba41868e811596081c16c47ef8c923b1c32647c39c3e304c70e42af8e0a1be43a28749055e4d4448593c50f86503c191830703fe2f745eb86c3268d1f0e48593c5048e4f9c3f78749055e385c5858e13034a08cc1b787cf05c6224c3e193da96171d3c37887050e021d2c3a28749040e083c70882d90c1e2f54565490b8fde0abc58e890a95b70d64595490b9c3e1d143a4890b048e1d3c37887051c3a304c5ce829d0482385c585940705ca384416c8e13049a2b6c5658dc91b352c2e3a282470e92242c70f8e1d18262e7414e82411c2e1c1437c8b2b1616081c1814c13a6a21d3c37887050df21d143a4835916560c0c103820f05b21d0c565831317bd2c769a8874f0de21c1437c87450e92503c1828b2b163a2e741ac8df71dae0c3418882e915962f7c74082d904161d0a58ec7450e92242c3a3874f1b8d1fbe15787ef18262c725eac1c317a9304e12387ab281e4d443a787050df21d143a48383060a2e7459583591d7a3a8c76b83790496500471f4b1d855e1fbc3a787450e92387c70d8e1d07060dcc5ce49db8c2e1b023f7c24727ce1fbc70b8e1b0492092c7088d9b008e4f143a4836b0e8a1d2448593cc8fdf4f143a2874912161d3c3a382eb827e0dac158c18b07150abe3a786f10e0a1be43a282af0ffa229c3e882b1278a0baca0783231b960c1c16d81ff0fde01c43a38749027e0c8c0ff93c51bf6372ca07874f0e9a1bc4380874b0e8a4ff4103820f02d6183c36180770262276c6d68b1d038634a43578d30963b37940b78e3293b71d1458e8d3503860952175c74513b626e412382b127ce385c9e2874905d64ff470d836b0492092c0ca818b1c223b2c6cd42eb8e8a276c175824705624f9c70b8e1d278a1d246098e1327b61efc1b5889f06e21fc418b8e218eda352a609c74f0de21c14380874b0e8a304c103820f1c220b64a194c138e9e08a41c593ba95b71bc4380874b037a0924307820f1c35276e12382b127ce385c70e93c505d6276c1248e1b27fa1f349f38e170e920dbc1b582f906e2384c9ed87bf113e1fc43b2831693b7091c15893e71c2e4f1417582af0ffa229c3f087491c22276c1b7836b05f2384c9ed87c710a21e644138adb0426357c9e8805d055600b41684adb848e4f9c70b93cb278a08a470d824b1b3601bc0238f11011e029c23684b3096e389c7348e2493b74f1438286f90e8a1d241b7830703fe081c3f7c6c304510bbe15582cc85630bac1588e1f048e1eac4ed8ea285d70ac4157880111321fbc17182ad1826503c1918df715b63b5c1758edf05dd2b6e1718323281e37dc1748ed68f5701c43a287491c410bbea0782e3064637dc03882470de21be43a287491d020bbc56d8e5f041206a410582071af2090c3a18ebd282a3a8c125805d1b621e4ca0488a11b9e1eac0609417061a0c3c60c4adba7821c143a786f1037a0b64171832300e2091c37c87450e92008406782431b9e3a8c165824915b63af4188820f28631d0c58d5401a7fe36c2191c7490645304e17182b10e92387c191d3c506dd0ac6123874f0e8a1d241a88c1305620d741a989b918360c8c70b824104ee0e0a191c7451372091c3a4940f06463886121802127810c8e6f582e71d410ac660983510e9e1d1c38286f90e8a1d241918357056201c4a0783051b8e2d02158c2470e8a1d2470b8e2100e60ac2191cc1306a2091c3a2874913720c8ca078e171c420ac60cf8242855f0ac41a88c13064a0abc15682ab1c42503c038874f0de21d1c38286f90e8a1d241828ac105b6033c0a14e21848e1d1c3a287491c2e01cc1218241001e00940d581b10132029413b828308d638447098e1b1c5e389c12781eb1b361f1c047885108da209c22483911c42124471486d506be352a609cc1328020d7ca1854458822510e0188060a87f195c60c4b0b848e) (ReplayFast.packedGroup 6 0x276c0f64127825605dc0938279174e27a46cfc1230e9205b43e68e3f17b70be41b74ba7824e1d1c0958bad0b72512c0bb8ba71dea4ff40b68e46974f2eb409587470b7a145c2dc85bf08121d143a4839307c2203444f882b098a11140968547174d2f5e30b8bd6824f05dc0958bdb02da049c4f48e471c7e09ec9a849e98e8e4d0c9fe8ef6824f05dc5d694011e022f6c09593bb024e04b40b6880d113e1e74091874f0e9a1d1c3a28749088636f46cf8077005601f42228e8d13d24d0c0b353bb87b21d1c2de85170b724eec1c68393279a0a44a1f83e4a79b1d1c3a293c580ea11aa9ddc7470b7a145c2dc83e70c4a509a5edc177175a50047808bdb0c4a3a049fe816d1c692f6e5d6812b0e8e16f428b85b90b7e05dc1ec94011e02102437c87010ca204b45eccbdb17af0f949a684ca975b05dc09584b509722eb4779822902ee04ac25a8bad1de64ff40b68e44975b05dc09584b909562eb477b822902ee04ac2558bad1dee4ff40b68e4a975b05dc09584b91e0212c43a28749175a2f5c5ec88c91dea3af434186d5285d3cd65d793cd17c12f5e0bb812b09620294091874917b22f5c77a836f27fa0be43e64bd7825a05dc09584b91e022eb425a87450e921a0c5f08bd70e921d142048ba70e021be4339864697b305dc09584b91e022eb420484b1096a048c02d87010df219440968bd90522507a5ecc12b09721be425a87010ca205dc78087450e921a0c5f08bd7a79a2f5a5d6c12b097205dc5d68bd9121623247514bd9825612e45d681771e0212d438086f90ca204b45d78bb18c4a4f4473c4baf8e922eba5d6c177175a242c79a4bad82ee04ac25c8f01096212d425587010df219440968bb1175a2f645ce8f359d464ff43c44bd982ee36c49fe9448975b1d343a5807708e212845d64bb18e920a445d7cbdb17b12eb63a28749175e2ec43588bac982700ac1c9847100fa1e843cf8893114220444168c129ca3015c13c80a69b7b0f643a387010df21d143a494010ca236f49a18e471ca238d434193ba9b7b3c8c79a86831d19367e3a38dbd268638dc5ce8d9e9b7b36f45ce8eae9d1b0f6438086f90e8a1d249e28e8ca89b103c262544b80ea1d1c3a2846b072e0064233874b04f23b2c05380ad26b530461438c10a8131d14a045447896a12e478f543f8812171c791543389725022a18c4ab09723cd2609c74708120f8460984c4a84f171c74654218e8e505e25a940d8a5216f2a04c2870d8d501e25c94018e8a2df29e8c7450e921b545f286b117b94f363578bdca78b19449ddc62517ad2e7613b8b9c825705e40bb8ef9025605e411493fd26e705b472653519d964ff47254ecb80ea1d1c3a284a701763b2c23553478e8a1ab43578bdb025228b2780c1311e013b7e015807e825705e409584b31dbd018603085a90f9d3b7e9a38eaa825705e49a38edf02f204ac9a3c28902ee3be2095c74502561b1a793c3931e2310241f1412b82f23c9c79687450e92027c25b8f19072610240bb8ef906de0b8c0958eb31be60be47488e87a7b63a1c031412b8e921d14122819f035639b401780610f22227c3bc812b000d3b7e2568eaa9d9700640534ec789661b1a75cc2890d8d3a7614186c69cd3173c2724e338006017a5e2c6ad178938b609f8ee71c5d3876341844c9bcb16a44174c118e8a30426e4c683284d371e42887c703d9228e3418ea29113228c44486ec8f4701ec3d187c69803109c2724b6f8e8e1d245b7835306b22f1a5ccc7470e922cec600835d173136b62d487da9a8314a47794c1b8b8e3bda609c5170b7e16da608c6430d95302e2e184ca96df1d1c3a48b6f06ae2c9a5fec74917ab09ec1b74b1d83562c7240bc807102d2e7603787450e92096c1204b7d84fa1b1a5b5c76513f92d7674e831d1d79242e039890a963b1d143a4807304ae090a585c7651a711fbe38086f90e8a1fba56dc07b00be2b062d487a0955713bc2ce8568954f1d3c3a587450e9209d41398a9f84ee0912485c7450e92242a3ffc8a30ffd2a6e41988070f491e8e42887a294d301bc05682611d95291e1ab8a44921706c413f8244909321443c34837822a14f2412c8a310911f6670f940f1bed1f0e451883685d70aac16742af85560c8209fc2af0f860bac412940f121637dca128a9b12162a7ca078df71d7a1d1c3a28749028604fc9ff8021019e05146d88dcf006601ec3cf88a10fb2291c122828305263c0436a8ef72686295e0be8ef8948f1d3c37887050df21d2c3a2827114d20c1476b82db14ae0c345234a9f9d7a1d3c3a3874906e20e1c0a1813f27fe033c0a28db11b9e00cca06490ba81e1d3c4858a9f0e0a1be4182490b8e0a1be418283710e8a1d24485482585d61d143a48e1f104a2a9c1b8890b92162b6c9a847cb8f964dcc1474aa78e9e1f0c1758e1f104a2a7e1c187450e922a7a412c82505d61c1437c81fb06052a260b88e0e94c306945fe93da904b0bac3e182af104a2a2470948259c3e2a6c3a787450e92209455381ff158229845558357070629a2560ce1b1c3e1d3c37886f90e961d14136820b03b238741c187431c5a0dcc605943f18212a9e70d8e1f0e9e1d143a48e1d07060dcc54fc90b17392a263e182eb0e9e079c1c18a8895371d3c3a5874500e601bc13888ca95131f0c70d82eb1c3e1d143a48a89173a0dcc70e4a8985d6)))) (q (q (ReplayFast.packedGroup 6 0x14e409287471056503c0bd812b282e37fa415c1251c4a05ec0958e391bbd14e64158125027e14e44858bc7281e2f0a451cbad1c1914e641585391146503c5e2878491470f6437c87010ca204943a38e2f1c36384c31281710256383c9a18e29175e1b541af8d44905720ac50c88a3024a1d1c712940d16b920ae50c882b1147503c3c2c1250e8e05ec0b8812b0f0a3782415ca19281214e40928e1b0e9e1d1c38286f91c262d742de85b90a5a171c2a385c91bbe0c2c71483871c1e0bb42048377166514e6092813f0e8e1d143a488a31056387c3ec8f0100e2050c01185390d0611ae77a846b0962295a29cc82b0a7209dc751482b90561d1c5ae85bd0a9616e258ec1251c5e384c7138bc70c4a0e4c58e83e71c2220540d08dc696df1d3c3a687470e922dba5e3c1251c5920ae092882b02562e9e052809f024a04fc3a387450e9212aca1884b11c523c8c0a1868300420914757482b824a2e9c09580a5013e049409f9447284212c441586831e252e9e4518ba7178b1d240528745013e1d1c0a18021048a503c092813f16ba12c45e1c17b1c1a38045d6c6831bd52e9e092813f1c5e2e9c4858ee7096204aa5d3c1251c5e102409f8e130c4a2e6477384b116b92e660928b9d286e366a5aec1250255228e092874f0e9a1d1c3a4827d10ca2d7470f8ef700e24fd40a18015019e276c09287d91c3e505425984b9096e3bd477c8ef30726228a5b7c07127ea050c00a80cf13b7276c0534b5d8e8a09f43638a19824a12e409549db815a02dc0b548a38812147402f83e111131ed43c84865895a500229cc1250e8e1d143a48e1f1d4601c429c482b824a1d1c3a287491c4a3aa429cd41b028504ae0bd817f1c0e503c715412796de2e62092c125025608a40958289024e1d140bc85390d8d04ae093817702da2ec409545c188da1382093c125105608a441588651216049c2e08a19111121964ed8889105617040938747114605dc0ba88650255276e444882b0b82049c4ed890b143305dc3a387451e023bcc75186d5190e28624edc8891056170409388a3096a04aa451c7010df23c7c32889da911304940bb8ebc905717044158ba7097212dc0bc8f18905717043a3882b02ee05d40958ef310cb50646fb47958c52222443245c1824a049c3a387010df21d141ec88a30b822324739865113b627a473c8625287233f22e0c1251146170420481270e8e2d74485879502ee04ac78085bd0b721b544ed85170b7e2f5a5aec12511460f6409387010df219440bb8f011d7a276e36a89e8914717043a28eb90b8250243a38177025616f428b89da8b83049409387470e8a170448588a311921e540bb812b1e023a8c25886d514333bd43418d028f2b1d1c3a2874916ba1e5476a48a38b8202943a484b902562f6c6f945c188120f6409281270e021be4451865102ee3c044f486d50b823af24f4c7470e8a342c68186b119fd170673c85c10c4a018a451c0a5081204943a28749097205e40958e911d9e0dac1b7837105c6228c7438eb29147029404f87450e920914120819f048e4dba2e0c0a50e920dbc171809f280639e2148c5c1099504961488279024a05dc6cf93fd13d204aa29cc4b9095a3cb20adc7731a150496148827900ae049c3a3874902b605dc0ba8d9f27fa02dc0958df7014e16f429c806f00ea240c7798db11dea0494609415b852209e40ad83511835056e0ad8177025612d4779479597862f145e3415b90560a4413c890b024e1d1c3a28749081205dc6cf812b1d463c042588ef507261a0c5d68bc3104604944498c1314321e546d8815b1b9e00b402f482b897204aa148c82b052236f4406d3fd101920ae14893fd105605b440684ab1c9520ae14893fd105605b440694211c8920ae148882b026209ec3a4836f05c64ff4204816d1c6a189403181f090570a449fe84b9101b05e49b94291852205dc4068ef902da2ec2406c29102ee3bdc05d81270e8e1d1440694011e0220ac7798059190e3bd445180a704ee3722451c7470e8a01cc451897e90573c0474087470e021be43a283d91055203614881771dee3a0409387470e021be43a284a9095a3bcc328880d1e0120ae328880d8c4a33f468086ad19fd0a460bb8e810256049c3a38eab0b7a16e4a0085170b7e3c046a087470e021be43a283d908120a443128651101a340467e889f0d5a20ac2654eab824e12d425c84b11de63c0477a862507263c9c5d68e8d901e208645088209c8f01cc13b80a688cf01d4233429188120a426e4cdc91d452eb670e84471d4611c45ce8db085230f641f083e5071a0e4c9e682911e5504ae0bb81791df1049e5d6812b2812391c46481269c8f05dc0958279024e306e9fe8d9e825704ac5d68c1b024e08a46dec7470b7a1c1437c874904f60dbc296830698372eb40938ba78e8a3ae2093c12702561d1c5d685bd02ee3502093cba7024e05dc0958c1b02da08a45d8c7471761306e5d3812b0e8e2eb42dc81770e8a3ae460d4bd99c660f825d8cef7268638fa5d3c1270e8e04ac5d685b90b7e16f428b817708122e9ca048f0111923af436a84cb105e224c40883e5025a4f425d3c409024e1d1c0958bad0b7216fc2de851702ee276c780812d0df20f64380865117622f624edc4091d560a241418ea31d0206944ed83e1071a0e4c9e68ef493b71d1440a88510f8e) (ReplayFast.packedGroup 6 0x1cc9c24bc580e64e1a5e1c5c926f12ec6039937a975f016499f4bad816a4cf25d3c0b926a9118e03a8462812701bc049408f80de023a307c7110c1d0b7638a82dc85bf1c5416f446580ea1192234c07508d11a4e3a28692840b015c102424580e6091211ec073047908fe039823e848301cc1204b9d80e64cca121c07304850cce3a483328afb1d1c2be46978e8a1a5a2bfc7470afd16063a385808af71d1c2bd43f780b20fda085c05502150236037808c811701bc045409180de0242306c7110c19185638886148c231c4430846138e22184a28ac7130a291a563a286948d331d1434c46918e8a1a4216dc71505b50b8638a82e085b31c5416c47438e1e1d0a19cc74906710cd63a4833486631d241984b9980e24cb209ec071027904ee038813a828301c40a045838e8e160a1fcc05907f10fee02c83fa87eb01641fa412b888604aa5b7c71526cd2d761ce93629657015c9944b25824a362a553c1251b0d2a7e0928d82951304946bf4a77824a35d252bc1251ae129060928d6c942f04946ab49ff824a354a4f4c1251abd242e0928d78914704946c7486584ce1d72424c2891d111f2e3e5822e902317bc013480d8d3a1d723fec7e70fab22143ea41638d421d720b0c1630eb605823ecc3490f471a94136446b8b964d721fec05907f9053e2dc85bb09f21602098c0b909c104ae09387050df204aca07846a8257049c13d874906de049c13d874906d61e8c0a781270df21c1418393fd0e9e1d3438087fd02ce1f6409f812b1c72501c32881310e8e1d14408880d0e8a04a451c9347146920363a287491e6904ae09f827b0e8e1c0437c8745042608640958649026220342b288119a0e27a43578cfc901b3a447598dc11cda3ce4126861b1e151ff637c8705060e295c9ea81268fb3049c37c8705060e4f2c9fe827b0e9e1d343a387010e96059c3ec8e39280e19440988e2d0d0639d471b8da91d52052431288b3142e1efc22284a113fd1f663a6812727fa1d2413d836b0e961f647078e2b1c2e38b46cd8865094238a42e885c308e22eac115829f14ed1f6640681268f470a7c9f3414f824a357c09393fd02da358a093c7fd281e049c700817b1de9050e9ed822b27d9049e3fe81230e0a1be4a078305027e049c03881250e8e1d2442493ff27ea050c0a2814f0042005445187d91af23af46d88dcf016200cc3d1890b1d461a0c1258f0100f60a1c54487a1014e081477988930972185c4088dd51df11e8e3fe884927fe228c6d893f5029e373c01981230fb2049c75e8ed7024a35e43a3874900e2050c01081450e0a1be4a0783050e021d1474082e90f463a8c3d58245154e0a0c10b8f010c923bf43688b2517291e8e9ed824b0f45228e3fe8849023e228a424c8490ff92326127803500f521260918b2b02f623223e3c00710921f1a464d40f02e23782451d40f024a228a093c7fd281e0494093820d1af2228e0bd8d5a8617008c1ea41278ffa503c0918071024a1d3c37887470e0a1be43a4830b11464ffc9fa8143029e008446481270fb235e47408db11b9e3a8c10994231dae0b6c72f8aa705d22902093c0710e8e1d240a1802111924fd49ff8123027e503c08f812694830b2c52048c98e8a1d2454f41278316049c092874d0e9635a46c18d5b1ada0bb422286831192364c43284a091471ff409188a3165750943ec48a38ffa01c43a7874d0e8e1d143a48b2b11462e7413b82450042050408e816a91472d743fe8123281e04fc6d2817b11452d76595827d043204ae3a2812a9193232459a4b2b824a05c46b14b27804a0f5206fc10501bd2a2625b8c108ffb2a243fe8125023e357a544c7fd1512387a464c8c906ae2d62592cb870d623a5258ec4b50ca1295e05493f691931d1c3a2874916562c9c2228b248ffb05dc3fe81751bed1ff609281171af11fbe05d84a9014d1f363b68d0a8f7f02ec3d7c4ab014d1e7e2a585bc8d770a74053412b8fde1b0a092c74902561aec142836f05f204943cf93fd0f9a1ff42588b6e8f3f1ebc092c12b0f3e37ec35d812b024a23243cf8071050a015c9fa874906d61d3c1b7838b031e029c25c82f91bde05f476741258f3e04ac35d8749050a0dbc17c890b27fa2dbc09287fd097204c23cfc12b0d761d24142836f05f2242c9ef8a57178d1aee3cf86bb0f5f04ac114812b0e8a0a2476346bb8f7e1e7c09586bb04511e2643e87ae824b049409f87890d06369235dc12b281e0a2435d47fda81e1ff40b7817d1c991ff66f081731c0d1efe3cf812b024a1d143a48e131c361efc03993e705020914123836b06de067c9fc47bf824a389c09587450e922f1c70b828906de0b8c9ed87c70d8e1b0c42884ad096e185c40a8e291e4e38923cfc12b024a1d1c38286f90e9209ec9fe879f06de0c1ca078e131c1e05cc7158e391c4a501c0988bc7163a18945cc851708122e9c2de479f8e8a1d1c64380750256049438286f90e9209ec1b78ecb05c60c1ca078e131c4a38a420480650f22227c3df87fc88d70c1c5fe412b824a1d1c3a287490256387c3ec80710286008c3cf846a94af12e4a04479f824a04ac3ec8e1f0e8e1d240388143019e373c9fa8145282a4f5c3c988a10f3e05f40b78ef91c7e2ec49ff8db1143311c403e4785881214e636a84c682571d1c29c8125025612c42de852d0f0920ae28e8b688a73)) (q (ReplayFast.packedGroup 6 0x2652a3cc8f906ba27128ccc85d0bf543de4388686930b0d7449348eb930a0d74475509f80de01c484f50d180de01c4839d07321a1438600d810b0a961dbc3b68990a0e743dc870814b20e543468689198a8ef1fe43cc4f1f8e2a3c7aa3ac3090f6d51ce27284a0a8e300ac02f8ac195823b7aa37c34728db062c1c2546b80de01c43ab875902ce04340b4546980de01c4088811502c1518e00d810b0a9e243c2a59462a8cf1d6c1c554658eda2432a31c76f12094346868814d20cd43de0a381492075427e8dc909f029643da8f4d09f029247a2a30c049011d517e37086e70a3d51760db81b90e19516e1c983e71d1a1132a2cc5c90b75515e05d84e2a8ab06843bc4dfb872a37eaa29c3930c4a0f9aa28c1a1038d513e056825b011d512e196813aa89302dc0535447896e0feaa1fc4a909c150e613b8257286f06ac11e54318cca198462b4c4f8cb6197c32b8c4ea85f1db43b28c64a857509ca1587670ed63072a15cd4f0eea3082a13c76d0eca1dc460f49478bae1802494d42712520ec44a35427876a0eb4499542588e211bc81e5423817202ac82154218812507e72683e4a8371a0c608541980562862a0bc565088d50563218204a81f1a0c224540d84f60d9aa04cde5098d501e34186b6a80701cc14080a6a8031a7434953ff81b64efa9fec77d0f254fe60278026a7ef026c04c86c6a7db068c124822ea7bf18641f153d58daa0a529e8c531279b035408553cb8a524eee25a83faa6ab12bc9aa53ab85660d2c16d5387865a0a041b35385865a2f12132c26526ff02b4047529584561ab494a537b86c20aec19853798b2e02240b5537789724d2a9b9c5d50bf94dbe275850690c7218c42b536981e60b6a9b3c4f90af94d8e067813aa6c30a041b6535d815e138a9aac39d07ed4d462fd885b10e90f5e3748600879b0f3400883d6a68f02bc04753438092122499fc397079d4cf637d860ea6671fac166532d8e12184a994c2b526e13ce63e188590bf61b9c2824f3589e61452796c1071e571cdc29e4f23868607741704f1f86861d7278cc2b305b93c4e1e486129e174ea41754efd8e6e041c1824ef98bc61a4277bc19307093bd62c484590af53bce2c58ee7826e15f276bc5e7004d3b5642588390a0d3b3e2f385e5004d3b2e19f875c9d8f1f544014ebd8bc6183a759c2ab06493abe0d5823e9d570a7c1c14ea98bae1a22751c4ed0ad53a56140832d06dd3a4603780ab014d3a1e2cb938b068e029c03781669d0316242c04e79872a10841fa4e3980920232299c3930816397a0c8c4b50a6638e42ba81910b691ebe05c87ae9ceb17a43484e7388e600dc03f4e6d8b2205aa732c031080a397e1f18e4d9112017a725c03f011916ce2d984f90af5391606a813a9c7f1a942514e398aea2e6271bc5e90d8d38d636786190d6938be06d82b5027538b627c85850b5a15ea715c52d0215362e34d8d8a9c5304ec9f980dd0af5304612481a31821389e3c8805e902300bc02f46418be2204231dc63b0c821c32712c5950eb9387e0b28597011d0e861d0839f0e19386e40b83e09c2f12a41fb4e139096159a708c59702c9383e3ea82509c1b09ec1524e0783423a646ee81ea9c030acc16c4dff896a0ff26fdc42307ed37de3b989bc9be700ac20784751bdf017c560807c9bd709f41524de18d3a1a5a6efc5e30c19371e1b5836d0682371a6eac2e527b5373e02a80a69b9309ec05682610549371e15d93708f7f09ec3df4dc18d921b1c6dec5e90d2d36c61c783e09b5303340854da580aa21226cfc88707a5366e25c8d5e9b330bf417a870c9b27186c36886b49b1f0a249b04d8b8bc61a5a6c3c07b01ca1eb43d04d83896a0fd260dcc1b27b535fe155831e9af311d403e4d7587a61a849af4d7189520fd26b6c395079d35a6387875c9ac7186c368937703d9357e14486c89ab7171c2724d5790fa1ada3c1c7890f05354e1ca83fc9a8306949a7877f03d608cc171831b06cd341e0d781e49a0716a402f4d01896e0e541fb4cff8c16088a67ec38f07c5306e3e287f70629304e144826f896e029a135c26f0eb209aa608cd99045d099e1ca842307a5057602380ab04ce05740454bfd85120db2453c60b07a52116422885491430c6c1b88366913f01ec44cc3090f41224e2d48064912302bc248808e911f0e541e9488d8d3e09c23e5c24903461f2a445c2930eea0a3a0afc15d02be1d72443c39b07321c32134c04704d21264047486584d22192442c4990eb90c262d4805c86030c0437f8308910350ac1f1487f80b24da243cc74926fd1fbe02c87ee90ef0494732486b9132222a433c89910cd216e44c885a90a7224c43547f591261fd23d6c8930f591de644f8778903f227c43c4809913e207a065c80901951fae40487ea909f214c427484590a6211241ec85310792076429881c90e3221443b4869910a21a2414c8851051206e442881a90bb221442e4787914e1e1a437c8a710e1218e4538862900f201c4404851900e21ba419c8071065177e42885de90fb214443f486d90a221b23fcc8510ff11ef642887bc8fef21f43fb47b990fa1ee23bec8a10ef9202e450880a8f7722843dd46ed91221bb242ac88f0dd91e9e44686ec8f0f221c37645df90aa177a065c7a70195001e3c380068f071e0c003477d8efa001a3bcc779000d2f5e19e93aa978f) (q (ReplayFast.packedGroup 6 0x3dac204840f22153dae02c80531eda10047b554a58ee626fa47ac4c311e9528e4199499898a1dcc263547d80b2014c989931108264052989c409080e409a985c6a30eb94aae39892aa9ccb0e3c732527f92ce4dca93ecdad052549de051872f0b7538de3268e370c9d49be05180a100b2015c30b86c92303460493e926f0c3249fa8c0d1812622186c98951818c3a189499148e793621d0439d80a30142025c02c805700aa014c00c80090abe155c2a785bb24ee139497090212616239c18083070cee0aec1e9836b25fa0dc40188405062e51dc02f49b1a74626c4476876911f526c6051854f0b7646043a1872d28da51f41ee89b0a8fb157ca32546d92ee1da44b249b193621da44c5546592821da4497518180b2015c02a92d323020ba493753a38e621d0a9bdc009002e1a8435281e4a6f30d349bc53518b1604dc0b2533586964cd299fc58b0eb94cce8dc82eaa65b438417552bd8d46078499682d8a557015c02a82b3060d4a8e2f0864c922719dc1e948f38762499a478c92f0eee244a474c727108a4ed2473c8e511d2239c1ee867111e5239e47388e500b20064004867711e20f4c1d892f4a4ef015c02a8bd924ee4b84174918a97b3028c04b84e490271e5c409840917b1018e03181eca52b1c1c38581baa4c3162c0b5524b834207b2922c4c52437340c41751b5a6ca0fda8d9c4b707ed46c635e85e90c8d2f6e1428bdaa35b026c04c86caa35712248d1c39708c515d62ba93bea2e30dcc14a515f86824cd28adc0ab02a2022a8acc3a50e19452e2bb9348a26709e412d81b1047d14d606c8535021544ae0aa9362a15f066c26c85d08d1b12cc34683a508c9424e438884ca11b0cec9bd45f78fc21fac3c3889d0bee1cfa833c74906761d7282dc3b120b3175c2fd50538dc61b949cb50518b221742825c3af0cca17ea70ac7590eae36f60b38165008a023a6bac60f0c1a013c99f43c78bae4d4434243bb87760f1c013430b801a0c2a4ccc0490125263603a80731b7925ee7e49251080a494a4b8c5d70bfa259e9998860915701bc03986a303c209ca135c06f00e60a7c0ea826a8da71b4c4559465121d2576037807103160582482d15b24920bb495148ab8da61574482877312191b4e455855d0da5255603a806f003e002c6ba849c91df027c04e807500e61bec396948e8da722aca3488ef293a51f484f809f013a01cc46688b512aa163c4de86d313064344a46836f138a1b1c94a89b68da723344de858f28d222d4156809d00e60074038812912ba26dc11591af22560ba417391a5236208144b391b30c6a083c8da86d32359259e03980710456385436c86cd235a200c1be85d70eba1a844d1495d8b1e233403a806f001601cc00e80711b161a74a4689a326be1a5c38984d50bd21d7449f89af0cfa0d0c32c88db03ca070c8d14955a13e027403a806f00e601c44a7807912aa08ac4db8d8b12ba260c094906520960b9c1b7906692bb268c4a7809d00de007c00590d112be0f541b789c5076a0d748574955a13e02740378073211e4144173836f212122aea4e88ab1bed23ae46d80e3116922ae2a788ab11d52516070850691d7259c3b98970918b01d4038858b0afd22de45b905908de414a45bc47108e645e2455c8ab068e02741b7946c91631cb43a148ab8a2e23bc84f809f013a007403888b10b6a22ac396820506de2514462893d06ba23ac09488b6927b4af48b882e924c122ae2ab88aa918b470c89982e9235522ae84f88ef116222ac3a188c50a2e027c2da893d128b25144bd85a7133125162ce8773130124f684f806f00e624c44a2893d248a092c126924b042a486a4a2c07322b2092c126915f042a452a49ec07305d24a3c125824d255608549184931a152416c174908c918b027400e8671040922ae28b809f0b6a0ab403888c5115622fc461812909da16748e1856922660b9c9d148b1a8fa027c03a80711162053c2bf48b18a2e527c86888ef0e560ab4037801f001601cc3ab858929420f3c49e8931118a22c44aa8945075a01e42759499212608ac4c6493d8b12434428b949f2942427c3b9895d127a2532a50c67b0e8524f604f8095003e002c03884df079e24f41d684bd239a05d48bc549f813e01d403886fd0b76160a477d49f11de1dcc47b549fa93a157447c549d8eca1db44e0549b83320e2aa46c07500e6362c037801f00161a74a46529586ba4a52a4cc07500e6362c34b89890ba60ed4a4bc855292b20f42825493907a2152a48c5970941523e3648698a19f437c86781492071523625184a109aa0f4aa45c5fd291321743f3548783b209aaa42c2a9059d51a61a3806f00e251a2a41d0db029240c2a40c28b06a20e1aa3fc5d70bf951f604e807506de049aa3cc76d134151a62c8819302cd518e2228566a1a301d4038858721a146e63f4883d26dd43863f5883ea1a313cc2c0509fa8fa0274a31946921c251e41b783710036042c037807300e2153c45a88f9055a427c8dc91b120ce0c8440087e521a20384086810f07123e7c015805d053e1e5c46687f7049a0b4418c50d1822a43428f4c59b0ad146e600d810b00ea04a44c18e2d1bed427e0378071213e46e408691e8a8fb438400d947d021518b6316870ca8fb153ca3dc9250ed62712a3cd0e128c6006c085854f28f1200e11583250d0e21c44014df79bee) (ReplayFast.packedGroup 6 0x25a4051809700b2006400488f512f244ac87483cf08da12444b190fb21460554272493b907e1fac169415580a601647f98a770b9e47b43ae8155127646f24b1c97907fe006400490e9079e11f489588f500a629dc4b481250b3601544bb8f671f023fd428e8bd90eba05542a58f9d0afe15944b14977824a25e41ff80a3012e0154205897d22da14744bb84e492fb4e6c4bc83ff0032002487483cf08fa0f4c89588f500a629dc4b481250b3601545ec89770eba0f7428e815522ce44b42bf85650cde25f24bbc54b0aba25da9cdc97907fe014c051809700aa13942e78120a1d325e41ff80a3012e144c8748e6921bd43a602a8053030204824bcc12500aa25e40be916892f304944bc840900a601540be8f8092f3016487d92d10236014c02c8ff321d247b247ac05314ee0ffc4b4812500b2006400487570a220f3c2c7848d0b12121447a93fd273643ec96892cf237a159408d89790b8647b29fec05314ee1d5c00c80090a220f3c4b4858911ea1214246858f1fee3d9c7fa8f9d0aca046c4bc85c31f5d4e6e0298a770eae0ffc00c80090a220f3c4b4858911ea12142cb848d0eb604942cd805900aa0054204840b21fa45a496c91c125c603ec28e8565114e0b644b1870b0dfe14f29a8c46d1dbd4cd678a840f1e054aae312924aa4ef070c169926fa912180a895c0a3012e123c270511f88e6111a835c7dd051d25a600c80090e261c441e94125824a014c7fc8969024a014c2e48faf00a601544cfc16f1f0104ae0958a9e92df406c2398f56824b25a40928405081e0ea402c896f0b8e4b4a4b7c05912dd04964b4899f00aa04942e385c920d643a4876c16f22d143a602c80550812435e0b79164a0d701647b5d1f1081247b27afd1fd08124802092c125023647ca092c05925a60ffc20492e10b9a154c9648125003200241e983cf0e221a8423684910eba05548e1893b215125a64b484e7134f264c3b6898e933f267c02c90fa933f0ffc05180971ebe1024205899f2246356c893499f9ebe0ffc4cf8bd9081243f24cfc3ff1ebe10142048055133e171c86285c9134d3d8633783d2933f267c0298a172242443c2e785cd21d23dac236848f08fa3d8488f90d7072623d42b1857b088e143c41188a70b523a648764f6b8146025c2704f6188da1244822893b829224ea7afc0531ecd25de4b9876512ed25a62df89689cbf100c80449b18bc2183a4d5c7152669193e3b489c28c97193c37d864a934f05bc873499f80320024389871107a637424b4c80b07fe028c04b896909ca43f24b4c11b12d1266e4cd8411080a4b524cdd2c308164b2a4b7d2d112db10149634969901601544ab895ba2d205bc8f848a780320024453495787fe2f620aac01500120554895833d01f5252e945824b254924ee015889900f924ce499919d029641da499c14d028e41aa496c4590d2124ae35280890949202e26184e7101524a6746844692430d041b549138726111a47ac015027a457c9df48f191e23d847a081491ebd23c64788f4702963e4a478c14d028e3d12473c1c30c05202e3b789ba89cf239c4d8880b09ce155c1ff805900a6006400488f11fe6244ca5348f187fe014c00c800908121004a5648d3a94e3fca273c80b1362194c47386710cee139c46985570a9e23c4261895312ca261c4c584eb0762210e2ea93b50bf6216442148f1803200241ff83d300b2015c02a895b133e26ac4b783b107ba45d4174926691a723d447644e78a9e155c4d886770ce2202c3a0805700aa0c1c15384e712a625944c3898b09d6234a273c8e709ce202c3bb891b09862482469c5d511d122be9fe805e90cb00140008e5e9017139c2af88f08a130d049a844e78aae239c27387430e5a49dca3e926f0abe24da273c67709cd0ede018805f076e202c3c944e78ce2153c43280e10cf6139c499899b12d222bc4ab44e78cf6142449d88650a9e038433d8509131e006400483d30ca6256c47384bd0762143441d883510ba210427385d50bf5139e4b6894b09d64ed41d888e70976028c02985fb20b6517c4d3840909ce16d4805450991ce219433d80e10ca61dcc4978953130e153c1d8896509d6142441d883510ba21042fd945f081252aa432c67b10ca239c00c800928ca244c7b548af89d64ed49cd936e90cb0dc4473873b00aa014c432802d0abe04840c588d3125224ac02f88af0f2e1fdc18c492b91ce016402b801900121024207891324cd24a6016873b00b2015400c800900ba1e5c3fb8319062e0ba433b83d3115e10242079174915f24ac07188ae91a721942af88e700b2006400488d30cda0f4ca53946491a72194016892900a60154090818b0a9e157c4738059295e4b4c8b58409018224ac02f892d115e24dc3c883df01c61de446981e925562392a57c0a30b75529e204840f25853d361708215070524a62a780a300ae16ec92c48658cf61c3c051805500a6006400494a71256153c090818b115e038c46992ab06860b6c170870b0e0a38bc4328677295e0f4c7fc8ff11f3a16d4494814b1d0216247a6848b0eb92196051809700ae014c0048fd51f2e16d40a58f4b011a022c2c48864a95f2394051805500a60ba42dd8f8ca94f153ca5354ad92263fc2a53d4a72957028c0298019001216ec489900aa953162478f54a791ce028c02c8053080216ec80a4f6b80b2))))) (q (q (q (ReplayFast.packedGroup 6 0x551e3b4877316415516aa28c098ede1dc43b28c08aa8b55143b587771a4d55166108769180d347e60c87771a3d550eaa1876f0ee22b5aaa1cb050eee2b7aaa0c771182d135e26b80a6aa7f0a7c13a53a9a75235faa9ec83d10bd54ee2f0866f0c8d54e644b87e30f860b3c3758506a64f4c9c9cf936eaa6f02e42725535853e076413a4cb199721abc65855338d5a1ac462b55318d5a1ac468c552f8d5a1ac4659552d8d5a1ac458a552b89f61c32751c4ed1d464e7c28255298b4e333a084c4fb02123caaa93c5a712795496377875caa2b1aac65b4c1f87ba18a2602cc050eea1ddca8a4c05983e1da43b38c04983f307c3b98c08aa4706ac309552181c64dbaa8fc3b1270554761e581e30c25388651d80e3197d26ee4dd87670eca35224ddce211a9925a64b489bf0eca26eaa8dc7650eda2c82a8cd50d0ece1db459155179a2a1d9c6894c038ee2300aa8acd250ed63012690cd210ece34725a0c30f168124ee49d850caa271d945f9550f8872543aa88c1b104fe0912a87c4270c9554365908765163d542e06780faaa13393c79b85c31e5d541e18780a0aa0b1d9451155038eca2c1aa80c76929ff1dcc51e527f8caa49fa47ac72111e9318625d8c60a99301bca6450e9806a43a272fc40b1cbd25562c78954a8a300bca2854318cae50c2a1fc0bb287d53f613d944895b700ac56d54f58b1653d29b4c34b26d152d601994b49257165c495548d8b1e5232a4fc72f293d539632a9372a82b0a1ca0a529b856a539277cc69b1df1121e140848691570d244554b9d84fe2e7294bd29b252e10147ef54f1a9e253ec0474ee7808e0792233c46708ca00941d18ee7048553ee007801129f308fc0528464a9ef189403154f5826e15faa79c1370afa1c2c9b854f18132026c11f802508c953be25c94ed8506029aa75c4b50a5239e2a74c19320a1539e15d8302a9cb0cf419854e390ca07baa70c7090c99537e2f1869b0c1d5376174802d29b707c46ee805ca9b31e5c02e54d78e160c1aa6ac2b5067a0ccaa69c0af0121534625982830d1e1b12031c86500c507ce0d281f2a99f012c07d52dda5ba4ba43419290a99b0ed44a354cb8e4e1c743918d469a5b198c32e86671a59318620494be98b7532c62d86ab18c1532e35786ad18a9095e9b8825710f1316632a86630cc23162625cc51189e312a44fc02b113d15d606e8574a993014c0548d8e9c9702a472554c789e615f2a62c5ed004d530e1ca8d70a9830e442378446a9770dbc1b6833b26e152de31991b2978f06c45e354b3896215dc2dc52bd86924af2a57c69d0bde115c34842ff8c96191c17f873302151b0e0d482048d831b0405286c2a95b0124045545f8c4a07b29bdc59702d54d660a694c2a2f705cc8bd516582da3de2895c05528be10142049178a1af164c28a4bd98dea1bbc29e415182a202324e1c4ed0a09266e3e081ea92f31f040f649698eda1d9c4e1495787ba262a48dc5770279229e29e8560901717343ae451182de3ed2243c327176104963b286b881cf173427240a180aa014c0508f8102fa52dc050805317b23fdc7fc85c912f10286092802d00ba202c2058409024a00b41ff80a30142025c02c805700aa005c3c88793101208c4073899b24b645b497194b70b9e030426f846d08fa124496e90ab0726112403f94b10cfe091c11f929081cf1e4c405840900aa255ca5b8bd922d2229c07385c9090b05f497040e7824a202c204805522d203041ff896927d608c40168019002a002424283cf07a252ec28185110c12429c07394af028a246a242c01508da121c2428489214e01f40a2814b12374d6448d91c0914f0494405840900aa45a4060805724ae1e4c9f58791005a0ffc00c800925b20e4ca2a94b1245e4a34453860b0a0614441e880e701d2051416394b326f612825ecd4c1296d264e97392db0d064a3a4abc80b0812101402a92c722c6255c2e7816f23d5255e40584050812255c963480b87fe028c04b8059295a435c40594a71cd24b42405d4ad024a016476d90d7005a0ffc0518097002a202c96a841325a244ac2e784df08da123424890a300ba1e4c118807d028a052c9ac91bd1237419c09d480b80aa01648b290d71016172448d480b80b201548b2880b123705f4969480b80b20ffc86b805522ca2f64968805724a6166c273880b1326531448d835105da0c04476491b80b24a9495b83810ee2246aa62c3ff21ae015c05180530516086c453854528b152ee04b8019001202341e781452975530e127807aa9830ffc5ec54bfa97e103c208930ca97f4bd420992f6a97b104478150d780b2435c8f654bb8a06039a86bc05900aa435aa5cc589094152de09280e100aa014c09048e989d623a2a5ac14d00f952ce04b800904be022aa58c1a50ef952be019814b01cd52b602980591fe552ae0b78f86a8fb1c1c28a497989ce202c4d341258146049404b83ff09ca25e24bbcfb11f6e10047d9415582aa4014809840d202d055672f900d0802408a092c12512ee055402c80531fe63fc47d784010b9e3fda092c1730249519602c80570e661932a2fc05500a63e149fec4011f15397e2038e5ea7371a8433e51678aa603ea4bbc977024a016402a817d22c943a6127807e97b3173c5ec497d8c2e19f24bbc12502aa10140be805522c5258e0d081ea91eb1abc314415587fe) (ReplayFast.packedGroup 6 0x1cac0e182a927d253323e9d5d7046f552c60295890682165c69095130bae08dcaf084ed275a551c0c5838507160d4414588750ece2a4c6698b7503861cac2d3886b0fa6212c45482510ace1a0c3b1487599ae2a5c5bc8b070e56070c15487d30dda09543f5807705a203840b542378682165ca898d212a96301409b8ef3271613a437e87070e16574c43c93712b56089c5e3823708a253d425a84b90ca254c4af588751072062c4a2c94502c9552e2ab854f2a9558061da83b1184d552e6029589275a1dcc3b495472a9633b46608b950552175c39584eb292e0ec42af8c64abff0eb49c195df08f51e2e277878a9c27169c709553daa7a251aa4ad495299957f6353875cabaf0204aeb55fb8e1e02042c586a720cd57e6a49850aabef198c82d4e1390d6384a583cb7919ae57dc5834085810a4deaaf6c3b1292d54c6a9895ed1a4957de277886b85521cac43555f58246059240ec81d10bd57ce32988b0abdf167c2d18cc8abd7175c3434ef3826e3a0477984510b7525c6245816689af070c4b844cf899e135a137c05904dd563e285953d20b111de22284769d4711141da89c31d4620ec09188712b1e4dc2aebc2b50e1e0d043a482d905b61a9c43c81570eb951ce1da89c31a4f54f43014081aaa2349ca899473026e048c2af808129e63484af5884b109a20e443886772bc21d0c39689c32bde575aa39c55f29e6349c1a08677273251caaf5d5e12bd6576c3b38c78abdf1d9caf755e199f21d9c67b5397855213b49cb5523897e11da040cd272a2653cc04095510abe1dcc3b48c8d1a16552caf08c64a6c31c9c70ac4eb292d19d604d85ba810355441a081370b16020470a867526c21c2c2c084b10a9e16ea33ac6752a45385604095510a9e162c3a483411ad204dc2dd809b03163852af8c4b90b6957760ee8610aa474e8caa85473a8e656ac43c800f004a0f3c30853998dfe1d0a9b0d37126c20cca33ac341026e349c040858b2aa219d415d95230c124e6408d95dcabdf33dc63c8d19088a53eaaf6c6ab1a3557ae63e95db19f153c613b8330a7330d043a481671c2a01bc04c809b2732371ca78814eabd312c42325523a6e20ccc1409522abcf0eb49c14081826e162c040857e8f071e0c07255e58bc21842aeec3412bb9578e44b873eabc313b41d684bd088a141423b95df905220eaaeed47310f256ac309800f0eae05940b480ab011d576e27684daaa47548c11f95d9801e00941e7559b888a566aaebcc7d075a3122adcc3bf0c252cde1898b3695af2b5c1888abca8e71c242f395aa95a301bc03a8095013e51ca55bcaef15a20c4455b5507ab72541a11bc017037608dc05355d587ea192aae9c071003a56aaae8c7190e3e1c6c5c555cf8bb61aac34355cd8c9a191c0fe86c6a637167c35884452635572e199833500e60b02161c09b0b690b0616082c3004d5726038806f02d1557eaaf84a2ab8f128c05784e4aa0f2ddc1868c06928309dc11f48fb91f6541c4a055c5872e1192693d5c50aae349aae2c7670ed21d942ab8d22ab8719b445855c1a5b64b2423990a8a78f03d49e355bf8e6a07fcadec5e10cde1922addc36129cd56e61878313167956de32686492b6b12dc1fa54f38e221a848af410d8ce222c2040c58b29e602040865143a46e14748a14c4d872e11a24b3c9670cc2199c62649679a62199462e46e58dca259aa44d48926e556ce39a85ed0e1956c602295af815a022aad4c7070dfa56a2ad6c1530a2956ae9b88333050208faad4c2010ca1569e2f381cf0c1d56961868a5a90cf1ccc386462b90ea219c3155523aa4608faad1c2bb06715686275905b8762416ca4ad49510bd567e3ad8591027a4dc2acec4eb1995566e1d68ea2aa47179ca91559989da0ec4282515f8e92457aa7cd4f92ad1565e02783d2ab2b0ed479c55938156022aac8c6ef0de6191aac7c2271d5127b62ae89ecab1b21b440a558b81c655b44a35589857642341b08731178e0c0aab5d56b10bd561e3988302ab0b0aa43948786983f176c3588c1e9daf185430783cb1dad560e15482cc81030d042c48451026e53cc2be870b06660a0411f8081002e500aac0c735060d55fe0de860eaae71cd4ab94081810206240b3557d8e1e419aabdc2a9061a0b32abcc0470125540e154830f059953ce2c5834129e545661d19158859f0b3cab587e8a9f7176c358868488f301e423c54f98ede540a233c76516210436a7c94fb29e22f1c03a8467068204dc0b380a508b64d942be8169273206dc37e810d03160c1c1b655058ede5412abbc33b05760d8419954f98042008ca7c5575808e0232ab6c85f10c21fac41e956d05a12d061898b40aae707fc3265571894e1742ab7c1d904d955b6375850aaad720f42864d1f874a17ca601cd1f0ede300aab4cb230ed22c12875d0d921d605248245567894e1192ab2c39d095e1192765c7491d95558e25384e4aa7f0d14a9f5561826605a2aafd3c5094e129262fc6610cc6317aaaec30f16fd556e1a28d6890b721d442d9058aab34e84192555782523acaaaad5530ece1d9465f555399821db46615513aa261d9c3b48ca2aa2733043b98ca697eb2fd43b5951297eb2fd43b88cc2aaa35534aa7cd270ece1d946914d27aa9a34943b68d26aa9b1da43b9876f1a9d3486690954b8ed21dcc6a55547aa8e55265818767160d)) (q (ReplayFast.packedGroup 6 0x16402b954c8f8f06843e38962aa6b0d14a9a535980664d6271fc0891c7d574e1a595d287d319cc1f4551d8d4a5472789c6a11e25588e214943ea92b162ca4a41d18d46074224fc33d2c45127624f87570939595e172896291031894440945eacab103ca2156538f8a1e5ca1ad43500b9594602093aeac9f17ac1fa564d90b2180ab25c34903aa0b62b24c0e305d52d1e02683ce853709d4139829b04892cee3498b9d0ca12b86037807509452b5603880750b012b1e5638b47061e2b8255dcabb16762b52b23c105060d5916104830696770c3c59d4abb86260c4455d4c21972e30841868b22ac8702a40475641823e05aa56bd50715ad16ce2c585b2ac7f185430785e5079d2b1e1888313158d2cde59b8ab6ac7b05849e68120ac7706340b081210a964f32665c719199558e61a381931cd958de2d785d08b6716cc05356358e6a1932b19c069044507462f381d10c1d424e8498c208e37532c38d42518456094252bd233215609349484a418bb60aac70a49ff94ae29044ff48fb8e920d0447d563187ba33bab17c7eb113a1cfa915c76124554a06038807326e14876940921d049e423ab0fc0752c3d293e1ac8357149d58b625585baa92b04d4a4a562b84ee0902aead3692ba958a613b827d0d25589e13b823c9c0b08ac18f4a41a7ce38141258a409af300dc6bc56258356090ab11c2b505b558860b38dcb02d5587e1cb8026ac3b11a42f283970c25586e25b853cac330a0412256178d0608bab08c3a308c556ae38385809997532c66548e98bb623a2acec2890d954ace25a83f6a5635844558509397ce0d4c5cb4f6b9fd64ac420292b299373dac7d74ba1a126567464d486fab562e82343c86f0d0d58561ca960aac2738ac09040d9860e036438656119a9a08ac5f3560fa6224c4c98f560d880e104c7f9552b8e6e54aaa4bc2ab292d582e15b82b9004d581e15e960691230124448560989f25502b03c2bf004d58168e3817522dd2e865d0835d1689580e09a8580998b13ac66244fb8e6e13ec15f870cabfb13bc2d393b4abf71cdc9db549181125242aebc1070601574e07982e09e5b3cb42b055ab86b20d5c59740d381a2034c386554f8d3e1d143ae55498e325522aa6c66d0e5a1932aa5c189014d38fe2cb8e3eaa83162c2bd553d85de0d5c9d4551785560aa4594549589fe15f238dc71b19c5513e3b28be4a75b1c4434f834d0e8a23ee2c8875c91bb23ec46e538d86c6029a59bcb370e760c3c55b538b89021d729b4c7330c9149be61b8767187548b693782cca3d345e47c2840922e9412e2eb904aa11b1c6438e8cec9d531c6438f8b949d474f340b24e0f8cae198458a4d058eda5502670c76d16311a26113868899971c84670468988861a2263ac09906d925c690e92350d0648b242dc39507f1136e26d8553010117de32c8d4289b717dc26d873b137517de26d876d0eca31d42fb885b172917de26d873b2aaa1db43b2808118ea064c2c883410e92332c38586f7056a1d7459086a70bee25c42768d0a9997136c39d95550eda1d9463a93691a0a2c846658d0a999313b42758cc890b702040c9834110b5341609b938d2a9d339e13d836c999713b42fbc5d70bed31d6a1384da98e322a416c4a6b8ee21db45354a8b8eda32e242ac3b52759136e26d95170dee02042c883410e9257f4040854b05761bdc153870b010216441a087492856064c3ae955512e226ec04081930b220d042eb954b2a925534849878710aa20d4427850701c24dec0b28495024647a4a744971868204dc4b8858090d72a6c26444db90d6136a4a2caad03862c7a435c54b01012136633876718c5212ea9e89c289b7383c9c5942b09b6212c4268ce71912353468284eb076a169c2828835108e15a4091954e909b02040c985910682175c426936910d63a8c1da8a8b1996525457e486b868231d46388aeb2126169c391894516ae216e1b08384909b216c686484b8102383c9c5942b03260d042c88137289d136e707938b2856325465d8c6d0bae553c09181371936424c22284db109621344388ea9044e42345b0886b26d22bbaaa7c081032616441a0944fab564dc40b3800f289e0e2aa4ac4eb03865252707d517137650acaa5954f2126383cac4c76719d5383e2eb8081032616441a087230b4e55543b38aad26d254640e1894517264234abb8361044e048c1c385690516383c426494590d60aa442588550ad220f40918944aa9f4e34aa6c7671a11552e0408cef1986353c27595f70ab6319aaa4c7230e4a2d9aa8bc55d0101539610a8742a99b026c2de538d868204dc19983630682574c04081372b564e3400b80a708a216bca7a54c5a7d25392828c18d20a14eb61d88c28a71702041a085910e921a9c6b4509389da13bc64a44d989b213440534ef3a126136a709c435043d1b9637285fc96f317aca6245f78e3e17da5b6c5ed03f21932583c3bd0a292a5e5ff830d16d922a60e681db004d0fa639a81ff0bd60fa4326487986da0a24142864a90eb171473340818102553c040954c90b73a8c64747d390b657aa2fbc2a9061e1e1ca4b85f7112a0b342fc873e846f1f4ca8b4081846e0204a8b823701021f4e3b487731a7108de2ab854f2a963014ac482370fa657ecaa48d212a2657842eb84ed10ea1d9c63c8cd316ea111470948758bae335c54b8b7918fa) (q (ReplayFast.packedGroup 6 0x1c3c57c871115ea198457b4b5b8e1e2d6cb67d6b32dae0634b674b5b86261c4c5ad96dd07025b7e3b68bf8adbb1bbc37b811506095b5e0c596b29bcf379cb6b8381022a5b7416586ef0dee1c3c3898215041e378c1838e5316b60ba45b356dd8dde1bdc387871515f22b4c188820f060e2ae2b6bcde7022a1bbc37b8715060a5b74b6b8ab8adbb1bdc37783050e1e1c4c5ad8b672daf083c5594b5b861e0c4c5ad8b3901c6062c4f04e7f8ca219f26f3c20f0dee57ec10a82190e221c3c2a681152db62acc33e86171cfe05ec6f381f1269e1e440bd8d591d32378a73fce7f1bea53746bb4ab3adae39fc1748df493bf2acc07189deadb70e0467356d984323592b6bc2e705ca379ab67d6cf19a95b562bb85b4ada7030408141a78342069c16641ef834207bab68c76d14255b3e3bb8bfaad9b1ba416656cb8ece328ab38c483015e59c29f4d3e90bf55b263b38cc2943f287c51156c78e1e5542b62cf0d2d87013cb5556c197e61db45f856bf89120f52b5ec5d52b095aee0718aeaad7308c403e4a298e221c3c38a8b0f01c628a2b5bc70f2a892e26387871517115ace38787152d652cde2389244956f2cdc55b8b61061a2fcab5ac70f0e261c546178ae701c627eab59caf90e1e1c4c64a96b181c62852b57ca2101c63292b56c7110e263c1c6c28f150086223ab55c7110e26223ab54c7671a752566388870f0e2632b465f8663185d235e3ba8c0e916703843a987552b921c4c38a89591166038c46b4c918e221c4c648865b0cc232a2648c7110e2632ac32b8cb291d703843a987550e1e1c4c38a95c911d6257a579c77719a9276e3a9875513b52b563a986f5013e2b542da4a0d8e261c545068af301c63242192c2ab04560c92b53d25b22da0bb495f4e258e260d3471256a58a522d72b51c3a30ae64f12b50c67304415a7e0228092ad3b0764351860ead371164a7a569987aa15441e8516582ea4592b48c7570eb2059ab39d6731d31287651987691439590e2c28591027900fe01f9642a73b4e0c275939c863f0d74156831ea8c713bca31519789723ae2832d69120ca052c8cb56978eee132a445c24f0ef61f6c44556958d42185226ac4d52a895a4e3aa875302c95a460a69064ad1f05340a39062ad1b4adc30e924ea63b1a3c11f5309978a08fc24f8ef903c949d61418244a4e712a41fd526b83fe08728cdd19b24e64c1c312931ca337466c935861924e9466e30e861b261141a6834814b028e41d2834d069029a466a86ad0d5207d43368669032a1bb434c0a490e2a1ab43940a490d4a19b43340a490dca0cb41c40a39064ad17268c46681c311b55a26015807aad0f1d94b42c76d147908e635f82390d255a0e1a38166ad03517411e567f896215dc8d1567d865a38a2b3dd0150aca4042a3ad475030d449e893851d223159e6125828eacef182cb2e5675a8ba2f12b39cdad051d59c625384e0acdf4fd44f4566d80f22332b35c41f2985571625395c486430ab4190566985f20e223e5d03720621f2c81a5667804a008c1628886accb1d9c51f54b18c2e492a553c03500f9221602488910116023c5538347110927de4fb8663145d5156257839d07f94a6e1cb95e8932f1a6c4cb4eab8bc251524bcd4b112f12cd61a28eaa959f11647404ab586764e3494d8e4707051b963728b3506262ad2372c311061e2b3a07cc0f905c11b8637086e4acc70c0c183822306ca0a8c6e75661a4fa017ab2fc2870d852c9e0278b2703c90fc61f896072bf5597602781e4a67b07749cc82d90eb24cf2b2dd60b004e03b416d5659867a0b7aaa6c1dd0bc2531e16c87590c1d0fc62f583f10c990e96383857d0b020e94af454a98962118aa52c7450d3a35a299ed33d0e8551b61a18e00a8ab19bc30753a186864d760ee8e00a64f11842bd4a1f8ece287a97fc10d0cee4e8c595821ca5831d1ca545271809e587a8bac48326b945569d08568982b189430d92d497132e4c1868b1e969f2e2460a830d162d2d365a58b4f169a4c9c5a8514f8c7237ea895c293098e20cc3ef4f2b85d24f6a75ec07304fe029a74ec39307c106e6120823d03721a42713c0d512350dfe1bf875c95571a3c74e49a78d3619e475e49978bc61a4a4c7c587298d262e3e18818930f19ec9d144e780121dbc27349658ce6192a273d46d0012139c00485a3294913c606084f10a41255e9608625256d22060d0888092a71a3c232492f82522aaa47ac4eb0a3d23ce20292fe8c9f16549c444e789ce193a476c2e705ca4552004c009134d146e38486fb060d02861558786803300bca2a8e268013157c49780190012153c4b240198142016402b805500a63df48a7840b2cb2455a004c92f0142139c02c80570a3a155c004954d0cee262cb2d92708013254c497805900ae0064004898707a623ca050c4e70b36016402b805512ae0284476873127460c1c4c786530ce219dc33d870b054e262c4c3892f1e5617544b2872707ba146c3d3886911ea265a050c95705d202842af892e92af157c8ba80a3012e13944978019001244ac2ab854f07a62594aa68956a2eb45d402c80552306157c086892f1316596e32e898ea2eb028c04b805900aa014c00c80090cee19ecb2c892f09ca45fc7c3840f22ea155c1e956598146025c33d84e5125e19c44c586770032002489583dd07a6150c4b2554d8bc2) (ReplayFast.packedGroup 6 0x2fac2618c1c830b21d4718414390260b2c387871302863254389870f0a9632942a68c2f197e25642618f2f042a399a0a1c28b024a204c16580a301c21d4c37787550e1e038c0c28207042604840a196b317f605acb498385053e01dc09193cd06a22a14add8bbf0eef095476382ae828703841098121042a081c3a987110de61bbc3aa870f0e261c542a5854d0a6214b4326877702d609840238ee7004a0f4c0a19509115a311a0a1c7110e1e050c6288d2d1a6d050e3878c5918c60ec40a18e5f20091dde3878a29144227ec51886592a11061640982cb01c6049405180e10ea61d543bb81652d6623740c247779c621c3c3bb82e3141a0c5c3fa87b719de1da40c347778e1e06145b393cd0eed06167338e310a9606143bb852d02e639aa3bbc1211bc608341748e52830b1c3c2e28b76824b028c07088130eee049450e88dd15c60b2c71883751cba09ec3aa875302d602b41b888eb0e1e28344b989db15ce156c0c28cd495cf1c3c4b9871119b61d4c37987130ea230e42b083b10ba239846c784b106d60f34348949109b52b8e0928755014603843a9877711ba05ac1b886ef0dee081c6e48302943b1c3c3898a0d192923760708a0d2d6504963bb88130596028c38788dd143a04942a6855b15e5049607087530e221d5438787131566325466d96b3187205ac1d8804715c604942098409106e2b9c1bc8e4104ce390a573c7110e263afc1338ec095c71bbc37b81172c892ace37786f7276e041c1048120943b39641bc8e308eef204c186870f16ce152c3bb8b7690271c3c38a881315f2152c38a870f2ad1283637786f7276e041c106812093bf1bbc37b93b7020e084409048dd9c920de476448b38e221bcc377870f0cfa083c32848ad9b1a277c79748139026152c387871529f1204e38a8ab282870ffc45941259ac20de46b740a390260494051870f0e2622b446e8cbf01c628ec0c58c1d171215340a148dd8146049440988ad05961c44387854d023e04542a5867d0c2e2374506818b2d6d283638787132d6a130cb5748dd9b0a399c701820b29ba3a2a456c7150e1e2c7c456877515bd22b63878715163e06643b98b049027028c38796ce824b028c38781252d9d1ec60c69544824b15343d880a30e1e049416588ad1e5e39bc08f81151b1a204c41b830d2d6a062c5f548ad824a047c16588ad11ba104c4598e6691bb1c443878c6318a25ad462c818b044607fc5f5830d169522ce208841308163c1cb618f14915b2564388870f1b0a35bc6b286db18c634dc1d884071af65b0c6be48378812103c59941258e221c3c38a8b0f15ce2c7c33195431e5d028e0518715024a1dc456987150e1e2bda0a1c1150285028e09283130eda028c2a68bf881471db418981250e22028c606866517d1028e3b68313024a1c4c5f8876d0626049441b80a317f120de189830f1685028e07081250626038c456876d0dde1bdc9db8efd050a20dc05148ad8ea61d54ae488ac906f06244f746f18812398a0a1c6ef0dee2d4c183412595f628343aa87b107060dc438886ef0dee06640ca818b024a4edc1b281430ca6313c378883715c632440718a1c8de31c4462781ff1165050e37786f7276e1ec43a986f10e1e1c4c37a80a300e20074005801b003e01d404f814f1e5a46d4321863916f63cfa051c6ef0dee4edc02b87b1014e028c5a98b7a824b047c3d887550706283457d819511ba2d6c0a187110e1e0dc45bd867d022a185c0928ec91ade37b401694dd284239dc31c8ec0824b185c0928d8527ae1e643ee876d0529049636a93d50fae207c0924b7b9da23cbc08f8d8d27ae36b49ea4b5b8e22194c41b8ae3061e2dea41bc6f30dde51945c080a707e62d6c41b4b818de61bbc14282890c912dee627943116f52d4e388870f03fe19f241bc6ef0dea20da46ec6f70eaa1d44039806f250209c4369414395f628343aa87b107061bdc38a876511ba050c0388073013a52ea0a1c7b10eaa0e0c0ca83710de61d440518115014e500c9c6828505121a4c75b8e971c163b4c1748b3102862e42051c7110e1e045408f80a31b223cfc799802d0cfa185c1f994211e39028e05186ef0dea363cb0d4afb941a2bd6387871315cb06642b04a0d8332062c2a6876f14192ace3b28afa8f632bd42a68ae505961ec408a82e32db62acc1038de305ce39723d8c7b11bce2b9416586ef0dee045408f881316a6081c1838b4a96b7363c3234b539aca378c9eb80c127de040a5a5c7110e1e2d4c5c086631725204e7978e6f1c12363406081030f661e5c409965516675b1478d49df88123c6a3d8cde715ea2b94165830f06261ec4109820d13be39ba3d8cae5061e379c5998d8d27ae1e443d896d3022a3822599cae506260c3c57a82cb13be081c6b293d70f221ec4b6981151bc5277e37b87130e2a2d6cafd8b4b1666062c4ef4b5b8e221bbc37b86650cce4edc5bf4b099c1e2c2432d8b0c95cb2d6c39e8efa95c71c4438a96d715c6195c57256d78e221c54332865f16113bee6f38115023e38246c680c127ae1e443d8810302f60b8cb6d8efa96b7379c57a870f0e2a2c7c5ad8f2f0a9a2b9caa1c4c30a962c125adc70f0e221c5458786630a9a2b9a57bc54b2a852bd6387871516b62be46f38115023e2bd47048d8d018200b402e87910f62040c0bd83111df60e045694af58e2a)))) (q (q (ReplayFast.packedGroup 6 0x187495a4013802603240a7480f813a203a0a7c14f134601b449f86631379203e36983668a7b1bfca7041c780ea01c437e81c7293d053e04f807500e2203c37e872f029e28342dd81c78b0a16020a7c80f00ea1bf40388583013a0074396820500e61bfca5d88ef13b6157404e809500160074329853d029e1d6435282a510f208720a7c06f001601cc00e814f0eb6071c109827110f3079408e82da838f027404a806f00e6071c10e453d8d8214f2407c6530e85032617f80c88a7b14f440789490caa2532407c075101e27044c889b526362602407c6550ece269229ec9ad0ece26ca0a7c07500de128421d8ad08193194c4d189bd0caa26bc39a81ff1251004e00980c9029e277c17fc6532745053e32993a3135d004e0648013029e18744d9861d0ece26b20a7c09d013e1b2404e801d040a01d47e880711f2e01cc0a78fd70c3226a434c8709297605dc7e541f3813e027403a8073291d053e7e386831fad032604e807300e203240a786ff0e6a52ea0a7c0c9013a01cc03886531252053c3238709101d053e3298929029e26340f980fd0192004c04f809d00ea002c039801d1b823ae434f82ff0e160bcc29e887906dd0bfe04e807305fd24a604f809d1c6d21e619e810d2d1607944ba851d1f890bfe038880e829f032403a80710ca624a40a785830dfa1d0c6fb414f819224a432982ff0e8e004c04f809500ea01c40a785bb0b121ccc43c84e31cbe1d0c49f4929813a01d403980710ca616142c086fd0e0e1c2c326880f83fe52ea17fd0d100ea007c005807300e20f5474085890dfa1c1c2bf86471bc2465a0f9c0c90c2e004c04f807500de007c00580710ca607cc17f8f431f1226342b190d1101e16ec2c285810dfa1c1c32389291f0a0f54a46919692530e4c201847312520f8a407d0d10ac601d47c4839300de3d0c00f800b00e2145c27c83e71d02203c1ea8821223e3e124c6c013013e007c00585b90b7a283429f85470b8e0f4c72f893e85ff0324329852d013e01d400d8071021616ec2de82f90b0a56acb1a41f3819201d403980710ca607cc7cc8fdd1efe3f842b28a3083e7032403a806f00e2194c5108a3103e63d547a285651eb107ce32980c9146201d400d81f3203a0bfc085854f138a167c2a5899485ff027c04e8653156507ce32980c91462004c00d81f3088a0bfc085873505f258d42f48743136d0bfe51882ff131a1a7ca35810d2cda22d2518c09d00ea006c0398071146252ec085854f0e16160c4c14a3180ea01c439a82f92c6a1c1c2c18743130507ce00983930192185c00d8a311506111c411942d0ef60f9c1f185170806042c17182f903e63f32541c3930c2e006c03886531512208c224867f05fe042c54187c9102e0f8c2018fa10aca402a17fc3930c2e027c04e801b00e601c428b83e7102a4f8454194bb0e121b1c17f4a3180260e4c0648617003601c45188ae307fe0f8c40a93e1150615340854ae38192185c009801f0036002c03883d315c620549f08a830a8a042a571c3930c2e027c04e801b0ca60f9c28b810b15671cd417c8e3695130e4c00d8071285a1dec1f3851702162a0e17182f903e63e5c2b28fd494630e4c00f800b088e208ca1683e307fe0f4c8688557130528860388f7702f23e3250ec51307a50326af980c8941b027c9c885b8838f09cc15240c9938a004c03a806f00e601c43298a0d11b653544878a1d11f2427c1ae8f831e9e40047cf8fd91fde032417483931f9628847de80350346093400387bd038d28860398fd900de3d3c10381d51fce092c4664a1d8ca62872506ca0d143b1cd44b94a0d91f228344ed8924941b0d641868fee93b70cd459a86d2866b01cc038833492e707fc326870906050cd619d83349273171c9a9433d80e601c419e932890f3027c04a801f00161614868858909c60f542204013927257cc0388fa300de3d4c04e865312e61d6400989db10f228341b54879802601c47d1806f1ea601cc9b882bb10f22836a3488b5029206647d9401380e23e8c0398fdb0026007c0058fff2b960c744874973927257cc4c689b700e63f6c03a90110d06406404f809d1b8124e649c897313bf268c32a89bc93b727144d18a89013e01d400f800b00e226544ed814f0b721624868894f07aa257c1da900493b701c47d18075202a59ec2d1898312ea13e42c149738ca61d0c04f809d003a23bc39886cb040a406430d8fce927326bc4ce855f1272198c4d649598d423b5a475c6fb0dfe531a46ed3551c2e128243ac6a10c190f262c983c928fa3c4a409c02309fa04ec74047b788a216bc2bd477780e601d46c54143815a0232051c0a3024b1c3c38995548147050c409812506260c3c05187b72dbe028c4098125061e050c3db87770eda2d923bbc1430146204c092830f01c61edcb68875501460e141b08143053e0d4440982cb024a0c3c3db828b01c21d4c0b5969300ee048c3b68a830eee2ef23dbc0e10a9628340c2c76f0eda2dd20a1c0a30eaa0e2c409812506260c3c16580e12dbe1d541c587110dee152c2a681432bf6277c55981ff1cde396473386db286230320a1c76f1679049640982cb014603843a987110eaa1c3c38987510e2a04940a1838b17f6303c5f9854b01c6301c4f8816b0a9a2fac1d88185008e1edc783934307a60094773949107991ede3aa870f0716) (q (ReplayFast.packedGroup 6 0x40dc49990470c32102436a9031005e017c3cc879b10da20cc335876f099524ce20494f720661b541059031005e017c3cc879b0fba20ccb4b829492531b541088217207240cc818862524961dec3ed811f052a0de481749278a5a12ac492c5c70b75248e2969044923f14c45d743e78c4a0e3c1f346319e160aba193c327069a2f12316c6310c59108e21194b6923b022c2524919a0ca433a48bc52f0a4e1c3248ac91514a2297c1ae8a6e922b293c52e835314cd2446361822490df21bc849453b8a761c32487c90f223a11cc821490f88ea11bc820490da43623b2484c38f27bd241e3a9870f0e261bd42e88f2c92033cfc78d86251d2523fe74c8ddd249523f602783d491f3011407d48ef80921c4438988ee91ef013407d48ef872e5afa476c46f098d238e471861b0c3a3c72471ce970c323a12470ca9b098d237e07d8d5491b30124b5548cf915a101c2098d7c919b23b449e48c3957a294c0e18b708acf13b476a8566901f036c09d48038812100480647fd8aba153c2db47d1840a1e3e007876b804a0f4a396c5db0252200a343c4ed0ab31e3c168435783fe088a19cc3a910e9004ea4e8012866f038c87542ff8ede2622146c7710eda248a009c013051a37da009c09f003e004c2af854f07e90a36009809f003e24142a4855907e909ae19d9280829f06641c240c98d4a4cea009c0c905fe004c19c80c9051a26bc49293a113bd004e19c8013051a03241b882ff00b6194c0a781dd066e08920a7c28d13be26ba064c28d06720cf432980c9121e242499e89070cb2157c48040c98672071c146801300b6053c49280c91239071e19e826b0da5053e04e833906e20a3400e82050026016c04a86530442088c0ea82a48193027419e8367003a081404f807500e601c4329822106ae07543b587430e5e23bc0e385bd0d96466c06492eb0aca053c461428d8ca622c4146435786ae2614471435786ae0d4c47e428d8ca6004c02d83390d0e0cf4146826b28f50a3684f88f9121e027404a80710da62334407892506a626f4152828d236e05d48ae4687867a243c15981ff2c96192cb1a82230442233435485d30bd20a2c0de89b704a208ac34387d088f701e423d433980260ce44824359813e027403a806f00e601c4a34834703165a441c5829f0da602046e0869486730bfc32987fd0e5a194c458833886af0d5c1ac88e08ed7472430e91a886730bfc32987fd0672016c04e801d040a088c11081bd0ed60db447f809f012a01d403986c9054a098c34a88cf121a23dc4e088d9061a291a3b5c76b1365233e32a891511be24444dc89a50556176c35581d91006233a48ac0710d5e0d6c8e548ff8ca61ff404e833906d6247c396873112e6248c2af891d0cba2452396c927067223fc04e836b013e007484f88e30e860d74396872f038e08142de89172a4e246248fc76b0ca61ff419c891f11bd0ce604e807300e24e8c1b68338923f194c3fe809d06d6247c39889731382157c4d9865d1285247e488909f11fa0d4c186817522c1240e329840b297d1ff604e807300e24e8c3a189db0dfe52ea3f2d48321950f1683691930296436a19ac7fd04a1004e19a86532746004a0a7c903045625fa064c91f0c361864921401380260f140a78777136e23344998925127e24a43f289af00261ddc4db83c5066a027c03980712b4656744e286b101920a344de493f9266249400983c5029e23343f289af0eee26dc04f809d00de01cc36289bd0d560a34943909d1fda093410492289267004c1e2814f119a1f944d78777136e0cd404f809d00e601c4abb890f045624cc7ed86190d8a3f92499c013078a053c4668777136e0cd40389577121e08ac3f289af013e027403780731266082436289bd0d564a1c84b824f244524ce00983c5029e23343bb89b7066a01c4abb8929921e08ac3f289af00261ddc4db809f013a01cc36289bd0d56247e48f929e878b1f9419a80130eee027c04e807300e2194c1e293a32aee0a7c4db89af121e1b144de88cd04561aac7f2929f041a247e30e9246878b1f9419a8013066f194c9d189af0eee26dc04f809d012a01bc00d800b00e601c436282a5137a22ac351969d066e076432e86ab11b6243c1398615127e1d6c1a683c3078a0e9445a80fb12be260c071812921b10cde039807105760cda43cc14b20dd1f9619a80130ca61784ab943358026194c3f2891f0bc25a7449989290bc21ddc04f809d00e601c443c833492671784499969d0da524ce2f0969d1253027404a82a4923f004c3f2806f00e601c4329891f11561a8ca9a969d0e121bec19b8928923f027404a8653123e0a92494c743013a0d9c00e820511f2249446d890f135e0c341a9968c923f01cc03889db06fa1b4c48f93708fcb027403980710ca61f94a5d891f8dfe1d0c482c9bd0ece2712468c94b214522ee49990d490f352ec37f95cc8fcb004c43c88bb11a21dac47e87e5029e233a3f2c3530eee26e4037807304564bc484892831002093c3f2921f2af6077446f48d1829e22ec329891f11722434146891f11c2427c99e88d1061a027400e8743120a1cb410248bb8ca6247c49488bb11fd247e039807106734e6419c48bb92521ddc48f88e3029e22ec1158923130a01cc36c9282925301bc03983350da61a8c1a2827090f3276ca3d414f80de01cca4340c9a49a) (ReplayFast.packedGroup 6 0x36c06e863e948f291c4d9902b1bc70ba481c4a5f8046378c52f83fc9c171b544504df780622434263904108da452a6f3c32d2069291e5238de3896a36b48224dd5a05614a46e4c17d2089291e0118a4707ea297e52f8dad9366358e0be902a967b017c00081ea948f0ffc4d9902b0046365c6ca8d63207605f40b78175208a40bc816811f01b603747a08a47206614a41fe8b3d0c76410ca119049085210ac8234b3d967a40dc0118d971b2a0ff430b863b03e241243e486d51066364e26585bf0b75291e1428a469ac726cc5c44b3d936640ac59e827b19ab05ec81d4b3d936640ac00a801b1462029a523c01b002a029c4d9902b0046365c6ca817d02de05d4822902f205a064406d863f0a520ff2510c2e5207126ce06a8645a05a05b432248078c4a24cc0314645822a40ba31fc63f0c8a1c32399d03100ca082c510453b865a40b20dac53b1b2e36540d981b5122d14ee01283fd167a0fe425a90490e6640cc2169045208e10bc7a0817d02fe40ac29d903a8e6712d4822819f085a411c36786b913663d0235cc61b03da1f2441988070d7114d62148d70802f17b430b86a9004a00846cb8d95002e40ac085853507e61ccc1f6945d035e4ee4aea9035206240cc10c8f4119aa291a6adc1ed19ab4d3c3c88e98802f007400b817d02de05ec822902f207612d4a7e4c75857a56a4ad9429180b6083c82380130522394405b82a318ea32948154c75a05e31d40b8903a98eb0be463a4ca581fa0482648c20f208d313e81a903b0f224d3c6ea9038987318941f14c138026411a603c27d1d112fce10c820d0c952efe8238ae720612ef61c089ae975f2ebc1079032975f185c3129049097209f46cd903b175e029c038817720592ebe02a8b8982f640aa5c0c4ab016a356a5bdc4011b612ddea2e824496e311f42704b5b884e4d525a5c20b206116362c68514950710e473446b58da20a52215c0590026029ca01828504f640d48199037034a2a0c0f687c90d6a201c20884131b2640f48218683208210ac9a046b9896a12a435c90452086104c2d284ca8a7700846cb8d95036a06cc0d482f92062042c0178517169640fc29a853a96971864205941e967b12dc1fe4b338f36019257dc20720612b9e017841300be1e6c4198791103e1ed414890490d9e186426594211e4e410425890450b461ae2148c02f0826017c3cd88330972411436b829095670844107820b0c6a3d0481b9031156640fc57389ad09722bde8178af382e64112573c2870d912ace0178635097612dc6fd8ab3207a19fc207805f0f221dfc40493ed206a5344820890f15c70e442244abd8d9e1b54823820f206d2ace14384b70d892a6e1068211206e1f5c8234a8987fe10441fb839520792a0e009861d0c3640fc609904894df1b541428281206640d44ba9031283a4dd44c84a5f8a524112529c16f02e2294681582f92075293e0b7902b02da05c4816903b05f24f32523c1a303d928c605b89a582de40ba450cd9b20911ece1249673114208b231ec5170a3a2692081c17d02e640ac8178113135a3d02035c2851b2e365401080db00d61c34a958733040901ae05f80230042145c14280570c7a081417181030f661e5c0358d9b021101ae03884b707ee029c1ff806b128528862059046941b014c05980a68683389c2bb8e6d06824f724efc4090b8e410a4edd045022a26ba4e0c0bb208602dc817809b207a5094b2a840f0f221e6c4048833298213142b185bf0b8616d482249b98302016c49380bc9113102c1f1888900c90bde1718d971b2a109c73c927307ea40f430b8735074200c417b94db20652496256892492e725cc0f549b7910e4fe24dac4b9208a26ce08f89af82e640ba4d6c933005e017c3c887b5127e412425c84b3208a410474e851d1353045481549a5821640aa4c6c98d07c5265636d84ca92531f5c49490469267102408f8f40925324a4499499184920a4a4c6d58d0cd1261625896a2924f05cc0b79045124e40aa4c1c11f022e40bc0b7902a92ff1894a16877b07c60014a2f49758fae411c48f82171e81247e20494f690fb11f4ae246b58c3650743e488071b2619fc3419041190e21f425d842b284640bc0b6817312fd10ae1ce84af00b21b4430d80131b2e3654a019035034a50746b187c50f924d3c12487b3100e1e4481886b50cfe559423e903d288a3d042158baf123e4dac28b84f9207240acb2882e9017e040a43ec6d10c36410c3eb903f00b212bc1ce887d130240ec4ba9403206a50743e48833100e14e435a846d0cfe11924c0c17f02ee25fe8228577205921f61ce84af0da24d249e2846d0cfe131c6c9887d106125d682187d7207e12bc02c828b0ca61b440f38975205a05b481780b1044525d630d8577208a05f40b9902b205e03544ba944b206a50743e48833100e132c2d286b892eb0264009954a92e74d3ca14494d82f640ac089894380ca3d02499c9331e811f5e3eb93d50daa18642038943105e21ec26587690d71250e36a8619080e214c3b8866a8faf186420386d50fb61f5c3ef942d103e20cc9ef83e51c6a1ae429c84cb071a0e4c2d1867f08da4104af49044927f40dc36a84091266411c49f903912961f741498247052a45c44a1903a929720543cc8e3327bd250ea7b9033050a0dc40d4861910da19a42fa8e6506d640f424f965c927f))) (q (ReplayFast.packedGroup 6 0x13949aa84a30a924e6a45ec9831e82005c8238215206200bc30b88bd096a12bc25b90452082412421688d5207a0e5460948e58a6240aa46ac4bb081e243c486839100be1aac3c88809089122f64c18f41002e411c10a9031005e139c81990390c2e37ec81e840f00be1e449a79657207609ec21686b881cf005c82382152062139c81986170eb60b84073829d053e23944d4903f151201646fd86b9014e40f433c8075121e127445e894903862352544c4b5208a2ef40bf903a9353005c2739033053a239482189831e82411c10a9031005e40e42048baf00be41143c8934f2cae05cc740903a81cf1d6c3ab89831e82005c8238215206200bc81c84e72066039c05288e520860a941238273044e24dc81f86250c4e18842048baf2092017c3de904509661e443c990410f6a20243dd83931d3a514400c85190a3a0b243d386ed10e2032c4a1d5eb0aca113249bc4b51cd1039e07390430eb61d5c4c18f41002e411c10a9031005e139c8198617126e40fc02c8dfb1c8e40f4139840f054a017c13d8c4e926f039c821875b0eae260c7a08017208e0854818802f09ce40cc30b862508122ebc824805f208a37ac3c882730f6a391ca688055208240ac28e8e9c81cf139c8198017208e291c82480e70c4a10a481f47bd834200bc02f81c90f7a1e6235cc0590d72029a472c617208e291c8248625207e12a43f784290d73007c1fb44e79922005e4c18f410026005c30b84e72066015c707820720621ae481f8619209201ac57346b993063d0455e8e2689cf005c009861b0c3a412481f826f84fa09ba00bc01713063d0402c903f08161ae427389368d73005c02c805700aa194c29e9581002e016402b89831e8240fc205903300aa40ac81c82e911ca139e2ad854d09cd080666a902a802f250c82480130ca6260c7a08a89002e40cc32586b91c8e029c81a827b283a40ec9a7879100ca260c7a08411207a53ac0bf9044802f2a244a190490026394400b903f1d122bea00bc015096a0fbc82289a900524d9410080169353260c7a0827900261fbc82184130d9e017c3cd8833181626a2544c01313063d0454490331c1e09e410390311d1240fc3f78abd20853a264c18f41005e14cc82084a715cf2b9c8214a89928641244c18f410d72391c81a941d269e1e445448e89207d2a264c18f411512260c7a0805f006240f41ca842107ed1ae600989831e820294744903f0fde12d482190450d9e1ae40bc817f034a40b481d9035065a50e40d090309d13102c03149438026260c7a0806b04fa410c0538413096e12cc81f8817a0823c9c40b879b1306250a740c381205d2e060368b80868340bc0b9816d208a40b425883412da926b62008cfc92eb40fc8198975206206844d69049123e517c7a0877b023e1f6c81793d506f240e24bac975209212e4734d045136b05cc4d4c17d135240ba4d6c28b097241144da8f41135a26ba081c28b209212e482281a9020640c272ed0370db612dc2579049208239740d481b12062506c81a4e5d896a38c68228a51840a05f40bf8a50957b0ff48228207206200bc55e84b7095e4124820820f208e104c367890d207a0e542108c1387f214c46b14abd9c1e083c60943fd896a53ac55e8529279640f41fe9455085a00c400f9041208e383c81b86db1219383e1488e50957b0ffc20990470c724f2a148c207206200bc05b902f0176410c00a8e0f041e0a4402e9047209228c43cd8413157a40ac4198c0b1c564112707c0b714a640ba6d6c19f0f6640d2603d0470c6641225dfc5e30c252bde01794f700be40cc3c880570efe4fb4a7b90351d7a40ca579d035289640b2541c0b9095a2a0a523d047087212ec5239423205e05bc8158173208a2a6e296892494df40bc0b7902b149f00547158af288470e542114a47895a13942e385cf15ed1ad61b986b493671a7c13a4807a77e40b21f3c3930f6a0f8c31290331d3a145c52783e7205d1ebe20593de87cf05ec4d4435b80ae3af481a87990fba1e4440f8013014e39441438285206e412481d86d10d6a0d6ca03406b8176301a00ac9b32056005400d8dad208a0f9c3d790490972029c0359423134901ae4d9902b134a291c81f806b206624cc3d790491b5a411408f8f4100c6185c4d9902b02f6366c81d47af948e40fc03590331b5a41141f389b32056005400d816f205e047c3d78f41123e410a1f3c80700d640cc523903f136640ac54d8bbf209218940bd903b04f60a0481b903514de507482187c9102e514c1f39041268240f25dfc9b3177e40aa54dc9b320562a6c8248bbf8512335254dce0f205a36b482285772082158c403806b2066291c81f89b3205618940bd945b20761a0c1409034900f291c81f89b32056145c03590331b5a411400a801b02de40bc08f8e371e82412454d87af100e410a54dc0a528b1228630b8625114104e62bb85bc80d701ac4d9902b050a3352035cdad208a383c81680dd136640ac00a801b1536412425c80a702de05ec817903b00d653342dd813903360daa54dce31136640ac0b7902f15363d04523903f002a006c49f8207041e2efca244a9b948e2a6c81f4e3789725162719c4b12da938c66d69045136640ac00a801b20861ebc4d24e0f936605d48154a5f9b364112523c9b32056365c6ca8a5f148e40cc70781752059389e25490429c1f) (q (ReplayFast.packedGroup 6 0x18c17193db206a000400b80cb000a1cdc05b902f29ce05b429d40cb80ae40cc00c934f00c60b8c9ed9035002e50e44b1903080c7000400b80b7149e40ba02bc00113063d04148801680331e4400080170176410c00289831e8214c400c903e802f001408180cb0f22005c8198983000a145c000852d208a018c02b40cb93063d0400080cb00ca1024a118a6e8197005c81980050a2e0b8c49189831e8200040b9902f284624cc0658b3d0006386c3e44017800a040c4c18f41002e1e4474c8732802f00140838517002e41144c18f41206e1dfc000809902fe40ec02b86171222082c59582051b5a40c202bc7b50002260c7a083e50812508c4d74017802a38aa002c0150216001481989db0002026c529902f032e16ea002c017000a40fc000898300ae018e07381150179015e00b89831e82001481f800100c61024a1189b9205d005e002903f002a042c171800113063d0405d90430812005c81d82f9206601943c8934f13b62284a714017800202dc0b8902e800b000404d89831e82045473c8005017a27041a09040800b005408580010136260c17b8f408003005c81f8937002e40fc0029033000240ac0bd903b00b2500c81a82330f224d3c7959038800304b402b9043002e40fc02c80052066260c7a0801502160b8c1198791269e4f6c0f581f1206a000430b807328aa354c0539041207a0a0c46a9048846704b402b9043002e40fc4c18f412caa019481e83ff036b0e541fa412d802e40fc6ea8017020714c481f40578206005c81f80590952291c00980a7051240ec1419035000a40cc12c817100ae0ffc81793db1bba2532081c017207e260c7a0812d0c2e4d1481e803102060c244114103836a005c81f84a9025a185c1fb838d02064104824805904b2500c81a86830b821122096c1032082412400b903f095201640da8259280640d434180052066069400a941d0f821e04410823306361384236844b0ac604b44034259a07605fc0b89045174e40ba0dac017084e40fa081c017207e2d6c002950f002e40fc824810320762d740bd88e48207005c81f839d0952260c7a0842b208e10a429a85312d4a37248154017800a40cc00b904301ce260c7a0806307fe249c8178115205605f45d3904481cf189430e8a472091005e1ec8017000a40cc4c18f41123e25d4204904900c6185c073903500e60a0c0538055205605ec081903a81cf001481989831e82005c20480630c2e247c82483d912ea039c81d8289020640ac6e780710c89040e0be8a5e81cf001481981a513063d042048005206625cc02bc005144240ca002c0170516260c7a080e7050e4124002904300ae24fc81f4057800a410c0738285207609fc81a80a5002e260c7a08057229e40f4018840f0205015e0da80e7002e00148218285207609fc81a89831e82411c209825903fa40c49aa8056836b039c1439049002e001482182852076260c7a08015125240fc0bf904507fa0fb4101810b171100160738017036a0ffc142903b050e41244c18f41000a1b448238429086640fc81e838f0062017c3c8817f02ee05c43da83e7208a40b481783e12082172c28b8e32800b0a1c824827f206a0a1481d835507fe02944c18f4128521dfc404881f02e21adc0bf8177205e0d7c822902d0b9616e411994b30ac6001470e904086ab260c7a083ff0cfe1a0c820887d207a00c402f87910f321ed43ee835522e240e21aac3ff0da21aac823842919fa40fa12cc02f0492068c02f87910f321dfc3ee822d06aa0a3a0dac0e704fe40d41439049002e260c7a081b5208e1b4412c90311822264433f86830fb641042d4887d288a40f212cc01701ce06d4823805713063d04142903b050e41240fe9355207240fc35a840b0fba252a02bc1a913063d04073827f206a0a1c82480a5013a015c00a90410d060d6ca22903d009e009c1ca839b207e1a64205861903fa31520dac0e704fe40d4142903b050e412400b81b5207e18e49aa8259208106d60738285207606d4273904113024d02273c0e7050a40ec13f9035050e412400b825985161a0c105903906e61f2a0dac0e7050a40ec13f9035002e260c7a0903d00621014081c9831e82082c02f903920621e641b9824920d5039e02b80e72086501482081b5020640fa0dac0e72086015c25480a7003e004c82386390852385a081c0e72086015c00b89831e8226d482284ab1d7a029c81a8013208e291c8248683036a0ffc08141b58026291c82490470956005c4c18f4109ca277c081caf71695039e02b80170516039c8238013014e06d472e903f0fae412408184b91c6106d68238015036a40fc25a83f3208a07fc0858d62836b185c4c18f410826005c3eb90490966205a073c0e7207e005c14589831e8224fc559904881cf260c7a0863907fa41140da8a50802f005c81b40198812019200bc019002e411c4c18f41042a083c81888ff2065032e204805e8033005c82389831e8200542739033042a40e4818802f01ce22f481f86250c4e18844d49049148e37ac821824708122ebc3de805f208a1e443c987b5269e20243dd965728a240ec1648259096641041c98e9d0032146428e863d0f4e1bb4171887101964f6c4a142598c4a412413e86171b2e3654362867f0d3e35043ae8259206922f60738017208e185c45e90430952109cb11934524e6) (ReplayFast.packedGroup 6 0x153c2a5954497fb1dd45e74bbfa1d2502ca204bbd8046004407d4baf8d7e39d2190c12909da45541904b89809e182c13341d78396075c0134b77a70223da5b8c66314752d5e99693a695d7203c9c7813a8dcb1b945758bef061a2d5a5add0e105a12d2e37f86f70e0a1c2c5bb4b4381ae042a5a0c13b0b012cf63ab86909637155c58cc5532aa12c4eaa4872b172d207640e8414909302e44244a47925a291a182c2bf0609200e2038802902711544094b078cde553226dc5f509b52b8e2378ae2960b104c4084a4f8de6293a580c0bb12e90d9e17c836695fb02ec6f549ff8b262c1a3dbcdc513fd17b62c287b6847317b411c4afb8056017a57bc4a722e92aae2598aaa8e331cec38c4af38b1e42ba573c69b1bbd2b7633b933c95af1d1437c87010d82193425b8747190e3ae409340d9857e036214dc34505352b1e3a796208e371614acf47198e321c6a561cc33187e168c61e4abd96ba530c2504abb8d221a5c25b94ec956702ac71c4a9795762a5c57e415181560542544c04b275d29ce2a2934294e3092cb444a6f80920e5c24483d094bf129c5b8437d86fa1d72529c2830d1e3aba484c4031211294637e94d691a7234c9684a4f8df61c24380864482b30564a5c4a4781021a948af49df93be2c043b98b18831f0d1c151818f071528c62f092a32866191a4edc9db2a3d288607095f48cf3178478943c38cf20f0a50ec6a51d95277e670855d163514de0e7853693b7466441d49c18d460d1414f956e937324fc5958330936b038c286476b8ed607924d9c3cd07a601249af49af9a1604a451e49a9a52642b412592ac934b269456e8b1f06222b0a4d2c9a516860c4c5c949a5861a0c3c60e49919306264435686af16822c4a4c8c9912a5a1ac41878b8693232d0458c49839306350c3588d4893071ab43578d3e93032b1c61049799a8e353c3558d4c92eb12b427249658b66117c05349638d2e1a4414186c8929b013450e48678bc2219a4a5c6772745250e10d893f850a0812499ca730aba24ca49bc1a512f124ce3b98a708d0b11147798684925b1a748af49298d362efa493c4f91de9248e0e188590fc62486b6685fc923f07ac3838ace9223065c32448e58cc6198463348d5ac0230b41d78c6a8f3f239446a879f068e243e151838a921b1cecaa848e592d204346cd479f85122394486836b026e395425c879e921b059cb41892091cb162c2c88e5491ab0a2425c8d8f280601c46e3968328d2162c72a48bd855648b2450c34307090f0e1e1969480b30164b0a4817a01211c4803480780ee092c90e4035805600d401b8fbe8faf0e841fa47cb80420094aec895907a51f260268d9e86cf0a141b347bda0c6469412691a08f67059c02281648e67393474e46ed8456573a35bd20d08e641ea35ac0cf0279056e0ad8cf88c8b0e841fc463fa9fe288a315cad70c5518f625991aa8b831d9c63e405780ae34b42e086650cbe34aa2e0cd2d0b8234da315d5071609189e0368673044917de34e892c8b8317d469685f68a77009411e8243050652ba29bcecf0c2114d634f8235067e09ca182c3612aee035418245198692582c16f44e786860b82225c1ff12c90c7695f9291063a4712215c0750962029a065c0cb21364224124909487fb1d641c143f79f1e1b3c7c843ed8b3a33b21f3ccc70b4633ca1ceccf72bde342a1cdc33b07090e460718566870f1c44985435fa9f6176c315435b868e3bda1aac5e90bc619f21a0d3a32b0e083c1c143278a5212d42dd42fb81764d4a17bc6a30c250a46115831e84ff048c75942599c3e0582119cea30241080634f82350d2d07ae22c8de0836302bc04541a38d4a52420cbc7090df60c0a0c8c6a303b23aaa096c289014d040e2448c4c81cf0d1c1c340cb81964a1412692268197093c1259220812f0d0c9d940638722503a02bcc4b2862316463140178092587a00ac6c10d9212cc34b4005856a5962000c0052056269406587990fba1e443da877f000a40ac0be904502ea40b402b80e72066018c81b8001002a508c08182f305f604b481f80172062025c81a81b1065a512c9c29511064e26ca04bc00127da264433f86d527ee412200bc0012846025c04a89831e8200546cb8d95002e40f4207838f07c2145c49f8e37209104b60009423000a40ac0be904502ea40b44c18f411b2e36541fe81910c7d040e000942301961e6443687910efe00148158175205a015c073903300c640dc04c89831e8200540969035020640c4361820b2072185c82386db08261cf4335412da896063c9c3410383461eca073c0052056039c81881a101961e449a78de303d5039e02b80052056039c0658791134a4d3c002902b000200540c790391e5605d457940e780c640dc02b80052056000404c89831e8205d40b7902d205e508c06587910f364d3c41980e7207e247c8248bfd05c60dac9ed8de681cf0004002902b02de40bca11817d208a05d481680570136025c04a89831e8200546cb8d950322039c081903d1bee1b6c36a8c071c15040e0278395004e067c0d781ed0a6e185c6a940e780020014815816f205e508c0be904513063d0420794eb2079032e0008005205605bc817942302fa41144c18f412caa019481e893329d640fa031c005205628c40004057800a080200cc5c91c65005e0d489b6800b015c8198019269e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x387e19693f29c3b0a040d59308902f205c7a84e1b880a49a270bc343029d38563508cf49c1f1a7467ac58f1e3d26fe1a38cf492d313ac290400992d200243b98769137d382e20292068fa708ac3e94df7876217544ed4de78baa385212ac07904a925a62ae89688b0f161c79a4de38ac6118a6efc6a31c49375697992650c3a4bba6e4c34d01121a9413a4dc7907619542ea91989b8b42f487d851d21fd36b617382e522ad0b7616e92629b2f175432a85fa865f1c3419796809b0f193402b48f38546361a401c803204623cc9864d9586860e2a6c3c1950715358e1058e7e96970a045a54c61814a0dba401cc611006405a5e8cbd10eda2f3a6a9c6fb0c2135062388ede8fcb47d40b7916c878b0f143f24c5fa0a215824b3c9671a66317c6a443c5878a05340a3906085371a4414d4d3f8eaa0e2a696c079000133f60b08081277d33e6124908097d71a844d84b5b936a038c5ad4be999f22fa43b68bea99f31dc43ba8c6299ef42d4982847325e933ce2b984b12c21018e410806299b333643b38ce1a93a26f266cd49d138933568f990a90292470a146c28d28f5303e60787751a6d32963568c8e8a2b4cac28a4c919a761d9c69b4c878ab6551263fc7650eda323227fc4ff09fa009a634c7570ba1316636a84ca989f0d141c54c3b8bc630565d7896293e3533c47b861293db27bc3b6877313da27c224bc4971c712d466898cd90b4634e24f3c3dd1175272e2109354939345947c9816f1eed271e4e3914102da44d24e3c17502de467a4d5cb2b0d25254e2e384dc911b1d84676433f867e08d4446471b8e36174248acb9d27b20c0a464c4b312a51eb603994ee8f5300bc92247898656203a3c1cc2518d20ec463f44fba4fa5112242cb5116e60f745b143698b3e167461d4367a6064a6434192fa86a705cc0be913e85bb0ba48b942d581d605820d2c9e70ece278a0aed2e9182a496a089c5ef08c21a62072ca3f0ece28ea06dcceb01af1d9c677407b9a8e353c32a8d3a80ab16142d7857e80a743f4163849f00a601ec72291c1018601541a4834301ae0b8c78c8113214e00cc0a580e50f524d3c0d2848706ce036c94640e98066092c0ae40dba7b6495a06bc05506860d24029849f00f639148e082c721fa036c01080d705ba044c85382d501d24aa216ac03302ba092c16a928c81b701541a18053093e01ec72291c121fa036c0a3814b23e2429c055819d0a96042a06dc05506860d2487e8053093e01ec72291c1058e036c16e8113214e00cc0ae80e92552092c94681ab05ab2f140d2c177257503a60bb80e881b701541a490fd00a6127c03d8e452382030c16382d5245e00e407287890f2e036c8538de91d323fda06dd0fd058e014c24f807b1c8a4704061922f007203943d687a100aa0d24464815c80ab43f4029849f00f639148e08055058e4ecc17082db213e0ae406d92a914d250e410390a7251a495c019814b034a0d4c1c688a886a7030c3c140db85c2075406d415d8186052c6c340db85b601ec06d92bb0dfe1c2c17090fd00a6127c72291c101860b1c7708ee3022659d4853928d0066052c1258d8681b7014c24f807b1c8a05dc8e0407b80f6036c17081d50225036e03d895b22d2127c1a1815d1e3205ec1b492ba80f7014c24f90fd214e036c91782e105ba3c641a4834305720adc09d91c1029601ec9549627251a09344e389c913960d4c074d40d257501ee87e90a700a6127c06d82dd057204ec8e0814b0dfe1c2c170834922d20b1c03d40db83aa256c8b4849f01b64aa49fd8c5881b745a424f80db03562f1462c40dba14e43f44ad8c4f023e1e8402990fd058e4a344d5814b2382127c09d93f3006645a40608ff701b60ffc02f879327d603a428184fb0aee121227dd28d049643f4019807f08da4b6473992c703ba0c2a06dd28d049643f401987a100fe11b416389ab02964704029849f0276036c9f98023001a45a427d817d25c215dc96c8e73258e181c1e844fb92b60b6c1a19169093e3b84771891509f605ec0be92bb25c217249d8491586d2245495d49178bd2245a627c5a9023e4f5c7fb49ab849643f401991690182361a464c49f245e0b74464824d056e4aa4b13928c8227014c023811301150d2e0b0816b0b164efa089c053015647c424f811322d209a6722816d2381044e05580a91949014e02987a90f220d2c17081d5028a43f41638ee327ae3fdc08980a9007e045c8b480c101ca00ec96382691355014e1a582db05720b840d693ab028a127c87e82c700a63fdc016805d0f264fac07280c1018645a48e0805527ba4f3471585172c124f4493892d1258e10146274053a69e0d2c17081d503ba0b6c15c86ff093e014c10482170226495c971806f007e22a429d928d283a185c3a1806d00ad044e853834b05b61bfc38582e1028a127c87e82c71922321c0b0811322d1331e1a481d505c13246853849f21fa0b1c0a2834b05c20b6c38586ff190e45a4089926127b9321e10992a900f703040198ee11dc603943d687a100f6092c946967518b305ec95d4c55817613924c8c991130125e64c18978989f36c40188e4c9897244c7468e9c987b1bfc384864898671284a56849a98430224352955e8d0b13bc0948684983b4e0c4c5841485ef076417b4c1380d2086a608c7d70ca1037e15f80de981717c40dd4c07868a) (ReplayFast.packedGroup 6 0x46c51843bb960e19bc0ee89b10eb24d7431383bb012a02740e382a499e358ac10e4c7196361db4486854b00b21cec2ad8765285e26ecaaa8ced2b4234e23e4d295004d001615a87151b3e1f240ed800497d33cb45f442d583160b5260bc1930b2258e4067968297db08cc2cb8bec84670d1c0c5823297db062c1a3963d11e6023a5f4cf77004231c21ddc709056e0ae41dd95dc84c309849bf4b3f83b603dc273405980b22432596d3831425195e81586571a712b661a2829f2935286e3568d2e90f30aa4596472d94362a346888cf10e5a343a2cfd0cd2d1e21e48ca43e787ce167ca9440598ab6016255fcabf061e0c4456c4abf967e0c4c55f4b9f8f122b369b182da94d751840b546018dce18024f7c2a9061e27ba524d04504d927be07182ce8f070eb43c14059a85e197c3338059205526be055827092071d945ca48a7935e2f9202cc90d0aa601623f6c9df14922b341488b208e7b240c72f9005081a404a29ed60d1fee102c9684059a126064484080590e762fa43b68fc52126077402c8fc507e21dbc29e8c4480b33f1484981dd00b2194c8498fc50cce57944d886a12bb21dc439e8a6b2ba62fb460b899913de01e45b78243173e08ac84740599f8a016484981dd2ba501667e2909303ba424c7e2876f00b20fc429e40598cce0fc45ba81dd00b114f61a18b6f05e3385ca4d829d06dd016632989b10d4257949c095d90eae0ea438f83430bc21cec0098b6f05b20b84475870b054e0384026850d1e82016441a90370c8e14f43f681e721120d4472a82f101fa229a7e2d427285e3f140de90930bc20fc439d86530cce54643b295510e7a2e54ac187e9107a427c9c190a18a9633b284fc3a9075a21d46464fc5a85e424c32995e513621a84333909f0ca626c435087592bca0ea41f8873b2a321d94aa8873d172a0aa416780e11f8a58e284fc66716ee266439d95190eca2abc6468a3d00f2038c000509d8552156284dc2ab0ab1425e2c28b40a12b592407191b8a1271d948498c530cce34e2849c6610cca3192848d55d1619422608d8384a0d70d341c350498e76158280cc3bf10e93d3e7a7816aa003178495183952b6d39d6091832487e31db4486906b07e2406432985e32d3a537c39d942b0d36178c0cc9001073650dc82443f1a032194c573869b07e21cd40ff8e751cf24a8a840c73b2aa941b62c89388a0d741ac48687651a8a197c2ad8c64a0d7406400986530e6a07fcadf92a327ee12dc0538eb904fa194c0ff8301022e0d5a832d519274250aa1f8c76d07e1418e14f89be8a8f1a8c9b643f1921a40641f8902b0cbe1d942a38c648e6f077c0e7802687e3194c39b81ff25460fccadf80132bae0fc475c81df29bd412600a8996946326c43ab95e529be1744a758a30a08f515c9d284e2a08b55d413850438b3a346a0cec09b033941062c2875ca07f0034047503d868e4f1a81dc7b3011e5a0a81cc1b90d2940de5a080cf0b0113ce389874709e61c3281ac57b0ea61c32819c115060d40c63258649096a593a817c067044140b625487d6a0571d946a25019921a239658586650e76156c4725009897209f4053500186ca0a747f2491185460e221cdc3610735080e1b2820307121cd413d827d12210afe15f96469fff1db43b88c0c96171db45854fed8b5e15ec2f694e908b6117cab3455989d6038c2ac4fe78336243a7f2c199071130d6561859f0b4e30d27f0c34d0112165c0b34fd98ed23112472c76511c93f5ea17884c91cb314c4728c649f970f341d346bf8d7a1afc0534e758d7a46c42578e749de73bcc73a4fc7855608ac7e3487f874221fa327c7130c9d3f1e22284ef025255642b54f558c821a624b7cfc712de11c423790a092df4b1423a90a4902f205c4b7846f08ea3d527e3d0a725b211cc9634fc591e651827ded3bf2d0522f60e188bc9ce70d347394c118e0e1c2c6084ed789d63b5a7cfc2a30d75145605680908013002428a47ad80121eb227fc00909fd2a260048a8883af00240eb4abb80122aea4b2c00912c9212600488488a33002428c442b801210aa3e5c0090f952de60048b7887e300241f84f978012501200bc009002d26de00489b69f070024938406b801201aa096c00902593b3e0048ece8d77002435d4ab580122ad27bbc0092cb53d3e004954a8b6700242d94f418012587a79ac00927193cb6004960a89b3002426c4f2b8012581a267c009099d22a600488a8858300241604959801225621ddc00907753c6600494029e270024a244f0b801253f2748c0091d213a1e0048e869b1f00246c747bf80121efa053c009014d134e00484d2804f00240134efda216443c28e90c09df70ad4b254ef7943a24b426d4ef396ba194276bc5d50e4e531276ad12721913b2e714857e9d8f0024a74806b137d3af6aca95e29d471a94aad4e8d8bb6524a59dc5e916753a261a38597294939461a2829f1ca2331a734c343053e07547344e8183321742739c6a5011209ca734ccc7044a397608c838a9ca3046c1c54e47a6024bec2b291ce8127024c4cc804712512b3e723832d159d391e34e845903d61a542f48d9a98a33bd4b4d870718a138de0e1927e98a3162422c81eb2cfa15fa42acc2f10aa3142718c00909fe4c9c0134e2b8e1a190600486409c4f14742e18c3498e300246384537801214da16ac13305a9)) (q (ReplayFast.packedGroup 6 0x221c002880f168215c62b882e1023604444e494131d32421c20490848e5b3de40ba8f928ae32b7459f83d3079a203c32983970c4e0d0c086885b075206f416b85b70e5a34442b8885717651cb642586ab0ee61cb2425c773193e212c687490fa8264f5c00048d38d4e56bc24e488ba6464a84341931890d34c54983868325391f563b38c8e8fa7281c3e98413081a3fc23e9cffb081e4b2a29eccdb19f6169c69d449f99d634242d38d4e84e714f413943ed9e62243c045439d91a632644b68ff685bf4b9496c8683251907b60d0888b03d90a865db8c4485371dcc66b42739ff64b8c20492d484c71ab43558ce284ab0fb41ce425399a609463b48cec83c31dcc66741438ece2e5a07bc76719b9035ea998c6480a7014c2ae8fd700a609442ae826305421784b32855d1c2e0d0ca4d828b0332127c07080f7023a29dc70a96c90286094c06b414382860d0c95e86a303c20a6caec8b6f24ea09ca129c4eb0a0e20ec3ea825316de06f43b38c8f04aa2ac2129c50710761f543b38c8f15624ac403c82528543555415095f72d510a8627580d684c706644bc86c123ee098c79181111325098e02b867d25d109462ae8e1706a20d0ca4d819918c628ec4de8ceb197e127c27580e101da03dc08e850714ee20ec41a885d0faa21a44528db91a9e1c8c13187d31a6e0944354806b232e1d8c2e885a70b0a3422128c9bd16f20d0ca4d8d4f0516066414d8aad054251b41cd81bd04a22f8a150caad17260a445028be285370d0c95e86a303c20b7c1508387079e0e5c24b95d916de0a6a3e9c3b10fa6251c15381bd1909098e6758d4f0e46318c4bc86c11a863ff460f83dd0822098a029c0530ac11f9625e8c8a8fa7175caf64263a59a216c96b4097891e12346b440538686014ca3680970fca4e8a029c05304c622c4336865313ea1dcc3e949f59a2227e2131c05304c6287a3e9c7671445098e36080530686098c84488a117ae045456687d319465812131c6c100a60d0c4fa874917ae0ad45b780ed02360474088838b04ae3a5409e821504c6328c61b49f5868629e463087d31942328c97392e5098627d42d189fc99471aaca1d4ca198aa54dc1c547d394261f4c64ec5a31479014e08680528ae33114651884b1a250e766698d250b4e0e721f6d5ef07da0e72029c3430d8215c4a988c9d00a642241c18bd705c2440c5348acd215a052c8e34c9d86861d0c37f82db0236044461bd1f7132705bc8b740538ae21b041a1805317ae2dbc3f2c11b279d014ea988c6107f64b5c3f28053125f1d9c62440538686014c1c58cc718aa047497284091ff9014e08d811f032a2e347fe840900a51f9668c8cd307ba31122b8c3430fca1d245eb82b516de03b408d811d022242241c582571d2a04f410a877304c70d0c5db8add07161b04497857116ba35a413186a709023282497d2dd125e264c5a8865914f71da46a2492fa7960bec29e47e586861f944978c6106862e7c3608b3f038e39444798be9011613940118cd10216130c62d96048fcb29e41a18a7b0dfe1d0464282db02360474088908907162e7c6308c5514d20fec3f28cd50a7a31942d18c3694f71d0c56e8a7a9933529c2008ff094f71b041a18b3f038e39445f48025048629ec8448f4c94f739445db8b3f068623cc0458a79173e31841fd84e514f633425dbc76918c929ee72886530686345c1c08a7b1766416c3b484eb19d92ece3b48d3894f729ec660952f135129e61a188e9125f42241c182db05c21bfca7248e998c216ea3e9c9e313f2284c51789eb14120ab4474472d85b60b8438582a70e1206f42c183a707521f4c425872d1791212e82d884b19891f4e53c8c9d0fa62eca42bd05910ae211c4978cc920b524be6498bb7125e326268bc38b19aa08642e18c9a99a3014c668811b23e134465138a132b422822668d1c10292429a663c3431142127c1c54cb9881e47aa24fc49f05c22e7c5348918994314f43f24c7198e2198c32e8d28971b3184272472b821a1574329854f0686046c1c58215190a38041538c71171a339469e8d3119721cac2ea83b109d64fa2638c77319a2328468b8df71a2131761d88d272a3d310e621877318b9307668e87691a9530469e583a6940f4b8c7fb8411258d24aeab58d969157197425f83ad18390d263a38a0685bf0d2416f88ab03c24af416c80f712552ce61898b388a3301cc037827285bf078435282df0a321c24adc451983c222ac16f85190e125472566ce2f1599281e3518711267d28160ee8b6e93e7281450383dd13e52d3e2ad942e96971e643ee829692570efc79641a392563d040d1427984f20812589c5971ded2ad638e8b128f9700743e5483787fe20da4accab512b12d0e3a28e0e958f1d345634ab58bca4062194c329169527fe17a8b4289eb13d44ff435f8d620d7a19ec33d1569201e14588068f97003c3e54837882620da55fd3e72ce91a2655f8b4e8bf739cc3448e3e8bb30eac2ec85fa968f4b2c96a840125c52c1e33795e491d71a8430747d98dfa3042313d64b198e3bec0ea829f0fb254445a5821b02320e2207cc0f90777509c56c890c85334c049888405204d091613a82730532091207cc73b18e219bc2f081dd2bba26c43ac86a126ba03e45b788eb05c20eec5a38395254607f4313836f1c2e5542313c66f254607f4a9d8c091e2e) (q (ReplayFast.packedGroup 6 0x7340ed800501f2016402988a3037a1cec1a183710e2a0b1c2b0949b1c2e29a41f6937d05ae03b40888353079a367c0e9885b19ea163c24785d1232e1ce42b892dd05c60e6c18a8b9f0fee1e5c28880d7138d0d4e1a1873b0ac2385c1f680ed29360a747f380f900b2014c38a835306ce50ba1d0c80b09b21a9a1b3c8a30e721b041d0873d10161a9c240857106ce1014434435386861cec2b08e1707da044402c805311460dc416382e30d820d4c22786a71e3e16142f587d30e7a0c545ae87f70ae21e5c4b6444f92aa12747bb844f014d0d4e2e38f9706a6222a2f5c0590eca1cb2029c73b01f219f2002c3430bd60b8408e83430bd638040028b6f00a6089438dc56117aa385a2f5c1dd0686076c0e681d50f7a526c70b81990426081c1f6937d05ae0d0c0cc8e1707da014c00281110bd6015c4bc86c1242e05bc8c845eb8686066470b83ed01da526c14e8fe700a6281400f85eb0e360fbc053471b8c9658d478b87fb232e1c6a502d36507ea3ae432547bd800a1582133c3a10c9904662548c5480a70d0c0298a051c02321415b82e1000a099c33787bd1b2a04642cc47bd967e0d0c17082a304320a7c045811b06e20b1c18c87f70f2e32145b783430ac2385c5cf89ff13921edca09802f20c205d48264267868600144fa8053140a001413381992aa1099e14f8b3f0546022c10782190cfa0dc416383190fee1e5c1a18e01190a1c2437f8b6f0ac2385c5cf89ff0ff6272432887b72826099c3de4a05800a08544fcc34313eb526c2b049e9955a1dcc54a43a187424d943eb41d39f060e5c0e983d291533f047e184011f7d200e3db802b0f7b00bc3de445b88b63f4a3fdc28906dd1fc661a8ac306d23122396cc3118a630aca398c3e8c4f1d9c3b98c4888b73f342008fce87db0b6c4ff8120867b0c64a3b890e85b30b64207840924cd0b6670d926c856700b4015800084af3d447ab84011ea503a61598731206500161a180e90e861bfc16c82db000a084c72e40d798b6035a12ac223127e0e0a002c34301d239a43a186ff05b2076c16d83ed039a1bec37e93a3038e2b74002810d0aba23cc08d8be921120e2c49f937d053a095493984dd1942113ca5d83a70d6a123c960425586e20b1c02983190fee1e5c0328371058e014c18c87f1269e1fcc410834305b24df41c582db0d822f5412b833d0d6a158c22d857104aa216c24e8817184e309432a8c2284ab0e341d383cd08da111c8cd8fd1283a3f72074c45501d205562ae872c81d3001402980e906e20b1c18c87f70f2e0192074c155021a0014360837100a60d0c163831904aa1fd43ed87f10f6a2cfc1a188f31ca2022c0868371058e0854105838b0706046c08a937d17ae0b6c9d98b9f0572071c630862711520fec04b80e9071a1fec23a9005201e30e47e647fb80661fec41987f3046201f40a58fa90a723e6a0aac34306e2014c08680050d820b1c18c87fb1066055412acc8516de0b84407811b022227220aac34302aa394456e83d3072e0f34236821507160e0c08d8e1d29320952002c55d00091cf639e880293270ba47d648d3881e10148bf47b786321fdca6c459992860e0a2b6c7b707050556026804f05c103a67b196791ec9025e7f58fa51fbe03a47b74005800a2b74086837100a60d0c1638b3f11e60c643f987f10fea1fdc4108231269e1f6c3cb809727461d0c73481c70d821bf437c86ff0df6022c5f48c8505b6046c08e9089071609ec9be815524e63e5c1d3415592da15b45ae81548adb0e3424e88d31ad216642b1856c92db504c4b6840f082642ca4b6d0b9082242c22b6c571102e0954223840d200d025e04b84558686085c1bfc11d05c1025e1a188f3167e2b740868e510e5a11543538097042a0a746428e0105c21c2c3828709056e071c8448d691eee1e242cc899308b6029a04bcb3f068623cc728808b021a0dc438a82c707160e0c08d81150f6e0dfc5eb82db2766243c2cc86d327b22e7c38587091e5a189c4c98b5d0ada25b404b49939822160a396c34311e61cb410a8e0116de0b845ea90888e5b0d0c1c5838302362f5c9d98b8c88ab11b459f834311e63944045849d00ea2d745f4802508aa113c36085b71326085414e820f190a2dbc170823f101e046c088872d2826017474c87bd8062420a396c6270e5a00d403f807d02921ef47d48fa325563e524c9c07506860dc4163838b0706046c08a8f191e6a2b3448780970c4e25b642b8fe91f463f6c0748f6c90af10048f4817d2015189e7a181751e89025e94b8f6b2cf23d5a002c10d10b62b741e6837100a60d0c1638b3f11e6189c18c808b07a61fcc3fb8025071a0e5c4108797000a025a12ad02520361a0c7ef40978c4e0d0c56e810d0e861b0437c86ff05b6046c08e811121120e2c13d823f012e11b412a8511a8261444425c413081642d2288c869081242e212ac57104aa158c22385111f1109562db884b04aa40549899020909719743318d0f0ed234ba2b8d01f1fc61a0c81440058686001410c811f0715001656e83cd10961d342c4848d15ba2cfc1e983cd0c4e0d0c479808b021a216c38a8741110e0014407857090972b7459f83d3072e0e341a188f3079a11b4425848f26a635a459293f513d2505c54f484b95ba2cfc1e98397068623cc1e68627011612843a583990046043442d87150e82) (ReplayFast.packedGroup 6 0x1ef66f487bc928f17a4779493d97de30642228bfe84c3011c13049338eda2f72498c4572595234e2218d8a919b1dd45a248a38b2e3082314c7270c512286b188c6690d30f2c3094855a06e57a49b1857c8c530f74314445788ae21520eec3a7014a0772431c1f703f60e9a170c2e11915215e83490dd0001212e25c85d09093304c05348278972258a40bc9771ebe103c705480da6aa34043484155949e0552401c0a504091fe66528c888f0712e42de465f81763834a7882a485b3115c16c865f0f051fc68fc92af06f24ada3e9c5e9175e50dc34b446188c2180a3dec75b0eb2129425180b51f2d1edeab184a28c53175431488630bf9196e32d952f19611cf630d861924bd1cb678b84408e37026404d86c88d6b00fcb20465b9982545465e42d98cbe19946544097873a025c16c46578aba30122e6ccbf0d5a330a0e3c1c70449115e22b85cd195911864a3896688ab1154230863b8aba50aa13cc22504f2088231bc69d1bc21ef434845cd875a0ec46414457875e0ec463641db98f6076a03dc45700f50b6e16d8cb68a231d1440644e78e8e4102227c44f1f5d11866028455800a156c22a445b92822f1c11144578cae196c3308d2e88ab00141f6c55f2aa10e9e11e880a86ff118484b43678e8a1b0411482150426228a1a9c9872aa10cf622b8de086331aac50d4315886e10d411142e1876a32fa16dc769193d0b5e2588698856f10049814005856e152c00242b98d0642b215bd5510a9e0012150c40524790a662b2901e84cf484c204920884af178c34d8aba83a722ec478840520d200040e9814921a507ce9aa91b31df107768d1896283a7438c20290e481e7008c1e9400581e6074c002834305c2084c15840f381e600120e9c1d30009076e6318c290982311a0eac38b10920e0a0e9c18b01e60fb20e6c4b50ba1001658d8004838f18d410d415596ba074a0a1c1431725044e4258fc8812f0ba48f488d327fa3e1a002c343000a025c1bf40e9853e0e2a04bc00504260d0c18a89f4806b00d430d861d25ad00d6929861924b9001604b946d190a0adc1a1800513f204342cc4005967e025ca3681c7190a3cb415b82b916de0014151829f2c4e03a401a82210c6e15840ed8e16806b025c5b7803528da1c6a074c9291e82362a01ac09709ce044408d820f053e2cfc151808b16de321415b962728da071c79682b90e121c2c00282c702aa043456e855d11421e241b3803501d20e9c22e8d5e81d30f347a08de0806b1cec0708371295e1a6408983cd088611742dd80e912662d343f88931006a07343db845b05d23e320e6d231049a4a3a074c39d1006272204bc1cd0686025c074949b03aa15820edc5ef050a24fc05386bf07de117432394af0dfa3f2a0ead3a3021a0952076c4e1095a3e5c04f8f5481d30774074829d040e0a8c04b81cd167e00141a187150ac22b945a18e1707da0f3407682d7022207540e38be91fae19040ed805703e61cf45ae93bb288e2cf42e841f3a4e6254c2e682991c621ad428881f302f23e9a0f9c405241205b48e841db8c821d1413386fd03b61cf45ae863b07de1a6479a943883b713843f784ad0c95075614e8207054607540e68b3f06860e6c1838a512b022f1437d81f317d2029c22e83a703a7511c34c40e9840e29a4151809703aa07340ee8b3f000a19fc1a18371058e1cec9d1810d0aba1d0c0e386fd0dfe1bec5f482db071a038484481110542074c0748319079a11b434e94af2582363c3f881db00ca095a18cc38d0cfe12741d393bb288e1a4434c8757270a15f43f8831900ca205c7fc8f8d06a63f5218cc79703b61fdc18c95c081d30d4407441d3800a15741a18b3f012e4e8c0e38be905421d0c37f82db0222422408d80230df6043439d8a69054607540e681dd06e20b1c19e83cd03a6216c34e94af258237841398d8f1c3e11544e4433d8e7a1f4c5ae944706321a643fb93850f2e25b44e442a189ba2c04a57409786860854a4d80970ac1095e80e8ff908920c643fc882683b71e443cb88090fee112418c92da81d3110c230845d0fe22d3479a82a10ece2ea44fe8c31064230fa04bc00506862cfc10a8d95041603a40e38be90bde008c0ea88f301160e0c08681550e76526c32981cd03ba046c16d8bd70e161e241b38bc5012e0f340e98de0812f0d0c1c181cd03aa2f14011810b000a17bc0ee81bd06e20b1c1d3846108ae11742da809705421d9c3964097873a0b6419e81db04ae0ba404b88571f0d212e929840924ad202e00a86928f7b0a0c11e477b8e564d2c00a85ef26c91cae349869500ea190231bc7430dfe32122f5c04d07a515c632194468a23480c0b691ce87db0d0c1f6838488b73eb47e78f7d1fa6389c7ea44558f6e00ac425960f02fa4172227ccb923e10d9e63083fa86a70ba45a442ed919a24f48b582ed24b10c561a184550e86047437f82da800b00142ae8352800b15841b3800511622b7418a42d985b2116a1b3c00506ce15744dd436786860d9c17080050ac22b743958c4286cf00141a18215293634821a9c00513750c566218c7118390bc631b87d680a7318444184e4800b0014029834306fe1cec1a1821313e9014e002834300a62dbc70082f12091076e60d8f7f02ea3e62029c1dd00a503e60cc890c80a7001439d8ae500a5035e14787db0b521deca1a405383aa)))) (q (q (ReplayFast.packedGroup 6 0x53a46c782d689cf061433094690326165c1a3871f0a962b9426d86e109ce190452e878313e12b960c2866115bb064c569c347159d1b8609980eb02c906160c286e0959f4fc41c24acd87ea35c425a94e89587165c24c95ac95832b04896817d23852b060ba817922d52ae637c952494bb52bca00823b004d1c7e07880848dc31cecaa88ad92a361b8444b892327791b863b2873f0e3e1b8452e4a21853e0ac24ccc2eb14420aba07cc61101f24efa35dc73b08aa2602330c455069219822f6c33b1fce17b479a86bb0705139e34e833b0332139c1c286f513312ad6976862524c5198655c8ab50cc21d943b78d249577070c84e4ab9956a19945a74ab588aa1cecaa8855307491b860e186e090f30aac43c4a9fac5e560a1a7cc07069d27be1da850a86230c441878b3886232b4c1888ab888cf509c233890c91cb07fc55a446783ba156c58584670aa623944f78ad9153d27be56c851513dd2a7e0ee83cd0eca1db463f93bd147a235454f4ab580da5a82559cbbd07f12a7e0e18079210527be56c969f1c9627ba0cdc19b12212396233946d2a35119e0ee88e50aa6119a4f1c06d153d119e22a846703ba2acc23386b5061e2b643b68b5f16aa278c52c83b501c6070cab688e695671db484846b588aa546a233c1dd08ce1ad43b68ab28d6b07742338ad90eda1d946608c8d147a2abc1da86b488cf1154233876d1d522bb475e8ae8956732ac5278a26953f02d42704a7988aa0e9212bc77704ad14de0078536914f1a6c45345ef8a2e2ad219ec5ef067929a69fa8aea948357247a747ab88aa341a197c7ab065d28c63a3903493e351a476349e78cc637da30ac6151c6126665678c508a6f007429b48a7814a30ea1afc72106bd2156a3485911fda029a3f6c19907351ad607192768d0b0ed4301461580e201d42bf451b807e05821b5c4ef01410c1e052836a83bb0774a1342b1868e0ac2182c55b121907760ee890c84cb1abc51c41dd8ab6014639d80512aa104262ca903c80a3154c02840f9a07e0c1a028c305053e0c140ee826500a21cd433781ff160e03e480040518e7601440ee830504ca0a8c14e9551032651a41cd80a70c22146c2d894e9094e12a42d98109277d146e0c9839b0a3518460c98591068e40ea28dc7190e761d943b69065137655547eb8c7f1a8a33b45f283ad1481034e06989f080a31cec028955081f31cd433781ff2b7e0a7495183f30d8d014607c8050874b1d9439d868481f307741328735060a066433795bf053a3c5c518405194460c1414f890d04ca0c1435a81990c2a077407c88a70b0a0144106820f0c221fb49b183a480a3077407c8455114e161418286b504ca146c0288bbd0222294442a451b8432045c28d8610914f1cec3b68765137655547eb8c7f1a16229cacd4051860a03e435a8265033218542a585150e221cec09080511c8a041417a82fd13321d2c322876d0eca3f5c0e98a3c9333184ca4e8ece8c2b0e143ac86130c2a083c0cb46b5921a066422a854b27020c1407c851502761ad23f6c22117b6048235ac85b16ee1d943b68d4519da5a144f38c648d0b1db4a8c9555149e28f207cc26501f20e6a2b6c74f0ad90c1613283050c4319bc935430594460c122f3c11d0d690dfe1b09618860b24344df8304860f064c2c88c171f790c16342837f03ba099438886130e121bec2f38305060e0d1413695112c320c0a183c71104ca07741bf86130df60c14183854b0e761db43b2906513764ef463f8a3d17ca342c7e38cec860f09941bf86150e22077430987090df60c142f287070b0a0e9442a8e45060e08444f74305860a1fb21bfc9bf0c421a8c1bf46218c421a163ac949a8c431cec22a826503ba152c534871127021fb43b2814110b626645bb819913de010cb1f96850eda08442cf88bb137631fc6768d4517ca342c31286210d0929a622a8b7704ca1c44273833b14d2010c4f7c19913dd29a69c095d9079e3d041cc909693df086cb3481209207218c10d41dd921a154c0ee47fb80d2029a0eec69b0e8a1c44836892903ba0a7c1bfc34504ea2acc1c541dd8d361d14388906d0bc624a43bb8265134e3aac9c087ed2bb2218c0ee83a706fe0a74021821a8fdb419cb21957684cb1154132834986920c3ca8d426584ca0d263b6890284cb1cecaa889ef0b221c4413286a306921fb4a13961d26da419c09387fb04530a7c11447ed84ca4eb44f74349869209962a989ef153e509c0c9896d0e3e1cfc44b88250f861644132876d284e0d1c39d90810eca26ec63f8a791a1509964b684550e3e1cfc54f89ef284e0d1c0c98a6904ca164444b876d0ffe1fb43ff87e3290a03840b28123289e3cf47598d4b04562aba54fc69b13de1c443a2906d284d2a5668589c319810d264f7834d0691099604081930b220d1c09b96910f6609944df4a79abb628849d34a6983260d1c388906d09ce1c04b0e8613024e2b1c9e49460949f038c82995390e7d27be486855b144611543b687651982323451e8b95164231941d689ee94471cec58c4a1b8b364ed2503cc49097e31f20c2c76f0eda06141878b02840311642fb85890402258c25c8eca940b2b04a09437fa70257641e784ff06fd27f622c85f712c61c6c4fcc4ad186527d66598c9307ba30b24bbc63326923be24b6c65329be01624b3cc6d00f229f24aac7451c55) (q (ReplayFast.packedGroup 6 0x27c04a807500de007c00d800b003a0154398855d129652842a785571312267449a91b512d60f4c4d084e509860f7424e8cf712910b2622a82c890e30d4409347f38e22058a23cc345070211e20f1c1d1004e078c4ac47198ece281a23cc9af14910b2623c855d05921af656c942a88f355444a582c900aa1edc2ae8ad906270c4c7ff88d687fb07fc3284313862634da1b3c4b10ba10b26164942708f10b261fe854b0fe60ff40cc839b08f20fc406c82c9137e0d6c0c7829d06ce077407c81df039e13fc42a43679f3e0a741a387110d42058c26c933706ce53a430784b1041e086409542c987fa11e43f982c903ba06f40cc839b0aa61cec832876516490b261fe87f301b21af423c855303320e6c38c873b20ca1d943b69555164226ec51e8d4519da13aca9082c91d191fce02a8b0b08f1074e7eb81d301c91f56045800d008e25621d3c5e3074e24a223cc4790faa252ca1547d580aa11e4607855d07f911e61fe854b08f11e563ea8c8a88f311e42ad83fc88f30ff41b882e30aba066418b839b0fe62084438871101b2154c23c87950bbb1d1434d906c88f315742a980d903320e6c47388ab18c62ab46758b1f1476353c6a18c8b197e2f8c39183dd075a579c155939d26c220ec2d385db0bba20a4226847891571d9c6338cef1a8e330c64788a11155239e2ae819907361af43cac97911ce25e46a78c67164633bc6a38cc317ce353445094cb0cba13ac15585db0f29239e6658767155a33ac58f8d431a9232fc5f185db045613ac15590f70f4d1af6350858f0bc60fa44fe86bc90e30ff42ae805519210c4e58683131819218e2f1880a8ddb218c528462190e21bb21fec8e72aa1036633785e12b7e07fcb1a84b71f3e07fc2f087350e2219bcadf8ad701b258d425b86210e6e0e54573860d1d720ff20b1c59702c50e9eaec83a686030c041c247fb94561fec5884301822a0c021e5c3bf07963caa473c055129608da426c6af1a691fee0718cae8f6f015411b47ad9e821282396c7b709b919568a1923a8c772f9c3b38be28c531da454840e9868a03a21a0c09b08a627e481c42bb85760d8419d834086ff09c413a81ab06fd13463ac838a890f0e04b1b8f9e87d31a7404d845309a230ca0d7c745057a07dc0d7945d18150d5e42e88e686a70ec46cb405580aa01bc00d800b003a01c422a8acd0bea0fa41a9855d28d22b640cc88b52d1607948b383c484071574146405586a6152c5668b1b06a60fa402a8ad90aba156c5668455040617d402b95191fae19540e18b0318ba5622101c5f500ae330c65a8cbf185e1abc31440558a961cd40ff82bf0bea0d5c0cc839b0aba555402a86530406121c04d863b09a2163c2e884b9206118ee329819915b211542fa83cd08ae0e8409d863b0122215ca67902f01f5121e7cf9633014d01562ae85f503fe0d5c39a81990e5a01545d08487109a1c7e82d89ba8d7b163c0cc8f9f0b7a3f942e8836509b1121e34e86bd128e16f457986be80ab06641cd81ff0e6a0afc1ab871f02762b6422a8747102601541fa8f9f0f5a526c7f28d3f090e1d641b2891f15ca1b1c63a8ee68e3f06644df835b068e1c7c14e8f9f16f2136435e94e9232e2c72396c73503fe0afc2fa83570aba06641cd8ad908aa115c1d0813b0e5a1eb402a8ba10d7a54647eb89bb2b425ac4ac746bd8bd21af43288947096a12a463440558b0a16bcab880548f5b3e7c7f2821b06ca1fea396c5f508ae0f340de94cf2af2215c7eb8c5d14290e8656c818f074203e2314ccb515de29f43148c948cab29d45428df7154518ee5b889fa88972c7c32a8b1687d318ec1a9c353125d0d5e03684550e6a0fa41ab88e50ce60a8c14e8f9f0f5a0fac5b6844b2cba1cb2581cc6719de351c32c8c5c925f24bc2a7955093b70d1c0c5871e925f2d0c57f89db0ee624bc4f3c7671a35276e57f8c0513ce2d0c59a836108aa276c68c8cd3160631145e785d509d61c9c1d8949693b72bfc5a195512746194c4ed8a7a95ff2c6ca894aeb8ed233024f3cb1b08aa2d0ca8985612746194c58a8aeb15fe24be49789e70ece335a575ca9319a62c0c5758c44962b1dcc58a89db976e0ec44ed4b159542337c62b8aeb162918a60e1862896870434aa849db8ee61da44ed4b3f808e06c24edc5d518ca276c6764aff98822bfc6678a8f15d7070c62e4a1b89d6286a55ecb5d157a128a3f2d2372472102445447ad8bd22baa0edc1db1a461f9463141eb9dea17dc0f586750f5922864508d4686af19cc1ab4b3d8d3a3bd422c8640967307fcac04acd88aa2b32592c76d1643555451e8ced21362f92576c04b03c92bae39a81ff0ce61afc3244ae988a640e2566c3bb07e2288c486855b0a961d9439d9519277a1cec0e1876d2aaa3f5c62e8cec87430d1ca4d829d1fce029c2a5859106b61d1c7f685af0dea1bf438384fd29d227c456684d1094e0e842f38699173a2f140d58e7f04412b962ad84d92b2e4d6a52ec3d90a450fa639a81ff057e0fa40eb88e4904f002c00f83d315c11e0e02183d2810b0f4c2f580848dc3139ca1346658ab61852320c8270d21185660484e788aa061216bc58b292a18520c2c1850cca2d3c48641858cc20b5c831818485af19840c28591068e139c2f3854b0ab60d6c4df827b28d2062c7f382330c2203ac0788f9f1d2a2b3c26d80ed0c82) (ReplayFast.packedGroup 6 0x1943c98231039a50640e3805b053e0c741aa83678036189c2a681d286ab47b483884b500de3e7a18ec0650f221ed402d818b053e0e4ca7b8e9d0f5e145c0e9801b23b6083c8fa41d3821636a40068bec839b062c03287910f6a47c400d83591f3e12d425c9207242a0e4c61c87af23c6083c90941c78316016c090819b028a0a8c22a80650f221e4c3cc87b5046221b4a3781cd03a601c40a98f9f1b1e071c25a831d23de483483c92050036189c6f991ff086a483c30c86cf0cd60614334431d863a00aca0c807d240e1adc313839324021ebc21a9212863b41dc1c994f70f5e41bc107907c83a7074c1a3818b02ce162c2c886270a9a16da0e9c1cd28de01943cd88330316016c09080f103360a7c151806f011e3e7c6c7846d096a074ca4c920c83a70a7c02d818b024203c4151808f08da01943cd88330f2220243da829d03a60d5418e89c686ab05d48ce431d88da0e4c9f284490cfe1aac34189a1098e47942ad824083a744f489d9141098e0e4c9f286ab08910736a3780650f2608c43c888090f6a062c02d812101e2066c2cd8145053e0a8c0b7816d03a644c4896801b06b23e7c6c784b5138e0734897808f27ca3a7423686230f16244a0e9c065028a05bca37879304621e443da818b00b604840cd82a300e2054c7cf8d8f096a07348c2918920ae45f43138df329ee45dc8a88435040e461c8a38619103d07360e6905f20aa0e4ca7b87af209e083c82e41cd805601f445b8471231e45fc31383930f5e10d48c641c7a42241fc0158a192429066e03a84b11f3d065e5c9818516fd043e2b185b6820b043c708810f0a3503e608b916c81cb01c404f8e8709c502f67cf8848808f065c1b2845513f2157456c8199008e0074005807528d21ddc0f280bd01ca40e434e8467120903963bb809f012a01d4037801f001601cc00d934b1b82239434e83d109c2119c4b7894e817b027c03a807309a2370481c404783322b640cb836513f2011c05e84d128ce40e407285d10972363c0348dc10d9250dc0e340e5a07212b405380690e361f4c0e340bd808e15740cb836508aa27e400d8f9f0aa602f403584a909b2134c77c83a101ca1cd42f483fc81cb0f3402b867d074a24c205ec1970aa63e7c151804703322b642ae836508aa27e400d80bd20721afc25c831d13e2156c2c7858501224fcc07c80570d8e19f407291c5029242aa07cc8a7074d02f60cb85531f3e0a8c023819915b2157422a89f900361d5c34d869d0ba2121c2ad84b501f20f3404893f312de212c08b8111073a24645b58c28808f06640cb8365008e1d5c3ac84d11fce0d9c7cf40478332065c1b2819b28ce34fc22982f505fa0be40828107039a174408b84b10b7a15cc10d80a712aa011c05e41cd88a6041c0cb82fd0336156c0cc94671a7e1d1417a81cd22b2041417c82b113f2391422a8ad90aba0d9400d84a709b2534c4f1966308c6086c329835509e61cdca6788fd074a074a229c1970336156c0cc946705622b641b2845513f2114c25384d91f2e01a4090855312a64d8c5de84630afa1c1c99786ec88a717442a584b10b7a029c22c8069017a5a7c090419b83322b642ae819706ca11544fc82a31f3e3e5c2a9845f095e12c4229845d096653a49f9854b0ab60244483819b1096178cadf8d75042a0e9a425c01b079a212c22b88b987e20e92425c01b23d605bc8b1419b80361d1417e810502222cec28089191b32178c072c057074a03920cbc9f903362cd40a781991fca1d643ad829d032e3e7c18e903906cf3e5c1b3431d80d6212a0cbc455003601c400e8073001601bc03a80130eee1a5c0f28197041e0c7452b88b893f30cec1b0814f057655424e2cae70355189e7eb89a10aba189a4d7c22b13474ea417549a19fae31942ae8fd8933b19dc3a1498985522d6a4c1c5e10cde23ac0ee496b88120ace159805e92bf185c0f64241810209024a4c06f00ea12824a3cff5126b3fe42b28f9c8d13006c34447b78f6e100c2088fb2835706ac22a81e48403162434e820113f9229e6c588a7286d24be5ae927310b6126a48fc1c3123d1b2e38886ca923f115456248e78c66511a46dc46f28990cae19582c4903f1b3c58287910f32207c4368e350cd619fc02c48d78802131a45ac4b525664dacade47a986564ffa227c1a1089e185c6ad444f885a4f2c9aa91f323de113c42d853102fa44da227d1f100b647ac227965508de1ea43c885a111572024a6048638a9a4f323ebc47f271507363eb902d03991ede8fe840b1f6103ce00680f28d971a8499846c78cfa015c8fa41ef83de5ae43e0449d895a1b221e1c3c303b90cdeb128cf085ff1a6c43142c9853e07646e4428d8fde1942101d68701c90276010800d03c901564ef8a4517ba1d9c5f0401b88aa006c02a82030591015600d82c90f6e252c146401b813a152c02a801b03fe1cd433792a30592027404f801f0ab60fd202ac2c90036043402a94791345027617f801b05921ddcadf809f013a1b1a17fc01b021a0bfa00dc2c911ae1ddc4559469033212742a9949d0036002c07d809f013a1b2c037807111b627144af8983066e22d246bc8ab15b20b2424e801f0036002c00e8055133a0794463855b126a46d433e88d707ba152c4b548d7802601bc039929d216e093491f48ab893a554217fc2c900aa0bfc4d1449d8592))) (q (ReplayFast.packedGroup 6 0x27940718b6081eb006c1888af916ce0c345fd40e58aee52a2036c44b161d015628783d280a3006c8488d368073062c151829d00da0ffc072805500720854107821900a2326c8ea8faf089e476a028c18b00360d6418e80390432083c10a8055053e0d9c0288fb323be475c89d82e91c0d014601c821903160a7c1a3838500360d9c09080f500da0ffc14e82a301ca0d6418e82df1166015440b819b041e08540a280f9081244f490a91d923c60ba4028802f0c4a11b42cb81ef110a41ea07cc0390432062c14f8347070a006c1b3812101ea0d6403683ff053a0a8c072831d05be22cc02a88170336083c0958215028a3eec7d58fad00a20684a2f846d0b2e1f041be823109322a9c7a3403980720a74151818b00da0ffc072805502120c74082834701f204cc20584071f6d04ce90384131f6500e614e82a3031601b41ff80e500aa042418e810504ce3ee408b8039227e05ec8fd41098316004c1ac801b23e90416151835480ab0154082810909723e7a084c18b00aa0d1c07cc38500730a7403682a303160ffc0728067043203e40828213053e066c5f98109041a058c0c3813312b24f041a3811d26f6165c08b81350a120cb43fe8057038e1d7478d8dd91e5238247378e931d6a3cfc1c98625018200e449b41c787fe015c3a884990d3a2c4c0e38b0b12f1071e98a82b7264104d69e082a3053a4efc2ba88550b6631849d185611586193a099c347023a062c14e829f033601b41ff80670432084c07c8bf302120a8c0728163030e4dec0998135038e1264350838518c21ff400d8057168d071e1a3829d053e066c03683ff00ce086410980f917e60a8c0c5820d02c6061c09981c707090736b538dad05b9071e2cb834715720afc5ea4187823a062c1a385e7007e1d5c3a687530b2a16442b7963f070a1ea40c38021004604cc06e90390be61c3429585b6830f0d2c67e832d0d29058e0c58347023a0962084cf9f020b04744ae40f980da0ffc1068219053a0a8c0c58347053e12d4a3783a102090156151818b28de0b7c02a831d28d20c9a02ac29d0546062c03683ff01ca071c1398215073a066c14f80f900aa5184084805080ab071c036829d0546062c1ff80e504e6083c08988b328de058c1b082e3073a085453b835103360d1c14f84550b2e14441be962b09324dec0b381110246267c703897100a9058e0e3806d053a0a8c0c583ff01ca09cc1078113042a29dc1ce946f03360d1c0a2829f08aa0dc41ac83671b1e048407c88b301d603d4028859702c60df44a68499004a059c19588870e8214ac39c85610c2e16fc0c387b902de594c7c04051879a19dc3048eab00a23be44bc41c7853e006c1b3946f00360d641518d8f053a062c03683ff01ca0dc4090816f028a071c7c88f8b1f0e101c7c78215041e3dec7be81a128be1f043e289c904621ee40a981871e8612f455341c7828a073420481c7005e3a64a3a879302da12f4118912f00fa054c82a41cda31e45fc205918d042a083c8a491531d3206846ee945e838f10242099145042a460a07cd2e51ffa102496b40e5895603941ad8c5480db062c1a382a3053a01b41c280e58f7e51a4072406d8336062c15181c701f2073400d862706b201b418e8fb71f6a3ecc1c983551f76074c7dc8215041e3eac4408fac83a71b3c9ef8619131a2054273886d0cd5073607c81c703163ebc8f8806d043226848fa86cf074a47da07cc1c70316074c07c81cd1fe612d418e807100de51a4b41858b0b71073607c81d3031601b44d081cd074b51bc1d0d4c90f3d0736036820d0432062c1a3829f05460a740e684b5020b1ae47cf8c3d00e20d640828b38839b4b4496a86cf25ad03e60e981cd038e0a8c1c98355074e4f941d0881527c20e940b8816f01f23fba1d3c3d9074e08641068213006a48cc92d888125d10e9e7fe86190c4a3fec1078fc887430a8c0e6835503a6071c14f93e5102a4f841d083a502de03e41b38f8081f301b410c89a101f2045c8b743a59fee08341099257249648ba1d0c2e302de07c41d0806d043208344d0925d24ae03e636780f887433e0417c8fc886ab062ca3782df9b1e01bc3cf41d38546006c1ac82df074207341aa83930c4e01b400d81c70316051414f816f0a9a074c09089c91f22054c7a18471074a50b44bf93df1efa083c7c743a58f4220bc6bc8f85098e10d41fb43a18c4e071c2a6806d00360a7c0e9816f1f150d56313806d00360d640e3829f1f3e0d541b3c52d03a50d5625a94aa863b12d47cf41cd839a153431341cd839a071c0cd862700da05bc7c442df9b1e51ba0e6c1c703360a7c0e6801b0c4e01b40e941cd822e3fd20e3c19b053e0a8c14e805b038e07340b8816d063a0b7c8df92b900e2373c6c784b525be14b496794f703a60be492a42df863a066c03287970f720dc40a281cd030e16fc0b681710f2220249a787b5038e0a7c14e835507264f9474e86170a2e16dc9bb85631226113433f824105be13041f689a086ab16fc02d852d03a60b8c4fc85bb096a4adc8de8edb05f20bf42ba8abf24a64f6c945431d838e016c14f8366839b062c0cd81c700b60a7c0e6836723dd07360c580650f2608c43c887b5038e016c0a281cd28320c741aa84b91f3e01bc1ac801b20e10d560c5829f20fe47dc037801b1f3e074c25a85171d3a482a18ec1450316) (q (ReplayFast.packedGroup 6 0x476c0ba91a703121e22054d24f0a5a05ec8a64037816e099c92b824524a602a484580ab016602c492491db0292494423a803704fe10fc92d86db11ae20bc416942d104208c45bd80cf0a2e158ca66427f84ce495c059924903de09fc92e86d5134109fe133925708ea07bc13f8e55299a16fc28b84c5269a2dea13fc26724ae11d40f7856304fe469c2bb92551896145c178427f816205b48ed4149815602c48ed80a92116099c92b80b7073a02ac21b80b3249202a4845826724ae091492981ef04fe486487487a5106614e4263925d0db6052492d427f815602a484580b703de39ec73e827f05e302c48ed826724ae07bc33a85bf098a20b411894b5023a43ba13fc437008614ac292870d0c0e367c2a18fd6815702a48458fc90156099c92b81ef15f6528c3cd40ab81523f2484581ef064e02dc054908b04ce495c23a9251012a026c04c80ab23b63c4c92481ef105e09fc2608315134109fe23680a92116099c92b847524a202dc2389255253633cc0f780991cf639f44ca8c5924b64974346827f0c5a1a2c00a40aba1163f24133925703de0d5441780ab24a20bc4262839d82da11b42388367a34e59fc92a42f184ce171492b40cfa96a01f448980ce815711d4a4c40a983de02a47e4806504ce495c05b80ab23b60d840f7809b0f221e6c41982f11b250d86296831c85e31ed405b8245015202ac178925123b602b49248fc904ce495c9298e7b1cfa1b5436d925d24b610d40b8924f1b36185c3168f270a1e4d0c92a42f18156476c056924901523f24133925724a607bc0188e6500be185c3c8879b10660bc436a925d1b360d660b8924e85e3099c92b87b516f6145c05591db03de23b426592550b7e38cc15b4245816e026c73d8e7d048a0bc484580a9015a088a178c0b729d614a4178924901663f241ac925104ce495c23a80b703de13142df867485e302dca75925104ce495c23a8e7d1cf6026c122925b03de1b6c4d0842f06ce3f22122c529085a0bc49dd40b784ce495c04d80991cf639f492c82450b86476c0588e91016e3f2484592490656494c1b08367085a0e7447383fb0fb218ba1cec42d0a5e149c43f436783de099c92b925b15f61b6ca044361848a0cac92980990136099c92b92590b86476c748908b1cf639f4236847108ea495492895651cf2245c4e5432b8132026c133925724b2170c8ed8e91211602c47e4802b016e49240f783610982598492b847524a24924123824f04964864920804f06550d861b092550132026c13392570b86476c748908b01623f2405b924906ce091c127824b243249045298eaf24ba19fc36a87850b4a355c41843678132026c13392570b86476c748908b01623f240f7947086c3099c92b85c323b602dc924809901363a4484580b11f9207bc1c9847106c235043d0879d285a202474e859d088d0d86133925708e207bc04c8247049e092c90c92411d5e19fc2248273864e208a122d2590622422c0b991db016208be117824524a908be0588fc9005609cc133925703de491405b924901623f24133925703de026c236847504fe4944920839708ca19fc11783270f9d08be125822f27da067c90c8f8302f205f48d380d5229909fe236847511920e5c9284273a4ba09cc92480b704fd0d66417835583de0c9a139c26724ae07bc62c8173105e476c2d480b104e50c461889258865733fc0d543278b522bea188c0ab04fd09167e4802b04ce495c0f78b36819f43bc067925483df099c92b831103de496c209840d1f924944058824485bf08a48ed41ef86220ffc133809b05be239c319852903de0c9c92c42df8622026c92e832b24b20b7c9288e79066b14c4196c17d22990b7e195925904ce495c2078fc9016602a405892492116476c36a847505be170c435432b84ce495c18894eb24a2103c194cfc905ef047c17b431d82de4532188c267022602c417bd1db04b305bc19441498166492413392570162476c054908b02921e740b8924f10121dfc02182f7064e496412c92550726112433f919684b302cc92480b123b605c49278e7b1cfa0e5c18e924106220962194c11722990c9e058827e863b1a3c19489850c5a46b2188c77f01364fb40b681730cfe469c92c857727890bde1339257013611b42389255072e232423283d1248219fc30593ed2431052602182df08da11c492a839702920f3c28990ee85bf43a412cc2172431052612c93590c164862067c1450292469c067891a85bb05cc0b7925915364532164c11122990ade0b691a684ff05cc8ed427395f63f22133c2670172476c0b992590b8e19d2133c0b923b605cc0b792590a5a453212cc3d1129a11b4a5a90ee848b476ca75822982e649620f7cfc924ae044c2078dfb24a1078e6ed8dd90eb9056622c869d0bee2cf432089630dea15fc25681590a21074e19a82ee82d305a4113827e838f13fcb0180268337388458f410383361a8c38187450df21c0438287470e9e06440ec969d0d8204cc0e38127020609d410c966f02ee242a0e3c2291499066e388808903362b1c064419b8b2e0d3438885110336071c0448597069a1a8c0ec86770a3207440f1824501d655820e3c2c90f61066e1df85e505ed061e38885dc82c7089c469856a826b351c3b38d4282671c44309874b0e1904ae36082871656202a084c60b0799041600d8ab681f3) (ReplayFast.packedGroup 6 0xd84068413187fe005c92a80b724a60e4c0c490ef006e10dc21a8fc924b600b402f80130f221ed41f180351b1e0d62068c0b724a64944068843b08723f2492d8e6505ba00d2068d251002e495405b925701a210fc7e496550f222024096c10f29810346928801724aa495c237925324b6034446b882f105a50b441089ad298200d42b195f081a3004c01b86db0d9e4924804925c816f005c92a803729d614a4928801924ae03442178fc904ce59542df8791101202dc15b40d1806e062400c852929d612d41fa839f01a216340c840d1a796043429484b5031253ac2b085870b69006625a85c71801005e00b91db003212c41144019802e476c00c83610032005c8ed816d0272469a00cc2df002f00dc00c908b002e129c2418244819f158c9e24017802e495a054c0cf02f6493a00bc0a9002e05f492c85c91c66052200bc01724a203443c896550569034628b801724a21ed45bd80d124a5006608f801900ee03447e48517002e49440c4925312f60acc3c887b51b61034629482c28033005c08f801907fe2d744bd40198312005c8778019234e052c08f8fc924a200ec6f7846d04ad01360be9258802f06248778017211601340688033029a052c8ed91a7003304548a6817d00324962068c4a7086204c200bc3970912012411c80170aaa0f5200bc239086a012401b8489011a51840e8801701a246ac2c5822e81a308f411c843507fe10c492b81db01a204b40d6887b24b6012401b8489011a12c42599259292a497401a864b189a1b3c1f3867f0d6508be01b848928c201240468397045e119211ec049006e12240469461072e39f42c8906b2d3108e6024803709120234a3083971cfa0f3c6ef8a6e83b7012401b848928c20e5c21b811f079e29bc8ed85530aae076411e81dd03b6495a117c34d1cf6553a0f7d1db0b9e54da019d257031243bc01982f71f9207bc92a8899283107be17b8fc90472495c026812d022607bc8ed822f24b205f4054422f831201dc026812d24a625ac03a85c91c6608ba0f7d25703de08e2164c4bd0982268211cd25724a237cc194422f845e469a096c42116b9039658d856081a301d401b848928c238e402480d108424d54b5293492aca1a7c16b823912c903465398049091200dc71c9461072e145c0c490ef07fe10dc21884350a823f2492b925b07aa00b40e8805f035a005c3c8882f0f6a0394068914d0a5a5252026c3970a2e01d401b812d07fe108421b8431086a494c7e4925724b62bec0d68791105e1ed41f2803501ca12cc8a6852d009a4962096c12d2d4a0b0e29882c1865a4962096c12d24ae129c098c47d047a04c48ed412d86520b04161812d23b50b0e0c490ef029a07ba096c39705820624877803300be1e6c41980e501510136096804c81cb01d401b817502f605f48d3924f24b210ac0728d8f04f611b492e853924910b0625d82f7022509be298914c845f1e4c118822e84af062487791a702963f2401b92511be6495c25382458b9e138a117c18921de052c01b817902ee496492784b11e323c2c117423d894e00dc11e84e2838f52d48454191a4ae00dc122839504ae010c21283d3079e216c5ae95b5032219bc77c88b50d42163c4a4925d1866496cad3855d00b249640e386cf093d095e2df9257031243bc7e4802d04ae496c209921b04dd095e92b8245072a10845ae925504fe3f240c490ef005a16fc12b84c9061220ba12bc2451712495c1ca842116ba495413f95b524ba216c1fa84b5014a00dc36a924905820b0c1e6825703ba19b43fc42c38b1e2af435285d103320a92160c39500923d8213fc46d08e20f3c024908a84df004c01b84cb132a1b3c924826f24b9091692885bf24ae09fc12282b5823e3f22122c037081e5954133879b24aa20cc03a8b5d28aa5134265842d08da496c122956484ff49442df925723b609647e4826724aa156c5ae4267acaa379446d42458d9e1afc92e41ef83de08a211ec5c7045108be9208a71249107be0158afb0f2608c403e941902da11b41b340b7896a38cc92a80b70b6906b64498fc88313046c8ed816f059105260ba91a681a3494c74e83e524aa18f401a40cf9e16088a058c8e100f902a608a914c809b05fc927403781520134195925324b200dc0bc817d02fe469c8a6924f05ea4f42054c0cf23b602c4054908b009a08bc92c40cf809a08a2054c311009b00dc054804d0156476a05bc563298102ae0b8816f249e27fc8a6404d816e494404a809b01323c4c9248e91211602c47e480370dfe1c2c0f7826724ae39ec73e8afb0f221dfc055846d08e249541cb80e52bd2469c33f80cf15b6052c87780d1009a009c54481b724324fb492040cf806e026404a8247049e092c90c9241035a013c160823c815707bc57d8793046200ac01b86ff0e16026404a8e7b1cfa51c4874807d048e092c0559219028a49048d381ad009e1eac11e814b05820f0415a8bbd21dd02de04a809b01323c4c9248e91211602c47e480370dfe1c2c0f7826724ae39ec73e8475016e469c6f994710296091c12790ef243203440258a890f560e342fa83b6816f026404d8e912116099c92b8475012a3c4c92480b11f9202a40558edf0f3a20242e482c31c66158c05b40ab806e1c2437f870b013239ec123824b015502dea60925481570cbc92040a9806e02a4296914d06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2684b3884eb06a60d541578801100a20e442795e719164ce4aa0816686ab0d44a37435380ee12ec24a95ff1915039e65f80e706b503be09b80ee81cf152c67584eb29d251a40738be306c613642698c8b1342579c41a8847137e02ec8318f970c2253d409181679a12127c2b440e781ce54342ad800481cf039c18d8adc81df16440b3857f0ab659c2073d4e9032616444de801b01de14fc65f8b571a1258249b384a7024618c41a88f9f01cd03be00d82eb0fd220f43f08db9108e0d4c1ad81930aa233aca7483470b2226f41a88365055e35fc26c8123044e322c0b281670f66263c07780af01da342424f94631a910d4e675936f197d0d0e51d8a370d5a28fa19fc0892c710ce607080b6866f016439f4335a57247bc1bb92a683131cec22a876f03110cbe0528ae8865b220c1c4432b86ca029a194cbc7066d0a863f288a9081e0a82193c69f0e8a3892055c77701550b361669546863b4a9495b837723d90c46aa485ef19dd0c2654284e715010bf68ee906f08e64782046c08b011a301c3d142f78ee61c6217ac7731a290bc6a4482d085bf123c26e42dd87f20fec012880285b31da451980e3196d0b0e3b48cd285830a7c54c42b7809e1eaa15ac7c31e724e0c50742b3826a006c273868884ff29542738a5a84e7277c02c947e84df0094a57894084b3006c53b42578ee600ea122c2a91c6d052e3db814a80ab0e6402a423d8b1e0fa211cc01b0dc908be00d89808453006c35d42018686526a0f9c0210a6d07be2fa846083d7006c4c841db87fe0b620ecc01b2121074619f82150a69071e527803a835b0a7c4e081d925fd064600d862a8313006c273862a830b1dcc0b4cbd102d22ff45cd41698a9e2eec2af8557030a2e9401d87410ce205a45e5883b10ba19dc5e48353179d06165dd85570076157c0028ac9174a4e8c458874316522f2c37e86fb030a20d4a8f95e727062f2419c8baa830b2f4c5dd803b09d62e9442095852bfa17542ed8bc117922f340f5969d29be1a6c6ba88a682d3157c5d2803b2a3e26745e4415f82be27dc512415f8cb21974513415d9b1a056678d84051e19054601580312165052e9049203080a3ee20a4c159040104f64b380792d7504e6a13893d152e1b9422289df061a2e3a098c021128103e607c8ac4825b48ac9184035806a0572089c71110cd043e39184eb2bf1039622a951881ab15e45cc40d18e22151a063c73b003606144d240c58036269205bc597069a02240b48e7281570074039800b00ea079434f86968153009400881e480db2c240364061a7da00bc030404d972a2e2c3558b9080775b2c65340378b8623d2019d279264218949864019a4f61874987401780320bdc7e4803b0156476c00b9255084e108492b92512caa099c3c888092982158c5e185a124b10066019925900320cd401d4033803214a401d40198032495c01980ab03dd006600b92550032494417b8fc9081e595413387910f2616fc404812d29820da492c40338032494417b8fc90076005c92a84a9096a495c92c840f2caa099c93787910b3a22aa00cc03b072a006428b83f50156476c08a803b096a0b0200cc03b003253ac1614019806600ec00c885b0ce20392019c037007602a402680370032005c0c490ef1c5a14fc05b908b26be00cc3048145029603cc09e91a6816f14fc026858f007602ac8ed8e7b1cfa012424c888f02be02ac8ed8e7d2b26301c1c3404d809a00dc01d80190846497405b83950a7e15241f98b89079a07cc0ee8978816f00ec054c5530321013601b925700760064211925d072a005c92a83f51bf638b429f854904fe2e241e681dd12ee1fe464540378076031405b914c803300ec01b80a924ae031c8a680190099031e05b803a8153496c17b8fc90076104c937826f05ee496c009803b0156476c0be9259096a02a201dc0ab23b6045417b9253002e49540c490ef1f9200b401d8733229a0ffc08980c5818a013201dc03b1f92031c8a692530156476c28b851d24b203441ff8ba70225034605591db0b920624877802d002e4954929839301a2495c02f87910f361ed4404883327ca244c22480d5098d034692980ab23b6005c92a846b01a2158c248891304e6422a01dc18921de3f2401680c7229a005c92a92530156476c928897b02fa00ec92c85170b92043c92b846b0ac6244c6818822821f005c92a96550f221e6c732880910662b8ca6088ed01ab1aac2b195f124b9034605591db0b9200dc25584e2818f453405591db006e11b4063925702fa496425585cb09c500ee01d8e4d1b61031e236801724aa02ac8ed847108de422c928804902a20522055c173015502de298966a8157496405b80ab018e096408940c7a4b20344062c037127102ae92c80d1031243bc01b810f04b23f24016805f0f2608c405584ab0b8e137c2368491038d02ae18e9259021e04c4845804900de03441b0926f016e494c00b92550726062487782591f9200b402f87910f6a0f8c39380371cf639f40b680ab02e2469c92780d5279a363c17e925d110e187c013819f0ef20314063884509e104c60c490ef029a00ca087c01724aa02dc929839301a20d849288139021e1e4ca2181308273494400b92550b7e171c92b8267026309647e4410f9042005c92a8037025a495c25584df08da043c223412d904204b2068c1310ab6) (ReplayFast.packedGroup 6 0x189c1fe87530e221c4c3a88dbb003e36cc1e68abd094236d41cb840907a6010c6a8401f885e189c206840f1b8608646a8401d803a01dc123842f0c4e0ff43a987110e261d44039809b003e021455e83cd024a05341f68d7a829b10442068d84824b1c44389842f0ea60ff43a88077048e0074039809b003e021455e83cd16ba194c13b86270de61bbc3aa870f041a04940ed84572b6e119c08e83ef1481049612387530eaa1c3c38987151e0e3c1423885e7023a119c500813d1ba1021632986270ea61c4438987511e2a10342098f03010a35f200fc653085e189c38886f30dde1c3c146801f1e0610440928d7c813701cc04d828d029a3c6a146c27700161fba0a6c277085e1c44387820f051a19f204dc07300ee10bc31383fd0ea61c443aa870f0e261d4404d8f2f1e362af41e68f0d081e115c6c685e708cd026e0398077085e0ff43a987110e1e1c4c3a88715041e08640a684a5013636146b98d7b08ea115c11c8467047f15841ba9050813709dc217862707fa1d4c379870f0e261d4499a8b5d11ce1a444a080251b060fd404d82a5047b3a042b0414d84ee01dc005842f07fa1d4c388870f0e261d441e6846d157a12846be8e631db63a141cb801b1d3217ac1e987910f26374c0078561269e08c4a5a823f2c76595c721823d1e163bc2039c27700ee10bc31387530e221c4c3a883d900e6016c2058405081205344568f071cce083c1e684a11d320e5c3c883d3269e003c98e83e8829b002c217824d003e3c32039c3d900ee10bc1fe870f0e2601cc0a68357089715842e385cf088f3cdc0b98e4e86af002c217824d80d622ca0a6c3d904ee10bc31387530e221c4c3a8814d043236142008d7b079a12841cb83d3001e08fc34788b2829b189c3a987110e261d447978d8d08020214786407380ee10bc31387530e221c4c3a886530806101c0398f071b0a02161e680f30f96010c3d64073885e189c201865307b201dc1fe87530e221bcc37787550e1e1c4c38a801f1af639841068561023a173c3268e831ba205ac720861d029a50f200fc277001610bc38886f30e261d441e687cb08fa08fc0358690803b01dc217862707fa1d4c38886f30dde1c3c3898751003e0f3455e801d00e6194c2058085024b08346c340859ad609346b2407380ee007c03981e50e1e1c4438a80851a761d9c0284085803607941ab8753085e0ff43a887110e260f3455e800b0dee1d5438786f5024a0214223833119ce17b42b04447885e1c4438980f3079a189c3a986f510262d041e9887d08a2010c4568b7d116502163888713085e0f343a987550ea2111c250839707a602144ed818d2d6d111e21787530dea02ec52f89390af50496387871307fa2e8421786270e1e1c7c09243578ea610bc1fe87510e221c4c1e683a90de61d5438787152c521a4c19e869708b212cc2f584431742290422381250a0a20ec1ab9518888f1c443878713195a33ec29e8a290acd079600d87110129007e03b842f0c4e0ff43a987510896079455e801d0806007a0f2c42f0e221c3c389845700e6006c04ac6e1161501ce72d824d1d3d007e225842f0c4e101400f824d1d6a08646b5401fadb239ba00ece63049a3a9a005c42f0e221c4c38a801d00e6002c00f806f07a602540f28447089a112c6d9444d885e1c4c38887510ea6209c313870f08ae1d944b083ad12a1112e730824d1d49111e04a8713085e1c443a880730de601d434b80130c4e0ff446388cb1182568445f409587fa027c217801f07ea1c4c38887510ea6209c00980950c4e1d5428c84e1042a084c45643e99d160fa4925443f97ce2f8c3568bde887721bc77f443785ce4e52217c55b2d8d10ae38787151496569453644258c2e35cc00b88ff1cb50a363a987110e261d4405d828d013e209c270428d8de61bbc035828c88431c3c36089791e7d0ff638783f78a965542117c70f0e2a006c06384e70d5e08ba1f9c3f30d621aac69c43199a520c64695426584ca28d21f9c84d1a610fb62098f0687d33a2c79986251e290f9e6b38d7d0c4a3642096c12d24690efe0ef83be87cb34dc51d89450ab10d566e39382806748741aa8cf92131006600c803287a308641c4437580720ac21b9c3d11ba90c763f8831d06e60dd48f340198032186c30c926c87ab3dd47b487611ee107860f083d5026907862ae81e119bd0f563b68cde87a31cf455a43cf8e6e260a077d6c101de2fc21e0c62525a50efe43481dc82071f8c17580e10b2e1ffc1a386cb2c72064c2448871133103462c7810301a10ede3b28bb8874f1cecaa8854b0eda0fc400d908d0e7d06161d38a630aba06121d3ca650eda298a069c71101a50e963be899a87431bcc3888e7e873b1c6c360849d095a297c60a41639b72211c09481631d6506ce1028b2b036652ea1ccc0e30d0d0e1e3378d7486ef042c09043698ed2056a1b3c76702b50d860e1948b2af50d6622a855d2a8d056e3e68d0d0aba056a127c359049a093c74d43599cae092c72c4355a43a201c126922486a718cc33e42578a622d720b3c9c51d5d03be2ae825681cf059c5f194e903260d1c2c885530a96156c65f80ef19d626840738d0917420384736816506a6048c8338711093e34dc2b4939f2a3d059e2a9855b02ce0014a864167a9d2064c1a38591197e039c0708e6d02ca048c2a5855b19d6)) (q (ReplayFast.packedGroup 6 0x128c03182050c2e01cc0ed806b0c4e156c8238085862604141da823880e736347328f1a80d735cc76d8edd006214ca031c3a90ea61d4425187110e1e006c0ff8ee91b5e3b742398c80803b002c388870f003a088c32181a9282a006c774842700ad0076388870f08520d4a005c3fd085e189c0058063011609f400e806b096e06d40398d7b0fde0532039c3fd011610bc03584b716ba09f43a9875100e602144f18abd04b6370207ac0c50cc60c4a039c42f042601ac1fe808b096e06d45ae83d9003a018c31387530e221c3c38987510e2a126c03996ad1cce3b842fc81d908ad01ce21783fd011601ac05984b7036a007400586270ea61c3c389840d0ac2047c08b85d11bf2363c0bd8eee80d701ac00e8653024901ae00e808b00c6002c217862707fa15c41068d7d080e01ac6c2401d803a083c00e8063041a363200ec08b003a10bc31383fd0e221c3c38a8153288e056478d8ee9003601cc14f830907ba0acc54c4073885e189c1fe870f0e2a01cc07a4159885e1c44387867c82a7022c031801d001610bc1fe87530e221c3c3898153043235cc6b3801b02b20a7c151827f05d20b946ac8d771b4a363c11e41598036018c21786270e221c3c3898715018a0c4c08283b11af603cc3b688cd0036018c1fe82e9021635620a9c08b04fa018c00586f30dde19346c684b71419022e0ac8063085e189c3898153041e081c106808b1b1a35cc0ed801b0f9609e20a9c159085e0ff438886f30e1e1d440a9821903422d7434880570842079477441a182b210bc388870f00ae054c10c8159003a1c4438787151e363cfc7498ee90c4a1a2415982c082a7054c03181e51ae5054e0ac8063085e0ff43a9870f0ea204d40a9892f07cd0566031801d085e0ff43a986ef0e1e1d4430b8159042a083c10c8d73074236446b28d6716ba06849258d810f821e04b0b8d6b03ca054c55e88d904b6126c1378d7082bb0c3c52141598de61bbc324808b2b21054e031842f0e221c3c389815281171d4437983fd085e2d7434880630ea61c443878713041a081c6c88d8d1aca01640458abd02a70f3422b8d7a8117016403183fd085e2d746c087110e1e23648998d7b1ad617e43418d3280c7018c14f80778e1e50aa031c063085e0ff43a88b5d0ea6054c55e88d9093635c403b87110e2a02a40454153885e1c443878713079a054c10a820f02ba25f40ac415d8e221c4c217806302a6588c1fe82150e1e115c233823f284d056673088ff1d05054e3888713085e0f341fe806316ba016c313870f0ac216fca1f81530826053478341539e523cbc1338f0c80c7002c2178063049a018c10a81591cc6083c74281a10e2a3b6c00d802f003a10bc31383fd0e221c3c3898751266a0f34079805d08da15843c98a050f7636d49f188ef1ba626cc0858bbd02a637f40ba8e2282b3018c107842f0c4e0ff4388870f0e261c54204840502b23c1c7708e8b01e6006c2b0810b1c060ba40ae8af5023606341898dd70cc203e20aece0302de39220acc42f00c6002c12640979db212446d7406380b6007421786270e221c4c00f83cd08da018c4568491140a370a031c7110e2610bc1e6846d003a189c209840b1e2a12445028db4803f016c0ed8158803b10bc31383fd0e221bcc37787130e2a091c00e80a90426565c10a82072b6e0fe40ae401d848e10bc1fe801d003e025c1468d7116ba59ac93980110c2e022c6a88d651af636049a3846d06ae083c4738d671b2209bc9258d6b00c61f021abc42f0c4e0ff438886f30dde1bdc38787130e2a1bd46c685f90ac2171c5188d891ae614f40ecc66703b1022e21783fd051a59ac313870f0e260a8404585610b8e173c1ab8411088d0d5e38983fd085e1c3c2b085cf0b8e3904152c1731e11022e1fe842f1ae2004401184a901761d4c3a8820f2c46046455e808b028a16fc00582a51f3e02ec37786f70eaa1c3c32f8e0d284e0c0c437818d1c790a9605d83fd0dde1bdc3aa870f28ea05bc1b8865f1c1a509c181886f021637d2150c031005e3982146c097001610bc313824d013622440aec15d03b7076ca5e8d7c83b7100c2058d7a8137370c6da840b1aa1025e10c820d010a1bbc379864d085e1c443878057085e0ff438787130895021610682190176002c21783fd0de61bbc3aa87511ae22d742549273004a192413e8afd1602053c6e08f352c4d007e00e8247085e0ff43a98751003e021404b8219041a00fc04d8f2f024b10bc38886f30dde1c3c6c34097810a007400f8247085e189c0928d851e2a102c797820f012e3b82042c01d003e091c2178627010a04944678247003a007c042842f0e221c3c329820f012e109433e40978e260ff4217870f0ac2091c00e801f024a02b431387530e221c5400d81db2b62022ca56800d054209dc74085d1062604543308097123d09de2e4961283b7091c00e801f024a02b4217862707fa1c4437986ef0e1e1c4c38a90510b360dd46f58105062603d432884eb0762210c1594125815a10bc1fe87530ea22d7446c849b011e14540088d83085e0ff4387871318bd021621783fd0ea61d446f4803f010a026e5ae88d9093502161068219085e1c4437986ef0e1e193404280571e35021610c842f0c4e0ff43a987550e1e1c4c3a88715080e3ba42b0811d20a2078c1ba80a300e70f74344401f885e) (q (ReplayFast.packedGroup 6 0x9d46b284010daa35eca8680c501e6012416582b111bd000e04b824700e6007400186390c6a19cc105862701ea01fc770837b2ce501fe387871508123c7476d86d52ce60dc40624003803a025c123807300263cbc04d8f3f0c863c6c456808b0c2e01943c887930f6a08c49f28f111e520e3400188ef00fe370a04dc6f30dde1aa436a86470526026c3ed8e6f0b5220dc032409783f201cc009801d0ea61c443aa870f0e261d4438a80d7012e18e43218f2f1e7e1b5404d8e6f106e59747738aed1dd205447868dc3094a078c028966108ea02c4063813c81371b54388871300be0ffc2078f0d079a23642368bbf1b85017e017870f0e2a1b54a8687112cc2017c0e1879b1a6e20cc3b78c58812f002c00e80d703f201cc00986170e221c5404d8f1b2b2222b404586a9075259744328e6f005e017c3c887930f6a1eec9f28f2911de025c75a80cb00c20f1c0e4409b8c6a19cc105862701ea026c78e84091e6503d63788e668137189c38886f30e261d4404d8f15080a3c1c74c83cd0f221e4c2368809046243a46dd88ef0d223c845e3839308921a0c756409b8e221c3c38a84090daa026c76d40d780e6004c00e87110e1e1c546c68d850c6a082c6c88d731aca1b5404dc051018e2512045c8ad0882189a039c013003a002c7688ec91ade18e476084090ce6189a009c09b001601cc6b7801d1d92104c31380130eaa1c3c38a81fd1d76022c06283eb11e6029a04dc00b00e6007436b8ec8812f1a3c5e3408b803a194c00580731ade3b24209862708823b0430b888900ca0e3400183930f263b1411888ef1b5601fe00587110e261c540fc82252cba23f4123846d00fd01ce3298617003a002c38887130e2a01cc04586d10db63ccc3218f150816189c22081f9044a597412380650f221e4c3da823127ca3c841cb88ef11fa4d446dd408b8c2e01cc00e808b03fe0ffc04b866b0cca19a204bc8511665022e38887130c4e053420584131e2a3c1c44783cd11b2013c2368dbb177e399a039c01d0e221c4c6c286db00e6189c0a684071af635f41e688d9111e11b46a8804f177e3592039c1ff0c2e1c440398665161501ce1ff801d1b0a1b6c387866b1726214c3ed8d730e1e1c54a8682a90e2632fc0058711018a0c342a682b1052e33ac12383e480d71bcc3a883f100b204ac4d5401d803a194c04b403d8016093c6d58da10492369a00fc9791da639c41248eb6803b007403983ff084e10c421c803d1e1a363478d805f0f221ed400f85171b61007e03983ff0872363400e8431007a017c3c887b5084e3c6c786806b003e12ac2e3892515aa3cfca7b8e93050a133c0458ee8803f109c21c8f1b08623c341c783ff1e6e0f8c1f086170a3a382400f84ad1abd007e30b86f7003e0a1417c8863165652ea039c0d700d6026c039810481af01ac07a80d700d6007400587110e1e0264052828905020a14272821f0b8e19f47358ecd1d1e3cec758861703da36dc6df86832ce23c9207ac01d001608945a9821a81af01cc0058d3f06d9026e039801d0016006c69f821b050a0db2039c11500e5025e00e808580160892039c70f0e2602e45d385cf09ca15842548bd880d71d54005838300ed015e2e68cba807b0a846bd803d1ac9007e4718900803b06f425d87110e1e1c5400e806b00ae35ec0398627003e0f642548097018a0c4c3318084812f002c3aa838b293654da042c6270e221c3c38a8313103a180a00fc62700161c5438886f30dde1c3c00f8d63150634fc72080c50ee606442e382a480e7007402b806b084e01cc21c801b00161bcc3aa870f0ea21c5411181a92cbe2cac12a8f0f0d2607aa039c70f0ce6564478680130ab60494aa240578862021402b804f001601cc03587530e221bcc37787550e1e1c4c3a887150c4e0f34acb8827092202a413880971ac6049414180c50ee613640c840978e221c3c38a8d8d2b22049407a40578e221c3c218867d00ae3632042c7110e26021421883cc810b1c4438a806b010a02a4123804f00e6002c37986ef0e1e11b424883b9140a189c6d5809b041619f46b18a831b46185c6ce837901ad021602787110e2610c41e9406b803a35cc76c804f00d6082c77480731db6102c218862680e71c44389841f111d01ae00e8ed91ae6002c38887130e2a088c21981092b2e11b404b80a9048e281200ec7110e1e1c4c38a8063003a01cc03540758de61c3c3a88b2b0d2625e200ec01d1ae63bac03a8ee9288a10443c886270f6a24242138eda80eb35cc00e870f0e26082c00b8075085202142b085c70b9e3b94082c1731c75021629485311dca05f46f840759dd61c4437986ef0e1e358c76d83ff29ed018e005875529365b1a00ec3a90ea61d44256801d011601d45708124803b002c0318223003a35cc76d84050872189a03ac7110e1e1c4c38a808b00e70c4c08283b109aa189a031c01d095a0ea438886f30e1e1d4438a820b03520a1c031806f1dce049412f80750d2e1b1430b807303b6054a03ad6710ab62bda031c2870352082c00e84ad0016018c042807514a604940ac8ebb1ae63ba46d78e9f04961b6427d41598e221c3c3898715062604141d88153990e189a092c00b0eaa0752045c00b0eaa01aca4d9046810b002c3aa8751155609c2035c7110e1e1c4c38a808480c70ea43a987110eaa1c3c38987510e2a) (ReplayFast.packedGroup 6 0x12e0018b1280931544313403d8762198c45e4031897e189a016c3b10c4d007e1a8830280270d9c009401d876a18044f74013803a004c684401d8aba0da4af040138eca056a001c003023e0122005c0b512e9000e018800b003a00b400f86270026000c10d82230ca619cc313806500c61e5c3fb81bd0e221c3c38a877500960c4c344937310c21fac028803d062e0aa416882a90e2a1c3c38883130e2603bc76b80a280a31c543878adf0ece08a2025c6dd1dc101260058d3f00ed00c638787152a1a002c00e802d003e189c00980030e22086c11181bd0ca619cc01880c5002e01943cc87dd052a0a4c12387711a6e04d403a85d5033e0d844b940318016189c1b880311dc20a543ed85a92caa0c5476c40318e1e1c54a86800b0e221c4c00d8051032e139c15882b305523884178402d805a017c0018d670e221bbc37b870f0e2a40cc08a8d731ab203141748196805b00b400f801d1b0a35840b98d89006235ec2378d810c4e15342ad8e3302da3572018c0030016088c00f8d610c4e19cc018842d1af900c600f805f003a36140018d6702e636240168d7b11ae05c44178d7712fe366c6c8402d803a3614009802d0db601246c6402d802600b402780311aa2012c00e8d85003e1c4438982930fbe20cc03081cb00d611b4238830b1f063602035c031003e00746c28013005a3544027804b2255018638787150e221c4c5938aad08da1dbc266404b8e22091c12581ab1ad5012600f84350c4d00c6018801d1b0a00b40278013003e189c00587550e1e1d4438a8d730092097c02f912b018a11b4025405f803a004c36e8d8480970ac41c184791a7d012600d807b00e500c6016804f003a3614009870f0e2a091c6b9807b0dba0312016c003003e189c0058e12803f000c005821b07fe1c44389801f005a35ec07983cd003a1d4c38787510e2a565c0278025072a0e5c0548d7d0942068c47c8d551ae6006c05185170ac2042c13b8d590a3a3622016c01d003e36141ff801300161c4438787130e2a10042068d7d1b1a19f43198d910daa35cc00d80c500a20ac41d88661197d007e1ff8003003a1c44387801f1d1600b47838405029a3c54797867d0c2e18cc783803100161d4c379870f0ea21c5437a8ee1003601743c8934f03e20ba4701825727a20454790849b0d22160469f8138805b0074001801f1d160ffc3a987110e1e1c4c3a88715079a03cc0248f1508163cbc33e86170096565c0278025072e02a425081a304be23dc756802d1bad012e388870f003a3cbc33e861700063a2c47f8e6680931c4438983cd003a000c74580130ea61d441ca88d92b2e23746dd895f1ccd007e1ff801300061c44389840f0812104c00f8e931d063a141e688d91712108c2368da31ca63a5c36a8bbe803f102420783ff0026007400587110e1e1c4c38a801f106e19f430b80491db24cd400d86331e1e1b540628051056234fc330811b03363742024c7530e221c4c3a88715079a03ccacb804f171200941cb80a90942068c12f8bbd1d4e374c016d41d1bba4f5a00fc0030016086a009c003003a002c388870f0e263b246b78e7700261e449a7801f07fe103c20484131d7e3b047688b890cfa52c472c401f80be007c00580030e261c5410d804b299e542c0668e1902ea37b200fc00b1b9a1c3c3898715003e012402f80f91d76007c0058d6f005a189c00e80031cee1c3c05182e90446145c6f6867302164f3409a8023017e38640f48179115e3b341ef8dff1d81017e005805f0c4d012600586270092017e2ad82b12d6d0126389801f0e221c543b286610ff5007e005801b1d75004e032800b2caa3afc388871307fe1024760839511b217ac4874003803a000c009801f00be002c1128ee10036012202fc00b1d921c443aa870f0ea219f410583ff1dc2399c408801b0f322cac3ee8ead04da0924147837100e5007e035800b0026000c388870f044a19f41ff806d1656007c03f8ebb1cb63a7c02f80611dd619fc360407f80161d543a8826d0e221c3c112867d00e6526c4f4870f0e2209fc38a84e702b901ce388870f0e2a0c4c215803d8ab6062200fc00b00d6000c009822500da2cac01e8073003d01ee0058d3f0562564a00fcb2b00161bcc387875102561a4c00f407380161d543a88003165609b4a138599070634fc00781f522b606ca036c7110e1e19f41ff800b00363aec72d806d00e6091c1248e9f173a27e4a15407390221e643ee800b1d7601cc3b8829680db1c44387867d0036396c0058ebb07fe01b400d807380161b7475d406d805e1c4438787152a1a34dc0e1966080d7004c001801d0016012400d8ebb0416006c774806b03f620dc0d486db00ea091c38a87110e1e01b40de86f30ea201ec039880b046a089c12f8be31b5e54f45a58afa80eb1c3c3888d370ea61c4c3a887152cba3b9c76c84a505c101ce38786c112f23baa024c1a90416000c00586f70eaa1c3cb2f893f13720954a1380750875004e001801d00161d5438787151ade36140098d8d0db601240d48d73003609540624049810a004e00e8d85001635bc00186f30eaa1d441058d731aca006c5958d6b04da09240098d91050e0052009c7110e1e1b545568a9d045e2a82001c01d00161c443aa870f0e261d4438a801300e6025c0018d8d1b0a18e431a8673041635f46c886271ae6)))) (q (q (ReplayFast.packedGroup 6 0x42c09894ba803f0fcc18c400994460eec48687650012016403686b5003e1cec3b6942b0fda01fc5ca8ea9037a2a7a004c06d2102002435a801f0e761a6c3b6942b00f602c43f680e30b0a2e549cb801280f71cec3b6942b030e28f2036c76d00da01fc0de86b5003e3aa45ca95030fd6227419b800917ca420435a801f284e061c51e9095214101b684080090d6a007c1d38897112a1f8c3e188410eda2f94155964905de28f40de83c31306189c6a2807b12520ea42a58a9519da286c036407b955e1ffc39d8d4b1c0a0d441ad942a80e7163c084400980122c2a036d495118a164434d85e3077e0b5c01281cf079e05240ee40498b1e02c2020cb2d1411008e4938012803f006c03940098012006c3704009801205e402084670046288400f402380da008a00fc02300120104233859502f20d341d3889710b204ac00f80231a0a24348258048808306f4020817900460c9c0de801f004619841f883a7112e216430183af0c4e154433083f1074e225c42c85fd0dd21f8c22a82cc8083115402c86e1074e225c42c87e302e1008e3709081074e225c42c83f1001205e4a13801f0d0a06f45108466803f31fc004c73b285600243a48190801300242c4874702f21a940ad8023003e065c3b68ce48047007c00485890e8e1ad416386e1074e225c439885907e205e435285d720b251fc1d481bd0bf61dc40518345069e04f200fc765001205e400f85890e8e1a9412387710ede05a405180bf1745007e37083a7112e1f0c18286272a3e1c7400485890e8e1ad43f18859112a0fc40bc86a505560bac070801f0bae41643b88787075213a486b80a3068a03ba00fc6e1074e225c18286270f86547c0048589032e05e435287470e761dc4051834501de154c6014009832e1ad437083a7112e20943ff87e3112a05e4009801f029a00240ba85d70eca28e4094939302fe0aba004c6b50dc20e9c44b87e3003e1ffc0bc814d002600242a2876d14261b8435a83a7112e1ffc09482af06a205e42a28b350ee204f2004c6e1074e225c3f186b5003e0bac07080090f860c1431380132b3217d43b28c97020e0254090401f803e1dbc2a9816880130474004401f8dc20e9c44b87c3060a189c0099599076d002600f86e1060a1ad40cb8009004605e42fa800d07a6228c16388b8803f1b84004817909ee047c9bc93f301bd002602d8013060a189c37083a71136206c44b885907e217d400483a900864164b268041004a0f4c2a284190d6a07140cb83050c4e1b840bc893303ee0af40de83a7112e1ffc3f18895016e0bac03d81bb0ba61bec0ba8a110252007c157407b83ee0b8c1138eb3018604a450883db0f8e005a020c6e107e20e9c44b885920b21f0c1828627002656640cb817915160e9c44d881b07e21a942c984f5004e107425d894880131b841d388970f860c1431380132b32065c35a87e310b20fc40bc86a500f606f402081cb28fe0bbc0048bb480f705e403d8089028205e437082e307e20e9c44b87e30d6a0c1431381970112067c04387c300265664352873b0106544410e8085057a17d408b8b390cf902161138013058e0e9c44b87ff00120212041c6e1060a05e40418089010e0e9c44b87c30c4e566435a87e310b20fc417186a5048e1e8c046875b028e084400b81a701824a2487991af07560ecc0cd40c194c24f6c82c87c10bb20ecc3c0877d045a0bac09780c1022e44b20a3d101238a08740ff81f7023e24bc00491f525aa051c4f9419f841a086400b9233259644048e281a7038a0eac0cdc0c3074901ee35a82c70dc20fc40cd85970b1e164c03d419b82f20c140cb86a52a7e1b841d388970f86189c00995990e76557c27a8bf48013164c5708008810b1d9404241978e7650ac3a2819182f202fc486418d868e165c084417982f24ef20c4c57b002505e6a1384e707e2006c1d3889712461ad20bac71d06d505c64908272812b152c04a83f1003605c42a2845500f505c639d818b0f6105b61d686268097012c831942a8097012c1a3942a809705b400d8c910ab650ac025806482db006ca15815f831a2b3a0aec7050e8a006c48a8ea0817f1a942c780be82b7301c0514103a5924b142b291ba80ab015408141599f421594803415382be189a0a8ca0f13c209144e7413d97f205442ae813c82a31dcc5fb414d85de0bac0de8338827b2fe43b68bfa8007000c15b413980061f5a099c003035d04ae001954e824b000c322410980061442082c00320d9040e00187aa81f3000c53440f5800624b2076c0031439035e001837c819b000c4db40cb8006599a064c0032d01031e0018d9e818b000c47d40bf80064db2058c00320cd028e001875c8137000c38640978006291a045c3ad2a4501fea13809500fe01cc22a834703ba165c350896d0e761d943b695192aa253cc3f98ab9266e4ce47548be50e0a04cc39f8103112d02165788a0b2aae2ee203fc09503ba25b403984550e7601fc1e4867901c2574439f88970fc61d943b69519290a2e5203fc09512da01cc53c407b8e761dbca7c81c72a0901de2c4801280eb09ac369407388aa0d22036c5530c2901ae052834080cb000c1a389bf06b6152c2c88fe706ea179c13d8e810c2208cc1918e9501e203ac83680ed0d4d018e0018193067e03246e58fe080c32ec4405405f8d5a277a028c65d0c4d) (q (ReplayFast.packedGroup 6 0x55b41eb40f5a8562b64aa840cd8c2624a42e985e113761e9c31081308047178c3a281a10046362c31b8641036e044a063d383131602aa02bc0f500ad02ae0e2805103dd028e045810303b6251a02ac16501fd013e96991bd0aca4b3a001d3a30c16013c3388002809f013c22a86a50aae1daa001d3a30c16013c00d8a770e62000c38480c68007006c9d1860b041605c422a8a770e62000c05580550396074405180cd1f0628841a2854f0602203c32089ff15810156027873100a9028e001880d08aa02ac00d93a3041605c453b81cb03a2075c7c183bd067a0974051859700ee123447b81410aba006c4b18641060e06740df4003a746182c105801b14ee1cc40d9870b0006195c1a28169060106fe48c808b13da0c7419a81dd126906ce9d1860b009e006c53b8731018f155c063419f83c2169c821417782ee07540f18ff682ef07f47fd416582ca3fc40ee92c282cb07940ed8ff2820b041487c411382ba044a00ec3b505a255b43f4883d0039056e0b6847a824f049caa9414da3a64c7c2b2931682873dbc89181d5222904de2b281772005048e80d85652041040648a81b7048503fe9638ff703be4b42062c325137502c60e2939c8123030405f81011a5a02da013c1b32bd206440094025804200942f8802680bf55440628091285627e402f4027804e08ec39586970966378a048c0910d3a015a048ca212855022e10392d880ff04dc0c881a880cb0994516405f95b2156c032404b9b1e066402f84ab096211541ba807f0116012c567407f814a1d643ad833b03721a546198c61137602440ad801b211e0ae4852405f86563cd45ea82b106a2166c02f819b0286080c0848321045d017e2cd835117aa08040a1807f00be02242a9800680ff050c9e180290aa601fcaaa408b8aba1d2419d87ed19b2363c79a819f096216c42ae84550aa6546404582a90285022e2ae83750b3603fc058805f2aa60e641c881c30116051a07fc4550aba0dd42cd876704065554061813d0722022e3658ef9025e11144dd404b80360594a8c400582120d740028029026a05e403f859b0ba25464025822d0a0613ac2ac850702121d9c0de8835027a36e43c38f3d063e0a442e98123044e26ec0d4869b125207d44cb8387073901fe09a807b0ece54642758879010a141c09e8835114a36e43b1831f05221aa4113814c800f04d4058808b2aa60ab4275942b005211542ad807f0a0e156441a883f038607040df8db910821e1c3f585210a3e521407f81c503d210dc0038e050bbd056e0ad8202845f14fcaaa422d8ece030a114cc3300220e5c48e416586a200a43f6804713764f0c4d7810882b74f0c03c812e827f445c88781e5224104167b381df21f500a62ae84552a3200a408280e30405049e03f80e300bd04162a9955480530384b1c8a210b22064c1ba85d1068e0594082854b0051041609187450df204fc9e9812706460d9400d815b1e2e5044776402981c258e42c8819306ea17440578a21028a154c1b885bf020a125401f808f005208a400d8047137e27c42ae803923ee51d47fe422981c258e42c8819306ea17445108105092a00fc1194225a04e0a647d34223843e481c90981d51f6d087e10f81dd03c63ee210fcfb303b2482210ecf7903ba44ea103d2e10aca47020ffc1c3278507f60ee92e283f70f0497341f98ab605b20fac077034206a20f8c4170c4d07be20a862683db106c31341eb883a189a0f4c3db0c4d0796200862683c7101c31341df880a189a0eec4090c4d076e207862683b3104c31341d58816189a0e7c40d0c4d07262088626838f130c31341c587ba189a0ddc6630c4d06d62b185008367158c23441af8ac64fca0d5c563277d05062b18140802715f400941a98afe004a0d3c5830025068e228801283431164009419f8b5e004a0cdc5ad002504de09b8012832f13f400941918b16004a0bcc5850025057627c801280d71a74035415b8e920572037c06f02b505d634e832e801710f400541718e620afa0b4c34506fd056e3ea8090829b265c4dd414b93a628944ec84d7145905260a5862681070b142f9809a80970aac1548082801300240254147801232420a1c009028504f600483e481cf0024073413580120c42098c009026904be0048794825700244504109801218ea083c009128904060048e2081df002417040df80124d5a06dc009062d030e0048cea8183002464540bf801228ea05bc009155902c60048ab0812b00246a7408d8012323a045c00917cd02260048cee810f00245cb408580122f8a041c009165d01fe0048b2280db00245c9405f801228fa02bc00909b653cc648403d9376562c1d8855b0c4d00e6004845500be0a7c03f806d1922070caa880570ab6189c1d881ef10be20f44da83430072012c26d80e7007a10fa036c0090106353c3af89790d5256fc5c987252aa2015c036854b19d613ac9b788351082040429040838ece0024aa8805700da25e435495bf0cde115402f8d4d00121ab45cb82a90a96156c1888cef0c4e13ac9b7883b106a20fc41487870fd61a04168808b037a2fac647407f80122ab455486ad156101ee00480da80db00244bc86a92b7e1784337845500be0a7c15180e101c60d0c1a3818b00da077c109820726d22fb2036c66f13622c1c3ab86a114d5017e0048b2300be543202cd3cd13fe) (ReplayFast.packedGroup 6 0x23458d8a6716ae29fa007c7070746033c0308902801b001426e800908aa2c6c249849515ee02bc0279353014a12a471481a910ee001c751801b167e06c4035800f001a004410282c5012608842f987410136017e2a781b480bb06bc06a81a101f1012642b88bb03be23c2010c4551636003c01080fa807f43ec08d91ec8073070c55096bd14b100ae0028b1b007602344e88a9301c6043433d8a8f005a24aa004c18b0011009e390872303c1009615582a91661005658d82da801301fc04b809109ba00141a3838b012e0094109807f04c20244015808f0a9e115400d838504f62c6c086818f053e08541ba8bed0e8603ac08886fd0df600246de836f1d2a020417f8155164e0524023807c801311543ab819102ae00240b3860d0092005434980a9004d002658d95d91f0635b4111803900fa07640b780088073089401c81e300bd00e604f9014805700141a3838b00fe0094130809704260e1413d8b1b021a0a7c10a93a30e8605dc37d872f011e00ac6b68038805701540b38b5d07f6511c34c808118c100961a3838b053e001403f8347070a0e2c13d802b007e02cc08e8e6d02d6058408682190eae064403880a72746019c6308e9505aa0204012877a808b00146a987428057001404b8b1b021a00ac33b894b005f09e43e581f280570dd4051809700fe024426e83470716011458d83cd0056017401791eb02e64b22017c1db005d01767fc81731f5d00be970817323e100ae00283750a9e02440868145011a006c5f68111005600bc02e807d20f6476444f81c3046d01f60b781732315017681081731f6d00be00d809108aa0dc40ed81cf005e35e47a38f491eb63d647a1820f0b863d2c17488c2805f1e843fa80db005e3ee47bc820f132500be0b9816f1f1900ae1b880ad0056402c0b98fb080570174017802b210501760ee801b00ba1e4c3cb82310fee036c05b913923fa41d4174945505ba0bf403e40b782de45ea056d20102de45e2051c09700fe0d1c1c58045011f001400683470a9e03c4090834b0576042a022c005015a023ca30800d00220114086809109ba028c00d80550a9e0fe2051c0050a9e0dda04bc55f000901fe002855f000a157404b807f15a5027e80885651f4501fe0028375068e0e141c5827b14423a242ae8241012e276c2cb801b0e624e8c10a820f04320afc53b8d69016e027c0d5969100fe126424580a2813f027c0d18189032e1f2205bc005068e0e2c9d1820f042a0e1413d8e8700e202f2050c08d023a045c77e82cb0ca902560868004812700144ce86770df621d2048c55d000902361ac80048113168c05840879ece077487d40858a9e001203fd691092a137203dc0050df21d0a039c76713ad01b651389dd117a27aa031c021013a09e202bc9430711013eae384dc808f011c0ec81cf03c64012023c047201a079480b404ba61a077c81140498092012c02780570392017e0918fa480af4be42b291cc809f07640e781588097012c0ec81cf2015012e81081c925f901261128e4703b60532023c1db03ba4bda003c007020500f69a993bb00a900e67f9817725aa0764968402387f2015200ec7691705004e0f08b730b462e2a004d18303ba4632003c94703be013a002cb1901ca554435e8007000a1d9c06f942b00125554101810927860cec009808d0d9601cc0a381c30079004e00295550ece1af41fb808909d64f0c0048203285600a42ad80310a0e577c0ad4007aaa2152c0038005285655443b38ad92786002416381270406555415580890ab24e9c0e1883500c6051a003c00528565544009876715b24f0c0cc801b010e0024163812704065554155831b02f2152c2ad8089026a001c275859b0ab2141c2e881bd038620ec41a84bb028e206c41480a10ba6056c04686a1019a3aac30783a90256194c0f74013800a1d9c00482c72aaa554410181272c921fa441e854b26de01ea004d42b144250ac1a3800500125544014818728d2526c0a7837511e641444dd854b0ab60a7401c835109763c5c78086cb1f2e5554097876702da022428680c7107604c441480d908ee01fc0af40098026554402f814728560d1c002802900120b4c2ad815f0fce06ec023885d28fe26ea009c1ff028d0016aa8801d285600a422a950d0096034435080b7009202140028187068e064c4dd822b0026268c1a8838480270d1c00d815e800b50ac3508049010a034405b84552a1a00a4aaa80bf0026006c2ad800500c62b2a002d42b033201b405f80b72aaa02542a5800480271a84024808501a202dc2c7802905d61f846dc80570186018c011815d033626ec73a801280c736e4276812902c6031202bc0292665012e00e84552a1a163ca159555028e152c02580bf00ae021402480ed0d3a041c01e40578096030ca8682ab15b204f2025c1472a1a00a4031834700ae00240c9818d016e041c04289bb0456074ca4089a2803b1154a15955115b250acaa880ef0dd21b9ca86801d00525554060804b037a0b443f4883d03f2142a025d50d2856012c09885db1376061c49489a701260242025d42b2a1a33847558b070eb23f9c0a7804b28c2156c073809196ee0242077d50d285655440cc80ef2856025406095550a9600a4061855b02da043a077c2ab055202141cd806c803b50acaa880292aaa03040a380ef01ea1154a868107003a))) (q (ReplayFast.packedGroup 6 0x4e742e190e4802f00143a1871701d22c6c0488095002e007c00d83a904a2008c6558d2b16a202c2011c0030012023458d8769155e2e546608a3d0386262200fc0e9002e006c1288bb3000a1d0c38b8b1b15d64dbc01688352222438c42081e3006d006e00180910012023458d803b143e2dd46898cd315762a4a00bcb1b012202540e3803b002b1d9c68d8d1519ae00b41aa4013800a12ec00480e91bd2045c00180910e8219dc10c83d104220e2ca3384d11d860cec00984a505ee001400480e91bd212ec10c84d128ce000c3a0867707a2045c1088ec307160cec00984a50122153c474809518c20fec08e8011001e04fc10b8b1b16a2235487180a10b86334a009c4551636032c3c140118022004c007c00f0015004e08b811d002900460028069022e04742a78091012a0044003927306760e2c9a98219041a2c0401a81e11b8a2c6c04a8009011a0b640054011822e256a001c0050012006c15d8987000e004400f800323e2004c08b90ec802747c413481208007001400189870576001c00d801f1dc6153c3988091012a00240ca811f007a03fc1fc9355024a0e7c407808b034d000e00289870576001c00d801f1dc6252c0048b1b079a004c1a28ea301d20a7c35288f3092e047c00182748027005c00987730015005e00289870576001c00d801f0a9e025442d92d10752004c9d18653129600240468455163627d40718016803f0014009800b130e003e0e3800e802f01b44ea4013800a00444c382bb000e006c87e801321f2076c7b3811f022e005686f816f2179004e00289870576001c00d801121fa153c4a593a3012a002458d885b079a021c08f821900d21e0c074946709a208a2008c005130e0aec003894b0036002422a8b1b177a17ac002855f0a9e0254004845516362ef408e8022801f1da4006c009011a2c6c66080e31479002e0148009011a2c6c01d80e3143d001e00585cf174e045408d800d000e43fc863801b00a605ec883400d8016173c004808d15fe038ca808a1e800f001400580b90b9e139425684a90236045408f854f174e001c7b3801b00a60042003c005001e003433b800b0b9e047c08d8a170172139425684dd021a2c6c04681df0026006c003910302ea196c00f82cf1276070c15581848027001400781df001a19dc00580b90b9e1394052811b022a153c0868b1b00a6004c00b801502fa42fa00bc08d05522c6c1679512802b0b9c17290c10fa242ea009c48500261da40e28b68801f001400580b90b9e139425684a90236045426e810d030200fc861911b0036014c59a910502ea1d84173804c801b001400580b90b9e139425684a70952046c08a811f0a9e13745d3810d2746014c59a8175065200340078011002a01440ea801321860b9c8824015a252442476a82630ec233a2008cf6d1eba0f547b482e71055003e007801103aa3dd41ea86191a89004689491091daa2232007d11321ea441488d86830ec2352a006cf6721f607548804007800a002c2e780b900122e9c27284dd0952129c751848d00ee06bc003400b8122001400484dd001a0ea416f848d092211f40058acf00a61d3c1a2838905f6046462a8b011c52029403581b9021a06a400787430df6004430786c3042600548c0817f06e5005600287430e5e1c5c0f0819f09de00549ce89c3106a211c42093252726148409b80fd03aa0bb44458b84802300143a1872f0012115458d80f30f1e23dc085965d040a004401a8919146650f4096401180120dc40088153039a0692008c3c520e6167cb2b82e50f8a1fdc06d400f800a043422a8b1b0e8219dc06580f30f1e017c041400b800a137400682df091a2b4423e84910012006c39893a300160964751801718aa0e2400795c30c0a0f2c4b1809b27b2004406e813a801f0e240048b1b01e61e3c09d8bc5001d005e002845500121374006848d0016096475193a30ca61cc400d847d09220b7c58d80a5095612a4256806b037238a400880d7021a252c10780f3002e561c47b82a71232052c0fd817f12ad004600484551636003c30586050066034c48c802a801f002422a8b1b01e61e3c47b9677123200cc015400b800a4e8c329801b09ba003423e8491091a0ea458d84bb0012016c5d68219016a2e0408e8043010a002c0f58c4f09ca38a4086894b04220f4c40c806b1232005c29d8011056a2732006c00509ba002400680b509ca0294007838b159e08649d1400f868a1ef2006c005021a0034254811926aa519c268804e801b00140068049001e1cc456787590e5a02ec196400f801e012626e80090eb611fc03b9467159e06bc17d801b000d003e26e8009001e1d642688481159e0bec00d8e29000e06a2007c005001203a426e80930e86194c00684a30e5a110c253805d013202ec38d89110ada0dbc00d800f03420404024821b0066079c17981f717b6347c04d815d0242038403280610c5101960468b1b14ce29fc9998a8680c31d9c1af8aa0809303a400484551636082c04e8017299e0124008802b80e62752008c8d1135201943128ca3145d003e1b7801b071615b40748455001e0324008802b0152033a015c00500361d0c105801701d200240468455163604cc5768049020a287c01588d11352189416c402b8ed2275a008c00501d21d0c004821b00662f6c09080e100221da40158a8c8023) (q (ReplayFast.packedGroup 6 0x443b4800b143e2dd45498001055201e42ac8c79037a23aa008c0910585003e002854f0122003c129800f001a13ac3b4800301220254046800b1a262dd468c85072d7a20d2007c767001b00142a78091001a003c0098015002200b417a401581220a6a008d383002220ea009c091012a1dcc68d4011903621746cb80ab038e3452007c005001a153c0018095011a2e546a28d3919da0aa4394802d1bcd003600280030012023433b899d0df6003c1d4800d002228f45ca802b19190046002854f012a003c42d8677000e046c04887730016346c66b8051038a4462006c0050a9e0254007885b075219dc003811f00062c6c23695d904f206f400680310ee6008a006c09108da1374003811b023e349400682c90285003e002899d0df61bfc0d68677000e047c2a7800301220254004808d03e601140088ae70c1a06f40b6845b0eb209541c08331004a2d6c31f4007800a153c00980070752003c0b6802d002a1da40088d38802b1dcc0094011800a000c004808d0cee024c0228a0318e62d640de909c801f2c6c0489512800f2c6c0489513000a004c2a780950012001c00787430e2e00443b98a2f1426022451e4011800a004c003800f0e861c5c2a78003012a02345ad82a90ee62e545c3808916c9003e0028003011a194c33b800f01c62d6cab686e9055217fc00e400f800a19dc329854f163602540048773145e00440204007800a004c074854f00062c6c04a8009011a1154003800f0ca619dca1e80110a1a4e0c02082cb02a1004641d883510ba206c420801109d61c9c0e281ef0a3e071c64e40119426365c507400f800a001c0de8091012a002404687430df60044165850d002a20ec010881b00b6047400781f103d60f640a9860f008a537c26882df0d82083400c91250d9a28ba008c00500f6153c001809516360044010822104f2005c16e87cb00a9001e002808d136a20ec40d883501c6004c074854f0006025400f801b0dc61c5c0138743133a001c0e380391a71001e00286530a9e02440f5805b0052001c89c91792c5a45ea003c0050a9e000c0488111279a443442b800709ba1254249957c805300142a780030012115458d80f311ee0dda00fc005011a038c0de8013012203f400f802f0e861bec010811d0052183c02282df0306439a014c005011a26d441d885d002603a42a78095005200ca010c003012a0024090802104f100ce0f082511b2e03da017c00501fa02344da883b0f1a206c42e81bd002603a42a78003012a0024329867703d6016c090802100ae0a2c01481e104a2365c36f86af19b900a641a80030122025404684eb046e1dcc01c401f800a02340de801301d2000c04a8009001e071c090802104f219dc3b48aaf038634e200dc005011a26d441a88410026153c58d80950012115400d801f001e071c0908bbd07f208742e1896904a1007e002808d01c606f4048800908aa2c6c01787430df6007c30780450d420b7c5bb90c4803f001404689b5106a210400980e90a9e00a4275801f0a4500be002808d136a20d4420883b1036004c074854f0ca619dc017401b800a02344da8835108220ec40d80e3037a004c074854f022200543298677003600be0f7801f00531dcc128401f812a02342758521038a168c55281c31a5d006e002808d136a20d442080e30026153c04a81c704a2007c2758a5c802b001408881170a9e000c04a8b1b044209e400d82dd0f96011a009c00501d2153c0018b1b01220254004808d001600ec50f80150cee267438b8013001e00a42868835108200cc09080fd006a2d6c0de802e806b000c0488095011a1bac1548b63090a148a019c00500162c6c048803b0a9e03a400a86770026003c014850d106a2104001899d0e2e002450f8095011a11545de802107f209e410f81bd16b61bac1548b63090a05bc2914029812a002422a8b1b0752073c0ed804715663dca009c00501d2005433b8091163600ec005854f0006025400484550026006c5de802107f209e40de8023075205b404984dd18ee31e4028804a804700140048091143e2c6c01d800b0a9e000c04a808d0a1a2d6c41d82a910362d8c5b980ab16e900560028091163600ec2a780950029006e0028121142e153c04a80170286448c7b7885b0392443200bc005000603a43a186ff00ea153c9e68091012a115400384dd06760ccc1b1810b027223cc1c580591b4a3be40314013800a153c08e800501222c6c01d80e9012a004c33b8015802a006a009c05b01d2024404a80171076004c40d801b19a6346401481c5075207c200bc091163600ec005850d0a0e0ea401684eb00523332009c091163600ec00580951076206c4f38051224607ac0f684dd075200b40e280931999003e002811d0a9e000c58d8091011a003c00987430df6005c01483a90046071c018803b0a1a20fc3f580330c1e06f410982d107160ceca8b40338d421702011c0050a9e047408b8011001e0254009801700520ea43a1871716360244011803b19a6346469281c50b564e72011c005001e005c01483a90e861bec0018009011a2c6c164802316ca284c6498c6f00570aa4350957f16b500a600287430df60114306821309a1008e00282c9001e005c3a187170df6000c58d80950752216c00f89f518d62d7c86186a105d2183c10490f0803f007c0e28a7a803f) (ReplayFast.packedGroup 1 0x865700090006002855f01222c6ca89800d0ece0014007899d0df619dc0d68007032a0024037800d0236153c0018091011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39196 : (runProg 6 (evenMask 217) (s39196,get4 s39196 0) p39196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h64 h76 h84 h92 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s39196 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z6850,(R u1 Z6 1)⟩,⟨Z958,Z5010,Z7463,Z958⟩,⟨Z1819,(R Z5631 u127 127),Z1819,Z1819⟩,⟨(R (R Z2585 u54 54) u58 58),Z6212,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3825,(R Z6949 u92 92),Z288⟩,⟨(R u71 Z1169 71),Z5279,(R Z7633 u92 92),(R u71 Z1169 71)⟩,⟨Z1953,(R Z5740 u120 120),Z1953,Z1953⟩,⟨Z2731,Z6416,Z2731,Z2731⟩⟩,⟨⟨(R u15 Z512 15),Z4376,(R Z7135 u92 92),(R u15 Z512 15)⟩,⟨(R Z1388 u92 92),Z5399,Z7815,(R Z1388 u92 92)⟩,⟨Z2131,(R Z5831 u127 127),Z2131,Z2131⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z758,(R Z4640 u120 120),Z7275,Z758⟩,⟨Z1640,Z5497,Z1640,Z1640⟩,⟨Z2346,Z6006,Z2346,Z2346⟩,⟨Z3322,(R Z6754 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z6875,(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5040,Z7510,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 Z1846 108),(R Z5652 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2629,Z6264,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z3868,(R Z6993 u92 92),(R u71 Z328 71)⟩,⟨Z1222,(R Z5304 u120 120),Z7685,Z1222⟩,⟨Z1974,Z5770,Z1974,Z1974⟩,⟨(R u126 Z2815 126),(R Z6456 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4458 u120 120),Z7164,(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5416 u120 120) u127 127),Z7848,(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),(R Z5849 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3029 57),Z6654,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4684 u120 120),Z7307,(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5519,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u15 Z2405 15),Z6046,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z6895,(R u65 Z64 65)⟩,⟨Z1073,Z5193,(R Z7568 u92 92),Z1073⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,⟨Z2656,Z6318,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z389 1),Z4220,Z7045,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5323,(R Z7740 u92 92),(R u121 Z1279 121)⟩,⟨Z2044,(R (R Z5787 u120 120) u127 127),Z2044,Z2044⟩,⟨(R (R Z2872 u120 120) u127 127),Z6506,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z650,(R Z4510 u127 127),Z7201,Z650⟩,⟨(R u126 Z1536 126),Z5439,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2270 108),(R Z5865 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3105 108),Z6713,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z881,(R (R Z4728 u120 120) u127 127),(R Z7357 u92 92),Z881⟩,⟨Z1746,Z5559,Z1746,Z1746⟩,⟨(R u64 Z2462 64),Z6092,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3500,Z6799,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3783,Z6918,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1114,Z5231,Z7602,Z1114⟩,⟨Z1914,(R Z5704 u127 127),Z1914,Z1914⟩,⟨Z2677,Z6370,Z2677,Z2677⟩⟩,⟨⟨Z440,Z4316,Z7073,Z440⟩,⟨(R Z1340 u92 92),(R Z5351 u127 127),(R Z7760 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2079 u120 120),Z5809,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2939 57),(R Z6550 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z699,(R Z4588 u127 127),(R Z7248 u92 92),Z699⟩,⟨Z1580,Z5471,Z1580,Z1580⟩,⟨(R u108 Z2289 108),Z5970,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3231,Z6733,Z3231,Z3231⟩⟩,⟨⟨Z908,Z4957,Z7417,Z908⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5583 u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2535 121),Z6176,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6826,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z6858,(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R Z5018 u120 120),Z7472,(R u84 Z999 84)⟩,⟨Z1825,(R Z5637 u127 127),Z1825,Z1825⟩,⟨Z2598,Z6226,Z2598,Z2598⟩⟩,⟨⟨Z293,Z3835,Z6957,Z293⟩,⟨(R u71 Z1175 71),Z5288,(R Z7644 u92 92),(R u71 Z1175 71)⟩,⟨Z1957,Z5748,Z1957,Z1957⟩,⟨(R (R Z2744 u54 54) u61 61),Z6428,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z535,Z4404,Z7143,Z535⟩,⟨(R Z1392 u92 92),Z5403,Z7822,(R Z1392 u92 92)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5835 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z2962 121),Z6618,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z795 76),Z4652,Z7282,(R u76 Z795 76)⟩,⟨(R (R Z1657 u92 92) u128 128),Z5501,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u126 Z2382 126),Z6018,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z6758,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z6883,Z35⟩,⟨Z1028,Z5045,Z7521,Z1028⟩,⟨Z1850,Z5661,Z1850,Z1850⟩,⟨Z2634,Z6276,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z361 71),Z3883,(R Z6998 u92 92),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5308,(R Z7692 u92 92),(R u57 Z1239 57)⟩,⟨(R u71 Z2010 71),Z5774,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z6468,Z2825,Z2825⟩⟩,⟨⟨Z609,Z4470,Z7172,Z609⟩,⟨Z1484,Z5424,Z1484,Z1484⟩,⟨(R u108 Z2220 108),Z5853,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3033 57),Z6666,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4696,Z7323,(R u65 Z840 65)⟩,⟨Z1712,(R Z5531 u127 127),Z1712,Z1712⟩,⟨(R u15 Z2417 15),Z6056,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3412,Z6778,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z6900,(R u65 Z68 65)⟩,⟨Z1077,(R Z5205 u120 120),(R Z7578 u92 92),Z1077⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5692 u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2661,Z6330,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z4236,Z7051,(R u1 Z398 1)⟩,⟨Z1290,Z5333,(R Z7745 u92 92),Z1290⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5793 u120 120),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6514,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4532,Z7210,Z654⟩,⟨(R u126 Z1544 126),Z5443,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2274 108),(R Z5869 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6717,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z887 u20 20),Z4923,Z7363,(R Z887 u20 20)⟩,⟨Z1755,Z5566,Z1755,Z1755⟩,⟨(R u108 Z2487 108),Z6108,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3506,(R Z6808 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3789,Z6924,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1121,Z5243,Z7607,Z1121⟩,⟨Z1922,Z5712,Z1922,Z1922⟩,⟨(R Z2689 u20 20),Z6384,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z464 u12 12),Z4334,Z7079,(R Z464 u12 12)⟩,⟨Z1349,(R Z5370 u120 120),(R Z7768 u92 92),Z1349⟩,⟨Z2083,(R Z5813 u127 127),Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6562 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z703,Z4598,(R Z7252 u92 92),Z703⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5480 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5980,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6739,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z932,Z4975,(R Z7444 u92 92),Z932⟩,⟨Z1794,(R Z5595 u120 120),Z1794,Z1794⟩,⟨(R u121 Z2544 121),Z6184,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z6863,(R u65 Z23 65)⟩,⟨(R u84 Z1006 84),Z5025,Z7478,(R u84 Z1006 84)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨Z2610,Z6240,Z2610,Z2610⟩⟩,⟨⟨Z297,Z3841,Z6973,Z297⟩,⟨(R (R Z1204 u20 20) u23 23),Z5294,(R Z7650 u92 92),(R (R Z1204 u20 20) u23 23)⟩,⟨Z1963,Z5754,Z1963,Z1963⟩,⟨Z2766,Z6440,Z2766,Z2766⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4420 u127 127),Z7150,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1401,(R Z5407 u127 127),Z7830,Z1401⟩,⟨(R u108 Z2173 108),Z5839,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6628,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z799,(R Z4664 u120 120),Z7292,Z799⟩,⟨(R u1 Z1666 1),(R Z5505 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z6026,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6763,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,Z6887,(R u1 Z39 1)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5049,(R Z7528 u92 92),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u108 Z1855 108),(R Z5671 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2644,Z6294,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z365 71),Z4096,Z7011,(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z5312 u127 127),Z7707,(R u57 Z1254 57)⟩,⟨(R u71 Z2018 71),Z5779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z6482,Z2836,Z2836⟩⟩,⟨⟨(R Z624 u5 5),Z4488,Z7182,(R Z624 u5 5)⟩,⟨Z1495,(R Z5430 u127 127),Z1495,Z1495⟩,⟨(R u108 Z2224 108),(R Z5857 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3048 121),Z6684,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4706 u127 127),Z7334,(R u65 Z849 65)⟩,⟨Z1726,(R Z5541 u127 127),Z1726,Z1726⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3422,Z6785,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z6905,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z5209,(R Z7589 u92 92),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨Z2665,Z6348,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z4260,Z7059,(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5342,(R Z7749 u92 92),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2058,Z5798,Z2058,Z2058⟩,⟨Z2885,Z6526,Z2885,Z2885⟩⟩,⟨⟨Z680,(R Z4552 u127 127),Z7221,Z680⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u108 Z2279 108),Z5954,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3204 126),Z6723,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z897,Z4930,Z7381,Z897⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R Z2504 u128 128),Z6138,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3527,Z6812,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R Z6936 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z5251,Z7616,Z1126⟩,⟨Z1928,Z5723,Z1928,Z1928⟩,⟨(R u84 Z2701 84),Z6398,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z477 76),Z4346,Z7100,(R u76 Z477 76)⟩,⟨Z1367,(R Z5381 u127 127),Z7795,Z1367⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2950 121),Z6574,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z4612 u120 120),Z7262,(R u15 (R u7 Z713 7) 15)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨Z2330,Z5988,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6745,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4989,(R Z7448 u92 92),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1805,(R Z5614 u120 120),Z1805,Z1805⟩,⟨(R u121 Z2551 121),(R Z6194 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3581,(R Z6840 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,Z6868,(R u65 Z27 65)⟩,⟨(R u84 Z1015 84),Z5032,(R Z7491 u92 92),(R u84 Z1015 84)⟩,⟨(R Z1842 u44 44),Z5648,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2619,Z6250,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R Z6982 u92 92),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),Z5298,Z7665,(R u84 Z1209 84)⟩,⟨Z1969,(R Z5765 u120 120),Z1969,Z1969⟩,⟨Z2771,Z6448,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z583 76),Z4440,Z7156,(R u76 Z583 76)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5412 u120 120),Z7840,(R (R Z1420 u12 12) u20 20)⟩,⟨Z2200,(R Z5844 u120 120),Z2200,Z2200⟩,⟨(R u57 Z3019 57),Z6644,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z803 76),(R Z4672 u127 127),Z7298,(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z5513,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z6036,Z2396,Z2396⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z6891 u92 92),(R u1 Z43 1)⟩,⟨Z1062,(R Z5053 u127 127),Z7541,Z1062⟩,⟨(R u108 Z1861 108),Z5678,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2649,Z6308,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z369 71),Z4200,Z7029,(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5318,(R Z7735 u92 92),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),(R Z5783 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2850 u23 23) u39 39),Z6492,(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩⟩,⟨⟨Z644,Z4496,Z7194,Z644⟩,⟨Z1499,Z5434,Z1499,Z1499⟩,⟨Z2233,(R (R Z5861 u120 120) u127 127),Z2233,Z2233⟩,⟨(R Z3069 u127 127),Z6704,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4720 u127 127),(R Z7353 u92 92),(R u65 Z856 65)⟩,⟨Z1739,(R Z5550 u127 127),Z1739,Z1739⟩,⟨(R (R Z2451 u79 79) u127 127),Z6080,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3472,Z6791,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,Z6912,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R Z5219 u120 120),(R Z7594 u92 92),Z1104⟩,⟨Z1905,Z5700,Z1905,Z1905⟩,⟨Z2669,Z6358,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),(R Z4304 u120 120),Z7067,(R u65 Z428 65)⟩,⟨(R Z1336 u92 92),Z5347,(R Z7754 u92 92),(R Z1336 u92 92)⟩,⟨Z2071,(R Z5804 u120 120),Z2071,Z2071⟩,⟨(R u64 Z2896 64),(R Z6538 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z686,Z4572,Z7235,Z686⟩,⟨Z1560,(R Z5463 u127 127),Z1560,Z1560⟩,⟨(R u108 Z2285 108),Z5962,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3208 126),Z6728,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u84 Z903 84),Z4947,Z7406,(R u84 Z903 84)⟩,⟨Z1765,(R Z5578 u120 120),Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z6162,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z6820,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z267,Z3818,Z6940,Z267⟩,⟨(R u71 Z1161 71),Z5270,Z7625,(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5735 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2708 84),Z6408,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u76 Z482 76),Z4364,(R Z7129 u92 92),(R u76 Z482 76)⟩,⟨Z1384,Z5388,Z7803,Z1384⟩,⟨(R u121 Z2121 121),(R Z5822 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),Z6592,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z4622,Z7267,(R u15 (R u7 Z720 7) 15)⟩,⟨Z1623,(R Z5493 u127 127),Z1623,Z1623⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3317,Z6749,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z947 84),(R Z4999 u120 120),Z7454,(R u84 Z947 84)⟩,⟨Z1815,(R Z5622 u120 120),Z1815,Z1815⟩,⟨Z2576,Z6202,Z2576,Z2576⟩,⟨Z3586,(R Z6845 u92 92),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z6853,(R u1 Z7 1)⟩,⟨Z961,(R Z5011 u127 127),Z7466,Z961⟩,⟨Z1821,Z5634,Z1821,Z1821⟩,⟨(R (R Z2586 u54 54) u58 58),Z6214,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3829,Z6951,Z289⟩,⟨(R u71 Z1171 71),(R Z5282 u120 120),Z7634,(R u71 Z1171 71)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨Z2735,Z6418,Z2735,Z2735⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4392,(R Z7136 u92 92),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1389 u92 92),(R Z5400 u120 120),Z7817,(R Z1389 u92 92)⟩,⟨Z2136,(R Z5832 u120 120),Z2136,Z2136⟩,⟨(R u121 Z2959 121),Z6602,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u15 Z762 15),Z4644,Z7276,(R u15 Z762 15)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5498 u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨Z3323,Z6755,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z6876,(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5041 u127 127),Z7511,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨Z2630,Z6266,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z329 71),Z3875,(R Z6994 u92 92),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),Z5305,(R Z7688 u92 92),(R u84 Z1225 84)⟩,⟨Z1975,(R Z5771 u120 120),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6460,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,(R Z4460 u120 120),Z7165,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5417 u127 127),Z7852,(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),(R Z5850 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3030 57),Z6656,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4688,Z7318,(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5520 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2407,Z6050,Z2407,Z2407⟩,⟨Z3378,Z6772,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,Z6896,(R u65 Z65 65)⟩,⟨Z1074,Z5202,Z7571,Z1074⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨Z2658,Z6322,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z4224,Z7046,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5324 u120 120),(R Z7741 u92 92),(R u121 Z1280 121)⟩,⟨Z2047,(R Z5788 u127 127),Z2047,Z2047⟩,⟨(R (R Z2873 u120 120) u127 127),Z6508,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4512 u127 127),Z7207,(R Z651 u79 79)⟩,⟨(R u126 Z1539 126),(R Z5440 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2271 108),(R Z5866 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6714,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z882,(R Z4730 u127 127),(R Z7359 u92 92),Z882⟩,⟨Z1750,Z5562,Z1750,Z1750⟩,⟨Z2463,Z6094,Z2463,Z2463⟩,⟨Z3501,Z6801,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z3784,Z6919,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1115,(R Z5232 u120 120),Z7603,Z1115⟩,⟨Z1919,(R Z5705 u120 120),Z1919,Z1919⟩,⟨Z2678,Z6374,Z2678,Z2678⟩⟩,⟨⟨Z459,Z4320,Z7074,Z459⟩,⟨Z1341,Z5357,(R Z7761 u92 92),Z1341⟩,⟨(R Z2080 u120 120),(R Z5810 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),(R Z6552 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z700,Z4590,(R Z7249 u92 92),Z700⟩,⟨Z1581,Z5474,Z1581,Z1581⟩,⟨Z2295,Z5972,Z2295,Z2295⟩,⟨(R Z3237 u61 61),Z6736,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z909,(R Z4963 u120 120),Z7418,Z909⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5584 u120 120),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2538 121),Z6178,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z6827,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z6860,(R u65 Z20 65)⟩,⟨(R u84 Z1000 84),(R Z5020 u127 127),Z7473,(R u84 Z1000 84)⟩,⟨Z1828,Z5639,Z1828,Z1828⟩,⟨Z2602,Z6230,Z2602,Z2602⟩⟩,⟨⟨Z294,Z3837,(R Z6961 u92 92),Z294⟩,⟨Z1182,Z5290,(R Z7645 u92 92),Z1182⟩,⟨Z1960,(R Z5750 u120 120),Z1960,Z1960⟩,⟨Z2748,Z6430,Z2748,Z2748⟩⟩,⟨⟨(R Z545 u79 79),Z4408,Z7145,(R Z545 u79 79)⟩,⟨Z1393,Z5404,Z7824,Z1393⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5836 u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z796 76),Z4654,Z7284,(R u76 Z796 76)⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z5502 u127 127),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R u126 Z2384 126),Z6020,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3331,Z6759,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,Z6884,(R u1 Z36 1)⟩,⟨Z1032,(R Z5046 u127 127),(R Z7522 u92 92),Z1032⟩,⟨Z1851,(R Z5662 u127 127),Z1851,Z1851⟩,⟨Z2635,Z6284,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z362 71),Z4056,(R Z6999 u92 92),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5309 u127 127),(R Z7694 u92 92),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),(R Z5776 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z6472,Z2826,Z2826⟩⟩,⟨⟨(R u15 Z612 15),Z4474,Z7176,(R u15 Z612 15)⟩,⟨Z1485,Z5427,Z1485,Z1485⟩,⟨(R u108 Z2221 108),(R Z5854 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4698 u120 120),Z7329,(R u65 Z843 65)⟩,⟨Z1715,Z5535,Z1715,Z1715⟩,⟨(R u15 Z2420 15),Z6058,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3413,Z6779,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z6901,(R u65 Z69 65)⟩,⟨Z1079,Z5206,Z7585,Z1079⟩,⟨(R (R Z1895 u5 5) u39 39),Z5693,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z2662,Z6332,Z2662,Z2662⟩⟩,⟨⟨Z410,Z4240,Z7054,Z410⟩,⟨Z1302,Z5336,(R Z7746 u92 92),Z1302⟩,⟨(R (R Z2055 u8 8) u39 39),Z5794,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2877 u127 127),Z6516,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z657,Z4534,Z7212,Z657⟩,⟨(R u126 Z1545 126),Z5444,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5870 u120 120) u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3197 126),Z6718,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4924,Z7369,(R u84 Z891 84)⟩,⟨Z1757,Z5567,Z1757,Z1757⟩,⟨Z2489,Z6112,Z2489,Z2489⟩,⟨Z3517,Z6809,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3795,Z6925,(R u84 Z186 84)⟩,⟨Z1123,(R Z5244 u120 120),Z7612,Z1123⟩,⟨Z1923,(R Z5714 u120 120),Z1923,Z1923⟩,⟨(R Z2691 u20 20),Z6390,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u76 Z467 76),Z4340,Z7081,(R u76 Z467 76)⟩,⟨Z1351,Z5371,Z7779,Z1351⟩,⟨(R u57 Z2086 57),(R Z5814 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z6566 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z704,Z4600,(R Z7254 u92 92),Z704⟩,⟨(R (R Z1603 u79 79) u127 127),Z5484,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5982,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6740,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4976 u120 120),(R Z7445 u92 92),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1797,Z5596,Z1797,Z1797⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6834,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z6864,(R u65 Z24 65)⟩,⟨(R u84 Z1008 84),(R Z5026 u120 120),Z7481,(R u84 Z1008 84)⟩,⟨Z1837,(R Z5644 u120 120),Z1837,Z1837⟩,⟨Z2611,Z6244,Z2611,Z2611⟩⟩,⟨⟨Z298,Z3854,Z6974,Z298⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5295 u120 120),(R Z7651 u92 92),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1965,(R Z5758 u120 120),Z1965,Z1965⟩,⟨Z2767,Z6442,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z577 76),Z4422,Z7152,(R u76 Z577 76)⟩,⟨Z1407,Z5408,Z7831,Z1407⟩,⟨(R u108 Z2177 108),(R Z5840 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6632,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z800,Z4666,Z7293,Z800⟩,⟨(R u1 Z1672 1),(R Z5506 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z6028,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6764,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z6888,(R u1 Z40 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5050 u127 127),(R Z7529 u92 92),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1856,Z5672,Z1856,Z1856⟩,⟨Z2645,Z6296,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z366 71),Z4104,Z7014,(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z5315,Z7713,(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),(R Z5780 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2846 u39 39),Z6484,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z631,Z4490,Z7185,Z631⟩,⟨Z1496,Z5431,Z1496,Z1496⟩,⟨Z2226,Z5858,Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z6686,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4708 u127 127),Z7341,(R u65 Z851 65)⟩,⟨Z1728,Z5544,Z1728,Z1728⟩,⟨Z2438,Z6070,Z2438,Z2438⟩,⟨Z3427,Z6786,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z6909,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5215,(R Z7590 u92 92),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1900,(R Z5697 u127 127),Z1900,Z1900⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z4266,Z7060,(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5343,(R Z7751 u92 92),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2061,(R Z5799 u120 120),Z2061,Z2061⟩,⟨(R u64 Z2887 64),Z6530,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z683,Z4562,Z7222,Z683⟩,⟨Z1554,Z5452,Z1554,Z1554⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5956,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u126 Z3205 126),Z6724,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z899,Z4932,Z7390,Z899⟩,⟨Z1762,(R Z5571 u127 127),Z1762,Z1762⟩,⟨Z2507,Z6142,Z2507,Z2507⟩,⟨Z3530,Z6813,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,Z6937,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5255 u120 120),Z7621,Z1127⟩,⟨Z1931,(R Z5724 u127 127),Z1931,Z1931⟩,⟨(R u84 Z2702 84),Z6400,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z478 76),Z4350,(R Z7108 u92 92),(R u76 Z478 76)⟩,⟨Z1378,Z5383,Z7796,Z1378⟩,⟨(R u121 Z2115 121),Z5818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z4614,Z7263,(R u15 (R u7 Z714 7) 15)⟩,⟨Z1611,Z5489,Z1611,Z1611⟩,⟨Z2332,(R Z5990 u92 92),Z2332,Z2332⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6746,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4992,(R Z7450 u92 92),(R (R Z943 u3 3) u23 23)⟩,⟨Z1808,Z5615,Z1808,Z1808⟩,⟨Z2556,(R Z6196 u92 92),Z2556,Z2556⟩,⟨Z3582,(R Z6841 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,Z6869,(R u65 Z28 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5036,Z7498,(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1843 u44 44),(R Z5649 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2620,Z6252,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3862,Z6990,(R u71 Z322 71)⟩,⟨Z1210,Z5299,Z7668,Z1210⟩,⟨Z1971,Z5766,Z1971,Z1971⟩,⟨(R u126 Z2803 126),Z6450,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4442,Z7157,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1447,Z5413,Z7841,Z1447⟩,⟨Z2202,(R Z5846 u127 127),Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z6646,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z804,Z4674,Z7299,Z804⟩,⟨(R u65 Z1695 65),Z5514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z6892,(R u1 Z44 1)⟩,⟨Z1067,(R Z5054 u120 120),Z7543,Z1067⟩,⟨(R u108 Z1862 108),(R Z5679 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2651,(R Z6310 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z4204,Z7040,(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5319,(R Z7736 u92 92),(R u121 Z1274 121)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R (R Z2851 u23 23) u39 39),(R Z6494 u92 92),(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4502 u120 120),Z7195,(R Z646 u79 79)⟩,⟨(R u126 Z1530 126),Z5435,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2235,(R Z5862 u127 127),Z2235,Z2235⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨Z859,(R Z4722 u120 120),(R Z7354 u92 92),Z859⟩,⟨Z1741,Z5552,Z1741,Z1741⟩,⟨(R (R Z2452 u79 79) u127 127),Z6082,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3489,Z6792,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z6914,Z141⟩,⟨Z1105,Z5220,(R Z7595 u92 92),Z1105⟩,⟨Z1908,(R Z5701 u127 127),Z1908,Z1908⟩,⟨Z2671,(R Z6362 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z4308,Z7068,(R u65 Z430 65)⟩,⟨(R Z1337 u92 92),Z5348,(R Z7756 u92 92),(R Z1337 u92 92)⟩,⟨Z2074,Z5805,Z2074,Z2074⟩,⟨Z2897,(R Z6542 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z689,(R Z4578 u120 120),(R Z7238 u92 92),Z689⟩,⟨(R u15 Z1563 15),Z5464,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5964,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u126 Z3209 126),Z6729,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u84 Z904 84),Z4948,(R Z7413 u92 92),(R u84 Z904 84)⟩,⟨Z1767,(R Z5580 u127 127),Z1767,Z1767⟩,⟨(R u57 Z2518 57),Z6164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6822,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3821,Z6941,(R (R Z268 u5 5) u8 8)⟩,⟨(R u71 Z1163 71),(R Z5274 u120 120),Z7626,(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5736,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u84 Z2712 84),(R Z6410 u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z491,(R Z4366 u127 127),(R Z7130 u92 92),Z491⟩,⟨Z1385,(R Z5389 u127 127),Z7806,Z1385⟩,⟨(R u121 Z2125 121),Z5826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z6594,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z4624,Z7269,(R u15 (R u7 Z722 7) 15)⟩,⟨(R u64 Z1624 64),Z5494,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2342,Z5998,Z2342,Z2342⟩,⟨Z3318,Z6750,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z948 84),Z5000,Z7459,(R u84 Z948 84)⟩,⟨Z1816,Z5623,Z1816,Z1816⟩,⟨(R (R Z2581 u54 54) u58 58),Z6204,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3587,(R Z6846 u92 92),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z6856,(R u1 Z17 1)⟩,⟨Z969,Z5012,Z7468,Z969⟩,⟨Z1822,(R Z5635 u120 120),Z1822,Z1822⟩,⟨Z2589,Z6216,Z2589,Z2589⟩⟩,⟨⟨Z291,Z3830,Z6952,Z291⟩,⟨(R u71 Z1172 71),Z5283,Z7641,(R u71 Z1172 71)⟩,⟨Z1955,(R Z5744 u120 120),Z1955,Z1955⟩,⟨(R (R Z2740 u54 54) u61 61),Z6422,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),Z4396,Z7138,(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),Z5401,Z7818,(R Z1390 u92 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5833,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6606,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4648 u127 127),Z7278,(R u15 Z768 15)⟩,⟨(R (R Z1655 u92 92) u128 128),Z5499,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u126 Z2377 126),Z6010,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z6756,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z6877,(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5042,(R Z7512 u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨Z2632,Z6268,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R Z6995 u92 92),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z5306 u127 127),(R Z7690 u92 92),(R Z1232 u120 120)⟩,⟨Z1976,Z5772,Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6462,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u15 Z602 15),Z4464,Z7166,(R u15 Z602 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5420,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2216 108),(R (R Z5851 u120 120) u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3031 57),Z6662,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4692 u127 127),Z7320,(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5525,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u15 Z2411 15),Z6052,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3380,Z6774,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z6898,(R u65 Z66 65)⟩,⟨Z1075,Z5203,Z7575,Z1075⟩,⟨Z1879,(R Z5690 u120 120),Z1879,Z1879⟩,⟨Z2659,Z6324,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z395 1),Z4228,Z7048,(R u1 Z395 1)⟩,⟨Z1282,Z5325,(R Z7742 u92 92),Z1282⟩,⟨(R (R Z2052 u8 8) u39 39),Z5789,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2874 u120 120),Z6510,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z652,Z4528,Z7208,Z652⟩,⟨(R u126 Z1541 126),Z5441,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5867 u120 120) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6715,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z884,(R Z4732 u127 127),(R Z7360 u92 92),Z884⟩,⟨Z1752,(R Z5563 u120 120),Z1752,Z1752⟩,⟨(R u64 Z2474 64),Z6100,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3503,Z6803,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z3786,(R Z6922 u92 92),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1118,Z5233,Z7604,Z1118⟩,⟨Z1920,(R (R Z5706 u120 120) u127 127),Z1920,Z1920⟩,⟨Z2680,Z6380,Z2680,Z2680⟩⟩,⟨⟨(R Z461 u12 12),Z4322,Z7075,(R Z461 u12 12)⟩,⟨Z1346,Z5358,(R Z7762 u92 92),Z1346⟩,⟨(R Z2081 u120 120),(R Z5811 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2941 57),(R Z6558 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z701,Z4594,(R Z7250 u92 92),Z701⟩,⟨Z1584,(R Z5478 u120 120),Z1584,Z1584⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6737,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z915,Z4964,Z7429,Z915⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5585 u120 120) u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6828,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z6861,(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),Z5022,Z7474,(R u84 Z1002 84)⟩,⟨Z1830,(R Z5640 u120 120),Z1830,Z1830⟩,⟨Z2607,Z6232,Z2607,Z2607⟩⟩,⟨⟨Z295,Z3839,Z6968,Z295⟩,⟨Z1197,Z5292,(R Z7647 u92 92),Z1197⟩,⟨Z1961,(R (R Z5751 u120 120) u127 127),Z1961,Z1961⟩,⟨Z2757,Z6432,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z573 76),(R Z4412 u120 120),Z7147,(R u76 Z573 76)⟩,⟨Z1395,(R Z5405 u120 120),Z7825,Z1395⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5837 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z6622,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z797 76),Z4660,Z7285,(R u76 Z797 76)⟩,⟨Z1659,(R Z5503 u120 120),Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z6022,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,Z6761,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z6885,(R u1 Z37 1)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5047,(R Z7525 u92 92),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u108 Z1852 108),(R Z5669 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2640,Z6288,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z363 71),Z4072,(R Z7000 u92 92),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5310 u120 120),(R Z7696 u92 92),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z6474,Z2827,Z2827⟩⟩,⟨⟨(R u15 Z615 15),Z4478,(R Z7178 u92 92),(R u15 Z615 15)⟩,⟨Z1487,(R Z5428 u120 120),Z1487,Z1487⟩,⟨(R u108 Z2222 108),Z5855,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4700 u120 120),Z7332,(R u65 Z845 65)⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨Z2428,Z6060,Z2428,Z2428⟩,⟨Z3415,Z6780,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z6903,(R u65 Z70 65)⟩,⟨Z1082,(R Z5207 u127 127),Z7587,Z1082⟩,⟨(R (R Z1897 u5 5) u39 39),Z5694,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2663,Z6340,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z4248,Z7055,(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5337 u120 120),(R Z7747 u92 92),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2056 u8 8),Z5796,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2883 64),Z6522,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z663,(R Z4544 u120 120),(R Z7217 u92 92),Z663⟩,⟨(R u126 Z1546 126),Z5445,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5871 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3198 126),(R Z6721 u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u84 Z892 84),Z4927,Z7372,(R u84 Z892 84)⟩,⟨Z1759,Z5568,Z1759,Z1759⟩,⟨(R u108 Z2491 108),Z6126,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3519,Z6810,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3799,Z6932,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1124,Z5245,Z7613,Z1124⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2694,Z6392,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z469 76),Z4342,Z7092,(R u76 Z469 76)⟩,⟨Z1358,(R Z5379 u120 120),Z7780,Z1358⟩,⟨(R u57 Z2089 57),(R (R Z5815 u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6568 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z4602,(R Z7255 u92 92),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5486,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2323,Z5984,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6741,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4984,(R Z7446 u92 92),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1799,(R Z5605 u120 120),Z1799,Z1799⟩,⟨(R u121 Z2548 121),Z6190,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6838,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z6866,(R u65 Z25 65)⟩,⟨(R u84 Z1009 84),Z5027,Z7482,(R u84 Z1009 84)⟩,⟨(R Z1839 u44 44),Z5645,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2612,Z6246,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z318 71),Z3858,Z6980,(R u71 Z318 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5296,Z7659,(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z1966,Z5759,Z1966,Z1966⟩,⟨Z2769,Z6444,Z2769,Z2769⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4424,Z7153,(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5409 u120 120),Z7832,(R (R Z1415 u12 12) u20 20)⟩,⟨Z2187,(R Z5842 u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6634,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4668,Z7294,(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z6030,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6765,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z6889,(R u1 Z41 1)⟩,⟨Z1058,(R Z5051 u120 120),(R Z7530 u92 92),Z1058⟩,⟨(R u108 Z1858 108),Z5673,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,Z6300,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z367 71),Z4116,Z7017,(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z5316,Z7717,(R u121 Z1268 121)⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2848 u23 23) u39 39),Z6486,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩⟩,⟨⟨Z632,Z4492,Z7187,Z632⟩,⟨Z1497,Z5432,Z1497,Z1497⟩,⟨Z2230,(R Z5859 u127 127),Z2230,Z2230⟩,⟨(R u121 Z3059 121),Z6688,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4712 u120 120),Z7342,(R u65 Z853 65)⟩,⟨Z1729,Z5547,Z1729,Z1729⟩,⟨(R Z2449 u79 79),Z6074,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3446,Z6787,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3773,Z6910,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,(R Z7591 u92 92),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,Z5698,Z1902,Z1902⟩,⟨Z2667,Z6352,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z4272,Z7061,(R u65 Z424 65)⟩,⟨Z1319,Z5344,(R Z7752 u92 92),Z1319⟩,⟨Z2067,Z5800,Z2067,Z2067⟩,⟨Z2888,Z6532,Z2888,Z2888⟩⟩,⟨⟨Z684,Z4564,Z7224,Z684⟩,⟨(R u15 Z1556 15),(R Z5461 u120 120),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5958,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3206 126),Z6725,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u84 Z901 84),(R Z4934 u120 120),(R Z7401 u92 92),(R u84 Z901 84)⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z6148,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z6815,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z6938,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5256,Z7622,Z1128⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨Z2706,Z6404,Z2706,Z2706⟩⟩,⟨⟨(R u76 Z479 76),(R Z4358 u120 120),Z7111,(R u76 Z479 76)⟩,⟨Z1379,Z5384,Z7798,Z1379⟩,⟨(R u121 Z2117 121),Z5819,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z4616,Z7265,(R u15 (R u7 Z716 7) 15)⟩,⟨Z1612,(R Z5491 u120 120),Z1612,Z1612⟩,⟨Z2334,(R Z5992 u92 92),Z2334,Z2334⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6747,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u84 Z944 84),Z4993,(R Z7451 u92 92),(R u84 Z944 84)⟩,⟨Z1813,(R Z5616 u127 127),Z1813,Z1813⟩,⟨Z2560,Z6198,Z2560,Z2560⟩,⟨Z3583,(R Z6842 u92 92),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3658,Z6871,(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5037,(R Z7502 u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1844 u44 44),(R Z5650 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2623,(R Z6256 u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),Z3864,Z6991,(R u71 Z325 71)⟩,⟨(R u84 Z1213 84),(R Z5300 u120 120),Z7671,(R u84 Z1213 84)⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z6452,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4452,Z7158,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1461,(R Z5414 u127 127),Z7842,Z1461⟩,⟨Z2207,(R Z5847 u120 120),Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z6650,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z808 u79 79),Z4676,Z7300,(R Z808 u79 79)⟩,⟨(R u65 Z1698 65),Z5517,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6042,Z2402,Z2402⟩,⟨Z3372,(R Z6769 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z6893,(R u1 Z45 1)⟩,⟨Z1070,(R (R Z5055 u120 120) u127 127),Z7547,Z1070⟩,⟨Z1863,Z5680,Z1863,Z1863⟩,⟨Z2652,Z6314,Z2652,Z2652⟩⟩,⟨⟨Z386,Z4212,(R Z7043 u92 92),Z386⟩,⟨(R u121 Z1276 121),Z5320,(R Z7738 u92 92),(R u121 Z1276 121)⟩,⟨Z2041,(R Z5785 u127 127),Z2041,Z2041⟩,⟨Z2863,Z6500,Z2863,Z2863⟩⟩,⟨⟨(R Z647 u79 79),(R Z4504 u120 120),Z7197,(R Z647 u79 79)⟩,⟨(R u126 Z1533 126),Z5436,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2241,(R Z5863 u120 120),Z2241,Z2241⟩,⟨(R u64 Z3089 64),Z6708,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z864,(R Z4724 u120 120),(R Z7355 u92 92),Z864⟩,⟨Z1743,(R Z5556 u120 120),Z1743,Z1743⟩,⟨(R (R Z2453 u79 79) u127 127),Z6084,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3495,Z6797,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z3780,Z6915,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1107,(R Z5221 u127 127),(R Z7596 u92 92),Z1107⟩,⟨Z1909,(R Z5702 u120 120),Z1909,Z1909⟩,⟨Z2672,Z6366,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u127 127),Z7069,(R u65 Z431 65)⟩,⟨(R Z1338 u92 92),(R Z5349 u120 120),(R Z7757 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2077 u120 120),(R Z5806 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 Z2898 64),(R Z6546 u92 92),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z692,(R Z4580 u120 120),Z7239,Z692⟩,⟨Z1566,Z5469,Z1566,Z1566⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5966,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6731,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u84 Z905 84),(R Z4949 u120 120),Z7415,(R u84 Z905 84)⟩,⟨Z1773,(R Z5581 u120 120),Z1773,Z1773⟩,⟨(R u57 Z2521 57),Z6168,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z6823,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z3823,Z6944,(R (R Z269 u5 5) u8 8)⟩,⟨(R u71 Z1165 71),Z5275,Z7630,(R u71 Z1165 71)⟩,⟨Z1951,(R Z5737 u127 127),Z1951,Z1951⟩,⟨(R Z2713 u120 120),(R Z6412 u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z493,(R Z4368 u127 127),(R Z7132 u92 92),Z493⟩,⟨Z1386,Z5395,Z7809,Z1386⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z6596,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z4630,Z7272,(R u15 (R u7 Z723 7) 15)⟩,⟨Z1634,Z5495,Z1634,Z1634⟩,⟨Z2344,Z6002,Z2344,Z2344⟩,⟨Z3319,Z6751,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z950 84),(R Z5001 u127 127),Z7461,(R u84 Z950 84)⟩,⟨Z1817,Z5628,Z1817,Z1817⟩,⟨(R (R Z2582 u54 54) u58 58),Z6206,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,(R Z6847 u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3613,Z6857,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z997 84),Z5016,Z7469,(R u84 Z997 84)⟩,⟨Z1824,Z5636,Z1824,Z1824⟩,⟨Z2596,Z6224,Z2596,Z2596⟩⟩,⟨⟨Z292,Z3833,Z6954,Z292⟩,⟨(R u71 Z1174 71),(R Z5284 u127 127),Z7642,(R u71 Z1174 71)⟩,⟨Z1956,Z5745,Z1956,Z1956⟩,⟨(R (R Z2741 u54 54) u61 61),Z6424,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z4400,Z7142,(R u76 Z529 76)⟩,⟨(R Z1391 u92 92),(R Z5402 u127 127),Z7821,(R Z1391 u92 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5834 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6610,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4650,Z7281,(R (R Z784 u8 8) u12 12)⟩,⟨(R Z1656 u128 128),(R Z5500 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2380 126),Z6012,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,Z6881,(R u65 Z34 65)⟩,⟨Z1023,(R Z5044 u120 120),Z7520,Z1023⟩,⟨(R u108 Z1849 108),(R Z5660 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2633,Z6272,Z2633,Z2633⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3881,(R Z6996 u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨Z1235,(R Z5307 u120 120),(R Z7691 u92 92),Z1235⟩,⟨(R u71 Z2007 71),(R Z5773 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2821 u120 120),Z6466,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4468 u127 127),Z7170,(R u15 Z603 15)⟩,⟨Z1475,Z5423,Z1475,Z1475⟩,⟨(R u108 Z2217 108),(R Z5852 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3032 57),Z6664,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4694,(R Z7322 u92 92),(R u1 Z825 1)⟩,⟨Z1706,Z5528,Z1706,Z1706⟩,⟨Z2413,Z6054,Z2413,Z2413⟩,⟨Z3410,Z6777,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z6899,(R u65 Z67 65)⟩,⟨Z1076,Z5204,Z7577,Z1076⟩,⟨(R (R Z1893 u5 5) u39 39),Z5691,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2660,Z6328,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z396 1),Z4232,Z7050,(R u1 Z396 1)⟩,⟨Z1288,(R Z5326 u127 127),(R Z7743 u92 92),Z1288⟩,⟨(R (R Z2053 u8 8) u39 39),Z5791,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6512,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z653,Z4530,Z7209,Z653⟩,⟨(R u126 Z1542 126),(R Z5442 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2273 108),(R Z5868 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6716,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4922,(R Z7361 u92 92),(R Z885 u20 20)⟩,⟨Z1754,(R Z5565 u127 127),Z1754,Z1754⟩,⟨(R u108 Z2485 108),Z6104,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z6806,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3787,Z6923,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1119,(R Z5234 u127 127),Z7605,Z1119⟩,⟨Z1921,(R Z5707 u127 127),Z1921,Z1921⟩,⟨Z2683,Z6382,Z2683,Z2683⟩⟩,⟨⟨(R Z462 u12 12),Z4330,Z7077,(R Z462 u12 12)⟩,⟨Z1347,Z5361,(R Z7767 u92 92),Z1347⟩,⟨(R Z2082 u120 120),Z5812,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2945 57),(R Z6560 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z702,Z4596,(R Z7251 u92 92),Z702⟩,⟨(R Z1600 u79 79),Z5479,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5978,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6738 u92 92),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z917,(R Z4965 u127 127),Z7437,Z917⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5586 u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6830,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z6862,(R u65 Z22 65)⟩,⟨(R u84 Z1003 84),Z5023,Z7477,(R u84 Z1003 84)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨Z2608,Z6236,Z2608,Z2608⟩⟩,⟨⟨Z296,Z3840,(R Z6972 u92 92),Z296⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5293,(R Z7649 u92 92),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z1962,(R Z5752 u127 127),Z1962,Z1962⟩,⟨Z2761,Z6438,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z574 76),Z4416,Z7149,(R u76 Z574 76)⟩,⟨Z1398,Z5406,Z7826,Z1398⟩,⟨(R u108 Z2164 108),Z5838,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z798,(R Z4662 u120 120),Z7286,Z798⟩,⟨(R u1 Z1663 1),Z5504,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z6024,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,Z6762,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z6886,(R u1 Z38 1)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5048 u120 120),(R Z7526 u92 92),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 Z1853 108),Z5670,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2642,Z6292,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z364 71),Z4074,Z7001,(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R (R Z5311 u120 120) u127 127),Z7698,(R u57 Z1253 57)⟩,⟨(R u71 Z2016 71),(R Z5778 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,Z6476,Z2830,Z2830⟩⟩,⟨⟨Z618,Z4486,Z7181,Z618⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨(R u108 Z2223 108),(R Z5856 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3047 121),Z6682,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R Z7333 u92 92),(R u65 Z847 65)⟩,⟨Z1724,Z5538,Z1724,Z1724⟩,⟨Z2429,(R Z6062 u92 92),Z2429,Z2429⟩,⟨Z3417,(R Z6783 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z6904,(R u65 Z71 65)⟩,⟨Z1088,Z5208,(R Z7588 u92 92),Z1088⟩,⟨Z1898,(R Z5695 u120 120),Z1898,Z1898⟩,⟨Z2664,Z6342,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),(R Z4252 u127 127),(R Z7058 u92 92),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5341,(R Z7748 u92 92),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2057,Z5797,Z2057,Z2057⟩,⟨Z2884,Z6524,Z2884,Z2884⟩⟩,⟨⟨Z679,Z4548,Z7220,Z679⟩,⟨Z1547,Z5446,Z1547,Z1547⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5872 u120 120) u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3199 126),Z6722,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u84 Z894 84),Z4928,Z7375,(R u84 Z894 84)⟩,⟨Z1760,(R Z5569 u120 120),Z1760,Z1760⟩,⟨(R u108 Z2498 108),Z6136,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3521,Z6811,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,Z6933,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5246 u127 127),Z7615,Z1125⟩,⟨Z1925,(R Z5722 u120 120),Z1925,Z1925⟩,⟨(R u84 Z2696 84),Z6394,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z473,Z4344,(R Z7097 u92 92),Z473⟩,⟨Z1363,Z5380,Z7781,Z1363⟩,⟨(R u57 Z2095 57),(R Z5816 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6570,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z4610 u120 120),(R Z7256 u92 92),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5487 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2325,Z5986,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6743,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z4988 u120 120),(R Z7447 u92 92),(R (R Z941 u3 3) u20 20)⟩,⟨Z1803,Z5606,Z1803,Z1803⟩,⟨(R u121 Z2550 121),Z6192,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z6839 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z6867,(R u65 Z26 65)⟩,⟨(R u84 Z1012 84),Z5031,Z7488,(R u84 Z1012 84)⟩,⟨(R Z1840 u44 44),(R Z5647 u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3859,Z6981,(R u71 Z319 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5297 u127 127),Z7662,(R (R Z1208 u8 8) u20 20)⟩,⟨Z1968,(R Z5760 u127 127),Z1968,Z1968⟩,⟨Z2770,Z6446,Z2770,Z2770⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4436,Z7155,(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5410,Z7835,(R (R Z1419 u12 12) u20 20)⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨Z3018,Z6636,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z802 76),(R Z4670 u127 127),(R Z7297 u92 92),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6032,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6766,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z6890,(R u1 Z42 1)⟩,⟨Z1060,Z5052,Z7539,Z1060⟩,⟨(R u108 Z1859 108),(R Z5677 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2647,Z6304,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z368 71),(R Z4120 u127 127),Z7020,(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5317,(R Z7734 u92 92),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),(R Z5782 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2849 u23 23) u39 39),Z6490,(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩⟩,⟨⟨Z635,Z4494,(R Z7192 u92 92),Z635⟩,⟨Z1498,Z5433,Z1498,Z1498⟩,⟨Z2232,(R Z5860 u120 120),Z2232,Z2232⟩,⟨(R u121 Z3060 121),Z6702,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4716,Z7344,(R u65 Z854 65)⟩,⟨Z1735,(R Z5548 u120 120),Z1735,Z1735⟩,⟨(R (R Z2450 u79 79) u127 127),Z6076,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3471,Z6788,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,Z6911,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5218,(R Z7592 u92 92),Z1103⟩,⟨Z1903,(R Z5699 u120 120),Z1903,Z1903⟩,⟨Z2668,Z6354,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z4296,Z7065,(R u65 Z427 65)⟩,⟨Z1322,Z5345,(R Z7753 u92 92),Z1322⟩,⟨Z2069,(R Z5801 u127 127),Z2069,Z2069⟩,⟨(R u64 Z2895 64),(R Z6536 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z685,Z4566,Z7225,Z685⟩,⟨Z1557,Z5462,Z1557,Z1557⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5960,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z3207 126),Z6726,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u84 Z902 84),(R Z4936 u127 127),Z7404,(R u84 Z902 84)⟩,⟨Z1764,Z5577,Z1764,Z1764⟩,⟨(R u57 Z2512 57),Z6150,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6817,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z6939,Z247⟩,⟨(R u71 Z1158 71),Z5261,Z7624,(R u71 Z1158 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5733,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2707 84),Z6406,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4360 u120 120),(R Z7128 u92 92),(R u76 Z480 76)⟩,⟨Z1381,(R Z5387 u120 120),Z7801,Z1381⟩,⟨(R u121 Z2119 121),(R Z5820 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z6584,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z4618 u127 127),Z7266,(R u15 (R u7 Z719 7) 15)⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6748,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u84 Z945 84),Z4997,(R Z7452 u92 92),(R u84 Z945 84)⟩,⟨Z1814,Z5618,Z1814,Z1814⟩,⟨Z2563,Z6200,Z2563,Z2563⟩,⟨Z3585,(R Z6843 u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,Z6872,(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R Z5039 u120 120),Z7503,(R u84 Z1019 84)⟩,⟨Z1845,(R (R Z5651 u120 120) u127 127),Z1845,Z1845⟩,⟨Z2625,Z6260,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R Z6992 u92 92),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z5303,Z7672,(R u84 Z1219 84)⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,⟨(R u126 Z2807 126),(R Z6454 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4456,Z7160,(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5415 u120 120),Z7846,(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),Z5848,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z811,(R Z4682 u120 120),Z7306,Z811⟩,⟨(R u65 Z1700 65),(R Z5518 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,Z6044,Z2404,Z2404⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z6894,(R u65 Z62 65)⟩,⟨Z1072,(R Z5056 u127 127),Z7550,Z1072⟩,⟨(R u108 Z1864 108),(R Z5686 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2655,Z6316,Z2655,Z2655⟩⟩,⟨⟨Z387,Z4216,Z7044,Z387⟩,⟨(R u121 Z1277 121),Z5322,(R Z7739 u92 92),(R u121 Z1277 121)⟩,⟨Z2042,(R Z5786 u120 120),Z2042,Z2042⟩,⟨Z2864,Z6502,Z2864,Z2864⟩⟩,⟨⟨(R Z649 u79 79),Z4508,Z7200,(R Z649 u79 79)⟩,⟨(R u126 Z1535 126),Z5438,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2269 108),Z5864,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6710,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z869,(R (R Z4726 u120 120) u127 127),(R Z7356 u92 92),Z869⟩,⟨Z1744,Z5557,Z1744,Z1744⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3782,Z6916,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1108,Z5222,Z7598,Z1108⟩,⟨Z1911,Z5703,Z1911,Z1911⟩,⟨Z2674,Z6368,Z2674,Z2674⟩⟩,⟨⟨Z436,(R Z4312 u127 127),(R Z7072 u92 92),Z436⟩,⟨Z1339,Z5350,(R Z7758 u92 92),Z1339⟩,⟨Z2078,(R Z5808 u120 120),Z2078,Z2078⟩,⟨(R Z2901 u54 54),(R Z6548 u92 92),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z693,Z4584,Z7245,Z693⟩,⟨(R u15 Z1569 15),(R Z5470 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5968,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 Z3219 64),Z6732,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u84 Z906 84),Z4954,Z7416,(R u84 Z906 84)⟩,⟨Z1779,Z5582,Z1779,Z1779⟩,⟨Z2530,Z6172,Z2530,Z2530⟩,⟨Z3551,Z6824,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z3824,Z6945,(R (R Z270 u5 5) u8 8)⟩,⟨(R u71 Z1167 71),(R Z5276 u127 127),Z7631,(R u71 Z1167 71)⟩,⟨Z1952,Z5738,Z1952,Z1952⟩,⟨Z2719,Z6414,Z2719,Z2719⟩⟩,⟨⟨Z509,Z4372,(R Z7134 u92 92),Z509⟩,⟨Z1387,Z5398,Z7810,Z1387⟩,⟨(R u121 Z2128 121),(R Z5829 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z6598,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z4636,Z7273,(R u15 (R u7 Z725 7) 15)⟩,⟨Z1635,(R Z5496 u120 120),Z1635,Z1635⟩,⟨Z2345,Z6004,Z2345,Z2345⟩,⟨Z3320,Z6752,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z952 84),Z5007,Z7462,(R u84 Z952 84)⟩,⟨Z1818,Z5630,Z1818,Z1818⟩,⟨(R Z2584 u58 58),Z6208,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,Z6849,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39196 ok39196)
