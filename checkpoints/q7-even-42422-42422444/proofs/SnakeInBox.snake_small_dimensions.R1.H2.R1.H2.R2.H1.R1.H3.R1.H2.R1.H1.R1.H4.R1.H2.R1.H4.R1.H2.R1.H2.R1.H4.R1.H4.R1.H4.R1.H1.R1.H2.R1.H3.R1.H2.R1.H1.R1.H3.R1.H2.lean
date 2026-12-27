import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s23735 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 1008922872280514644) (lf 11611185285) (lf 11611185285)) (lf 51133264076869) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 963864884968865836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 8456634470) (lf 3691421747) (lf 3691421747)) (lf 6510321749) (lf 3342673)) (node (node (lf 83417800140907063963435012) (lf 98963563528244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 1103489671851704356) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3441023)) (node (node (lf 33537319477275) (lf 15704342618) (lf 33537319477275) (lf 33537319477275)) (node (lf 51132727140421) (lf 7969759128750899150860) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 94568200896536))) (node (node (node (lf 1335443) (lf 7822338307344378200092) (lf 1335443) (lf 1335443)) (node (lf 1450121) (lf 117656200626262) (lf 1450121) (lf 1450121)) (lf 9003002018649834291348) (lf 3195157)) (node (node (lf 1187979) (lf 94566053969964) (lf 1187979) (lf 1187979)) (node (lf 4094074901) (lf 1103466580228128776) (lf 4094074901) (lf 4094074901)) (lf 69825364451415) (lf 3408225)) (node (node (lf 117110136283269) (lf 12214845494) (lf 117110136283269) (lf 117110136283269)) (node (lf 1613893) (lf 1103512761998884906) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 954862086377865268)) (node (node (lf 8117288054694580748428) (lf 983142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707854109071898083468) (lf 7969903257133114802212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147479) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 85770363519004) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 117656200872022) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3195179)) (node (node (lf 5435957257) (lf 12080578612) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 720652914447876108) (lf 3691307031) (lf 3691307031)) (lf 12986944727638820388896) (lf 3457387)) (node (node (lf 963870385950048390) (lf 100063612108854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736546106338197510) (lf 1103492972534120516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856929895) (lf 14362435670)) (node (node (lf 53328528744465) (lf 1008918473160212556) (lf 53328528744465) (lf 53328528744465)) (lf 13893198023) (lf 1007709) (lf 954846691403137048))) (node (node (node (lf 1188963496369373188) (lf 11543560236) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879702695) (lf 123153758847072) (lf 11879702695) (lf 11879702695)) (lf 14564384921) (lf 3277119)) (node (node (lf 3422773267) (lf 8265105214304626065460) (lf 3422773267) (lf 3422773267)) (node (lf 12819194011) (lf 1103503964563554326) (lf 12819194011) (lf 12819194011)) (lf 6913040483) (lf 3424633)) (node (node (lf 84122774184073) (lf 14227914836) (lf 84122774184073) (lf 84122774184073)) (node (lf 58829979623499) (lf 1103512765488545886) (lf 58829979623499) (lf 58829979623499)) (lf 1007735) (lf 112159515148364)) (node (node (lf 12013838499) (lf 112158642733132) (lf 12013838499) (lf 12013838499)) (lf 15101206673) (lf 1810621) (lf 83570400722968)))) (node (node (node (node (lf 548899) (lf 819740902141902876) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 116556286427220) (lf 1368103) (lf 1368103)) (lf 102762974726248130400632900) (lf 3326217)) (node (node (lf 112710479126669) (lf 1008900881242652716) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 8456700016) (lf 12148170915) (lf 12148170915)) (lf 6241820701) (lf 3473749)) (node (node (lf 99516339626131) (lf 98964100481076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1597507) (lf 1103500666968145956) (lf 1597507) (lf 1597507)) (lf 109412288176133265261609002) (lf 810731505138958360)) (node (node (lf 85837127663781805736280084) (lf 15033204832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100344827939107644646129676) (lf 7969714098252183502870) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1728691) (lf 774702706307989528))) (node (node (node (lf 872488965) (lf 918820093944234012) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 1008923971792142422) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 52232775721031) (lf 3162395)) (node (node (lf 1695883) (lf 819754094939258932) (lf 1695883) (lf 1695883)) (node (lf 99517816152213) (lf 1103475376321282056) (lf 99517816152213) (lf 99517816152213)) (lf 123710025162959) (lf 3375461)) (node (node (lf 7822230220957683957892) (lf 954863183272247350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11953868503918561476612) (lf 1103492971191943216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7315742765) (lf 12214919222)) (node (node (lf 8117414157133615890572) (lf 15704506474) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6376005711) (lf 7969849215037097885734) (lf 6376005711) (lf 6376005711)) (lf 8523800631) (lf 123155503644696))) (node (node (node (lf 7231862348606289805445) (lf 98967589650476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 123153356161114) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769431) (lf 3178801)) (node (node (lf 9731940489) (lf 918833286070501428) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 1103486371706159116) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 141302345490593) (lf 3408241)) (node (node (lf 1677910025) (lf 13690945612) (lf 1677910025) (lf 1677910025)) (node (lf 14430101703) (lf 1103492972668338246) (lf 14430101703) (lf 14430101703)) (lf 69826438324303) (lf 1106022)) (node (node (lf 123705863938201) (lf 1008918473428697164) (lf 123705863938201) (lf 123705863938201)) (lf 16040714439) (lf 892989) (lf 963853889852588056))) (node (node (node (lf 10268844169) (lf 11543756844) (lf 10268844169) (lf 10268844169)) (node (lf 12819226795) (lf 123153356292192) (lf 12819226795) (lf 12819226795)) (lf 15101272217) (lf 3195205)) (node (node (lf 14161191059) (lf 963869284760207412) (lf 14161191059) (lf 14161191059)) (node (lf 103366039781530) (lf 1103496268250480666) (lf 103366039781530) (lf 103366039781530)) (lf 15772442787) (lf 3187075)) (node (node (lf 972865490711134356) (lf 14228111444) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 113813212455107) (lf 5903633718300100444168) (lf 113813212455107) (lf 113813212455107)) (lf 1007715) (lf 1008923973604081750)) (node (node (lf 15235113123) (lf 963886876006727764) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 14093884496544902529086) (lf 83570937610264)))) (node (node (node (node (lf 1335429) (lf 10469720092) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1053958869091172436) (lf 12282290339) (lf 12282290339)) (lf 102762974726248130400518164) (lf 3293453)) (node (node (lf 112711552835717) (lf 1053936877919043628) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 134700510175258) (lf 12282388627) (lf 12282388627)) (lf 15101304989) (lf 3490135)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161584323) (lf 1103492970520854566) (lf 14161584323) (lf 14161584323)) (lf 130307900334251) (lf 819740903416971292)) (node (node (lf 88521223397517) (lf 15033368672) (lf 88521223397517) (lf 88521223397517)) (node (lf 130306155323589) (lf 7969849206241004863510) (lf 130306155323589) (lf 130306155323589)) (lf 958565) (lf 810731503327019032))) (node (node (node (lf 1409392645) (lf 963856090218020892) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 117655261184086) (lf 129204227498147) (lf 129204227498147)) (lf 118211661586583) (lf 3522845)) (node (node (lf 927837190414745734) (lf 116560312827956) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9002857884217955877012) (lf 1103490769484300296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123160269340878) (lf 3506533)) (node (node (lf 84022336846697872777953286) (lf 963870383869182006) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289283) (lf 1103512762401538096) (lf 117111747289283) (lf 117111747289283)) (lf 7315693645) (lf 13690830855)) (node (node (lf 4228112411) (lf 954875277229064268) (lf 4228112411) (lf 4228112411)) (lf 7449731147) (lf 16577650871) (lf 10201464856))) (node (node (node (lf 581639) (lf 7822239236948668891180) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8053899354) (lf 97318390243469) (lf 97318390243469)) (lf 53332287332377) (lf 3309873)) (node (node (lf 10805715081) (lf 918833288486420532) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1103496267310956556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 141302345441441) (lf 3359091)) (node (node (lf 1677893641) (lf 128656551526476) (lf 1677893641) (lf 1677893641)) (node (lf 1712325) (lf 1103512763877933126) (lf 1712325) (lf 1712325)) (lf 131407344681134) (lf 983047)) (node (node (lf 123156108116112) (lf 112157703045196) (lf 123156108116112) (lf 123156108116112)) (lf 12396644407632502292496) (lf 2105581) (lf 1008889885857890328))) (node (node (node (lf 352267) (lf 918828890037256236) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8456552548) (lf 16040583343) (lf 16040583343)) (lf 104576584825608357357961242) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 1008905279423381556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 1103489671583268896) (lf 4094074909) (lf 4094074909)) (lf 13134604257418382426148) (lf 3416479)) (node (node (lf 1269787) (lf 14362132566) (lf 1269787) (lf 1269787)) (node (lf 927853687049044106) (lf 7969714090555602108424) (lf 927853687049044106) (lf 927853687049044106)) (lf 811059) (lf 123154631426144)) (node (node (lf 55528894275619) (lf 116554944168020) (lf 55528894275619) (lf 55528894275619)) (lf 14295916739) (lf 3162371) (lf 83571340410904)))) (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 117654455795798) (lf 1368229) (lf 1368229)) (lf 9003002018649834406084) (lf 3244303)) (node (node (lf 7527046280383705464964) (lf 1053936877919060012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094074931) (lf 134703462965318) (lf 4094074931) (lf 4094074931)) (lf 1826911) (lf 3473755)) (node (node (lf 117110136316053) (lf 12214648886) (lf 117110136316053) (lf 117110136316053)) (node (lf 15235342531) (lf 1103478677137915946) (lf 15235342531) (lf 15235342531)) (lf 1071986469458690218) (lf 12080021511)) (node (node (lf 88521223348365) (lf 917604) (lf 88521223348365) (lf 88521223348365)) (node (lf 8117504253868195217548) (lf 7674755344256643710998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007221) (lf 819738701776470040))) (node (node (node (lf 4630814725) (lf 1008892085283848220) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 117656200724566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798002144061571222) (lf 3195173)) (node (node (lf 3288473613) (lf 12080414772) (lf 3288473613) (lf 3288473613)) (node (lf 3691405351) (lf 1103503963624030216) (lf 3691405351) (lf 3691405351)) (lf 53332287299617) (lf 3457383)) (node (node (lf 118209782145171) (lf 100063075156022) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289221) (lf 1103500668712976446) (lf 117111747289221) (lf 117111747289221)) (lf 15906726061) (lf 14227767307)) (node (node (lf 53328528793629) (lf 954875279644983372) (lf 53328528793629) (lf 53328528793629)) (lf 14027448523) (lf 1040507) (lf 918817894920978456))) (node (node (node (lf 1630343) (lf 117659287601196) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 8456634458) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564384981) (lf 3506485)) (node (node (lf 7674638256168252833928) (lf 954862084565925940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120606745) (lf 1103478675661520916) (lf 8120606745) (lf 8120606745)) (lf 9445746397716005191840) (lf 3506547)) (node (node (lf 48930482233353) (lf 117661971955796) (lf 48930482233353) (lf 48930482233353)) (node (lf 1777873) (lf 1103512764146368586) (lf 1777873) (lf 1777873)) (lf 1657386792662171696) (lf 1106046)) (node (node (lf 2885984291) (lf 112158642585676) (lf 2885984291) (lf 2885984291)) (lf 15101206735) (lf 2007261) (lf 1008889886931681304))) (node (node (node (lf 1400971) (lf 8634031084182186917932) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 8456634468) (lf 11879702701) (lf 11879702701)) (lf 6510321755) (lf 3391821)) (node (node (lf 46731190542357) (lf 98962892423220) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548445) (lf 1103473179177041956) (lf 1548445) (lf 1548445)) (lf 61029808136231) (lf 3539325)) (node (node (lf 10537361555) (lf 14362329174) (lf 10537361555) (lf 10537361555)) (node (lf 1679437) (lf 7231799293808627335180) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 9329115238)) (node (node (lf 11611185315) (lf 116556688998484) (lf 11611185315) (lf 11611185315)) (lf 51133264076883) (lf 3318163) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 548869) (lf 7527091322972686172188) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1008922872817385556) (lf 12148056197) (lf 12148056197)) (lf 51133264076821) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 8634040091381441675308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289650596080848748562) (lf 8456700006) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 6510321741) (lf 3375445)) (node (node (lf 86321931657363) (lf 98964100399156) (lf 86321931657363) (lf 86321931657363)) (node (lf 174826577117214) (lf 1103490771363348516) (lf 174826577117214) (lf 174826577117214)) (lf 61030076801099) (lf 3473791)) (node (node (lf 15944730714125) (lf 917594) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928820162629) (lf 7969786150348663422988) (lf 59928820162629) (lf 59928820162629)) (lf 2023603) (lf 7895981166252251250712))) (node (node (node (lf 1597587) (lf 918820091930968092) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 1008923970986836054) (lf 96768164659336) (lf 96768164659336)) (lf 1761367) (lf 3227925)) (node (node (lf 1433745) (lf 94566456688684) (lf 1433745) (lf 1433745)) (node (lf 3557072917) (lf 1103469878763061256) (lf 3557072917) (lf 3557072917)) (lf 69825364418639) (lf 3440993)) (node (node (lf 6641530511650192507012) (lf 918834385582129206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 55530505150531) (lf 1103486374122078256) (lf 55530505150531) (lf 55530505150531)) (lf 7584194667) (lf 98965375369268)) (node (node (lf 8117414157133615939732) (lf 1032294) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1695823) (lf 7969930278730879074340) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 85769960947740) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 123152013983834) (lf 33538124898341) (lf 33538124898341)) (lf 53332287348821) (lf 3244331)) (node (node (lf 3288604689) (lf 12080627764) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 1103472078054785036) (lf 34638307581975) (lf 34638307581975)) (lf 123710025212113) (lf 3506539)) (node (node (lf 1253401) (lf 100064014827574) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511622) (lf 1103500669115629636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826572574827) (lf 15033524320)) (node (node (lf 10625473221738958618640) (lf 112157031874636) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14966972619) (lf 1007677) (lf 954846691940007960))) (node (node (node (lf 1188963496839159814) (lf 128654404042796) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12819243183) (lf 123153356210272) (lf 12819243183) (lf 12819243183)) (lf 15101272277) (lf 3309887)) (node (node (lf 10134659219) (lf 963869283149594676) (lf 10134659219) (lf 10134659219)) (node (lf 104466222563498) (lf 1103478676064174106) (lf 104466222563498) (lf 104466222563498)) (lf 7181475939) (lf 3449251)) (node (node (lf 119307817394327) (lf 128657088397396) (lf 119307817394327) (lf 119307817394327)) (node (lf 58829979639883) (lf 7231754255613330292744) (lf 58829979639883) (lf 58829979639883)) (lf 974947) (lf 963886877818667092)) (node (node (lf 15235063971) (lf 8265105231896812109908) (lf 15235063971) (lf 15235063971)) (lf 1008921229322190992) (lf 1153055660864929980) (lf 83570937593880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112160655638556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324087979878400006) (lf 116556689080404) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 102762974726248130400632852) (lf 3178765)) (node (node (lf 112711552868493) (lf 1008900882047959084) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 134699302215688) (lf 12148170899) (lf 12148170899)) (lf 6241755165) (lf 3490133)) (node (node (lf 117108525670547) (lf 98964503199796) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 1103503965503078436) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261412394) (lf 10201686040)) (node (node (lf 85837127663780156267462668) (lf 15033221216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100344827939109294114897932) (lf 7969732112650693017622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1108019663920054450) (lf 98966247473176))) (node (node (node (lf 1409359877) (lf 8265096193911231774748) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1008923972329013334) (lf 11745468587) (lf 11745468587)) (lf 103367511432038939215151174) (lf 3195163)) (node (node (lf 1433735) (lf 819754095744565300) (lf 1433735) (lf 1433735)) (node (lf 1098981675319574692) (lf 1103478674856214536) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 123160269340878) (lf 3391845)) (node (node (lf 1237015) (lf 954863184077553718) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 1103496269726875696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584194661) (lf 12214255627)) (node (node (lf 4228128799) (lf 983152) (lf 4228128799) (lf 4228128799)) (node (lf 7449747535) (lf 7969786166841337839658) (lf 7449747535) (lf 7449747535)) (lf 7986798679) (lf 10201366552))) (node (node (node (lf 73735) (lf 8264952087519248678956) (lf 73735) (lf 73735)) (node (lf 90673421238057828838834188) (lf 123153758814298) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332287348761) (lf 3211569)) (node (node (lf 10805715085) (lf 918833286875807796) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161174) (lf 1103489670241091596) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123709890961617) (lf 3441009)) (node (node (lf 5972893719) (lf 123158993305676) (lf 5972893719) (lf 5972893719)) (node (lf 963883583311200390) (lf 1103496271203270726) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826438291535) (lf 1138790)) (node (node (lf 123705863938193) (lf 1008918474770874444) (lf 123705863938193) (lf 123705863938193)) (lf 16040845519) (lf 761917) (lf 963853889986805784))) (node (node (node (lf 1253513) (lf 7896125292435443646508) (lf 1253513) (lf 1253513)) (node (lf 16040452267) (lf 123153758945376) (lf 16040452267) (lf 16040452267)) (lf 1008925627905638552) (lf 3227973)) (node (node (lf 10403111059) (lf 1008905279020679220) (lf 10403111059) (lf 10403111059)) (node (lf 104465551409306) (lf 1103503964831989786) (lf 104465551409306) (lf 104465551409306)) (lf 128658095751330) (lf 3219847)) (node (node (lf 972861642219094152) (lf 14362034262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 129206509478091) (lf 7010438362724686807048) (lf 129206509478091) (lf 129206509478091)) (lf 1007699) (lf 117657073287254)) (node (node (lf 8338730055520019054755) (lf 963886876543598676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107619411) (lf 14093884496544902398014) (lf 83571340263448)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 116556286525524) (lf 12282355879) (lf 12282355879)) (lf 117112149942421) (lf 3326221)) (node (node (lf 112711552966797) (lf 94565517000748) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 134701181263908) (lf 1466531) (lf 1466531)) (lf 14832804045) (lf 3359067)) (node (node (lf 117108525703317) (lf 12214550582) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235326147) (lf 1103500667102363686) (lf 15235326147) (lf 15235326147)) (lf 131407411765419) (lf 954848892238331932)) (node (node (lf 86322065875085) (lf 15033417824) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724033677) (lf 8781505945485701529622) (lf 114912724033677) (lf 114912724033677)) (lf 958549) (lf 810731503863889944))) (node (node (node (lf 2483134469) (lf 85768618590236) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 117655798054998) (lf 15772000427) (lf 15772000427)) (lf 122609976533143) (lf 3244321)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (node (lf 1098981675319459988) (lf 1103492968507588616) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14967029966) (lf 3359079)) (node (node (lf 100615582834835) (lf 1008906378532306998) (lf 100615582834835) (lf 100615582834835)) (node (lf 14295867589) (lf 1103489673596534846) (lf 14295867589) (lf 14295867589)) (lf 7315693613) (lf 13690830859)) (node (node (lf 4228112407) (lf 8265096220299510841420) (lf 4228112407) (lf 4228112407)) (lf 6375989319) (lf 16577642678) (lf 10201530392))) (node (node (node (lf 1122439) (lf 819749697698054188) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 8456552538) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526426865689) (lf 3309875)) (node (node (lf 11879587985) (lf 7896161325630509187124) (lf 11879587985) (lf 11879587985)) (node (lf 3691421721) (lf 1103500665357533196) (lf 3691421721) (lf 3691421721)) (lf 141302345375905) (lf 3391859)) (node (node (lf 48929945329673) (lf 13691125836) (lf 48929945329673) (lf 48929945329673)) (node (lf 1777861) (lf 1103496271471706186) (lf 1777861) (lf 1777861)) (lf 16040706222) (lf 1106040)) (node (node (lf 123156108083344) (lf 112158239916108) (lf 123156108083344) (lf 123156108083344)) (lf 12396716465226540220432) (lf 2105565) (lf 83571340165144))) (node (node (node (lf 614411) (lf 7896161321232462676012) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 128650377511012) (lf 1450033) (lf 1450033)) (lf 104576584825608357357895706) (lf 3293511)) (node (node (lf 1220629) (lf 1008905280094470196) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 1103490771094913056) (lf 4094009373) (lf 4094009373)) (lf 13134604253569890156580) (lf 3441021)) (node (node (lf 50029725442067) (lf 128657222615126) (lf 50029725442067) (lf 50029725442067)) (node (lf 1053955576194228362) (lf 7453367386077380771848) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 679987) (lf 7517011975)) (node (node (lf 55528894341157) (lf 116555078385748) (lf 55528894341157) (lf 55528894341157)) (lf 14295916691) (lf 3187075) (lf 6715389547731715719196)))) (node (node (node (node (lf 1204363) (lf 10469900316) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 117654590013526) (lf 1450151) (lf 1450151)) (lf 9003002018649834406036) (lf 3260687)) (node (node (lf 7527046286980976582794) (lf 94566053888044) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187621) (lf 1103458883646619656) (lf 3557187621) (lf 3557187621)) (lf 53332690034775) (lf 3490139)) (node (node (lf 99516339626117) (lf 128655075131446) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161633475) (lf 1103490771766001706) (lf 14161633475) (lf 14161633475)) (lf 1071986469458493610) (lf 12080701492)) (node (node (lf 103914654638221) (lf 983140) (lf 103914654638221) (lf 103914654638221)) (node (lf 8707800064226900869260) (lf 7969732114849716273178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543) (lf 819738701910687768))) (node (node (node (lf 9463472261) (lf 1008892086491807772) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1053959968602800214) (lf 1417261) (lf 1417261)) (lf 9076770979996205891734) (lf 3162407)) (node (node (lf 5435957261) (lf 12080431156) (lf 5435957261) (lf 5435957261)) (node (lf 3691405335) (lf 1103512759717183496) (lf 3691405335) (lf 3691405335)) (lf 12986944728738600517712) (lf 3359083)) (node (node (lf 819738705199775878) (lf 100064014680118) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 954875284410613892) (lf 1103503967247908926) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906480301) (lf 14228217940)) (node (node (lf 53328528793625) (lf 963882476483821644) (lf 53328528793625) (lf 53328528793625)) (lf 14027448519) (lf 1007723) (lf 7896161310237346398232))) (node (node (node (lf 9739988966106397196292) (lf 11543461932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 8456699994) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119311441764505) (lf 3522869)) (node (node (lf 1204243) (lf 954862085102796852) (lf 1204243) (lf 1204243)) (node (lf 171527438237720) (lf 1103472078725873686) (lf 171527438237720) (lf 171527438237720)) (lf 9445746397715736690848) (lf 3252619)) (node (node (lf 5972959257) (lf 14227816532) (lf 5972959257) (lf 5972959257)) (node (lf 1777801) (lf 1103500669920936016) (lf 1777801) (lf 1777801)) (lf 13577312605488510795824) (lf 1138814)) (node (node (lf 2886000675) (lf 1053954470507790412) (lf 2886000675) (lf 2886000675)) (lf 15101206733) (lf 2007229) (lf 1008889887468552216))) (node (node (node (lf 1663115) (lf 954857686519414828) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 8456700004) (lf 11879686289) (lf 11879686289)) (lf 6241869909) (lf 3457357)) (node (node (lf 46732801155093) (lf 98964100382772) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 1103475378200330276) (lf 12685058221) (lf 12685058221)) (lf 65427854647335) (lf 3359103)) (node (node (lf 85772310036618) (lf 15033172058) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535388921925) (lf 7453160222693544607756) (lf 44535388921925) (lf 44535388921925)) (lf 2007251) (lf 128652189565034)) (node (node (lf 12148056227) (lf 1008922871475208276) (lf 12148056227) (lf 12148056227)) (lf 48933972369477) (lf 3482023) (lf 98966515908636))))) (node (node (node (node (node (lf 548875) (lf 819740900128636956) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 1008922873220038740) (lf 99517413499013) (lf 99517413499013)) (lf 48933972254741) (lf 3260681)) (node (node (lf 81000834017446539126980612) (lf 963864886311043116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 128650914431082) (lf 12282405043) (lf 12282405043)) (lf 6510321693) (lf 3391829)) (node (node (lf 99516071190675) (lf 1053941276368257076) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819292335) (lf 1103492970386636836) (lf 12819292335) (lf 12819292335)) (lf 61030076604459) (lf 3506559)) (node (node (lf 18143888187405) (lf 983130) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 8191264177221939052564) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 774702705502683160))) (node (node (node (lf 1597603) (lf 8265060165114212745244) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1008923971121053782) (lf 1400875) (lf 1400875)) (lf 52232775721043) (lf 3162391)) (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (node (lf 33538661720085) (lf 1103472077786349576) (lf 33538661720085) (lf 33538661720085)) (lf 69825364418591) (lf 3490145)) (node (node (lf 7822122132367603810436) (lf 8265060179407863906358) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042021443) (lf 1103489672657010736) (lf 55531042021443) (lf 55531042021443)) (lf 7315742821) (lf 98965375615028)) (node (node (lf 8117414157133615939724) (lf 15704391786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5436465227) (lf 8191327236412815376420) (lf 5436465227) (lf 5436465227)) (lf 8523800679) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 85770363666460) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 123152148201562) (lf 24741897609229) (lf 24741897609229)) (lf 66526426882133) (lf 3457325)) (node (node (lf 5436088337) (lf 7822338320538517733428) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 738667312957390860) (lf 105015642742935) (lf 105015642742935)) (lf 141302345490641) (lf 3285391)) (node (node (lf 1677910037) (lf 116561923440716) (lf 1677910037) (lf 1677910037)) (node (lf 13893165251) (lf 1103503967650562116) (lf 13893165251) (lf 13893165251)) (lf 69826572574823) (lf 1106020)) (node (node (lf 10625756950164884619280) (lf 112158239834188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 16040714443) (lf 958525) (lf 963853889181499416))) (node (node (node (lf 10268778629) (lf 11543642156) (lf 10268778629) (lf 10268778629)) (node (lf 16040468655) (lf 123153758863456) (lf 16040468655) (lf 16040468655)) (lf 123709622493337) (lf 3350935)) (node (node (lf 10403094675) (lf 963869283820683316) (lf 10403094675) (lf 10403094675)) (node (lf 104466222563482) (lf 1103490770692259866) (lf 104466222563482) (lf 104466222563482)) (lf 7181492323) (lf 3473785)) (node (node (lf 720660063086346376) (lf 14227996756) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931) (lf 1008922874092453972)) (node (node (lf 11476983971) (lf 963886875201421396) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 69826438225983) (lf 83571340247064)))) (node (node (node (node (lf 1138821) (lf 116558702215196) (lf 1138821) (lf 1138821)) (node (lf 1324114368157466630) (lf 116556286443604) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 102762974708232082422267924) (lf 3195149)) (node (node (lf 95118293049477) (lf 1008900882584829996) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499315) (lf 134699570651148) (lf 1499315) (lf 1499315)) (lf 15101305045) (lf 3359063)) (node (node (lf 117110136283283) (lf 112162400469046) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033746499) (lf 1103512761596231716) (lf 5033746499) (lf 5033746499)) (lf 109412288167125515646877738) (lf 954846693215076376)) (node (node (lf 85837127663781805736230924) (lf 128657893703776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912724082829) (lf 7969741119849947774998) (lf 114912724082829) (lf 114912724082829)) (lf 2007157) (lf 810731502521712664))) (node (node (node (lf 2483101701) (lf 954848889755303964) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 1008923972731666518) (lf 129204361732267) (lf 129204361732267)) (lf 103367511432038939215151126) (lf 3293467)) (node (node (lf 1695879) (lf 819754096281436212) (lf 1695879) (lf 1695879)) (node (lf 1098981675319574676) (lf 1103486371437723656) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15034212566) (lf 3424613)) (node (node (lf 47832447000599) (lf 954863184614424630) (lf 47832447000599) (lf 47832447000599)) (node (lf 13758931139) (lf 1103500667773452336) (lf 13758931139) (lf 13758931139)) (lf 7584194637) (lf 12214951990)) (node (node (lf 6375612447) (lf 1032304) (lf 6375612447) (lf 6375612447)) (lf 5302214727) (lf 7986798647) (lf 10201382936))) (node (node (node (lf 188423) (lf 810742498980167724) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 8053882970) (lf 97318390292621) (lf 97318390292621)) (lf 66526426882073) (lf 3244337)) (node (node (lf 11879456909) (lf 918833287546896436) (lf 11879456909) (lf 11879456909)) (node (lf 1107986125593821334) (lf 882782501033508876) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709890896033) (lf 3457393)) (node (node (lf 18143619751945) (lf 13691027532) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630405) (lf 1103500669249847366) (lf 1630405) (lf 1630405)) (lf 16040935630) (lf 15704612970)) (node (node (lf 123705863905425) (lf 1008918475173527628) (lf 123705863905425) (lf 123705863905425)) (lf 1712209) (lf 14020074998952721350716) (lf 963853891194765336))) (node (node (node (lf 106507) (lf 918828888695078956) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 123153759010912) (lf 12819226791) (lf 12819226791)) (lf 52233044189259) (lf 3162439)) (node (node (lf 12013723795) (lf 98964100300852) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1103472079396962336) (lf 1548349) (lf 1548349)) (lf 55531981545509) (lf 3375485)) (node (node (lf 972865490711134344) (lf 123159664394326) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 129206375243971) (lf 7969669054559328321544) (lf 129206375243971) (lf 129206375243971)) (lf 1007667) (lf 123154631229530)) (node (node (lf 1351717) (lf 963886876946251860) (lf 1351717) (lf 1351717)) (lf 6107586579) (lf 14093884496544365527102) (lf 83570937692184)))) (node (node (node (node (lf 1138823) (lf 10469802012) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 116556689178708) (lf 819750800901554310) (lf 819750800901554310)) (lf 119311307415701) (lf 3162383)) (node (node (lf 6346382602072256233604) (lf 94566053871660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 134701986570288) (lf 1466515) (lf 1466515)) (lf 14832803997) (lf 3391835)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (node (lf 13624729795) (lf 1103503965637296166) (lf 13624729795) (lf 13624729795)) (lf 129207851638955) (lf 85771236081692)) (node (node (lf 121506572230805) (lf 835684) (lf 121506572230805) (lf 121506572230805)) (node (lf 121510062301325) (lf 7453367393773962166294) (lf 121510062301325) (lf 121510062301325)) (lf 958517) (lf 810731504266543128))) (node (node (node (lf 2483200005) (lf 85769960767516) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 117656200708182) (lf 15772016811) (lf 15772016811)) (lf 9076798002144061571270) (lf 3277089)) (node (node (lf 1140957193) (lf 12080332852) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1103496267042521096) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3408231)) (node (node (lf 118207768879251) (lf 100062269751350) (lf 118207768879251) (lf 118207768879251)) (node (lf 13758931077) (lf 1103490773108179006) (lf 13758931077) (lf 13758931077)) (lf 7315497005) (lf 13691347020)) (node (node (lf 6375858207) (lf 954875278034370636) (lf 6375858207) (lf 6375858207)) (lf 7449731143) (lf 8121147481) (lf 10201579544))) (node (node (node (lf 1237127) (lf 112161729380396) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 128650914381914) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 66526963769369) (lf 3424565)) (node (node (lf 14027071633) (lf 954862083089530932) (lf 14027071633) (lf 14027071633)) (node (lf 8120623157) (lf 1103503963892465676) (lf 8120623157) (lf 8120623157)) (lf 9445746397716005191888) (lf 3424627)) (node (node (lf 5972893717) (lf 13691191372) (lf 5972893717) (lf 5972893717)) (node (lf 14564237449) (lf 1103500669518282826) (lf 14564237449) (lf 14564237449)) (lf 62129856716849) (lf 983051)) (node (node (lf 1335331) (lf 112157703061580) (lf 1335331) (lf 1335331)) (lf 14027448525) (lf 2105533) (lf 1008889886126374936))) (node (node (node (lf 1155211) (lf 954857685043019820) (lf 1155211) (lf 1155211)) (node (lf 167129056116752) (lf 128650914381924) (lf 167129056116752) (lf 167129056116752)) (lf 104576584816600607743361050) (lf 3195211)) (node (node (lf 46732801122323) (lf 1008905280631341108) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548469) (lf 1103492970118201376) (lf 1548469) (lf 1548469)) (lf 107598678076771388835266596) (lf 3473789)) (node (node (lf 10404098780955983101962) (lf 14362214486) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1053954476615417994) (lf 7674728314962298044424) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 111830139851395718072385586) (lf 7517011979)) (node (node (lf 55528894275589) (lf 1053958868151517268) (lf 55528894275589) (lf 55528894275589)) (lf 14430134467) (lf 3195139) (lf 94568469331996)))) (node (node (node (node (lf 1335435) (lf 10469965852) (lf 1335435) (lf 1335435)) (node (lf 1450149) (lf 117655261102166) (lf 1450149) (lf 1450149)) (lf 9002984002601856041108) (lf 3293455)) (node (node (lf 7527046286980775231620) (lf 1053936878321745964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187605) (lf 1103463281693196296) (lf 3557187605) (lf 3557187605)) (lf 69825498701915) (lf 3277151)) (node (node (lf 117108525670533) (lf 12214730806) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235375299) (lf 1103500667370799146) (lf 15235375299) (lf 15235375299)) (lf 1062978719843958954) (lf 12080021515)) (node (node (lf 121506572181645) (lf 1032292) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707854109071898132620) (lf 7969759141945038684196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523817079) (lf 819738702581776408))) (node (node (node (lf 10000375941) (lf 85769960849436) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 117655798153302) (lf 26941055131685) (lf 26941055131685)) (lf 9076798002144061472918) (lf 3260711)) (node (node (lf 2214731785) (lf 128654940913716) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 720652914045222924) (lf 4228309031) (lf 4228309031)) (lf 12986944728738600517664) (lf 3391851)) (node (node (lf 963853893275631750) (lf 1053942375879884854) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630279) (lf 1103512763341062206) (lf 1630279) (lf 1630279)) (lf 130307833036972) (lf 14362001415)) (node (node (lf 53328528777241) (lf 963882478497087564) (lf 53328528777241) (lf 53328528777241)) (lf 14966989007) (lf 1007707) (lf 8265096191712208519192))) (node (node (node (lf 9739988966106397196292) (lf 123156845821996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 123152819322976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101272279) (lf 3211577)) (node (node (lf 1812111379) (lf 954862085505450036) (lf 1812111379) (lf 1812111379)) (node (lf 171531867439128) (lf 1103478675795738646) (lf 171531867439128) (lf 171531867439128)) (lf 9445746396616225063072) (lf 3375481)) (node (node (lf 5972893705) (lf 123159530176596) (lf 5972893705) (lf 5972893705)) (node (lf 972891882010476680) (lf 1103503968992739416) (lf 972891882010476680) (lf 972891882010476680)) (lf 1657386792527724592) (lf 112159514902604)) (node (node (lf 11208532131) (lf 1053954471044661324) (lf 11208532131) (lf 11208532131)) (lf 14027432081) (lf 1941725) (lf 1008889887871205400))) (node (node (node (lf 1155085) (lf 954857687056285740) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 128650914381926) (lf 97318457409680) (lf 97318457409680)) (lf 6241869901) (lf 3490125)) (node (node (lf 46732801187861) (lf 98964503035956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1103478676735262756) (lf 12685058205) (lf 12685058205)) (lf 13208400242012121219142) (lf 3383707)) (node (node (lf 1286173) (lf 819290) (lf 1286173) (lf 1286173)) (node (lf 44535388921869) (lf 7674521151578461880332) (lf 44535388921869) (lf 44535388921869)) (lf 2007219) (lf 9329164408)) (node (node (lf 99517413499043) (lf 1008922871609426004) (lf 99517413499043) (lf 99517413499043)) (lf 48933972369429) (lf 3514795) (lf 810733702350274588))))) (node (node (node (node (node (lf 548883) (lf 819740900799725596) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 116555749556308) (lf 810742502000967812) (lf 810742502000967812)) (lf 51132995510293) (lf 3293449)) (node (node (lf 95118293082253) (lf 94566053789740) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 128651317149802) (lf 1482931) (lf 1482931)) (lf 6241820749) (lf 3424597)) (node (node (lf 117108257235091) (lf 1053941276905127988) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819284142) (lf 936838890701586468) (lf 12819284142) (lf 12819284142)) (lf 109412288176133265261609034) (lf 702645114081869848)) (node (node (lf 33537319477261) (lf 1032282) (lf 33537319477261) (lf 33537319477261)) (node (lf 100344827939109294114947084) (lf 7010483406417541988374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1859763) (lf 8633850929201975492632))) (node (node (node (lf 7158066364012550996100) (lf 918820092602056732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342096881098178570) (lf 8634085150467459645526) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 48934106587207) (lf 3277079)) (node (node (lf 1433739) (lf 7896026217641687826484) (lf 1433739) (lf 1433739)) (node (lf 93091568025196665124454420) (lf 1103473177297993736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 7822230218758660702340) (lf 918834387595395126) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 55531042086981) (lf 1103490772168654896) (lf 55531042086981) (lf 55531042086981)) (lf 7315742797) (lf 12214255623)) (node (node (lf 8117414155484147122316) (lf 15704457322) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436465223) (lf 8781623046772594769956) (lf 5436465223) (lf 5436465223)) (lf 8523800663) (lf 10201284632))) (node (node (node (lf 13221798021) (lf 6715425585324827770924) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 123152819290202) (lf 33538393350181) (lf 33538393350181)) (lf 48934106603545) (lf 3522861)) (node (node (lf 5436219409) (lf 7896125296833490157620) (lf 5436219409) (lf 5436219409)) (node (lf 855784546461073558) (lf 1103478675124649996) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025113761) (lf 3375473)) (node (node (lf 2214797335) (lf 117661435084876) (lf 2214797335) (lf 2214797335)) (node (lf 14430036163) (lf 1103512763743715396) (lf 14430036163) (lf 14430036163)) (lf 69826438324327) (lf 1138788)) (node (node (lf 88521223381137) (lf 112158642487372) (lf 88521223381137) (lf 88521223381137)) (lf 14966972615) (lf 893021) (lf 8265105198911463276568))) (node (node (node (lf 1122437) (lf 11543707692) (lf 1122437) (lf 1122437)) (node (lf 11745452199) (lf 1053965466160939104) (lf 11745452199) (lf 11745452199)) (lf 14564368537) (lf 3547567)) (node (node (lf 12013707411) (lf 963869284357554228) (lf 12013707411) (lf 12013707411)) (node (lf 104466222497946) (lf 1103492969715548186) (lf 104466222497946) (lf 104466222497946)) (lf 15772442819) (lf 3506553)) (node (node (lf 7969714099905612644488) (lf 14228062292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974899) (lf 116557561659476)) (node (node (lf 12013887651) (lf 8634040113371674230868) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 14093884496544902529118) (lf 83570400739352)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 116556689096788) (lf 11745419427) (lf 11745419427)) (lf 102762974726246480931749908) (lf 3244301)) (node (node (lf 112710479093893) (lf 94564845912108) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 134700107522068) (lf 12282388643) (lf 12282388643)) (lf 15101305037) (lf 3424599)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (node (lf 13624713411) (lf 1103478676869480486) (lf 13624713411) (lf 13624713411)) (lf 131407546245291) (lf 810733704162213916)) (node (node (lf 88521223397525) (lf 15033303136) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713566560397) (lf 8781397859094644441110) (lf 112713566560397) (lf 112713566560397)) (lf 991349) (lf 810731502655930392))) (node (node (node (lf 4630585349) (lf 954848890963263516) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 117654590095446) (lf 11611234467) (lf 11611234467)) (lf 103367511405016791359471638) (lf 3490077)) (node (node (lf 1695919) (lf 112162266251316) (lf 1695919) (lf 1695919)) (node (lf 1098977826827436180) (lf 1103489669972656136) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15034212558) (lf 3457381)) (node (node (lf 47832447049751) (lf 954863185017077814) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295802051) (lf 1103503966308384816) (lf 14295802051) (lf 14295802051)) (lf 7584194605) (lf 1008906381418037302)) (node (node (lf 2080595991) (lf 1032312) (lf 2080595991) (lf 2080595991)) (lf 6375989323) (lf 7986667575) (lf 128653061865496))) (node (node (node (lf 319495) (lf 100067101294636) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8456536154) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769429) (lf 3260721)) (node (node (lf 14026940557) (lf 918833288083767348) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220062870) (lf 1103490769752735756) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 141302345441489) (lf 3482023)) (node (node (lf 2214797333) (lf 13691043916) (lf 2214797333) (lf 2214797333)) (node (lf 1712327) (lf 1103503967784779846) (lf 1712327) (lf 1712327)) (lf 16040935598) (lf 1106032)) (node (node (lf 123156108116120) (lf 1053954470105088076) (lf 123156108116120) (lf 123156108116120)) (lf 62128917192781) (lf 2105589) (lf 963853891597418520))) (node (node (node (lf 221195) (lf 8633995055385167888428) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 7517028452) (lf 16040452263) (lf 16040452263)) (lf 104576584825608357357961290) (lf 3211591)) (node (node (lf 14161207443) (lf 98964502954036) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 1103478676466827296) (lf 4094074925) (lf 4094074925)) (lf 13134604257418382426180) (lf 3391869)) (node (node (lf 972865490711117960) (lf 14362116182) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 129206509461699) (lf 7010483398720960593928) (lf 129206509461699) (lf 129206509461699)) (lf 811091) (lf 9329115226)) (node (node (lf 55528357404707) (lf 1008922871206723668) (lf 55528357404707) (lf 55528357404707)) (lf 14430150867) (lf 2105568) (lf 83571340345368)))) (node (node (node (node (lf 1204359) (lf 10469818396) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 116556689244244) (lf 11208532105) (lf 11208532105)) (lf 121510330671253) (lf 3211535)) (node (node (lf 7526974222789667537028) (lf 94566456524844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 134703328747588) (lf 1482805) (lf 1482805)) (lf 14832738461) (lf 3440987)) (node (node (lf 117108257235077) (lf 12214632502) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161600707) (lf 1103512761730449446) (lf 14161600707) (lf 14161600707)) (lf 1071986469458690250) (lf 11543863340)) (node (node (lf 121506572230797) (lf 15704342628) (lf 121506572230797) (lf 121506572230797)) (node (lf 8707854109071898132676) (lf 7674728322658879438870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007253) (lf 100065759117336))) (node (node (node (lf 4630683653) (lf 1008892085149630492) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 117655798071382) (lf 15771984035) (lf 15771984035)) (lf 8191327264458147414166) (lf 3326241)) (node (node (lf 2214731789) (lf 123157382692916) (lf 2214731789) (lf 2214731789)) (node (lf 4228309043) (lf 1103500665089097736) (lf 4228309043) (lf 4228309043)) (lf 53332690018385) (lf 3424615)) (node (node (lf 118209782161559) (lf 1008906378800791606) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295801989) (lf 1103492972131467326) (lf 14295801989) (lf 14295801989)) (lf 15906726093) (lf 14227767303)) (node (node (lf 1318945) (lf 954875279242330188) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 1693419988264583256) (lf 918817892907712536))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 8053981274) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709622509781) (lf 3473717)) (node (node (lf 14027202705) (lf 954862083894837300) (lf 14027202705) (lf 14027202705)) (node (lf 8120623129) (lf 1103472078591655956) (lf 8120623129) (lf 8120623129)) (lf 8302034753247350751392) (lf 3473779)) (node (node (lf 2214797321) (lf 13691240524) (lf 2214797321) (lf 2214797321)) (node (lf 1613961) (lf 1103503968053215306) (lf 1613961) (lf 1613961)) (lf 1657386792662171728) (lf 1138808)) (node (node (lf 2617548835) (lf 112158239932492) (lf 2617548835) (lf 2617548835)) (lf 123709085573325) (lf 2007277) (lf 1008889886260592664))) (node (node (node (lf 1269899) (lf 954857685714108460) (lf 1269899) (lf 1269899)) (node (lf 167133284016144) (lf 8053981284) (lf 167133284016144) (lf 167133284016144)) (lf 1810525) (lf 3342667)) (node (node (lf 29139004497941) (lf 1008905281033994292) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548461) (lf 1103500666699710496) (lf 1548461) (lf 1548461)) (lf 13134604257418382180388) (lf 3506557)) (node (node (lf 10404368996933625331722) (lf 14362280022) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1053955576127045770) (lf 7674755336560062316552) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023669) (lf 9329115236)) (node (node (lf 10773132750418740527108) (lf 116556286345300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14430134419) (lf 3227907) (lf 774704905868115996)))) (node (node (node (node (lf 1597579) (lf 10470015004) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 117655797973078) (lf 1351817) (lf 1351817)) (lf 9003002017000365523092) (lf 3326223)) (node (node (lf 9961593097067841011718) (lf 1053936878858616876) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 4094074917) (lf 1103464381204840456) (lf 4094074917) (lf 4094074917)) (lf 69825498701911) (lf 3318163)) (node (node (lf 117110136348821) (lf 12214796342) (lf 117110136348821) (lf 117110136348821)) (node (lf 8338874188302428700867) (lf 1103503965905731626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071985919098699946) (lf 12080734260)) (node (node (lf 6936696433977169445004) (lf 15704342630) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8707854107422429315212) (lf 7969786163542802956324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495) (lf 819738703521300504))) (node (node (node (lf 11074117765) (lf 85770363502620) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 117656200806486) (lf 33538393350187) (lf 33538393350187)) (lf 9076798001593970114710) (lf 3309863)) (node (node (lf 3288473609) (lf 12080513076) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 1103469879031496716) (lf 4228309015) (lf 4228309015)) (lf 12986944728738600452128) (lf 3441003)) (node (node (lf 963870386017198214) (lf 1053942376416755766) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12027664488512300269574) (lf 1103490773510832196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1957999) (lf 14362001419)) (node (node (lf 53328528777233) (lf 963882478899740748) (lf 53328528777233) (lf 53328528777233)) (lf 16040730831) (lf 1007725) (lf 954846690732048408))) (node (node (node (lf 1188959098322862084) (lf 11543543852) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702699) (lf 123153356193888) (lf 11879702699) (lf 11879702699)) (lf 123709622509721) (lf 3277113)) (node (node (lf 1812127763) (lf 963869282344288308) (lf 1812127763) (lf 1812127763)) (node (lf 12819259563) (lf 1103500666028621846) (lf 12819259563) (lf 12819259563)) (lf 1859683) (lf 3408249)) (node (node (lf 88520954929301) (lf 14227898452) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663051) (lf 1103512765085892696) (lf 1663051) (lf 1663051)) (lf 974965) (lf 1008918476045942860)) (node (node (lf 11476967587) (lf 112158240014412) (lf 11476967587) (lf 11476967587)) (lf 123709085556881) (lf 1941693) (lf 83569729634328))) (node (node (node (lf 42334217805837) (lf 954857687458938924) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8053981286) (lf 1466419) (lf 1466419)) (lf 6241869853) (lf 3178833)) (node (node (lf 46732801122309) (lf 1053941275965571124) (lf 46732801122309) (lf 46732801122309)) (node (lf 12684992669) (lf 1103486373316771876) (lf 12684992669) (lf 12684992669)) (lf 13208400242012121219110) (lf 3408255)) (node (node (lf 18143888236557) (lf 835674) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336231399437) (lf 7969732107153134878732) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 85772107743256)) (node (node (lf 12148121765) (lf 8634085149367948017748) (lf 12148121765) (lf 12148121765)) (lf 46734814781461) (lf 3178761) (lf 810733702887145500))))))
set_option maxRecDepth 524288 in
private def p23735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec28645098b761422283c5bb0a0d11ce2de847288df16f423744f38b2213ca27ac59109e905d603781748417013c105408580da0212114c07104510d060288340810301b4040436580e60d9219fc051067d0d0e0288342841b013c106408380da020a153c595054d10362c9840c8823164c208440f8b26103a205c5930815179e2dc85e688eb16f423a44718b7a11c2362c5bd177510262c984088bd316e42f445ed8b7217b20bbc06f02ed1b065d9881a89ef164427b44ef8b2213ba278c59109e11aee37186d48d6f1b8c35b468f8dc61a3a356c6e30d591a9e37886ec8cf31bc433c400b8db6002a311c6db0c45199e3748c428be31ba42f8465b8cce196a323c6670c8d18c633386308d4b1a9c352469b8d4e1a6a348c6a70d211a2e353868a8cfb1a9c33e462f8d4e18ba35cc6cf0d811ace36786b88cf71b3c33d46af8d9e1aba2fbc6fd0bed1a7e37e86ba8d031bf435946658cca1a02141c69f05051a76362869c8cbf1b1432f46358d8a18d22fac6eb0be919a637586688c731bac31c45cd8df21732377c6f70b991bb637785cc8db31bb42e646d78dea1732368c6f30b9915d636c85748ca71b5c2ba45f78da215d2141c6530505002e2fb800a8beb17d400545f18be2002a02dc0bd0096016a0edc04f03b5300606f804d18412fee24a8c008c7716f431d45eb8b7217aa5f9c2f517f52f8603c8bf28553010c154437180f60dc204ec0750139026603a8098855f166415742b18b320ac21bac07b06e9085602b8214847301e411c441b8b2e106a09fc055027d050602a8140812f01d404b409580ea025204dc075013504f602a813c8843165c210441d8b2e107220cc5970831107e2cb841e855b166415642b38b320aca155c599055505ee03b817a975f16645f0463380ae2eba02dc63300b5316e273802698b3038c09dc055027519162f785e283431b3c322419f834217840cf464b818609d2320c64b0c810d2e02c834a8cc71a7c33146778cca19da314c6e90c51315e011833a98ab009419d416182c210ea30dc0c71835027e30d809e98a711a426e4c51877a02c22fcc5f90109313e22e81d2989b15541e94c4b8c7a17fa33ac55504ed153e057854e8ce3058c0e946198dd619d21b9c07b06e5185604f86150c321ba436d85ff0ce20cfc001805e86ef01ec1bb45038a062f0a624c3dd0161311e0148084988b180c321467f813e1854374867f07a5187e30f809e9883012c62043678a0a0d9a621c615013d018e02580629883027c30a86e90bfe017a369c6f10da615d261ec04b187930fe301864c987b00b402d405d80960172330c6c50cc119ae36d866a8bf317e404f46178c2e027a319c633038530ee02580b50102017461cc6030c1d18ee23c83eb093611c2113c071044d094603a80cd04a218ea61bc5cd0dbe1bc4377443f887e058c21a45fd8bfa1a2a61ac6ff0d2b1bc434a46e18dc61b8230ec61d013d30ce34886a70e091a1637886849863084c16445eb8b4e127c2f54c178196305a37dc6fd0df6302a617c3cb095d18ce31986038db6180a306c6eb0c192f0e2ba85cd17861b42616cc230bd530ae2c78c0b184717345e186fa983f2ed4354467389e218fe2ba8c1f0d5118ee01f80948bf31854374860a8be718ec31f85f30bf217fc3398c229853186404f4c239846017a613c6db0ce1309631f869f0ce504c606f813097c7020413a860d0c971bac3254131813e186c5f181308ca317e43284c2380060d0260bc0750332305a312c6e90c49306602d809f183217fa610c1af026119b6374863a8c7b1ba4336462b813e18ac37586168c4f189c362863c8c431bac3104c1f8dfa1b425eac07b17a9307637f86bd8de21af20edc1db0415306e13a809f0c9230663748614982f00f404a46cd8ab217ee2fd86cc982b16742f48bb7976e16da609c857088a2162608c3c709a9303e2cb8333092610622fec5fd0dcd303609b82cc811302241d04c0b8b3a2ff2604c2fd0222300e2cc8285055912c605784b0897f173425f8c030ddd301660284bc980f16a42f54c058d0a300e37886a09803071c08981a297ff165c1f7845b092a044c20d4bfd8b7217aa5fdc597050e046415646d58daa15d2343c6e30d0d1a0e34186938dfa1a4a5fcc6930dfa1b72346c6fd0d192fde17282e7052608e232ac6e30ca92fd6010802309d504b62d7844b025a10b25f9c26704712fc62dc85e70aae1bec37e86c697df16dc5f6c4bb0d471b8437186a283c307840ef82e897d70b94174807903be09a411c42a98552039c091443d862a10f25f4c15f01c6048a5f3c2f705d12f9605284ae97c71b143134be185ea0a1c1554bdf815202b40134bdd8a562f6e2c884f717b3173435686e30de52f5e0f081e30b152f561e1837697a70f2c0584bd1891e0e725e7c57f0b0a10e25e6c0e30249134e24783a0899b034c13e443d80f60f041b84437887a160421b44c589a613342f144c3898a130c2f14bcb877a12ba5e4c4970bc52f1e23e85bd06c2149c5e2c46f0b9a1a4c5e1c6fd0dd92f0636f86ab8de21aaa5dfc5cd0c8a1b3c37a4bbd8b7a11f41b08474977711e42384bb987b20f840584bb78dba2ed637e86fa93d327a45008445145127a6224844f13d12ece179886497630fc41f98026975f07941338214975b11e42de849b07d611ba2dbc58f0b6d) (q (ReplayFast.packedGroup 6 0x95266ec4e11a1a151466e4d8b80820252225c447089611345014d898a6213ba106c4f90419361e24b81a89b0306146c04d858926107a6c1c191012d33ee23d83e90811133e67d84c08997132c26785e29b0309240404085849202126bfc1d70415345e2a284fc96ef0be40bd4b678b62345a1bfcb7706fe2d9a384c47b0e1135f62fb86dc9af7138c29284f09af316142bf843a9aef13842774d758b3a179a6b9c53b01260e8263dc1f30a6613da004c009000231ea6b8c0f3036e05926b7c6690c01171618085c498fb31f40414d6d87ce10225f8c05900aa0fbc21d4b698b4a15142958bf08297052c5b44ce785fe339a2f9c5f3041935ae2c2858903d535a614682f705c919c605286709acf0e3c6b2c30f06e12f2617c8bc89ac70fd418ec31d0b15057e0af813c99ff117426a8cff1771358636b86b90a0d357e35c86989abb1b7c35584ee9ab7167c2db4d5987de16c42c54d5789c613ba6aac523093a35542b785650a0e30742f34d55893a148c6758d4a9aa716742db43ff8ade0ffc27a45c5890217126a8c2f30a6a01fc36b867b0715353e2d88434999f14ac2a184e3199e141a6a6c28b021a0ac26a5c479093a11ba6a4c54109ca141a69ac2ff0a76024c12c4c57801e315a5cbc2730ab12e4e35686ca971f2e4c15e8b8e8e4b123c69a47158e4a03f438a4b7d89c216445e14b79972e2df41bd8b78972f0df41bf8b969a8f33ec25e4d4587b6137269ac07b00ea14dc69a4d438d1610226a0c06b02d534fe1b08bac9a7b125c1ce4d3b8aa6147a69cc467083534de035816c9a6b0f6c1ce46578d5e195a699c0f3034d1c8624684571965062e2e6863103151c4e27184f08e1f0d84237470d88a21c261f4840a8e0f1c1c387870901fa1c32387c0f901ee1c82383c7070e1e03ec3894d3187ce111c2054c6d86c214320cfc0750036003403b8c6d033d34be36b85fb0aad1b3636686d69a5b1b5c695c6af09dd34a635c85089a4f308c2f44d258d16102a691c49d08e1348603a8077092207240d245fd8bfa102a68fc6bb0e01327664e86d09a3b331c2044d1b8b1e16dc36f86ab0d4e15a42784d198082026268bc13707de10641a6843a83d316e429485470d4e1bfc68841e783ce07a42c54d158b1607a41744d1381ae0f8a2f8c04f03ae17c21a1c4f906850ebe03983af0ccd10c60da8c2883ef075c0fb431788620c5c1a54d118b4a17a2687c0d3016134362958ce08df71bec36e4d0b868e009a67fc05519fd342627184f49a0f1564682c5fb0dc9340e61a84709a03147c29b837099ff016421b4cfd874e31441a1417580520df404140df835e037c0ba4cfb8d4a1bba67cc07904d202c267bc5370a3133d602380268c8309d432082268453076411e822899e703ac0a04cf1850a0bf41564cef8a1233b6180822505c533ae34d87050d321ae42a1850719d3158c2f34ce7892e024c0d44ce58a8a0f3c5f84ce38a8a2fc25c6c2bf1719338627084f099bf0f9c221840a99bb13fc339c6810d5117161f38cdc8b8717242e285c309c219ca66ec4430bd6102c343870099b704441564cd9891a106266bc5430bd13356199842099a709a41834cd1819e0f8a667c4ef199b1ab435f4ccb8dae17ec2ae4cc9819e0262663c68b0ddd331624e8cc388f212f2038c52500e1330614382e8997f1a1435584ef0ade1022285c5230a1532f614382ac997716c41654cb987de107265bc06b02dd32d636b86b90a1932ce1f7841a99630a141574caf88c61062656c5b1026e0b2a655c23317cd142e2a1850a99530c041724ca78c5e1bba652c5b1026e328e2308438994312742394c9f8d2e3276343840a99370f3c29683869933047420f4c978d3e1b6264ac44f08161024079832103520e840db83cd0981324e17b85e288eb11ec23a4c91839602c2647c1130835323623184d4991708cc28c4c37986e16da644c23305c5321e0ef823880e301cc0388c848dc31b8435f4c8589c6143223ac3e908e9320e03983b10ccd3206020809698ff0dcc1bb830f09a530ee06a8c3a98fb18343374c7b86823146625805e8cc70354628461d8c3a198c1814c79892206a263bc03b012d31d629d839e89b711a426bc4db0ba6135a639c1ab00b5316e2748c5a98e312542f1431986320c5c2c54c4f81a6313a637c2fd055531b60938495034931ae35d869708dd31a6131827c98cf0a141554c6581ba2f5a631c3c706953186014838500ba317e61c808298bb099413e4c478a6e1472610c30705f23082622c0550161310e05a802900b930ee26381d0985b124c2f14c2b836205d2610c28d05d1305622c83ef181d301e185833e9803038c0a04be3808e0cea5ebc035054604025e9c3cb17652eee1388bd2872b0b04600419d819e06741ca8096976709c42a946fd821207ec01346f98a3a13a4103425797ae081a129c2570bbe094a37bc52b0d4d066e0cd80948deb14dc2f1462797b213d2076c02101da0ab410341db8582076c3138c008de714e412c4313988a017a188c3130622162a378c271060d01b605c8033049201b2167c13d0b620b22163c2c70b060b3a376cc25068101b60368be28bf301b42fc46eb8b7230b22f9c0510be50d9e03983668dd316e461546e380da30ea36dc06d188d1b562dc8c148d9f16e4603405f8096017a030c04b00c1142e2dd850a8a1b) (ReplayFast.packedGroup 6 0x11e44e54eb39492120c4e24eb18ae20a9a3fbc2ef0fed36ae6d582e29d5f261423c89909d5b0bbc4334eab949a11e452f4ea9894212745154ea797c20b8a735c28d1cd6039417442698926023c19c83a084730ba41728269047127360578306938f273423c8483138d3a9616a82d90f2d292e16c8780939b273423e8a4a9d4711e424189489d432f042db45738ae63a3274fc81108f2204a61bc58f186d3a7618082e69d3712845114e998b0e0b8a74bc47f090a25ea74ac6d11d1b195435682a71d1a13d2745ce8b13213a4e117825a93b316742cf89d89d230b643d54e698a4a39a2747c2d711493a3619080f3083d3a2e242881c9393272441484831075272624584851395209e4e48483090a209a654cca91296122c4094ca98906121440549c99392122c41b49f3981605c465449b593e611f44da49b993f211f44dc4e89845634d25f6cbed1aa50aee22482ba9d0f14cc3534d439a861ac2742c47b1c913a0e1f483e7143d396619389549c87390c3fd4e5785e239625d6c4891cad022624b80888577126c5d686970d1e1aec15d842c9d030bbc0f98bda9cff14cc4314e7d81e60a9a73dc1b709ad39e623d848112f539de3778bc30d160a742054e758a8e16942f34e73864e32fa724c2ef1c9139c61938cb5996a1a2420449c188f6121c24089c09cdf05c41734e6d81960252735c28d02f60ba2734c52910bd399e3568ce09ccb08946424e638dae1b443578655054e15c4278441188221ac2730c49f0bcd1b8637085069cbf0b5442745ad850216b42fb4e5d867a13f272dc44f11e134762c98d1c9cb30bbc3fa4e578902204a72ac5b1026e10e2175c17106020baa729cced0bd1394648585471205393e48088c29b572f846d54cb58d5e355a04ec03f01390e2619385270b261bbc3688cb50cfa1ab41c482451b350c7618d831c9c8f1b5c35c8e469c9b11142278a229c97164c724c1f31c552efe2928bbe9c8f13942a385069c8b0c9c6c44e4385e62122720c6d10d5a36224e7c2ef10ad21be4e785330a6221ba4e7c8910a6a273a5dfc5290a4e21b2415cbbf049520964ae8485101920864128e411042120c4154e41890a122c4d94825890e120424488249c7b00fc04b4823904638f271fc82f091626da71ec9450916203271dc9671c27384c45846578cae0a9a6e9cdd30ff538e6292894c9c6f149c29289d29c6b033c04b4e339b122f046a94e318a4e149441344118d161042717c5a112f1372e16a89208cb70c9c65f8dca8cb3196432d868b0b9a15ac2074cc7998e1042716ca5f088628ca513c445144d38ae2dd84e30a4a38a65ec84f09ac316ec27185251ac1389e05283769c4b0d646b94e2385b21ea2710c4a108dd387e2d384a10dd538761bb83b90741386e25e86a38d4616da6e2cdc51179286624f8a189c331afc3568d569c2f163c2c888fa9c2b0b643d14e1385aa243a708c2d90f69383e16c87a69c1b0b544894e0b85b21eba704c3f5004d381e208840905460ffa642c5251909325624b86df0dce1a143528c949c0b18fc2794e03881e380634586b09bff37e44604dfd8b0a15fc21a4dfb8a8a1b52075c0eb02f537e6178881c9bef0f6c26a4d639ac60dda6fac321081d329e653818c9be71a2c2074df189c214ac6964def8d92155a6f6c5a50a8a179a6f5c2f1102137a6178881a9bcf0bc440f49018a86151c4804bf987d2352c2278bf91aa5379601382951bc70fdc2c54de186a61352341c3e908ea1a0c2044a25894228926efc0fd01f61dfa09fc13f02d937762a18bb69bb711142058dd98d161b9c6a94dd78dce16da6eac5430da9374e16a8800992f16e464b4843908603f45094dd18a8a34426e7c2f1102536d62248db49b9b16e43538dcb8dbe354a6e4cccd09e1371e2918a76992f142c2918c969b8b0bc440c43558dbe16da0b2c16906aa05926e1c8b105e220326e0c99b1b7f0b5448b4dbd81ca04a23ddc4490f7536ee19a83a0996b16ec29284e31969062e2c982f101fa062a6dcc2d5123536de542852b14e936d62a2849f176d36ce227844311cd35462458d508dfb080c37e40ed81c603b26c0c0c31b01345e2d28d168ceb031c33a4431809e10c267ec0c119f92d9e22d8b669b3714946cd442f8b4210ba6c6c5391b19021601980848e1b11ec3864d558a8635526acc5971ab133ae2918cea83ef00b40fb4343876a0d0a6d8c2631a1d328623c8ca098c302ec6304277818609da1b3c3b106cd32be2468cae9ae7125c6b94d098a4a34226a4c5231a91336e17e8cda99bf120466f46db816a1b6a6d2c2871b49067601e819c801313e40044daf879609ac0584dad83e6092a6d5c28d059136a622c84189b4f118421b4da585ea0b8a5bbc2eb16ee0b8a0cdc0cb0335368e29584ee9a03340428c4da1829a00ac6394d9f850e0bd4172413f827e30040b7409b819e026a2f9c23d0c9515461e2826b0a261542004c0090be536760218128904711ec4114d9b864e34224edc9d113b614b429589ce93b72744539853113b5274629185270a4a2742217c44507ce10ba411c489090e208a426c2f105e621326ccc48d0835365e06b80d309ad3656506832713ad1b8e01486e29b272e4c2ac4c77819231da5dbc59d176e179a5f0c1e517c136461e184ae9b1f14dc273836d0a2d153e22289908a9b153c2a64d8d8466))) (q (ReplayFast.packedGroup 6 0x170c7888c090d9e11543d146cf9e8a167412345c3837627e42e189a90b1e230c72488688d33372c46145c392d227e42e186991352302476c858f05f2149436886870d9d1c361808daa8d9f261c38687b48d3326a44b4898713f20fa42e4844f05f22ebc0f68f068b8726a422785251e9224822a4c1ed178106ee4cd81bb13210e2614085a90d7506ee4338967037630d476d854904fe0a344d789a7090226142c88f010db21a4c691817107d20be427183891786125c6a585c30b52141412588ac8a93269c4b3848103760e244b38c3503763c044d785911db6120436c86930a9205c469189848a93259c0dd89af186a3b6c2a443899e0226141c489548a93138c2c884811e021b6434f82f905d2089428486a70dfe0b941808e6f092e294424e86eb0ace092c72844bd8b6230320ddc1bb132107062a182428377259c61a86cf135e269c6048481050e30d417c87550ea226143d9849d08a226ec0e08d9f1b4a05c41128d230d321a5435c86a103763cba0e0c2f9050e261460487b31376114424e87510eaa12041808f0502e2348c34d86950e0a1a842f681bb897a12ec2a185490376070433f4c358a66149444f46cf92ce247c4d386cf1b4a08944d784e3130a12747a789aa8d9f0a1c17c8301175e2fac0b889af130a120424e8d23186a1b3a7a7c54317ee30742844f4d8c7e33827a5ce5f1091383670688b49e0f1c4c78386b09e93168c123ce651781090e299859104861a9c36c8e2b0d921a7c2ac823d1e5d090e12386c90d561af438982431e5d386670c8f2e9e23243c16b8f109e8f3c7472f4d7d9afa16da7a2c5330a4a21e25e0c5b717821c4a7a1c453088a1f1a7a0c5b70dbe372635586850e263724205489d8f460b5c487469d913a11c21c4c5bb0711129e04f869d094d36ae1468daa9e7f169c1f584a11a062ff2774c2f900423ba275aceb5116d3cf62fb86a90e253cee17c88ee9b0f023c6c34f398d5a34322d7c2810b5e1aea4fcc48108f227e279bc545174d3cd67978c1d0bd90e261b083889b9303cc0f682b099d3127423c82e305d20c040b886eb0aca1b12267c3cf099d26ee22886828b8712742c986a713761bfc67442998532170a4ddc49d08f21a9c36c86ff0d261a7c2f68d230a120c044dd424789c6156411f82471b923cba799ce491185224673488909da73b4c4614a1d893a127c50e424b83e6092a798c49d093e1f12767c49d1d9d3cbe27185089e5b0bbc42f4d159a2a08e25ecc5bb17b2355a795c10f011e069a4f8c48108f227c2778c2f91de134a636b84e31a513ca61a2831e9e4f0ccc768489d913a10b2624c3d518913c9623a8f239abe141a790c40f1c02355a732c1ed175d1a0e1b0832719f61a0c34481710d7239941744f1f92be22c442b8f1d8b22392278dc31906953c662c88e2a9e2f0c9c67d8e0109ed3c561f3896a9e2712645e743c7887210ec1e384ae9beb03cc6fa4f1199b61e8a787c4530f513c361fa8347063d3c1e3458f069a0b0a1c66d470d9a0a1c32785c3f50b150dce1dc83729e1312741f48481050e113c78486970e02348c60581710602367a784c6871e0f34142054f05850e0be45f58bae9a671a4c2384d0581e60ab2677c49f1bd9334e1748cd305c91b1e36486c70d7a2ed42f385ed0ac633ba285c6c90d8e1af45da850b19da34ca5fbc5430b52179a4bfc6a70dfe179a49ec2d51279190e1838bf6844f3b1c6828d5a801707640058643044d07a642d897f03d2151c2728cee938327044d849ef87d21b124d9c3e9177926c64d9848308f226c24d9c9b308fa27ba781c5651a39348e1f48d229e033ab446049f58b7a16ec4fa4eff8b1e167c2728d7d1ab53bf6240847b14913bee169878a980b3014204401580ee0054776468388f61a0a77ccee505c53bde23c89f69deb01dc00e82389de70354044493b8b3a168c2cf893a97f712540898bfb1a32069a453c5a30b42229a778c28711df047c15648df91be23bc24d88e891bf127c24e88de9ddf0d846a54edd85f23b72776c2e505ce01e47724eeb80ee01e4173419f8142074c0cf4ee982f208e2773c8870c762212772c293052a009a771c07700ea069a770c5a30b42244276fc44908aa1e9276ec1a3034e032c0e94edb8b7a16ec52a4ed98b7a16ec4c04ea7890611e449142d39d4a247c16987b29c3b38741cf42d19d4e0b426bac5431ae936a61f784951b513b5e1b08d549dab0fbc6d44ed385de21a2437cbbf10dd04c602681309cdf13942a38cef1a2126ee1128e6e8f6f112422a89bb17fe1eda768c4950226119c2104ce38b3a338a767c49f12d53b360b882e4992f16e41b0847d192e1b5c36c82250d722ed417183011a653b2e2a186df0dba1af45da850b08da35d2764c4a11ae93b1e2a285569d3b264416a89149a9711e42dd86d90d261b5c35c849d1942352c0b8856f0aca143437582251d393b1624f8449176d3b0e25085e6924b24cc23e89249c430fac7104d338a86141c2b185e88497165436886d70caa0684153824b00fa34ca760c3cf00fe0e1a562c07f158929ce2708d0d0d521abc5da86810dca37b468b84291ab52276347869691232274297852b11212276539853311393afe01e80949d7b0bbc4314ebb8ada0a9a75cc2e105913ade17788609d6b0bbc42e4e9585de07cc74a4a19893a2862759ceb308fa) (q (ReplayFast.packedGroup 6 0x288e4f2886693e7126426b49e59db626bc4c286cf135526ee2858556926734cc36c41e98b4e07a42f348ef88f61e1a363c5a70b5224c2285c5430d8e11b428548d389660f5c26e48a789c616440f982811e79220e2d384a107d6340c2f34879814a12ca439c87308f611f44db487393ee121c4e247d58c7e34323e4c6af1a191f161ed8c5287bf0fa41f589ea84871504121412d87be0f5c05840e181c204b44c447b7892a106a3c3c4a10f891c363ea844d144511ce6af8bbc825b04b4070899685a711243e4412d825a038416980e10f6e1e1c09680e108e62ffc386886b9d2222e2386cf3b08e71e1c09680e105f211cc1418e690b62163c42f88b9133a25f4177859d093a1c34375478781c21e1c3dbc47912f91e1e734812d0b1e16ec07082f90f0e3cec3db47c988aa1f223dbc12d0b760384734858f05f211cc3c3c8b91e5a26744b7897d1d9e1f12239c2f908e51b1622489e488e7257c4ce8f0912f90b4e1468287050736fc45c412d9336038609680e1051a3a740708287025a22da0ddc47b126504b6070812d03760a0c1468db8850704b44d3424b822634e20ddc12d01c20a1c45e412d825a06ec070828d04962ffc169828d050e22945ff828705ae1e2a125c0e103760a341258e5f049603840dd828d050e164470684791c91092e070828703760a34706824b089e22c2125c2830d3104b612584950376138c29285bb01c20a34143827f0b1204b470684791cbe164474a412d849606ec070828d050e3834316812c849706ec070828d050e092c23c8e0c8497092c0dd80e1051a3d1a125c1bb01c20a3414386c511be1edc34c41c38a0e357c23941bb90ce070c75681bb092a138c29285bb01c209fc2c4859103e63a3436884791309070e070828711810386070898d0f0e092c5ff886b03860384711424b90d6070c1258787052e038475a897b0b2225b41f584a1178e252c439844d1e4e1ea2439cddd131d21ae07089908f8b0fac3778e1f0d360c0476684708f0f03844c681c301c216444ae885d1d0a25ea3c1c4451459070e0e180e1116d070e79d80e1131a03840e188b68d9f11ec0e041c38d9e14940e1824b01c20be41558cdb03da1c4c3548bb50d3e39bc78789fc8d9f070c12585250b3a0be42a4c54905551a86250867e8c6f11343ee45c38662107a125c0e11325070e07081c311e907a6619842c83870be447781ba81c30be412581e908f203840e1844908aa113c2e18637093a1a74441878717fe21e234ec59d0b7a164429981f305de1bac36886ef06021ab434d82e502e211c42b784f08c6f26a42e1c24b0386113c22a80e103d211e42e18f1d0c6e1e045ff88568c6f12742928455089211e42c882f910e612b43c18ed102263c9c1908bfb065e21ac1ba817106c23bbc6cf82a517090d8e07986ce838703840f4824b03860d8c31b849d08f20be44318ebd0a660b5445386e912360c04656463785f2164475e8e7f093a11e42de86e90dde25cc180869b1d9a18ea1b1c9a9038703840f4824b0b861f142928479093a0be434e814317fe070c42b83e90cfe356c43041c388f2149424e8ddd0b7a164417c817d05de1a9c6a58eef0dd2351c3508363035612ec06281c307a6199431b469d88f2127417c869d114f1ba4169830113751f1617c8479093a1f1442c83eb0cfe354a3e2c4791e391a761778a4a8b87170c07081e90d3a11e42de886909c614942c881f305de1b443568c0d09e91a760708e1104951a3e1f4867f8dbe1b7434a8bb513e611c215dc2250d7a3cba123c0c50cfd038612580e108aa091c15d862d17fe1e2a316c44911650aee12580e1089e091c45840e1848e22f407082bb07de165c0f4824b048e0be4347849d0c5a16c468a81710d3a1c34605469d8dfe1a546508361182a22ba347c247118518b65ff85eb9d1e1e2a15dc1e90496091c2e18283893a1eda070c1e90496091c15d82b509c611e42c882f911be230c2ce88b307d6038418082e305ca2f840b8869d02560b1a070c3eb08f216f417c817d1e7e17ac0b886ff0e0208e4369868f03aa038421682830c5a037a15dc1e90496091c3e2812d914a229c27185bd0b2222cc24d83eb05760d8445785b70dba3c9c346812d0f151f1612582470b86237c3dbcddd117d1b162248db311a507a612382f90d8a30d445a898710b614cc177859103d2305475141e98b721b5c35c81e88d8b216c61a824b19d2120c36287c51e4e1eda362c6c503e614cc4c3824b0b3a2f044c04ce98d8a0bbc29989870b2216e436b86b905f207a60f48980986b1b1442d8c350902256a61ac2ef12b6392c4c048738892113c43946c5848e22d2125c1bb04960fbc4c284790b7a165c61a824705f2164436285b11a2a26bc7288ead0dde1a6c6748be11d7139464838f011dde305446746c58376092c5ff82470ae70b4c460424b930a11e42de81bb092a30d4123859105f2230475686d10db21a4c4d7849d19d2089412581711dce1b140f983e50ade15ca125c5910b7a1a9c37f82f905ca0c0470f8bfd110a159c12546cf86421082123cf3b0376170c12386ce9b9714945e047c5889211543e24d9f9a120d84354869308e5348e22c8cb285a304f44bb8f3f06020b42606c3211da127e60fd8203004d091e17c8f091302113c2ce8525048d1b3e3678962937716c46d546cf8376) (ReplayFast.packedGroup 6 0xaee026816111220e2415d8c1308261114286847b1e3a22ca286c44512d5104e4ad84e3116225a44b2895903e616742a184a109e20f7e60f85e6857722440b082bb00990e465088a8714aa23bc51d42bb888203841ed83891e023b6c2c8849105f226141ef896708f61b4434382bb03921f1426b85d1093212cc28683c302e20e5c6fa81a287130a3422080e109220be41ed82ab055a2fac0c7819309ba135c2e8836997a231fc1b48bd482c301341c481611de2038422082f90826110424883910bd505861c486cf1e961b3c1c4804d112211d417c80e10c5634840e4844109220f6c26d8499110a384c443817119a6190c0d18f2b0b12160c0558ee5065a0d1c0b0835c910f16ec2c88899113a221c4c188ab05de143244ec5bb038235d420086ff0d56355a44cced30a1a261a443c2d5117d2216070849103921f142e883db09b60be469084b3015e0f0c3218bd1072e33cc0c981648c5718ac44e478788f63c72367c28719b61b3c1c4804d10ae114c3c046cf809a0e241438cdb0d9e258c22987ae8d9f3b6478884530f62196e3d386cf0f69131626289588c57114c77d44c5889a1e8a1c4c891009a131422080e106ea269c2718edb1e0216444b388c1130a0fa423d86d1135e0e2448f450d87d211ec499450599e6059a262cef1050e013422080e105f20f6c26284d712ce126466989a702e2261423d83e908e21a6c38289ab123e2fdc4d744c5850e0be469982ac88db321c6d242d192ce0aee4bb84470f65013623680e10922013415d8589051a2f0420d811305a104ee09d843a857701342368bc1057622440708491098a32cc210832109921b7c3558d5709de31ec27088988993354c71785b6898b11b402682bb1122131423681130576382c02644c582260b643c0865b0f69104e2488ea507232ffc08981c91a0e33cc0d1437589220ccc1ed8c0f08420fc41ba85d107420e5c0cc8390857724f445e8891009a24f417c88c3057622fa1c8cbd509ad0dd624884dd09aa06645ea839885a324f40f3cea50bd5057e112850c809b2f0449e846d0b2e038424882f911223c04511828d1dea013439083ef0b62356408e84191a2a2fc418884eb031e064c12b854d03ce0b8c182815f06ea0b4444f8907150a2a1c53e81f31e6d0b462c8850511da27640f988871146325c450415f825a292a026ca23051a24f478088910b220be41c8878708da288c14683911db624f4780889117821644070849105f223b4442804d08420c8468486af0dae261423e8954809b0be449e88911db60e44511828d08da164478088ed110a14f47748bc10b2e03842488113023a01340af8171135e0b4420c83211a121aa45da869f1cde26820afc49105f20694664809901bf21e426b404d81c2124417c85e3051a3ba40be84c5099206640c7815f17d62e6c5c58ba517462dfc03781af01be01341d480bb0c550e462368f2708da2f04070849119aa3514070849108da288c5e088d303260e442098c0e91a70a3477482f905d22f8409e8d3888270fc42098e1c872312442e888d307213516070849108da288c1468ee9178204f466a82f9051a063c1748be11a730b342c08c0e91db242447688cf192e242a699c2f91a07063c6694a2388da24f45e08a2317fe15ca511c0e10922340c5118cf30ae6341e089816894470be451181a29a0703840e48572986b3af445e42d1851a160416848859e0222125e0c46d08c60382286c35f0a192e9e05183069743226c0f989028f0f3b6c52a8a8714761e1c4ee48858b2227640f98885110e228c3c3c47d0f0d288e089857293eb072426e439189220e440c784d88a0b2e745d08505174d276643881f3119d26e62718506927b3bc423642d192aa26144d7847d05a124161b089bc872310841c884d48d0724f4482467f893219fa236ca2308da0a1c146868308e921d623d848712451a0e341846d051a0a1c13f8a231e961644706847b07d2392427185bb0b2222942d18d7c8d07288c2368287051a384a32dc59d03e62f022a4c263060d11d66dc88bc88db288c17c889108da11d476c8591117e25942a489ad134a2194177847b07d216742718e7688eb288c23682f91db222442c8854908ea11ec1f4865b0b22142c42488690b3a37346a98bc1054a17f2285c59103823cca23ac89112c6215c28584748cb722f475e8dcd135111d678f896288db224451182f908da11d443a82f90a921a0c4a8865b13511a0e1f4868313b23d0223aced908da164417c84750b9626e44a2895b12ca325c4b14475986a258a236c2f908da11d443ac47b0a911b564fc82aa8a93261c4c089830577150c36a8d5306021b7c15d82e288eb0be423a89ad134a16742a444759db2038417c8875135226046a983e90dbe19fc3428695197e1284205832112e603cc22e82b107b611d45f5487590ea21a442d859d07d23d0243ac1c10486268a370c3e91e2911b64b189f509c630d4681887510f621fc6ee85431aa611b43704d0385f2142a674c5431a0e354a285c95b12ca25a4285859d0a86354c5e08559047a3b2a61ac857186725940e08968981b11746a246c78d8e26ba5fdc6ab1bdd288e51189a688eb0fa423d849102e211c423a849906be135c0c88398970b221c451847b0dae1a9c35c86ff1cde226a511ca2312cd292e26b84dd095217442e78d6317a1)))) (q (q (ReplayFast.packedGroup 6 0x15dc2cb85990af610d471d8599080a100c54b844f173d2a5e54b858d0b3226844cd89ab11820a846f84d2d89c234b254bc34d152d3af62c686d70b7a287a615c59712b218ac4b6844f12ed18ae0358ebd098e1104615835d039203cc720862a98570d3476548318b3220c207ac0fd01ea03fc0308aa118562ab2765c441039203cc2bb857d0bb615ec3158bc1087603ac6694ebd8bb211042e784d5039215dc2bd834f086a18aa708c4e11c212f662928bd8986315dc2be8c309063239c2cb89eb01fa20c267fc4a919fd3ae602c85d90b9e2ee426e47bf93fa11543df47d7889e114c3eb470781e617642ed85970b323b8c38347d9889e114c3ec471581e617642ed85970b323b8c38a87669d6b15f42ed8a5480b315dc2bd805500b210ea720c43302d51f761f081cd09b900de01b8d628c57165c2cc8959116603f440745eb8c5617ac3ee41c38a4e0d8423e81c29a6715047208d4898e309ec12e490784e634ca1bbc59705fe31c218dc31b06ed04f62cb82cd120e356409e4ea9997e0d52477c8ef004d3a962ee85df03490066012801d0032004417c8ef8897712ec61e4ea387de387e2d8813708752fbe2d0849b17dd032624a8e1e807700ec0644e958e42123422b804508311c3e1f5870e9d23150c2844e8f892a107a746cde70fe11b3e2c086ce80130ed40044e87816a017a742c493084139fe2c984890d4d2db61da81d706160832327c6350c9d056e0a3815702b62db261fc3c31ac912ee61f827486830c341d6834083b3118c6cc40ef81de05020bfc1d9047a1902019c17f0066020a128c251049a07aa1e0c3c1062a0d2a1d5c3b7075612ea73bc90d05aa22ba661c49b1985397e0238c55040d395e02382069ca3234c01381050559376e1f38dda9c9f14ac725c5911a36158c2b08e289c930464233841c9c87047c6784d1f9a3e2ff2720c37b0aad364e2a28d931a1938de66e82bd1bcd387e5d884189c2f0ea40da861a9c27178420d4e118a56151427786a9176a1a046e884ff1beb0c0410482c89bdf1acc3814de79ba2307c6864de388d2196a699c4e30d5e1ae469984f09bbb011c4dd4cd1871a3342694c5911a5136fe0f6825c9b3f1aac34286a709ee0a942074ce59382301467289ae980b38347098b9f07d2113c6024ce5934216944c88955135614b46724d8d846a08ac0704c4d818e31326c0c3b3180d35f603c8267016135e61d6830d067d358e18584050651357e05f805e991f1254647424b892a092a6abc2730445352e19083cd06b9351e27085311c81351624e868e972f17ec5cb4d3d8b0e15fc1664d3984fe17da2fec5fd0b6d34ce5d681ed044a0952644c2f71911345664582331d31322e29c8c8a9a0f379c4614cdd8b4a3372018c0311b01142e049850a8f0f0bf43c349b98a4a26e25d6c5251e5d20965d6882499ab395c7214cc98a4a355a65ec2f71b19021605c8084992f0bd465e439b8b2a385a1ccc39b0bba0e62376c2bd1afd083627c86ed041931fe2c88e8698eb11f43684c358b4211342db4c3385f607fc1554c1388ca36625f8c1ff175d2f06035813708c205aa4eece37150a14b44ee46fb8df6354a5d5c07500f60e7a5d2c1391af123be44f88ee974704cc166472d85aa1cb200ac2f900ee01e40538c2100290326064809896ff2dfc4a4848712b52e7e74e88b68ae7079c2b94b9d842207aa524c3e9081d24f6772893c833f12547718113033d24f624a8bb1127a009a093c045024d2276754889d14912e6e01381791dd92e2e1fa831e970b04d40784b83851a12f25c0c5b11e152dfe23d847d1289295603b807905d1292e5258a03090626da525c481090e272a4ddc07b1375288e17e81790212069a4f9c9f317562e0c1228b9e93e727cc11e8249170127ce5bf82411739279642b848110b9276612f82650a31241650f8905147526ee1878026930716241564981827a0b320f4c12b03d10b3e16782c692d7244c24e8914927b21f408582f902f203c40d181631db9241e16680ef0b1523be2d88de291db042401348d385120a2c013489f851e0a44013489d893e287a44cc91b0a8e2462443ce4f11790b4615d82d0910b16c41fb82910b1521f624a8bb1004e042c20d45ed8bda3444528849d14c51f460498d3c8f8f04dc163478782220aca389cd4f0b621b3e2c482c88d3b1ed44d782d91185196e0e484d68c8724ec2db462b9e621f4425087c68bd71f4c24d87ce8a1b261424e899081cf039c074858a8a17125c63a44c588fa387a1c8c8b5094222ca1c4c52d186d0aee2628445098a114c3d24161809a110407083750576218c026816105760a34070838912c60e44229844105f222f44d489810f5e11ec1ed81c913e61a721c8c96308a630243d74389934e0aee0b082bb1122013422080e107120e4442b84530f02104e0e481371a6d0e462208ed901c20e44209850b13061e1c45f450b88a61104285865b08f607244c383db13e62272209c4531db230243d884530cb50e462d882f907222594458896903e6167438986a91b562ed41808cd6872325942d88ed9051a038424882f912d2256c619854313760f3415582ad17d6064c0c78a4a87130584448804d1db20a342c882f907120e4443e8f0117090e464f28966857722440268161051a164417c8389057630d41c88963088a25ca1c8ced90721) (q (ReplayFast.packedGroup 6 0x25a0a8c58f0d99030617984850d4d016602c815102c60a8c15080c1000203cc2cb814f12de2564035816f12ea11a4727848112d9058e060805901e6053c4bb41518b3222cc02c80c101e6053e2308cb681eb0c9c66440d18a561562060c059000203040a8814f01a1030606080010b2e07dc0b182a1054603d20b1c5990f1503062cc816301821e4a0b1c05902a2053c00080d195ee0d6c551405981a2083c0688059018103fe3ed83cf0f7103062cb87b301f6259a02cc0d1135603fc23080010182034407f820f05461c542be8b5b165a0164584855516be0c240b18cad1672247c15e821916250c262cb81c712ce03f440e420f8b3223020b1c271177602c41e4816281ff03442cc88e70b2e27ac07d88310f9a0724515848105460a845198a3d0a5628dc68686af1d79034607f80d1018200040798599116622e42308b5b165a01ac5e088bf114a15542d185b70dbe1b9435586b3117613840e5cd0d09fe07b4104822281ff034407982d501fe25d45e0891c81ff0b5406880f301fe25bc5e0891681ff0b5406880f30b2e03fc4ac8bc1121d03fe00082a10546393c29580d101fe120420384f70d5e1b946ad81cb08c211a44b641cb96b62d0c1a68357169a33f455b40d18002165c0fb80d105420a8c16c80f58f621e8c727847b0f4d034606085990002083c2b982b50e0e17642bb857d0b9e165c3c5871b117e22c40a2815101f21fec068845d0322072c26a8adf042603d416440d18bae16640e988b701a22adc55a83cf06a63bcc457420f8b321e9416c88b2841b082427f41f78f56166416c88b882c715dc2bd843e81eb01545968b5b0b322eec2198b5f169a155433a88ab0c9a0b1461383431625030606080f502c60a8c2bb857d043a086c56d82cd15f20404160893082c7166445940f5818203d42cc816311660004151821d161107563718ad282030b5448840f58002166410e87a502a203d415188b281830004110821d0436040462780d316b62c4c55b8b0902a2030461e82a30bfe180433686390dda07dc59c823b18d1040610d821d044200042be8143097a11845ad8b13156e2c240608c3d0bfe19b43768549167103d6552835b161102ce1a4843a8057030405f8b2a800302cc0008405020203ec0ea820d01f6100c1fe840501ea1f7c3f385b9054600aa07ac58d041e03d43f0420f8b3a16e427082a3053a381207ac5b90b1a0a8407a87aa841b02cc00084050806040407d858d0fca1f4c3f787eb0a5616f40aa41d58fc61f343f484e10fda14ac27786a9176a075424c8ded0fe107563f184e10a5613bc3548681088215dc2bd8435067a345c3f84101888215dc2cc857b03aa239c47d89091206242c29584e10b4a151427786a9176a1a046f6810109f907562cc85770afa114c3c687910f1e16d43ca8e111df5055615082a31cce1b42059c00102aa02ca0c8ceb9039602020bbc6dd176a1b9435985770af6345c6f68101867a126421a40f58a561b5c35782a31a1902ce2cb87a2810718fc27740818bb2173c67f80b080570a845ee4001888203cc035800102dd001e6258060800b358c6b7806080070e3c19d400181e6165c2cc8c2b178238ec7208a9700d618ac202800500060004015803515622abc552835104322ad455383a7041a30bc55d4005880610142208c2b0af615dc720843b01e62f0454b806b0c56050c2cb800515622abc1a88ab5074e02040e880a30166032c0698a9b15562c14003830f01d60cec550837901ba060c041860f0c16184c30186230c5219940808c4d01ea1bc455d400795362ad42ec85d70b322acc1ce837d000e39dc07e88ce810301445578a8b093206dc0a185790b2e16342eb859902fa02040c88aa100de03740bb8ab3061a35e4602866f133618842fa8c650202075455282a11cae093c5ed8e2b0a3a36da0bbc3c31acd02060be8a9b000e36445594007817635e41be8c7c800b10147208a970c5601ac0a1844100c217fc300863d0c1a00141ae8b3f01aa0ef461d83e31af205f41bc8b4119a22b2c05a8082800b18ac6158e41080a050c03085ff152e12640798bc1036e17642cb85d70b320d4400380af014a0e8c1e183cb03a20c1c0028191073a3392002c63d010235e419f8b53166e2b9c00280c103623102040c04b16962d245a88b3515ca03040d88c82800f11043158c2b1c8210140a1806106a21804310860d080615ec2bb843b01e62f042c6800715322d2c060808103a205f40bb8acf03222b9406e81011d3a0a8422789a1133637c44d5417782fa020c1bc837d1aca2d22040c1430b2e166406581c7159e03ac572818318ca020c0408b0306f208ec72f4007888201ac3158c2b1c82050c03085ff0c7a0d4430486650c021834314857b0aee10ec09a80f317823ad454b80590b2e083c05180b30196034c0e38b0506120cec1bc80eb000e2b4457481830105001e20184050b1a166467e83a707a20f4c19f844f000e37fc41e8df10b7a2a44546818302ed20f62cc88fb01fa20f2184cd7906120c3c19f83a716a52c160088047042a088a107c5ff0c7a35e430086210b2e0744058817d041e35945a983a7067e0c24003833b17ae011c582420f866a0cb401381d5041e364431e8d790cda2c441a1820b16b20af41388b369c832a5c0798c2b088201ac7204a9781e630ac5e084410c56) (ReplayFast.packedGroup 6 0x27825c9cb951725001e603802f000d10462438327082239126c5c39d1b160e5a733c0930a763872730ce6113a614d444a4e618a6614c44384e578a6614c442a4b9d846213a45ce4e4f846207aa720c06b06b935be1f98d6e9c6b119c3e84e2f846213a40f54e2b8a562df25ecc59117b1386628689ae9c230fa42fe4d859b0a1b7a707c9170a6224322aec3cf0ab91c5609b87149c13227c01384e91ab1329624c8ca49c0b137c36943a581760e926fbc813089e20326f7ce0f1169070e27281c2982317842ea83bb1821375e23f87a69b9b14b4295894c9b73117c2fc834d1a7536b60fc8201004d193e06182750c9e07121d2c37d074917e61f78cd8874b0e942fc4d858d0a1c226c1cbb51a2136063fd877f05b220726bec9610a8e258a6b7c0910245320673b895484a732041294d67913a296a6b2c107022e009a61ec5311879062617881888c4711ec3114c2f891e30ba5e4cb531791358e2d38e608cdf11ec3374d618a463a42387c47d0e1d00ce05b8032833f19340cf437588c60dd2672c2ef19c931962338c6490630f844184d5d874e301a2e1c4930b85353e0148e869a77116c7514cd18772334269bc4291b01066602b8d7c802b007c00a40978332025a694c3ef1d290e262cf8388914f14cc4534b9b85f22e6a68cc5251e69342e2928e70838316e40e04d018a463d3a67fc4851d8119662c98658996b149465a4cfd8b1e37320c5c4890315090e2dd824299eb14c478b45af8b2a16ba672c5331b5903b600780ec802b003400a46138c261d5a663c59d1c5d1f1624787c4981b123c6064c9b8906326a661c5251c31032e0658c80998338344c24ca78196360a130c2611a1d2f5e270844517ad327e2418327089e3aa264ec1190fcd130624184c0992709cc1e6855c81f7138407d8e011c891c4e19e82090e252f26070853b1791320e2cf8533186d2f5e5eb8d6c830318ec0c08cc298fb30dc2db85691ab9319608b83370839286e2968a1a98ab164c64e40ef81de300420d4c4f865e1062626c11302dd312e2328c8e987b121c73944518b26114261dc0f90bf930be2348df6985714ec6494c0585e614bc3684bdd88be10da5ebce0109dd2eee2918ce8927302f431982e2831303f42448188920322fc47fc91d05aa26aa341cb950d06150c2a28db911fd1a0e34189010a8e0b5449c4b95972a29fc2a38a84972b150c2a28a7c8d331a644d74b9395062a242a08a86835b06b40d586fa971313846f68def1a2d2dd628e851704d709ac2a94b738a8a056a5b8c49308312d6e11b81ea88e70d84239850696b313847224b538a6e2f225a5c4b50d992d061fd8bc2839713840e54b11893237b2365c1ed0f0d12de25b8dec83971bfc0e587008d6f13842cf852b0aae1b2436581cb8d561adc0e540fb88861e9207bc0f701f62032582c4391a9e04e46854af985e62172574c593198d2b9e5ba837d16e52b965bc8b9495b7150c5d64ad198a235e2560c3271e4103a60748e08957b12a426b83bb086d2a662468119083616241f883f313f20aba54bc0e502f52a4601e8e34812f032c01e8096951b02bc132825f1a0129b628e825b078a359a52cc89d14d9291e2278c36948b14e411982f704b5286e1e7855693c714946944205823608124c9c2fb11a60ac2498c3391b09174e2e983a091570a1408a82ae907715942b084891939081610282c29063073426d4451891211423ebc2851865114607c8c9c8897112c228845308aa278a3dfc7d70f7d1146225845114551f6e1ed84d288a3112c22889ea8f9b126c51f47c39436127c52247bd948e287452c47bb8f761f6c3e184430f991eee3dd8f430f791eee22787ba859716042c482ca90572af45608ca682b714ac2708557172613ba0a5c15b02951fbe19083a28fcf116c65947df85e614d403f848b10551f461998e848d430fac35047b9888a1e961f38327090e10223cac539046614723c9c1fd1d250cfe19f8489090a280a3c8cefd1dee280a3c7c5d30ba20e5c1cf878d819e02523b6c53b0fa106162c3857f059101b60c2806c8ed315342a983c50a390e3e1c78d1885870a1c157420b8586082a3b2c449089e25623b1c2f31a5d08561df8552817b09b410a405d817a056402e475f81a63112333c1ab0ccd1d761888cf486370f0c18d471b8f4222bc16c89548bdb17a42ce85ec8e2b118469b415d9312113c4af414b82962dc40a48b88829705740a5470792d2264c22789ae8d9b215c42e844f10cd10e62d884388d23125c1cb442d885a1a446eb4041807a04a2001c0410b2e0c3c00146758b2e004462a466f87d2327c237464d823e1932332c0fd081d193617e84951dc5133e24184ce8c7f18fc222844f0ed118fe3b184490ec918e605081d089830f3c260462b85de01fc07e818c8c530f9c222840a8c470fa407c840a8c4318843af84790eb9188623e84830ed905fe063817e8c271c2c16c871e8c1f0d842938f2308dd182e03a80790ba2175412d46098b22358221fc5530a3510ce1f58470880f01e403b828d17cd100e2ef8ee287fb02a4053807b00f234ea1e9c07900ee0bd466043d183fe1e1a1e5c107026a116c0b543c98b76149c24586a687473a84664434384c602c219fc82f090220ea186c3a1073a0c841af8cce86133a5c74f420f878a0dc20fbc23305ee32f40b1c25b019a))) (q (ReplayFast.packedGroup 6 0x3b9a75bceb71175273e4e788b09e5b3cb445c4d458b960bb46a2470d844a2f9a169c2d30e193c3e2278f0e91e323c424088d69e7b232c24388d69ca3394401086d4996f0464390410585ea041464b48e391ae111447149fd91661114458483988d232da416c82d0902122441c482d93fa12144164f3b81fa18a249bc937090a201a79bc8bb05e2205a79ac16f01c605b277dcedd1029369622c8cb8989f0cdc021842080a72ec420d8123004e0cbc029441b88ce106c2338c4f1ac928663848629144117ae50c85ea93db36946c680b093cf113c22489e68f0727b422787829c9b25e4222896892533bec49449f193e22622512c32712c11b1672686c48f871f0c24e8a249e671ee44b84f3192c2114c3d64f099e122052797c91905aa22ea795c81705e6218272dce5b11ad3c8e1568337065e234a790c1e700d62ffc089846704963c7e1f98eca90eb21d4487474f9e3e080c0fd874e851738ec2408b9e82771624145813a9e3f0bf463782b30236234a3a7c2fd11a61d3c1564f178efe12243d14f15900212244874f1185ae2002643c28705ea2ebc64382e28ce3122c3fd44d1929a122c40a40f185ae1eb2043c2ff02f22e6c0d38be7034603c404384d10ce233e271ece3d04a91ec648e82d70f613c2e22d83ef09261d4c3f3cd650fcd248e245847f12453c26179885e94c312245304f078ad61022782c2d70f553bfe16a88b89dfb27e41614efb88f624d277cc03b03512f7609b8bdc9ac70bc41e44c238906308c6b14ef792a614d44324a01888a25d23ecc28d1cdd1f063ec8a0108aa1f0270acbb1140902be05180af07c52dee70a88b0940b3594609485b90b60bcc40840b388c202ca4f6ca05089227b23b2c76516f538f671e82589deb02940e840e797ea039a779c7ad05b222ea723c52706c2391a530c2f101fa31523e5c45508921f2a442cbf5110927ee197887c8bd7298452141318bd60b6409846c58d8a27ea777c30501613b9e0908ee69ddb124c774ca2d083610641988d64945b124c1f88bb11aca0ce421047cf8e9e33c231bc637145a11543e74637889218da626c1c91899326624a8589113e0cdc64c441388ba104a773c10d004d11461f38450906321e44184ba385222e8a772c10b00a5133e29684ce9dbb0bc445c48ab840622aa68ac2f71a293b3e07281249d9b0db43c7417f82fe155a61dc453187532c61438205195605e474c4a9988ca2a622fcc4570bf12eb61798c7e8ab3150c2ac482b80fe20aa5b2c6a90d3e2eb2572c11919611d2613c827b01610dfe05181d086f72b940a4874906fe0dec1c28b649927324c6b94bef88f22fba765c14102d5241e17f890693070bf408f8982883f0844013405380a6107a60cc0531831237e02988de91df014c4774e9780a63a5a283c0530a0d38260298e0884c3014c1304dad80a636b26b2c0531ac92a660298a989327014c4c940e980a603a2582c05316091d76029875c9bbb014c6ee434380a60d0a040c0530101064602981909bcb014c6f240c980a60322760c0531df139460298e509737014c5cd493d80a624f24ddc053137521f6029887c91a7014c469412d80a604b244fc053113d31260298c4893f3014c4fc4ebd80a63b9275cc0531dd9343e0298d0e99f3014c67c4db180a636c2648c0531921198e02986628163014c0584bb980a62ee2013c053004d2ec60298bb09d4739946bd4e9996c6322a700c1ed1af51f5627085ab0fa9362613980d09a5704446734c9f8ade39122b1c487064e02b42b185651a86362263acc3d06a9241e29d809304b515662fd852b120e156262dc1ed055d23861b088e0978b11142fe4b8f84663a643ca4b6380a6316a082c1050dab014c36a47a59c8a38043d24ae78a72178a476c5bd17891d6602980750082009c5d8875386622dc23a7c053023623b23a4cae716c50ca618583288e8b15842b585fc85630ac42c48d988e5319b42ff8d5e8d1316f463a42c785fe024c29d825c80af1a242958056839716ec77f40ad8a62327a055c4891d45015e2708d2a80ab047c17e89831d1d014e3a987450e92167c3a780ad0156015c02a80530eb2154c2a281cb1ba20c041638729057e2e3a646c48d191937262928dc89d53148c2a085569d4711146b64ea1846e0ba274fc5911be13a762428c36999b125421048eb8a820e0e1c185568dfb0a4465640178046005c67886fd18cd23866648ccd1371237e03b80b08263237c47088ea80df01bc0984e9b85ee0b8a2c9c5910b2628225c0c463091a108220fcbb1083d23be5c088ee8f77112c3dd4d5594be29ec53b8a751aaa293274bcd6508393a561f5895a973303940be817a96f725b4222895c96f311fc4ad4ae596f22b945bd838517313a4e29d87da985f303c19983db185e0fc4631835c972f16f423e8df0839714ac3818b9703950e26243844507113a463ca83c519153a1e45782f110153a163d882d9117d27a64f48a69147a110c5094e7394ba28c424f8a789ce308441114daf8a7213a411885188de70bdc11986f283ff0bec0ff82b2983301e46d748f7817e012c1da8c1891c323dc25088e094c33a6c530450789ce13a46b2438387060dec2834c2d8b2e30b205ec2c5017938fe71f8489090e20a2474c8e9088a23725cac5dd0a391a0e341869893eb17742e889f483872a1c52d8a830386) (q (ReplayFast.packedGroup 6 0x3d1457c8dcb0ac607b47a38119058519362d186cb1b9514165f88187830e168c5cf8eff1c7602b473b41878106168c02a8bff1952061c1e4c5bb0b1e16dc61b86df079238c20c3c05501062ffc2d18e870b6e1b7c37386790d4a0b545cf8e0d0ff622fc1b084c1030e326a0ecc1c91a5501c650584451469002e038800b190906a62468465023219340e482fd0352068c0ec803b0a09148e521847f106d07fe32681190b860a2466d41cb87b611942468421022e044c035835d185e0f043c7411f82260bdc52a85571ac903be23d88108107047c2dd85a303fe1c2c041896f102a257c1f38445091226544cc8523039630dc13f8c331e11020e38581ff01de047c2d1805517e2020c7ad86df0b6e1114407885912ea122412189708107138c29285a30b1e25644b2885712c2090c2a0882308d201ac1ed8f5b0d6a1b7c27e84ff0b6e0cf421382b906ba0c84041477f87820d72370c6e11ca11c2e0ff8bf300a907fe077811f00aa07fc16a8eff1c761fec45983e70912111465a8d0b064211a40358c81091e0f6c1ae83c112023cbc1cb82430a7621220ffceff05aa047c3fd80ef00aa01ac31681ff10923834480847f04863cba316c4651e3e36620ffc055023e03bc24682d50e3e045c083805303030bdc2ab40838b76138c04140ef823e06042d185bb00aa163c0778765104a16dc36f86dd17e222447ac86a705da3d4c78440ef8232119c0ff8d4101de05042f080ed1a990f262dd86a7079238e20c0c11f05aa2e7c3fd862d12020b5445985a30b6e1b7c34a86e70d4a16ec2428523186e0604706462d8c5a22da2abc293045e0cee54b82e8823f015408f82b1839211a40fec06b027d07665c081d903fa0ac209dc1ed058d047e2d1833b023e16ec02a858f12ba25b45cf83e702220bf415682b303fe09fc0f6898b112226242728f4c823f0cec3b285a300aa16dc36f86ab0d0a04ec38585bb0b46155c5238525023e39a22abce3b12be0bf470082b28277168c19d87650b6e1b7c35e86ab00aa155c3bf813b1af6200c0f687871ead155e2d1833b0eca16dc36f85570a5225ba2abc05506761e042e582ed0b461d942db86df0d0a1b7416a85bb0b1e337c079813b1a72155a3c0cd051c751dfe342870b81e6044416a88b119be22ca294c947187a256219dc05502260cec2208c8f07e601ac765435586aa3b4419086ab0d2a3324294433b80aa044c2d185b70dbe1a5419d8ccd06420e8c294cf27129a26244b78d3f12f90cee23380548277038408fc1ff1dfd015619d811f0f2e047c02a8453121e015422a844d023e244448a89170bf23054190890d11322384489411f82760b5c3bf811f0f4612243f78f4b0f563c6473281e682770b5c08f87ef00aa11043c082d10e1614a43da81e70e9e0bf40098f31027631bc0f687ab1af61aa45da869f1cdd047e16b87ab0fde0b5c3c080550882079c08f877f0f5a375c12187b091a715bc2fe47b983da35ec48b40f79bbe03dc3d147279ae626ec3b64557916622bc3dc88b080ab01542ab891a858f324c163455780aa155c39385bb109e245c4008f491232320c23f89128e4f01547a1855780aa08ec32186e50dba17ec5da87270e5624742ab89209133226449045578a46150c5dd8dd51aea385c2ab405580aa3d02073c0e7024920164a2836112b505fe3c082d91091015678285a30b6e1b7c40287ef112201542dd8f4f1cfe05fc40d48059e0a1fbc026417f82fe207a3f7cbf103cd015602a8f0e8f5f23ac4b2405583ce20142dd85a30f5e224416b8f0500aa3c447a588d30fde17e2469ce9d0f5101563f78054900b1ebc16b8c3303fe1c2c09084590277160c09d834711a5200e2928dcb09c60e8c0f6832102bd1ebe77085b70dbe1ebc48d81e70d563a8c48b46899246200c34488048f5f3b842db86df03ce0b5c3d78f051eb71aac7514f5990b2203c4b68529018135ae5d8822f1ad53c46788877e851316241444f5781c23352082c2870209358e2ca8d6299630f4c6584c4d88ca31322b1c44f0ac5005e17e801697df11245f74f558a5635da5c7c2f7171d367e13184cc8b27163c2c945c387e2170a68fc5951b3d1856028861482ab16540aa4c9589023252536ca6d0a312b062dc8d1e907714c4560455f8abe20ea523c481148d0d0e03a8342914f16ec45344738a4e11ca568c02f15a1278e2dd89e28ccf030c333462b891618aa307c47d0c1d07de29c81f6832311740c844bb817e12ea2d6c5950b593b0679789a09b2714ac6c94d0b890e342a67fc53519fd34967758ec08a170bbc427415f920e057c28549839b961ac42b28d24823f047c4c187b69ea734e47a34f519b9211347a54f4f85ae3d2e3bf82f30f013d2640082f3109d2be657c88129b932164179880e9a73138c1f38d391b913d1e42b82f310193d1640582f310a921a640f82f310d131c643182f310310cee3d782d71235022e29d808b18e1011618880450675028605080a704f928060ec8cae926b28044b2483388f212144194931900e11fc49a428985123b9c49888d29e87013448b4f4185ae1eba0ddc48103753c3e16b87a299d33c3c3d1417f8b4616dc37285fb0dbe1af46e584e30a8633a40bf8d609d2b12244074e519d2a2562397c8d31ca1076619b832f1dce2ec40ec47118e221214397462188ee188420c842107e2) (ReplayFast.packedGroup 6 0x3cc2fe40ad8a16229202ac0ad0016015408a81bb035224a405681bb022a015400581a91e2a072c0b081108397076443a41a988ee171c2e5858f08ca04642108321035224c466486ad1c6a1a220d4ccb706ea06a20ddc115001601540dd81cb1c7611ec70641cb97fe20042458c151ced06ee08a80ad001601540dd8e3b09120ac440041bb9e4205ce400847f1c1904ee486848b100104560058917015a01540b9813b0b76002c29284e303962f6478c832103da06ec0ff8289022a09fc49d819b8b1e2d0461b411585560abc2ef85d5022a1f6c0cd87c48513214449781c1125507fe78c81ed17b2163c29285bb0db2138c17d82ab04fe243c15983fb0b6a17da0ddc1cb0b1e14942dd86d70d5e04ec00581ba839702b402a81730276002c0ff81cb17e23d220ffc00b121e24341f683e91225072e0ec816082e70a0c2718525027638ec05685bb001601542c781731cee072c22f81ff17b21a9c19086b507b601ac797835d0b3e1a0c72e41ff815a123c141800b06aa155c29d8093061a24020e5c5250b7624442d08445186e0ac41aa417382e60a0a0ddc90d01ea243a09dc0ad00aa04ec08c8cb700d618b209dc0ad00aa002c141813b1cee002c02a80ad1e420d54246846517b20c842fc83db039601ac0afc35d0a760f041cb413b85063c841aa84650b1e2f6419085f919b224441f28e0d178e128434c40ad815a002c02a828b0276168c23a413b82be002c09d81bb07a104ee145815f015a002c02a813b02323b842e181ff126e1c446e5828918b50a2e0af80ad001601541458b9f090a3c9c40043d18016243a0afc00b02be0f4432642b38b76149478c8c3703da159415980f318a919364878915089e245c5d78c9703da1ee4079898287a3057c3a680ac82bf0f442dd8283173e38ec292878107a21934056800b02be1b7c6ad8f2e87a302b40058b9f07a211243c743d185061494056800b0b7601543d78bd9186e0c842d083d112211ebe056800b02be1b7c2db85a10f1f3054488415f8d7a1aac2e489171eae138c6648d7b064207b40af83548f03291c2cf8f2e88eb2454227890e86ab22941788800815b002c0568ea7124902b6005835500aa2fcc0564355922a243448b8563121d02b600585bb00aa163c4868e0f122e2294056880105e21b5c35c891306c222644dc40ad922a158c4878bff12223b8422483548017002c4cb8781112202b423a886300aa1e3c40c85a312c612242c7828705ea26944d485b9180a1ab415581ed19c2267a3c7c78102c202b23a6c0550b47046471a40ad8016254423a878100aa02b42d18963090e0c9c0888c71175e07b476c8bda8b47002c3a68a9900a902b62d1898d015a2fcc4b14787893239ea3c0cbf108e91c36277856f081d1c2e64f8d1e88eb002c23a467b888a31d22f4c3e71929096e03c807504b515664c5844f12c1002e005828705ea17a42ac86538556325c54b8bea8bd3002c682805481df1224077455997e2002a236c70912f904ee2498c9c81070c8409d400b8016020c236855905aa240477f869910921fec0e08489182a22c22acc00b08da058477f455782c23cb2236c00b0a76020c17b85bb0b46163c16a89011dfe138c34c85590a861c0c2f482b70ca6305471d83e911690f4622d83ef16e10c3634c83db0619032e6f588b48017020c005855700aa032c08883d110de32dc2dd858f08da1b5c357867b0e161c344a688550382255a236cf4510b60d847a38f450d8221a47848327199d04460e4811105fa31e4161803f0132028c5d3846c8e1b16ec07a897d133a391c4ca470b92be20144b48d7d0c110f4602a8cb71045032e5f880cb07a22dfc4e885bb0b1e0b5436888b1115e22e435680f487a32fc41e843ed992e03cc41d43d187a2032c74383ed1df50f4602a83d10aad19ee4b2899901ea254a2abcc8101960fb477f44b9879a378a1f6ce3b02e71a647068901064e150c47040cb8196002c04185f9064201545ff8cb702e5061e245847d102105ce16a8e771dfe1fec2458bd88197002c04185f9064201545ff8cb71d0e341c0658efa82bb37a445f40cb85aa22fc66783611c19002e02a818700160fb42ab8ca9177e12e4065894b02e62572065c1870972002c5df83ed195201542ab85bb0b1e113c35386d7128a1b2435c815d09c6032c5ec44b980160fb465480550106061c2ab84b917e62e7a25ccbbf088216ec2c782d50b9a1b5c318867b0972046464e8cb90bc20f4c79144b9977e1fec457884900fe12e41908bd9117112e62208cb901e622d40c6836109720e1a2abccd515f2113c5f98f4687db002c07041738b76163c36886ad01ea0572065c7af12c1002e5f8870b1952002c16a8e771dfe22d41b0860911761504480400b8e163bec38581870a0a113c6e18e870b92020c17b823b0882015416a871f00d60f2c00586c902e632cc65c814f02d617741978ef506fe1d7c0658dad04b905ce035871f07de319417b85570836009c20b834706ba3cdc1e68ea9117d002e27186ab09de35ec01c83230d7a1a543fd8719116a0d8400583ed02e62ef2385c05507a201540418bff0c9a061a365c27f0e1919365cf844f1c750f2661b83c9136114166e788b68793163c3538a47090e252a0c3c5bb0b4601540c3850511220f244c4894d090630dc0708f088793168c3268ca90792))))) (q (q (q (ReplayFast.packedGroup 6 0x321c10982ce8a7b33f468d899c88db0c846bb440b89c20d161a284f087eb16842cf8a2e868b1abc37284c885fb04f41088bb082af008c142815718de07ec0f68cf1023603cc08482fd0b320f4c3e7853d068a01341fa86df0d0a11b21a2cb6311de331c2db86df0d0a11b435584f109ee33842b78321081611dc1a286f506da14dc2f7839707ae2dd2205c68508150fd66a98d5b14e10d164da847b090e270a0abc53d068a2ebc64b81ed01e603bc0ab85610b3e3cac31141578b6e0fd40ab46238b1e33f43688c370d0e167c52987eb141e188c420449b89c213fa1a2c0231156325c0798baf03f607b41e9810505ea0a142cc823909ce23bc66385b70dbe1b743558bb50c5a03bc0ab83450a42157c1f68d8f16ea14fc05183bf0bce02545e8849a8c5b3c243608d0d1e5517ae3c683968817102c4b045d58efe0e5a1e4c3c90dbd170e29988528b6714bc50345a38a56051c299844f10f5162e52e852f111115963e5898a8a370bd41e981211dce14dc3c440d981b2146a29ec53d0a5e14cc4cc453d90ca14ac42f450f8a621732286c5b90b7a296a285c7c110cd132e2c88d2c84732a5c11c41bd8f6606f440e4475858e0c847aa446b864e380c722431d863a2d4a21bc5bd0f2d0fd636f86c11e1218b4795437b934225541938df086b7024c1968e92863b0b042f742d7860e0b8a11ac32f1dcd065628588a10a5622520a4c3d31dce3bf2011c2f50045051e299852b111503fe23485e10baa1f7206cc4750a561e1204cc31917be3c6a011c0ff004616641e98287175e325c3a78c3301b216cc18e831101322fac0c987b50046325c1438c33175e02645f5819319b603fc00587b30b320f4c3a780d90b660c4418e8c591a0614f410f814b0882132c026837b13a50266143859900460f4c3a780ff01b216cc188831d06322ebc64b8d0301e6080c66d8c331de20b0404c82e3046a2ee4388844107ea1c441ad8c590292051a04ccba70de202640ca414998b20c04172819306f60b5c0a440d9975e008c07f8287192e336c62c8d0307a6117455e8cd303260364005878f0f6503c61a3845d0f61036610f81ed0296036411a82e3060203c206ccbb90162087406c43f58f561e8c3d082af0f590b5e16b890c85830cb429b836d07b61a420e9ca5b08f6285a0cac4e70c9a145c1708ea481ff2ebc10c821f00460a1c61980e107a61d3c0ca8d8f192e336c778859901fe11ac3dd85b306220c641ae80af060e3164172818f02960b0207fcbaf07a60a1c0118ef119b6325c3a78c3301c2139c0ca8d8f043e086410e8c5903da0d1c1fa850d0c9a1ee418f8d8d086e0c845f281d3060e052c16087a70aca015407f87f116e61f8a286c599050e038427383f50b16166c4e083470abe3164079835f06de364421b844106b2143c180850d0e5e190c36f86ab0d0a170c2d1446d88da257a286c5eb0a1a1bec33789848a1b1e0428682d712d517ae4b289671bf62582287c28707a60b944f68193031e036224dc2b3093634342f5419580460a1c61980e1192e0a1c2cc85ef0de20b9417181950a1e178a3f4cbd914f919ce27084fd0ce613c23f0c2bd19b91ee677884e706a62e2c3dc8cdb08d50ffe36b8ae91a3a1abc1ff40a3814602942a947b98b12161c18f83fd0e9d1ed61ed83988f630f6c19687108ee301a40e6816c8aaf16e44bf449b8936155a1a2c5b702ae1b7c3428a19142a14bc43f415782ae30da156c5bd130d008e15683d3020a008c1438770862b0c541a247998a5614c44ef416382c609521a2c34516e90c36295853112a507fe18689f708fe20ba077c0ef03fd0ab61568baf04061e623c7c21f0295055e2dc8d1b0f7103c607887ed0fd23a343f140f182ae1ec43c780f11bce1ed23e6c3db0a6e134a3e0c2f310391efe1938966837b06f44c847bd81f21e7a3dcc74514151ebe299852b10c91e9e3df87e88f3f1d140e5479d976228023cdc58507fa2ec2156c287055a04343b84799850e325c7678cd282af1e743cd87991bce1e7a0a4c37b12a9051e0a48157028e2daa0a4cb8702922dba3cbc5911c511e3e3f18f050f311e261988ecd18591e063d3849d0f510b0616087968ee305ec669476b9d0631523b3c34b06b91d361938b968c7f18fc3b3877108861daa397ca5b13c229ec67a8a168e23087c1ae470987fa23ba344c4e706ea2f7c2a9468386da311a326c4e70a3d18b63558d0c8b8718b42e18a0a8c5b14ac68684f111a6283a315c3271425170e3848a4e8b472a046708a788acb1f043f6455f9dee14bc296852b10d9126e3e18a53093628e22abc7c314c9146e23a87888a1714bc2998a7689cb227452c8d670936290223ac52f0a661f82208c23511bd0e7e249839e87db01ec1b6872e87a31da428c43758a32146c03d8b6285830dd416082bd17210dd65c68ba8824b008c009812485f717fc33686ec85670acc17d430d891211ec41a42fb945229ac25087bc856728743e687bc856303541f142ab85560ab40218bcc855f1384208428b89ca151c73a842909f90a26144895e82bf01ac1ed815e851311144b74187830e252423f880a83ff2de440641d99d2a25620e5c55f186d06ee4a5832712b906a62d08449186d02ce5e081370b620a345c18be70422066407480b280ab33a422a845312b9002e0058055123504560db862a8223) (q (ReplayFast.packedGroup 6 0x14c435b868f879e005c2b9846700d6002c2c786ef0352332c6a8867d020209cc1908cff1972088c76a835f0a0e18cc5ca468386e22172338c07f19c904ee00b86830ce20b5409d8699002e1a3c2b94671802e320433880170d461a6235bc5bd11691a8e00b85730d061a3e23289011e5e14ac2c785b90d4e1b2435a84e11a5a3b1c68b8321079a0cf47204683802e320471d88230d05040608088b28d07005c34185bd1c191a0e00b858f024a3cba25bc6ff0d9212dc763466f83e62b1228ac5b90a8a3b1c6e88ded1c2e05421c2c58f0b721a9c36486ef0c5e1b645da85451d8e3a7c0aa8dd11bda05441c28515031919362a286b68ac301ac00b82230c9a232a267c1f31c9513062c784cf09821584351462b89c2049407e862a8ccb113c1938e45102615bc3324653864e0dea327c01700d616741118e5b0c9b082427086438a8a13fa31bcded0852345a316c1f318f61e5c19085711cfa2e02315c56b08d5189e13682228c4717043a2462189ce1a0a307c3f10ea5182e23d868e8b6716ec72345a38b7a31aa228c52d1a65111e22384508b27122461d4257802e095a01ec03d0eb106be2c887d480df06bc0374343819a0d0a179c2f3102515761128ce487170fac30743778a720ddc305855d0906286c1e782730a7e09746d7807d011a326c1c58bb106be0c8428b8e8f02162d8a2b2c4870ac90dc60fb800f00260dc42c3817b19550dc63ca8e9106e1159629886ab0ac9162e29c823307a10e0e2a183828acb0c9c385453d90f2365a291ce0b11790f261e485b68a3704ac1884515836a193a21cc5b70a2a1b7c36e82ed0d7a2ed421c4515986e33f42dd89a888b70fbc22d8e968a23084472744eb84222d6a1bdc58f06f61b7c2db85611e050dee342837a89870bb421cc5c91b8a341c3ec8f36882b04a40b743c787de116c2d88137078d021e75e849510fa2ec40138415010d10de11b893c885b0d446f043ed85e20bbc3f942f385e60bc4425437b9e0e1a9a18ecef502d10ace3e1854505650c661188a6c86231684216401f832a007c2d18311089e16ca188c195003e168c227887682cf31dc653816685eb274c526836114e90b4e5b28d7a847327542988a6e8407080c41a847d1051080e245847f138907ee5dc84dc828f38b45044125864e351a086c01318c5041651389fe81cf28ec53384431421011641985228047125c733401f828e162a00bc045003e16641e982f5050e008c3eb8c6703f6080c08288ef01ce005c5b1831081cf0f4c17a802318ce080c0fd8599050e04144778c0301d216c402280e709d60c640868c150249039e01182f518ce039c082c0230fae0f4c022801f0b3204143a7831d0621041617a802318ce07ec60187d7050e08e4011801f05ea1f5c633820303f607b460183d3008a14dc28d82d3020a0fb4273853c85a7142c0ca80f30a1a07fc16882d2862305844cd42cf9b6e14946e3414b84660cea0a4cc490741042679c86d0808b052464b8109175e080c0fd828719b630cc1e9874f1de21664011814b0b6223bc022831909ce038416783051772117438842d38b261dac36b8a0d14121f24509414b82920a1c66d8c97003e03cc778814a82af2d2c4464149803e14340a48e3f050e30cc28581568293007c1438c33175e398464b81fb01e6027410183d317e61e740a442cd8b22189a155c62b13bd0a1637786d70d161abc27a856f09c2103c50642358f7e25520e7ca37141a110c53141578b26055c4d541bd89ea34242708a7c8293073c4e4850b0292219a0abc99b06f6259a0a5c99b05a226844aa82af12cd052640e8955037a20aa00fcbf1003d04e60528766821b118470f40e78432080c0fd82850b3216c438482cd09ce04e41e989f880e33d1c61e8f44803f008c142807101ce055c5d781fb0292043400f84eb1ab1043622083ef029607ec08685b1050a1664773875d0b62110414285990bf2356418c8dfd17961c420a4c02302ae110403880e7175e07ec1f7814b021a0a146ac84e70291039e1e9823511222ebc10181fb03da055c073802300e2390c7a884411762052c77387531db20c4211acbaf040607ec0ab802300e211043cd814b07a608d40388baf040607ec3cd81570882008c0a580e707a63b9c3a9855f03da390c7a88cd90c420b4c31b85b905550c4611a844119b2188416982ab8f2e13842b2414b9c26300a073cbf300e3055c2208023050a1664038814b057616c41e982f5175e325c6d588850daa080c073830506220c6406c80e0842f379c6fa8cdc829701c4011828518120bd432940d997721c42038c1570882008c142859907a60bd45d78c9703da07ec1018623057616c438480e909be139c5b1874f02722e947358071087232ec16683490a2a144424c8301095e085c2618bd1182e052c7a580d91e2e1ba43f284370fa501c60118157050a0bd45d7862303da0aac03885b104320b32311c59900460a140ab83d305ea2ebc0fd820303da302408284e711de01c429b83ed0a7b363c5ba80a3077e0254196839880e3188c2af80710b7203bc29e40718b1e01c44b48445147226fc510874d147d188e7a384451b9114f62c786d10d5a0a245ed8ce1144a253a0abc02302ae390c14283d305ea2ebc64b81ed03f6080c086823916c6146c6ac8cc70b6e1b7c355862d030e157c29e42cf850a) (ReplayFast.packedGroup 6 0x8cc0f6820101e234941808de687db16e42c88b7d056e349a0b9c343088203d424781e7001614dc179817307170ccc0af88311c6a3afc3ed417385e624040b985b90bf20c84452880105e20dc674f8ec085e70bcc0b98e0d0b3a16e471d83e91d821384452880105e20d562288b7c868738340f3800b0b7203d46a986df06860b5438f87fb08fe2eb442482f705b208cc0fc82010c423af470a8d25051232ac3508e3b04e203ac080860b1916117c789434385e605cc1aa8cfc85e714ac48040c18b220d0c00b859d0b72354c61b86df07da0bcc3fc80c1108d0d0e29585c28637124c2338ee885b30bdc1198cbd148a18840488d2505af27341a1428b89c216b2144c23305ad07de11b8d2482a30f6c2478333191a118c6578b8109ba0c6c60b839881eb005c07a411599c2360c35440f59cee1a646e9848b0a62032c0f685b901ea0bc408a40f5819607b42dc848b0a62229408a8f2f19c21aa45da80f502b904563cb84e11e5d03d63f08dd08197032c4a6801703ee03d40658115104e20544b789891dba0a240d4411583ee03d406584d1102a25bc76e811510d605444cb899d1172168476e8cfd1ac61ad437f828b1329054607a80cb09a207dc0a8899c851316f44be41518e8e16e467e844105120ff40358995066e0cbc4cc8e150a8a05441088d5683ef14b40658998822b032c14140f5802e03d41f780cb0e8e0454005886b1a762f046328347020e227c013813b842212f208ac0cb01ea1d1c08a82831a760fbc5e08c65068e041c7044115819621aa07ac0170196134440a8edd01ea265c2c7899512fa16cc4ce40f581961344141899d0b7203d40fb885e81eb22e440a8edd12be0b643d5858f0a6a173431881150e29032e09d80f505da032c6338e86819703d4176813b18ce03d466a85050b760dc4683815d1b8a138c2a180cb09420e2a30dc5a10cf516ee45982f1101d141607a8cd50b7614141b88dc502ba341c76b80ca8b7703d466a813b03ee371468380cb06c2186c6e185f9064216ea30dc361064e16ee667815c81eb005c07a44eb928e255c6ed894481eb061c07a41558d561b2406840f589d603d466381551296251c22489530a5630dc2de894889d7055407a87350e3604ec035871517820dfc77a85bb01e625144a5894f1292113c2cf8e1082ab03d40aa84a5998e128e2c787330e6222bc4a38957129e254c2dc852b0a8a29cc2ab8d2f02a207cc25184a50c35103e4058945115e251c37080fd1789055607a871b027636e407a81550b6a251445789571292253c4a985b907d21384295840e88a30a6c3cb415581ea202c4a288af12ae252407e8d851aa503d607a8ca9002e03d40aa84510a6213ac2da862b089225e2315c8b712da262c31585bd12f518ae270879705362df41f5897a89d705542288531055a331c61b4451827603d4228871500d62f041bf8ef50c7213ac2ddcd3b0796045c1a38d0f0a2b39c401344eb81ea0554383813b08a203d438a81b70a62194c4ae84c112c9055607a85310b72055427585310b1e16e43538cfd0a2a06a44b884b712e9145607a853119fa163c2dc86d10d5a1a9c37f86b50b3a25b44c5828b19c226340f9868289d722dc0d488b282ab04ec22880f5078e03d42988cfd1bee163c2dc86d10d0e1ab435386ff0d921a3c0aa86650a29114600b84510d3912d625a8c3688ab388c45b445181ea14c467e838305b21ea42c785b90d4e3bcc25b8e8487071e2c22a88b681eb061c09d80f5070618ac6dc858f103e2b944618531134626b427589a90b76358c5ec86d90d921a7c22844eb8eb611941fe8337065e227c70a84e909d518ae07a80170d3912d62de8dee870703d42c78382870b005c2988cc7070a22c44b084e112ca1b844ad85bd081f1e5c14d8e2a870b14c42c78653088a22cc407862b12e10e0e1568969024a268a07ac01701e908363a084450e750706193840e81eb061c09d80f5041a0e0c14681430b7214c42c786d10d5a195467e8441091a12d41fb832108322e041f8811f038218b43fa8861070a21920e0c849117a070445f43f797b234b44cf43838b7214c42c786d90d3e1a9c364852309c62f641c18e8481eb04ec298820d104616e42c786d10d5a03d4337828d19fa110409b8cad0ee20c0437484991caa2f741fb8bc1069204a40068eee8cdf1adc33740f596f603d4291420d830e04ec36081f7041a16e4298858f0da21ab467e84411b720ff41908d2d117631ec43046c1827607dc33743fd80d6123420c8b81106216042c2858907e20ff46b282110a22088c63482c8841b04ec2dc858f0a621a9c35a8cfd088212342ce8ef309c234b419084190b0216142c48e85027a151410646b7847616e42c785310d4e1bfc36486b70a2b1cdc39c89610a2a259235bc5b90a62163c3688687024a3cca351c5b90b1e2dec0928ef28cdf208c33785b90b1e055442b812510c105562dc85310b1e1b4432a868f03e6055475887968d1f22c409288ba82ab16e407e815512c119be2dc85310b1e1b44356880d0ff61fd41938c7a83ef0a340fb8cab001e05ea09dc017001604ec1b88cd48277005c09d8b9f1952002c3518371002e320416a8901079e200439685631c7614c442781f30d1e2c1c04d866e8d47005c09d8c811952002c351837110911a8e00b8b9f12021fec38f85631c76))) (q (ReplayFast.packedGroup 6 0x34424b853b01260adc0ea864482bb30dc72582a30c45034600b8cc70eca16dc36e8bb50dbe1a1429480d10c3618a415084a281a325844b489650836257204cc0990046005c068815d0a563a14020c1730081057606884230132008c00b815d02e62dec6c08e851de61a742dc82f308a61e2c2cf84e109120bc474f87970536066a0b9c2f70a761c540e68b8304360864109821104ba01d4048817282bb034421180990046005c0208b7b1d0a3bcc22a844f05e61a72045c0f705e21e7a020c2f70a76005c38a8bc10c723bd4024821b0432097412a808b008233e437e40498e2a01ac02487c71b62088a068c0990046005c6638217091e03442e3852b1d0a11a40af8321126a16dc36f868506ee23943fe80ab11b1034600b8cc70046034410d821902ba2dec6c082bb091232f421c415d802e008c04c821701a2086410d8209091e331c234815f064205742db83a30dbe1aac6bb8cbd133d05760778cc70b220a4447488e30b7213846bb8d2d0d52057434086428523331c72685b90dc2083479b829f053108362c886d11a5a1a1c4b888171e762582068c017198e008c0688b7b1b023a1477982bb0d3a0bcc2dc83e714c2164c3c540d18046026410b83db091e331c234806b02be0c8419a832d0522088c13c80d10b6e0e8c36f86ab1aee13bc26f858b133d034613c8273002e03bc2c8841f041a23a42dc88e31aee34b4355815d0d921514068420d8b220a7c726820d0b722e8c1fb857f0b15107e2c884f70d621ab4345841f11d216e4368815d1b263cda20fc59106ee39346c985b91e6e1b42106c5911c9a08342dc889f004e38bc1fb42918642005c2c881ed07da13dc14881330d521ab40b58bb50d3e36f465584c3055a03bc36843ed8a7607e46ee8dad00ea2f4210bc017198e008c3b285b70dbe1b743428bb507da085c7428ef308aa1a7420dccef05e5085e00b80230eca331c2db86df0d561a141f6821703da209403584390836086c65e441b83da088c13c828d1956162c0758d3c87db209429588bf06ef206c4ba8f3b12c9085e6708f37105a392a04cc0230196086404c417388ba02c404084a906922c146fe858911dd026606581ed002e02642d880491d0a3bcc34e814b851a085a04cc017104602641c284a481333a1c6e1861b0b75019e5bd871b0ac61152024c5b1002e2f045d18d9c8047052c24a80490a760adc199860f17560fb401140498296026420582ff002e067c1868e851de61c6c270859f08aa0f3c024844108b216dc1a286df0dca07b433c85fb06ee3aa429140498092125400b80c9051e08440fc8e2f0a461504033815b02e6106a033c5810afe10640f58321044a330a024c08d0402019c19b811d0091106e010828f04222602064c9fb0191102e24a82ff1da2119c1258113066e0cbc1f98ee310fa36b4128c2111ad508e627984f709c214ac11c421f9762106a0a5c14b092602642cb85ef1855055629d849306662eac03584671c6a106430781070b0a16245168dad0422144411182511c39052e00b830d0196086410081f903da02640a5845907de05543098e851de62c1467084990d522ed46f6869c82ab34ec38a84bd068e18e444f414b802e0c3406581ed02960554220840b1de505562338099078e052e065821f043a07b404c801702aa052c6838e8702ba3cdc3268a73079e25b20a5c2ad019607b465484a51e3214c47258bdb05fa0c8420e84190bc20a340a542fd92e611244c6415587e60fc4228409988c6005c04c82a90c263a14779813d06420d5c19b832f193221f410881f9044638bc13985230a8214ac0aa8d76827b0aa46578b810b0216142c483f307e2047420f813c855301ac62640998132118c2468017182a0ccc60787d11d26057c6b7409985fa123400b80cb030e07b40fc820105520264683815d1e6e29cc2dd42a983da16c46918b6705523a1477982170d3902660f68017094a14c404c84d186422f6c156c5b9055902662318597195e1c442c0858907e6026217ec01706a20f6c6578b810b0216142c483f307e21144768811d0c260bf2228c0cb080e36b21b6c4910392314a134c2f90a6e09a41b680f486e30be424b837086db14dc198836d0d21049e39280171ae61db41b5845101260bfc24b8ce7024e0692047c497011e36ea228cc910e9208b469a43fd840e077c37c43ed8c1e125c1998c0f0fa20fb408e890704622ec21f6c1f904023b946d6438b92b611e44ae437183ce0b640fb410593ce04121a1c36d065a139c78642f39aa61b942fd86b30dbe1aac2ce84e119c235dc7638dfb0a8a13fc27e86ed184a357216cc1790206068a093c0e5024d0ade1a98e2483ab075455b41f79b1e33dc11b802683cf043c6c34173864236a207ac1f71735030606080f1802e1a62060c01701ea002c29b85911c1a03c45cf849d08f2030416a87fb03ce38ec0b985b91aa62edc37d86df0a7e0c045d68d151091079e24e859d0b72113c5fc83e91aa62edc37d835f0dbe14fc15b8e050a2d030670680f1173e11e424e800b01ea0bcc0b98bb70df614fc1808d15018105ce2248c15020103c670681e701ea002c29b85b9091e0d0c220817305aa1fec38f847f01e238ec480838b0bf21c847858321030233541b840f185aa1fec23f800b0b3a03d422283e902023b0448085450a560fb41768cd505b2) (q (ReplayFast.packedGroup 6 0x33540748cfd0c46072c40f410d802603fe03880d081d3273c45884cf10ad037673c838a81a304dc2d88bc108c2040c087802701d20d1c21d4071851e04ea01acdb9078d004e00b80d10026050c01182b500d600d43d78083064201c445d88b3116222fc46180d917ae12243fd40718f5e331c03889351c9a01c42dc8173088a25c442c80d905de076410640718b6e1b7c355868500e1020e1ed8469091e17541ae85d113ea0f043e284d5073204347364035998e1d942db86df0d561a1434a8083117622dc38e88b310921c6416d88b109c2337c299865d01fe13c401a832503de17d406e863b1169020e66387650b6e1b7c3428591010616fc299885710ba218442c8cdf09c20f9c14e86d2810716dc36f86ab010633842788eb712c2262c2b48a468107020c0f989e481ff1aac6bb88f1197d01c627b807109dd034601180d10026124c2338e35066601ac776860f181e045c14782110b0a1b3c07f8c69012a088c0ef81491c3a177c19d41498a6e33dc138814881ff02941ee876681a33c9c0094067822611940e48c4b189a0be47768ccd0b0a01a463c838f02c208dc6234013802e008c72b801300ce3354065882303da392c2da8385081d019e0098067004603fc663806b039211a40b780f31cae034449a89fd1c9a13ac2dc8173088a0c9c06c897081a3331c72b84c90dbe1aac0688083116230f445740ff80262dfa06cc5451aee056c35483cd176a2c446f140718ade07cc151840d10ad019e01180671812331c3b28e57019620842db81ed1c9601c436f4067998e008c72b876500ce16dc36f86ab01a2020c06c8209139d036603387650046395c1e48c7d0b7a066c19388d481070a7c0f9815d10ad004e00b8013004603640768cd51cae020c07980cb03da335472b8591030e0ab436887970caa15c427082a7117503b624681c902263be462640d98026008c17c80cb091a11946278127051a077c01080ff03da0bb472b8187055a2ddc5ed83051dde0c8460880d88107032c0f68b81030e1342009c01700261784011808301963b4419b821f08ce01ac10880ed0445020e23380130bc2177c1768c4f05f2008c10381df03c6009401081ed010607361ba81c7841e1472076c113191e05bc6cf86ce8027008c07681ed002503b60658ed104960cbc19b85850b122ec410881eb086e0382009c06b08ce008c2af8219038e05ac0b780ed00263b4412583210d9e08e418086a9055a2ed40e685ed0566302a0e6ced3138e2f6a009c02302f63bd40e880d5039a004c023834b0e2107360f08206838f008c0218113040e0a3c0ef833a831f3054065414b80f201d412c412b9dbe1152041cca901063c6417e4127891a087a068cce1129e31d44b040b3855a0c24353409181220cd474940998bd216da041c30d1c95019e2e585c70b820752011c0d10132008c00b80670a76024c0598b7b1d0a3bcc041845507b63a4c5e8812706420d7c34e8ccf0a45020e2958481089e356c36f86e50d5632fc2fd808319c102ce29d849717821c54081810f031e071c059801d17560d4439340678b62005c033841316f63a14779871b090e0c9c270869d1c661a8c229878b053e052a033c01700ce2f0438a810f031e071c0598735178203cc095873b055e1d2a095c12b089e1d0c059412b8e7602ca068c0990046005c0688cc716f63a1477982bb18ea14ac2db84e1068a1c6c36f86e503da1aac2fd847481a301ac04c82ff0046331c06885210a560c3449a849701260adc2db81cd131e25942f4897481a301ac04c82ff0046005c0688477025614ec04982b70522073669081c907b60d6c0af8bd11e6a079c0e64291998e1d942db86df0dca1aac2fd829111e20a646708d77090207b419082c711e50a4636f86ab0dba17042c882910902262c4b684e119c20f9c14d85f685231b942fd86df0d5625841488964825703442e085cb002e331c03580990046075423481c902da05bc09580f305e63cf419685b70dbe1b9435586b30bf633846bb81ed067a121c46688d10ac215146c4433d918a236446e8381044d0cb6234806b002e24d4474832d079a378c24c8ded17121bfc19e86ab08da0d72196c2ff1a4201ac3268ce304f212645dc8de285e7331c17985b70dbe1b7435586850a521a34196848707ce10bc4a7895312ae103419e8d4b044d0cb64b0896912ca251411383811aed0bce2e08cc7126a39340b98487088a251a0b9c59112c205cc4ac84e10536085c3698425084e2e2210bc6b50dfe18da0eac76507910346035809905fe085c23484911a42072479a816f021e075410b846900d602640e4816f01e6005c0688cc7004627f42db86df0d0a22c463a8629118d085e00b80d1198e026417f80230eca16dc36f86e50d5617ec10b853b01260a6465f832105e625d42f488f285e70b1c0f68ce111750a6646c88d7052333840418d76842f331c3b288b1041331d4457419b8b7a2322068c06b01320bfc0688469092234840e48f3502de043c0cd81d58a76024c1ed835b02be2f440e6c7271bc60fb444f8b9d17a9066e234806b013207240b780f3198e008c27581cd033631d20e6c96912ca05cc14f86b6833708ec49a8e4d0b721adc14f81730c360c9c2b2873f0e7a25c45b986ff1bce364c70b8dec82e72584539895881a301ac0a1809905fe05f4011823b0eca) (ReplayFast.packedGroup 6 0x26844c880ff0115035e00d80d70026292c07b80f98a1a3a7a07bc0131341035e00987991496164453f8d2d016716e454440a3893e155a045c97712ce03ec4aa408991ea36cc46d40558b221b5c36886af0d0e02247aa8054811324247038a1280cf14340114055941a381c481405393c20c9c50b40498146317200dc04900363c9c0aa401b8036004c3cc8049002e102c6ff804d022e049c14781f90422022c76d80531ad632ba029c5910642080c06b404d88ca1234609842107e60fc419b8dad04a23852024c01b00921194776807101110126009801b00aa045c079804d002e3c040ca806b024e084402982030a1a0122029c01b0026015408b812704220a3c012810700a6013400b8f01032a11942c882030a1a14f436b8c6904fa1abc3678185151a097c65781eb064207b40de40559c6a1434232848d08420c8402680171e0206541018022809b0be403380ec8093005c05982228037006c02a815500261e640268117020e014c4e480171bfe16440248b931db61b645da84e505ee39ac11289e3150a29f46f68a8680a701c469d8347004d01262338799139201ac083811701e6005c29c850701ee00941f8832f062a014c1ae831f0bc21434548836f0092344c6df40f7820e045c6b28dad113e2e72026c0550036119c035816b02de04cc1bf8ef50ebe074406a804d065e0cdc6d6851481af34b43f4408b83f22e7202ac0550036005c66a801308ce01ac71a8c0f0666305407981170a1a3a2c0ca808b016707b4024409d892617ac1cf408b87e22ec410882230d9e31a406b813880ab004c00d801719aa157c4e4805501e6143403ec04900ea219a024c5910dae1abc6708049120501d60f988c080ab01ac233801719aa05bc0b5850d06fe3bd462280d500460c84026c41d062e0d72011c591004634b444d401b8816006c793855e80373c9c00d40238b22051469689028037004c4338013002e3c04759850d11821254233804c8027006c00980170c25006e00980230e2e14cc0118013001a007400b82070036015403e873b00ea11143a0841302522f0203ac717001a0074103807500f2028423489f280fb01f40658c1500fa032c044c06b0666020a03ec2f91a41015600b80130e86015439d844f0026005c02a801b001a008c03e8cd502522f043a1873b0ac61cd403d807509020dec1908399079a1d042d08bef02ba1c8a03ec013002e1d0c02a873b0ac61cd4240807d0e8204dc2d880a9014e01e403b8c21095e0b2c651407d892e16842db86df0d0a32fc314832101e6100c5d5405580261d0c011800d003a081c02a80cb00fa1b7c04584490111022e2db85a1011330543a0407d804633542c880b280ab0be40cf404d83e605141b180498b22398a009c0170026008c2c88049009a33546c08089011603e45bd817f0a66027402a844108a61e2c34e80f71e3a07cc2dc85230f2e2f6c3778def0ade0c8431783db091e14dc1cb87cd06be01f44768787031902762998b7b1b023354065871b03da397c04e807f064e2b345ed40f99a521c840918021040e063a045cd810916122438d8c1516f50226009804d1b02008c66a804902fe14cc044810b16f60b44045878b116603e431184468217008c0bf853319aa16440858def0b7a1b4432a86ad0c5a04ea085c02302fe14cc66a810c8113004c0268d8108fe37ba026c013004616440bf853302162dec095804d08a61e2c34e82ef03e616e4368879717b619542b88405054d0136095801302162dec098802302fe14cc024805505da013434e859d1aa631d436f871b197e14dc1a183db06421a44047808901ea0dac777410b8262008c009817f009234a439085f902161a7419085b91bde305438d847d028a0cbc7048523110e23820a2c5331d0104c6011801302fe04ac0988b7b05a205243c588b3186a0f9c36f86851a62051418883910d3904c60958023002605fc29980490b2204c409e83210d3a3bcc2dc8d2d05de04ee3c5844d116504c6011817f02921e2c4598c35051a0be434e86a11bdd04ae009812b16f611ec6f7412b8026012409e83330e3611f46f7405599fa1a72024c01300461154024812b19aa3604242817f0a6604c45bd805501161ef43c54131804611542d8859707de04c42208c150196095c19b8043197104c6011817f0a6636042428cd51c9607b40c7412b8026115401182b502562dec02a848102fe14cc22a869d027637ba095c023002605fc024813102b60e0c177812a82b7004c6f78131004605fc2998455056a04ec34e41498a660bbc267413b8b3a354c67e849d0dce0bbc5db86fb17da386c352871d0e320eac06281ad0c3904c6024801308aa120c60a871a825712540098da91a460c84197833702162f6470485228093004c22a80230256012466a8d81090a05fc299810d9c9607cc45985a109690126009812b08aa008c34e84c90b7216740bf8533021a2dec52382ef051a0122086c0230026115434e812b09921b7c0bf85b9021a31fc09886fb17da04ec18083cd04d23d5a09dc12b08aa2fb438d83cf1d090436009845508f237ba009c017002501266a288b48027004c02480e9826e117c3b88b83042602c4254834917b90126011810d002600d4412871517823bd4079804904c21ebc66a80e90ab21c1c36684e10b7231fc3cb86b503da07cc32788be81d3)))) (q (q (ReplayFast.packedGroup 6 0x3a6009800a81a3004c76040ab8a560422044c0891bd9026665585870f2902462718bbd0d2e1ab46d140718b2a0bc436b403588c61f42009c03500261d1a022c2f51aa900d600b803501d203b401a801301f601c40228bc10e2a03444cc89891df6253404881b712be113c2604045806a03ec03880ed00263c2c5e0871501a201144ca898912be03cc0db859f089e17f470d83e51949024669d83471ac900d600980351339013653a82f51a9100d600980fb013200d44af896f133202442dc89950a8a03b44a68389088a2edc2968edd044e126425c8814806b0264246801301f600d4048840b009a045c10f81f90196266a04cc091002626644b78989133625344be83cf17dd024607d803500260264247846912de057c1908333012226744cd881512be02ac2228dd8813300d407d853b002603fc17f80931e4e25bc4ca89890b5603b43b2809912bd03fe01a80fb002601140aa896f132a16ac4cd88150eca257c1f385fd01fa22e207bc3e701ee127c28d4083877e2dd201ac035010603a607480fa8107020c2af808301f601ac01a846901da004c4b7894d0b4203fc15481c912be05bc22283e7090e044207fc013129a004c076881509163cb44cc858f133a16e436c8bb5132a1514764897c810703ec035803508d203b400983db133225bc42f8f2d0a5e020c19980ff12be205422283e7132a07246f1899d02da12642a281e8810701ac04140ff86420ccc4af844509120dea07dc0ed002621aa02ac3db091e32340a88055096503e653f8a8914ae277c2d98a84806b00d4009898881ef167424f8ddb1ae2386a01ac0ed00263cb44ce89990b72167442f852f148e00d44ce886b1e5a03dc07c8485090627c440a8f27129903e61fa80f90a5e14d473987750ee628c45378449176e386c5f6854b035a091a07cc5b907ea163c61b86a7035228c425b8a2e81ef224c44b88811b6a223a01ac01310d600d44af40ed8026266a06cc83f11fa03f4505409185fe11a40e4853b0126339c1ed809106b63a4c5e881030cb6009c1b4836b09d20c6425981dd1705035e793802385f203b200dc84d0fed004e00b801b0c26004c00b80231bfe3c0405289a70026005c00d828d13421a7406b829f118102961468c8919560c14052858a81af151c2e482ed022a33b416940a589ce05e45b18dad011a2912051c6571a19022e1b5869080fb047419b8e8e80cf0dbc1978f2880ab14dc052836b07ae362a020c5430b4e155a011c0130046259c00d80170d3a004c00b89ab0a5616e44d085a5130a0fa423d80f71181008e01180410bf20c8400d80170d3a115c00989ab134213842d285451eaa1aa45da86811ba237b468b849b0602126438940418026006c02080170d3a25dc4d085ab130a128434e8591135614ac2a285568083008c00d80170026261423f847d1b021c6c199813c8047004c00d8023002e1e444d0869d0b4a16444d5852b0a8a38642ab40238026005c00d89a1132216444d5852b00463abc60a871b079e01f434e40238026005c00d89ab0a5626442c88eaf0d3a25dc05189a08037006c0098756803701040118017002637fc0e487150026005c0118041134226ac6ff84910036259c78085c908d226bc06c8321064e057c4aa402380ce005c00d804100d603a40118469051a004c06b808b091e057c19080fb01f216e402a8e9f059e28f46448cab060205c479f8a5681f303e454440fb950629fc2dc852b00a9022e2c8808b01f616e4092895481f716444f0850d0249035e23485c708ee11ec528887302be0c840e981ff01b2295a033c01b01f5008e00980ff032a11a401180830642019a011c967032a022c72c802301ae16e4079890b02de03f40e4884481172a0c2dc808a81ff259c244847b10e6020c1908a51103a065452b80d903a502ce29980b281171e646ca80558b2234b4481859117b61b4415186ad0d0e1c32020c0170026010402a807101a237fa02ac01300aa01044d583210116005c7808dff132235cc4d083cd135e2da424f8976816707cc3cb407d8b72151469740418116006c00980b300e22f0406880f3067e01040ca850d002e01f2059c01b002e004c07f852b021602cc47a8a6314560f9c2d587910a1a03de2708354816703fc00980f70a1a005c00988c1090214ac2c886ef0d1613843cb8013054602ca085c52b0026164450189eb141a1e4450b80a38b56151405140ff802626aa07dc01312cd022660f8f5480ab006c00b801300aa37fc4d589a11eaa1ac434580ff1322259c2e580fb011235b447340fb854202ce66f897680ab004c4c880170036022c059801312ce048c07d8055008301c4068804080ab14ac0098127039e01542dc8a8281f7005c00d801312ce048c295810d178203cc07d80d7120503ee5e080f30cb2005c2c8810b174203ea086c52b00260434093cf551d3e1ac42de856b0d1610242218a1e821b16445d081cf0219048e0098790821b0ffc2b4856b1a8613d2059c08b0036005c0098a691426120453f80b300e2034408580410329042e5e080f301ad03ee75d828481af13842c884ef1a5a1ac42b58df2816713840098a1314d21204484859113d228f41f385ab1ada1a2c14680b30b7e0654167857519120a742e28a888167004c48480b30b222ba415183fe8117006c00982350026006c00b80d71bfe) (q (ReplayFast.packedGroup 6 0x17642bc85d7039615242a2815d03f2045413282150aa61da462e83c5049a0e720ebc599027901862be85db16762ae458a8b0b005a075c172806119e617fc570866d041502062cc80df0b32040424f81ca8093004c0c881df00920c1c04040498af206442c58048810302044d08221043608742cc81eb03f32c3458b8abb167a051401682fb00c1077e0408221043608742a68b93161a2c5c55d8145005a01842ff85490cda1bb459e41918afa176c131825f05c5020610e80a10436173c0ef81f90322032c6068081099907e62cc81ac83bf15e42bb857d0bae098c0ef408184f609e404041ef8b32019a0f5c13d03c315140e541df93b20b2400541cf954e2ac427c8aba8143176c2eb825b0141071e2a186bf0e02394c56d41c38172092413a41bd85263a820d6c06f0219067600e800d040d015e02b8d6c82ef16f449941379e6a105207ac2f901e903e607c813682d703e447b416781f218520b2c0f9094d058e07c8c4082ab03e42f8414b81f210c209ac0f90c3d027e07c809e826703e430b412781f230a208fc0f91835041e083824504922c62083cafb04822bf2073c9e90a82039a07cc0f9002e1c7207cc75500260b5439540f78b22143a064c463019102a6007895c814f0a1c093406f802601bc00b811d01be113c06e80f10b72002c06080ed00d6029c19381bd092e354c07b86df020211840e784e1027a17bc099817705da1bd2053c01700de047406f844f01e2354c36f868519f6067a037c01301823bc400980c101da2ffc078814301be040412584491aa61b9c35286dd0d1a1b7c34a8ec5093e16741f2816b062210ac0cf83b50c762fbc0378cc4813322bc5ac89ce80f7005c09e40799e4e03b203bc07900f6029c054843e80cf04340d688fa809b2ffc07640459bfe030477d400f81da003c76a83ef1c920e6c0358077182a11646d2804500ce17742fc81d917fe004c17b800b1bfe268476d89dd01320d1c786835d09be067412e86d903da1a7c3cb804d14ed02660078ed517fe0bdc2ee8077029636940c0845a80ef003c76a85dd07de31945ff8c1505ee01dc1a3821d04b6058c117845a80ef09cc022800f07de39242fc845903b22ffc60a801300ee0f341cd89db001637fc76d8ccb135501de22c800f1c81019e1b9843d1c810116022807700f60262022c00f08b230541f78067008a3a5a033c06b001e17e422c8c15068e369428380671daa0d740ce8d130de503ae060810c801f0fbc6328bff182a0cbc00780f9091a105c02280eb020e059477a84ae81d704d407589bb0131041e22c800f0a720cbc60a8bcf1b4e071c21e8349045a154c28b40458a7213a402240f99a46041c007832f07de319460a811f0a0e03e43f3411f8a72007403c80a70d12071a07cc00f0a720cbc60a80458462071a007c00f065e0fbc6328045003a03e408c899281f32ffc0078c15064203e2022cbff182a003c065832f06420fbc02281551409011608f832f05ee011477587e6808b003c08f832f17fe11642ee841703d604d418e813505ee096c1f78c6517fe305422c8eb902ce1d2412e400f823e0cbc19083ef18ca2ffc60a801305ee165c0f681e11d72349475e817101d6077c0fc8e15001e166c0058045069a369a022c9a10932276c5c98045038613841ef84f483c30c8460a800b02ab05543b087770ede23843bd411f865e047c0f08bff182a004c0ff807903dd07fe1978bff182a004c6b2822f03df2e9c2a4825283c30fbc6328bff182a0bdc69185dd04b6058c17082df045e2e14013411f865e0fbc6328bff05ee0d5c0ff811f0e4212bc05483cb03c1047e19783ef18ca004c08f81ef1d7907fe22c834d07de369c21a8583026a0cbc1f78c6517fe0bdc0fcca5503c3078401341ef814e0c1a0f5c2f71a4636942ee833704b6009a0e3c1c70a3107a617780b283c305ec0f0405b82b2016a007c021001e2fd46f241e383e6028a0ecc477083203720eac8a901fa201a0e9c4e1032d03e676c89db0736032c4d082031bfe03e426586d90d3e01320bac1790c422d8c29b8d250de21462059c4e1016504ce2c886f6818b0bfc573406f818a01ba014c0290265023617f808c817702ec0ba406787e2019a0e8c2f905b1070624381c0839f004c79741cb80261a620dec0131ced06b60098dc0835311ec52440f1802603c20cfc0131981066e2dc8c22832f121c235418f87a627b20c6c02d0e5235fa0c2c1970de505fe675870e82e70bdc14440ff8a4e31b206fc013173d01561998c1507b6118c02a80ff1d7e305c06f416b86220afc37d415f839203b20aec32709c23d543d286ab042d056e2478c2a82ab1de43be85470ef5044608888ac82a3178c2be82e28293176c2be82e8828b050c076c01701d9025670e80951c4e027209fc3011ad104f600989008277164429988ec820b02fc114802d06250236046825881cf04140734139891e1244065413784ee199c324405d805e0172099cc43016a317a098c013002e38ea095c843121104a6009813e824f0a246448271196104962d385431d85048e2a6826f0c660f4208ec0131c7504560098c808223202407e892c821b004c1414101802604044bb410b877a02c2084c9d713be37b44f0401b803621343ff410387d612842d1407380a201cc1d68c2881ff17442e940fb80260302076c0130ae5) (ReplayFast.packedGroup 6 0x9b400f816d01aa02c200fc0bd058a00846008eca802300740248005176615e42bb85d70af610ec00380bd0022079428c40118022012400685db0b2e175c2cc801f05620f8c067825d01da038409b401f86a20014024800d0bb2175c5d58627189100760248005176600341f0801d1d6a189c085401d87c20024002800d0af2175c67c851900b603a405f8b9316610026002834f003a2ecc1a7800906a22abc55b80050bb215e42bb85970bae15ec55d81cf04da004c017863307b60f745d58519021610d4073401d95622adc2bc85770bae15ec1dc83bf077a0f545598517157210d40748429120900262cc80d0800f00341114005800a3ad400385cf0aee01242ec857b069e0d641ed842d086a136400e8009003e00c45858b4f006606cc0d88bb915c22bac6188cf28067003459780bf00be180c0b18073076a2d5c5b085510a9a00cc58f4031801a06d40188b25167e2d0c05f83b30852059a00fc00d1646007c05f8c50806300340da8031165a2d3405f83b302c500c60da804b001a00c402f85ff0c7a34dc5938b0300da0ebc5a88b490aa2153458d80338a020412018c00d017e017459380970852000456c4009801a2aac5578aad156e2ac455c842900a20ecc69b81b50002309c0938a9d0172025c54d40078aee00142cb857b000e02bc10a835106b20d3c21a8009155e2ab455b8ab91576015c2f2878300a500260248351003a0d3c1ac80af042a0024668805d00be17fc31e801f006601b40178b4480130d3c2bd857706b210d40248351003a02bc10a8081001202fc01b4009801a2cbc07484e4800f012400685db0bae001c12e8255019e0e4c6688081000a1534024800d07aa0d3c018819900b602fc0308b30800f0de42e78005009217642be85db0bae0f540a882e504d60f741a8834f06b2007400384110061001e2bd8577086a00342cb8009164a2c9c5968b2f16620ed4214844b000d002605f805f0bfe180431e860d003e00cc0368b0b017e021456a800919a202045f0406d836a0edc0b14061801a2c945938afd16da2c3a02ec00d017e02d4563405b8a9a01241a8834f06b2007401bc05f0bfe18f4030803396a22d7c5a38d3716c100c62a680611575007e5998b35167234dc59d40058afa176c52a804906a200741e685970b1a0d3c1ac801f000a00cc01883db01ba00dc05f805f0c021814303860d0c6a194402d8a9316062bfc5768159035609dc3258c7302d614bc3b1405b817e0de41de808500ba016c5788af3157e0e3457a8ad1084612aa02ecb33166a2b241c68b3715a2108c256405b82b202fc2cb85990356192c0e28131089e01d44cd403787b6165c06e8379069e012400e8aaf15462ab45588aa5018606ac041805106162a6c1c68ab3075a01cc07c8133023e309c335861906820cac12183648063012400e834f06b200140198031006e00e60178aae806f0d3c1e685970b1a02fc02f86070ca200dc5498b0116062bfc57681ab04ee192c0ac816b0262016c6e684010ec500de01c80bf00be181c32886050c6a00dc0178b32806f056405f85970356071409881c3089e00dc4cd895507f613b40cb403396122adc59c8b4d15ee02fc0d5805f02c6181c1da83ad0ca22d7c5aa85f30aa22c72018c03116122adc59c8af700da36840a684bb00662b4a018c01d0b2e026c018805d155d026e2cb8b0100bb10140984031806200e60178af0806302fc02f86070ca218043068153006200bc01bcb33159631cc325803382fa08ec04d4005801a0d641a78049003a2c945938aab165a2bbc57e802f001a2c9402e86010cd218342ff863d02b20de41ed800506522b640198cd1165235e4221854e80670de40068ac7006600a45cc8ae2803f0d641a7804906a200740068663098e02bc1bc801f164a2c9c5558b2d000a2b640948ac71a9e30e4069400582a6001200fc34f00920d4400e801f006e2c0a00fc04906a2007401c80bf00be18043068663098e02bc1bc8359069e02140508b4d003e2b3a050c04906a2007401b401f8142007a01cc34f00920d4400e80371561007600e8aaf00722a9201bc663098e02bc1bc835906a201240668aa516022c2405f805f0c021834334803715ae034c56181298142305a069c663001a1b6c08382670445033633184c7015e0de41ac83510106033466880a1003e2adc5a18b55017e2b4421184b08143131c331809306fd007e2638cd1036e0ef424c83cd182e007c076808109562f04005401f8b2e007c06e858d0b32028450488fb14be22541778443097e000454740a18b2e166405040cd86f20d64024800d0bb6165c2eb859904ba2b2c54d8ad3061602fc02f86010cd20cac03780a180ea055a041c0850c2219440e140818af2175c0418516809307b42cc813d03be0122030c0e9172501261e68599027a019c29580d117f63432017c5970b32019c08e832702290076017802d160100362ed85d70092003410e825a801b1664024800d003a081c050400996c22c540048b4e80af1b140a34049832203b40a180d300d6086c10e85970092057406e812908820d4c1ac8013060e17642eb85990202019c08e813d01a2015c193811507420e5c06680b10786020403041df83c20342094c049025105762ec85cf08d207ea069c0ed00d6086c10e859901a204f42cb811d00ce0124080801301a6))) (q (ReplayFast.packedGroup 6 0xf6c1ad800507da35ca002c1c9000a241a00dc33100890016049853b07b6136c1ad8bd10e4e2f542898dae800703b407d80030262035c037400381f600b4001813900dd000e001806f0392074400a82f902c2079c009801a800701bc17c8003000a157c2348028805b000c002801f08f6012c0f682f91c9601bc220802880070a1c0014005802e0bb466a8ed3002a16740378013001600b42db80ed088201ac0e48049000a3cd4087800d00372d8c160801a805b004c005806f005a335400a8ed3139e172c17686df006214dc07683db0582023c00f84690392135c75e83e90cfd00c6355802d0062004c16a80ac805b005c01640038026000c060402d99aa00b4037403181323ada006c01300622ffc0064031802624ec01881ed0072053c07980170846001c0788033023a04f406880511b2615146f385630a620c9c66e8b73018e19cc044804f074e00f2018c039029e03cc00b80cb17fe007c01880518066047406883e903a500e6009800d039200e2020c941127e3b5c493403b852e03b401d82a9023900ee0768469007603b417f8d2100a2010429d809300aa0f5c09687491d1101561b4865a80a30a5c07681cb027a001c08a832700a2196c24c808901a101460038297022a0c9c0e5813d079a2dcc068404b8a5604f201dc2f9032a03b40038469052e3ab4014c0130052001624881c903a2348463c81a302d205bc679806900ca00ec0b0817516c60dc41708c19000900a600f8113023a043c07981cb0b7212440e481d11a4216441f4847b0da21a1c0e081a9022a0c840b0853716c60b041b88029176603d2024c1c903f9011e2dc88ed0a06155a022c339010d010e17b87928083024c1198a450de60294310820104f23af40b9403d836a059201bc0170201000600080c4806b00045e4401180f2004200dc0f50de207da008c3330036118c01a8011195e183c29d82f71d2606041f980410079006e00980430a6e002c0768c1509ca3a2c00986c7008614dc29d85df0a42007c2de83330926119c71a811702321064307839b00360f9437786d90da200dc34d8bb508e205c475c830117fa242c5208a871286138c2d74043982a007c2de833309262eac01c8e8b09ca03b42338e35022e0c6c20c818107ca02741af846f0d36065408c801b07361bba020c12109262eac77380090302025201cc06f000d00de2728a7b14ea29dc5198eab008100ce00b81148063005c086402f80fa0322016c0d701d900ae143800280530f54045401f802e067a00ec00102b5004602a8034801b03040034009804205ec0de4007802e019a002c1c908be135c0f383d701ea363c13586208007336c076400181da01ac0eb800d000a0004004822301da0034015814300c6181432f814303da173c2cc806701a2000c16e8e370395000e009801e8003075c2eb80050bb2000c000839700710006004800d0446000c557802f0002001455a80ed0006155455d8551002607b45548a8b0bb2175c2cc83a1007e001c23480111ae60344022802c8023166400e80d1047e00b2003c5d70006176400283a11552002455385d50846016454e800703260522003c0ed0b3205142cb813717d236f454f81db1541000e00285d90bae000c0eb8007073a004c54d8005156a000400685db0bae155455d855104b22aa41208030800f001c0028ab50b2e000c54d85990cea315c6ee8ab306fa0452001c599027a001c0028011003a093c00185d70af214740008ab50aaa153455d401d802600c2008c003000e011c0048aa70b2e175c2cc823b07fa0d341a98ab1156e004c08e806701a2002c27d88c1123e269c78e83f9114d001e0048006800300040be8005001a2cac5558009028a2a542e7859901da088c1b681ed00ce04f406f80d100de0f3c0168029022a3c040498ac680030004002800d15560024587802b028a00442ff86250b2e166411180431b3a36f40718ae3072a2b72000c005001a2cac5558009161e00ac0a2801d00662b642cb85990026012401b80c1000203640eb81d5057a0b546fd88f88067003456380110c02183430185d90bb6165c0be81a70dc6318401480bb164a0de4594830f187e2f8c59781070752052c1708b22803b003456c80ed003a00cc01b80498b2e166408e4037806e165c0098599022204ac002800d00122c3c54a80590572088c1f381ed035e268201bc597107a2822019c01d000a00345958009152a173c2cb858d0b320db406e81ef01be04f411183cf03da045406880931e0202aa00ec0050b9e166400e836d035900762cc801301d500062228000801300740098633001200342ed85d704aa0014018c0ed0b9e16640338867003f03041b6806e80130074009801f001100b62cb80dd0b1a166409e80ab00cd0026319800d0af2175c09185190011007e2eb86330af2048c28c800a803b004c0ee857d0bb624e2008c14500c500265c98b31161a08f4590400586b215e42bb85d70af600141dd83b9077e0ef41ec8517086a03a42728b9316c100160048005009217642bb85d70af600445848351069e2d0c00e8b1304da03b401783dd1756042c21a801e803b00b40068b2d1abe17fc31e8b4d0616180c05f804b0aee15ec0c68b6d02aa0ad45af80db17a62d7421a83b30282049c603812f15bd00461a78005009200342cb801d00221eec31f8223003f) (q (ReplayFast.packedGroup 6 0x12c03e8055000e07cc004800d010e003c019853101e216e42c887df044a002c00880ec8017001c00780330a6203c42dc8591010e1b643498009001600dc2c4801f098a12841758432800b019400283cf00f50016006807d010e012c00c80650a6200240058037093e16442dc84bf037201ac0df819b0b4e1bac03f86ef0cfa0e1c1d8809f0cc204d433b8d51064603dc323867106ce0fac0028281060500462c886d10caa11946098cd901e60c8400d82a6800b07cc29985b90b221b5c368813b0aae05dc0238bc3034219541af853f000a137c153851f03061572007c01100130ab400c801300a2000c0398595010e002436c800f000e0a2c041400f82620fa400f400980f614ac00340018026007400a8ba70002003c119853900ee001c04382f7004232f471e81ed007e00243108ebd004e32ac072801f010616f464b805500de025447f4021803a0b5c00a401d802a003c2a486f2802b000400782331d360a5417b817b05cd003e009800500f6003c005800709c601b476c85910002021c17b801700aa01bc00680710db21b4435c8bb5002a014c00f400f802600740788007000201bc143800505ee003c3568ea2803b004c03d8007000a138c0368ed90b22000404382f704761b5c36c86d10b9a1ae42fd8bb50caa18c407885431ac21824112801700aa0034098801501fa0a9c0fa81f1003a0c0417381710312062c0d580b700d619041d2855a803b3444041400f80f6003c028401b8ae20b3200ac57104fe159c14080890061003e2d481c68017003c008801b01e600542fc8321000e020c00b8075003a002c0118086802b005c0078075000e020c00d80f3002211641f78021003a0c840ec8015027a157c041800700ea00741cd86d70bf6010450d8545009202cc0144021800e020c00d80f3001e0074005804d010d00762dc856d009200f40f180288037003c22c83ef19721edc0038321010e007c2de801719aa020c005ce9f0279000e001802d0236325a001c017005e07b4003808309c2000c015801d0002038400585330b220be403a819d040e06f40b8801f0b7a006c3778095059a177434d8045064201e431d8ed500d1006e010802509d2006a017cbaf005b020c001802b003a001c0058055055a07a2015c0030069007604d801e800700ac001401b804e08dc0e64019802e015200ac045009e22dc0f980948017012c000c00b02f200041708019000a025c29c80150a921bc40464019801600041708301003e05c400380130a9234d403d8019001e0214019836101e2150c66b8c1d137100662718525005a00cc2a183611e4a04c2000c001007600641f2808a8033000401d801505f2006c17180190b1200ba00dc001001e002c00f8171002a001c1128233000a01b4271801b00861b0c35c869b0e062ef402d8039024a016200dc22f045614ec049801d025a006c269403b803e00ec6448e9b000a01b41158057000e138c005801f02e2000400a813100be11cc792803306be04b43b6405787d204c201dc03b0001014e2de80850d760fac01b400b8002057c00540438a1203fc04e400b85f2000424881a50002002c01dc2870005002e0008be7049e31bc001c03b00a9000600f807b006a03c400080070136002c00285430006015c1b0808f1372182403386bf001e1ab434381bb12ba366c0d481ed01e60a941618054800700142a1800709c6164417c849d1dae010c02d800f00c60fa400182251a02346409f80608007127417382e9060209fc1468ac10b52000a021ced70b720fac2d380810dfe1af436986cb1ac1002e00082f9046632ac1738587051a1bc4645400180ca05c407880070b22004c0218055000200142718035000a11e424e80030b520a040058ed70a862fdc44186ff00b61a5400789ef00c5002e02c83610b4602641f48069001e002a000c01301e212740b88001171e34541af853f19421a6c38285e70b520142000c035002603c401980010a920612021c01302e203c417c80a7008611e424e80050006024437f869513de18ec029805c812312745fb807a800317bc03d80011dae0012029c361194238844d980a900cd00b601c802d00a60242046c08d1d3100d62f7803480bf01ec2a180f080bb016c007806280870f4c29d84970126081451180430e4e0f541ee818f016233e41318d348083017c02c804100ba0bbc00980a30502018204ec0590a8600e204dc47908fa015a048c3e9012102662d38102812f101c05240958b2202aa047c361094205fa045cc4b01d9008e01180ec811335846768cd6810300e424f8080810f061c00880ee808301740f9805e8007000c020403b800600ea042c0030d8d020e00189a08103000c08440538006014a03ec0030a1501e600182aa80eb000c7804073800637e2037c0031bfd01b600182ce80d7000c3a84069800628f2033c00314550196001899080c7000c4db40618006249a02fc00310e1017600188ce80b7000c4de40598006277a02bc0031395015600188c080a3000c48f404f80062232025c00310cd012600188a2808b000c534403d80062a2201cc00313c100c60018942805b000c50b40298006242a006c0031039002e0018a12800b269c001c0070006004c00580c105fe029c0098003018201bc07681c908d201ac41c8f35189a043c09880050066186c0068100800b) (ReplayFast.packedGroup 0 0x40018017000e03c40078033000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23735 : (runProg 6 (evenMask 217) (s23735,get4 s23735 0) p23735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  intro h23 h28 h32 h64 h79 h84 h93 h96 h100 h109 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23735 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4953 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z5771 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2147,Z3352⟩,⟨⟨Z268,(R Z5279 u114 114),Z268,Z268⟩,⟨(R u57 Z1239 57),(R (R (R Z5867 u115 115) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2360 62),Z3696⟩,⟨⟨Z461,(R (R Z5409 u115 115) u120 120),Z461,Z461⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,Z2719,Z3883⟩,⟨⟨Z655,(R (R (R Z5628 u32 32) u96 96) u109 109),Z655,Z655⟩,⟨Z1935,Z6978,Z1935,Z1935⟩,(R u121 Z2956 121),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5795 u109 109) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2188,Z3413⟩,⟨⟨(R u71 Z318 71),(R (R Z5310 u120 120) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1300 28),Z5966,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2413,Z3759⟩,⟨⟨Z486,(R (R (R Z5442 u32 32) u96 96) u127 127),Z486,Z486⟩,⟨Z1712,Z6490,Z1712,Z1712⟩,Z2772,Z4276⟩,⟨⟨Z700,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),Z700,Z700⟩,⟨Z1976,Z7553,Z1976,Z1976⟩,(R u57 Z3021 57),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5050 u115 115) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5816 u124 124) u127 127),Z1079,Z1079⟩,Z2242,Z3519⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),Z6043,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2480 u64 64),Z3806⟩,⟨⟨(R Z545 u79 79),(R (R Z5506 u120 120) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1788 u36 36),Z6606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2826,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z776,(R Z5725 u109 109),Z776,Z776⟩,(R u71 Z2016 71),(R u62 Z3182 62),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z5242 u32 32) u96 96) u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1161 71),(R (R Z5842 u114 114) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 Z2277 100),Z3610⟩,⟨⟨(R u1 Z404 1),Z5383,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u93 Z1487 93),Z6222,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨Z574,(R (R (R Z5612 u32 32) u96 96) u115 115),Z574,Z574⟩,⟨Z1879,Z6706,Z1879,Z1879⟩,(R u57 Z2938 57),(R Z4548 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5752 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z2074 100),(R u126 Z3209 126),(R (R Z4891 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4964 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5777 u114 114) u124 124),Z917,Z917⟩,Z2157,Z3359⟩,⟨⟨Z288,(R Z5292 u114 114),Z288,Z288⟩,⟨(R u121 Z1270 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2367 62),Z3712⟩,⟨⟨Z472,(R (R Z5415 u120 120) u124 124),Z472,Z472⟩,⟨Z1659,Z6386,Z1659,Z1659⟩,Z2741,Z3988⟩,⟨⟨Z675,(R (R (R Z5632 u32 32) u96 96) u114 114),Z675,Z675⟩,⟨Z1949,Z7198,Z1949,Z1949⟩,(R u121 Z2963 121),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5010 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u23 23),(R Z5799 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2194,Z3441⟩,⟨⟨(R u71 Z326 71),(R Z5321 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1322,Z5982,Z1322,Z1322⟩,Z2432,Z3775⟩,⟨⟨Z491,(R Z5467 u114 114),Z491,Z491⟩,⟨(R Z1734 u36 36),Z6510,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u62 Z2781 62),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z704,(R (R (R Z5649 u32 32) u96 96) u127 127),Z704,Z704⟩,⟨(R u7 Z1986 7),Z7601,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3031 57),(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5195 u32 32) u96 96),Z87,Z87⟩,⟨Z1088,(R (R Z5821 u109 109) u124 124),Z1088,Z1088⟩,Z2248,Z3545⟩,⟨⟨(R u71 Z361 71),(R Z5365 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1389 u92 92),Z6066,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2490,Z3827⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1796 100),Z6630,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2839,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨Z797,(R Z5732 u114 114),Z797,Z797⟩,(R u71 Z2022 71),(R u62 Z3192 62),(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1169 71),(R (R Z5850 u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2286 100),Z3633⟩,⟨⟨(R u65 Z422 65),(R Z5389 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6274,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u121 Z2551 121),Z3866⟩,⟨⟨(R Z595 u92 92),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1898,Z6749,Z1898,Z1898⟩,(R u57 Z2942 57),Z4596⟩,⟨⟨(R u65 Z856 65),(R Z5758 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),(R Z3233 u64 64),(R (R Z4896 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5784 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2162,Z3378⟩,⟨⟨Z292,(R Z5299 u114 114),Z292,Z292⟩,⟨(R u121 Z1277 121),Z5891,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2390 126),Z3722⟩,⟨⟨Z478,(R (R Z5434 u32 32) u96 96),Z478,Z478⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2752,Z4064⟩,⟨⟨Z680,(R (R (R Z5636 u32 32) u96 96) u124 124),Z680,Z680⟩,⟨Z1962,Z7261,Z1962,Z1962⟩,(R u62 (R u57 Z2970 57) 62),(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5027 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R (R Z5804 u114 114) u120 120),Z1056,Z1056⟩,Z2230,Z3458⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5342 u32 32) u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1339,Z6002,Z1339,Z1339⟩,(R (R Z2452 u79 79) u127 127),Z3782⟩,⟨⟨Z514,(R Z5479 u124 124),Z514,Z514⟩,⟨Z1743,Z6530,Z1743,Z1743⟩,(R u62 Z2789 62),(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z5709 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1993 7),(R u121 Z3060 121),(R (R (R Z4835 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5830 u109 109) u115 115) u124 124),Z1114,Z1114⟩,Z2255,Z3550⟩,⟨⟨(R u71 Z365 71),(R Z5372 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1393,Z6082,Z1393,Z1393⟩,Z2499,Z3833⟩,⟨⟨(R u28 Z560 28),(R (R Z5604 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6650,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R Z2874 u115 115) u120 120),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5740 u114 114) u120 120),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R Z2052 u36 36),(R u126 Z3201 126),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2318,Z3645⟩,⟨⟨Z436,(R Z5398 u115 115),Z436,Z436⟩,⟨(R u62 Z1519 62),Z6318,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2582 u52 52),Z3875⟩,⟨⟨Z599,(R (R (R Z5620 u32 32) u96 96) u115 115),Z599,Z599⟩,⟨(R Z1919 u109 109),Z6789,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2946 57),(R Z4668 u124 124)⟩,⟨⟨Z873,(R (R Z5762 u109 109) u114 114),Z873,Z873⟩,(R u121 Z2117 121),Z3317,(R (R Z4903 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4987 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5790 u109 109) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2183,Z3385⟩,⟨⟨Z296,(R Z5303 u115 115),Z296,Z296⟩,⟨(R u28 Z1289 28),Z5927,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2401,Z3738⟩,⟨⟨Z482,(R (R (R Z5438 u32 32) u96 96) u115 115),Z482,Z482⟩,⟨(R u65 Z1701 65),Z6450,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2767 u125 125),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z689,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),Z689,Z689⟩,⟨Z1972,Z7278,Z1972,Z1972⟩,(R u126 (R u121 Z2998 121) 126),(R Z4807 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5037 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5810 u115 115) u127 127),Z1072,Z1072⟩,Z2238,Z3489⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1343 28),Z6018,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2472,Z3789⟩,⟨⟨Z535,(R (R Z5500 u115 115) u120 120),Z535,Z535⟩,⟨Z1756,Z6586,Z1756,Z1756⟩,(R u126 Z2807 126),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z762,(R Z5716 u127 127),Z762,Z762⟩,(R u71 Z2007 71),(R u62 (R u57 Z3125 57) 62),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5238 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R (R Z5836 u109 109) u120 120) u127 127),Z1126,Z1126⟩,(R u100 Z2270 100),Z3569⟩,⟨⟨Z386,(R Z5379 u120 120),Z386,Z386⟩,⟨(R u28 Z1410 28),Z6126,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2503,Z3840⟩,⟨⟨Z564,(R (R Z5608 u32 32) u96 96),Z564,Z564⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6670,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R (R Z2900 u52 52) u64 64),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5746 u115 115) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2061 100),(R u126 Z3205 126),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5273,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u62 Z2351 62),Z3672⟩,⟨⟨Z453,(R (R Z5403 u114 114) u115 115),Z453,Z453⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6350,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2632,Z3879⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,(R u121 Z2951 121),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z5767 u109 109) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2137,Z3326,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4955,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5772 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2149,Z3353⟩,⟨⟨Z269,Z5281,Z269,Z269⟩,⟨(R Z1256 u29 29),(R (R (R Z5868 u115 115) u124 124) u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R u62 Z2362 62),Z3707⟩,⟨⟨Z467,(R (R Z5410 u115 115) u124 124),Z467,Z467⟩,⟨(R (R (R Z1574 u23 23) u29 29) u32 32),Z6374,(R (R (R Z1574 u23 23) u29 29) u32 32),(R (R (R Z1574 u23 23) u29 29) u32 32)⟩,Z2731,Z3884⟩,⟨⟨Z657,(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),Z657,Z657⟩,⟨Z1936,Z6988,Z1936,Z1936⟩,(R u121 Z2957 121),Z4775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5004 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5796 u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2189,Z3415⟩,⟨⟨(R u71 Z321 71),(R (R Z5312 u124 124) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1302 28),Z5970,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2418,Z3760⟩,⟨⟨Z487,(R Z5456 u109 109),Z487,Z487⟩,⟨Z1718,Z6498,Z1718,Z1718⟩,(R u62 Z2774 62),(R Z4284 u109 109)⟩,⟨⟨Z701,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),Z701,Z701⟩,⟨Z1977,Z7557,Z1977,Z1977⟩,(R u57 Z3022 57),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5054 u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1081,(R (R Z5817 u109 109) u114 114),Z1081,Z1081⟩,Z2243,Z3521⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z6046,Z1358,Z1358⟩,Z2482,Z3808⟩,⟨⟨Z546,(R (R Z5508 u124 124) u127 127),Z546,Z546⟩,⟨(R Z1790 u36 36),Z6614,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2827,(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),(R (R Z5727 u109 109) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u71 Z2018 71),(R u62 Z3183 62),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5243 u32 32) u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),(R (R Z5845 u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2279 100),Z3611⟩,⟨⟨(R u65 Z415 65),(R Z5385 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6250,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u57 Z2512 57),Z3861⟩,⟨⟨Z579,(R (R Z5613 u32 32) u96 96),Z579,Z579⟩,⟨Z1885,Z6723,Z1885,Z1885⟩,(R u57 Z2939 57),Z4556⟩,⟨⟨(R u65 Z847 65),Z5754,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2080 u120 120),(R u126 (R Z3210 u125 125) 126),(R (R Z4892 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4980 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5778 u114 114) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z2159,Z3372⟩,⟨⟨Z289,(R Z5295 u120 120),Z289,Z289⟩,⟨(R u121 Z1271 121),Z5875,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2368 62),Z3713⟩,⟨⟨Z473,(R (R Z5417 u124 124) u127 127),Z473,Z473⟩,⟨(R u1 Z1663 1),Z6390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2743,(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z677,(R (R (R Z5633 u32 32) u96 96) u115 115),Z677,Z677⟩,⟨Z1950,Z7211,Z1950,Z1950⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),(R Z5800 u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2210,Z3443⟩,⟨⟨(R u71 Z328 71),(R Z5324 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1336 u92 92),Z5986,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R (R Z2449 u79 79) u109 109),Z3776⟩,⟨⟨Z493,(R Z5470 u120 120),Z493,Z493⟩,⟨(R Z1735 u36 36),Z6514,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u62 Z2783 62),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1987 7),Z7639,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57),(R (R (R Z4832 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5201,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,(R (R Z5822 u109 109) u127 127),Z1101,Z1101⟩,Z2249,Z3546⟩,⟨⟨(R u71 Z362 71),(R Z5368 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1390 u92 92),Z6070,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2491,Z3828⟩,⟨⟨(R u28 Z556 28),(R (R Z5601 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1817 u115 115),Z6634,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2842,(R (R (R Z4452 u32 32) u96 96) u115 115)⟩,⟨⟨Z799,(R Z5736 u124 124),Z799,Z799⟩,(R u71 Z2023 71),(R u62 Z3193 62),(R Z4871 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5259,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u71 Z1171 71),(R (R Z5851 u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2291 u124 124),Z3635⟩,⟨⟨(R u65 Z424 65),(R Z5390 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6282,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2556 u114 114) u115 115),Z3868⟩,⟨⟨(R Z596 u92 92),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1900,Z6755,Z1900,Z1900⟩,(R u57 Z2943 57),(R Z4616 u124 124)⟩,⟨⟨Z859,(R Z5759 u124 124),Z859,Z859⟩,(R u57 Z2095 57),(R Z3234 u64 64),(R (R Z4897 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4984 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R (R Z5786 u120 120) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2171,Z3380⟩,⟨⟨Z293,(R (R Z5300 u114 114) u120 120),Z293,Z293⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5899,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2391 126),Z3733⟩,⟨⟨Z479,(R (R (R Z5435 u32 32) u96 96) u109 109),Z479,Z479⟩,⟨(R u65 Z1695 65),Z6434,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2761,Z4084⟩,⟨⟨Z683,(R (R (R Z5637 u32 32) u96 96) u127 127),Z683,Z683⟩,⟨Z1963,Z7264,Z1963,Z1963⟩,(R u62 (R u57 Z2971 57) 62),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5030 u109 109) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R (R Z5805 u114 114) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2233,Z3471⟩,⟨⟨Z334,(R (R Z5343 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1340 u92 92),Z6006,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3784⟩,⟨⟨Z522,(R Z5481 u109 109),Z522,Z522⟩,⟨(R u100 Z1749 100),Z6570,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u62 Z2790 62),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u7 Z722 7),Z5710,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1995 7),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5219 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R (R Z5831 u109 109) u115 115) u127 127),Z1123,Z1123⟩,Z2258,Z3560⟩,⟨⟨(R u71 Z368 71),Z5373,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1397 28),Z6086,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2500,Z3835⟩,⟨⟨Z561,(R (R (R Z5605 u32 32) u96 96) u120 120),Z561,Z561⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6654,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z4462 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5741 u114 114) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R Z2053 u36 36),(R u126 Z3202 126),(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5268,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R Z5857 u114 114) u120 120),Z1182,Z1182⟩,Z2319,Z3649⟩,⟨⟨Z440,(R Z5400 u120 120),Z440,Z440⟩,⟨(R u62 Z1520 62),Z6322,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2584 u52 52),Z3876⟩,⟨⟨Z606,(R (R Z5621 u32 32) u96 96),Z606,Z606⟩,⟨(R Z1921 u109 109),Z6857,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z2947 57),(R (R Z4681 u114 114) u120 120)⟩,⟨⟨Z882,(R (R Z5763 u109 109) u115 115),Z882,Z882⟩,(R u121 Z2119 121),Z3318,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5791 u109 109) u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2185,Z3386⟩,⟨⟨Z297,(R (R Z5305 u115 115) u124 124),Z297,Z297⟩,⟨(R u28 Z1290 28),Z5954,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2402,Z3739⟩,⟨⟨Z483,(R (R Z5439 u32 32) u96 96),Z483,Z483⟩,⟨(R u65 Z1703 65),Z6466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2769 u125 125),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z692,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),Z692,Z692⟩,⟨Z1973,Z7316,Z1973,Z1973⟩,Z3018,(R Z4808 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5040 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5812 u124 124),Z1076,Z1076⟩,Z2239,Z3498⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1344 28),Z6026,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2475 u64 64),Z3801⟩,⟨⟨(R Z540 u79 79),(R (R Z5502 u115 115) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1763 u114 114),Z6590,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u126 Z2818 126),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z765,(R Z5717 u109 109),Z765,Z765⟩,(R u71 Z2010 71),(R u62 (R u57 Z3129 57) 62),Z4859⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,(R (R (R Z5837 u109 109) u124 124) u127 127),Z1127,Z1127⟩,Z2272,Z3570⟩,⟨⟨Z387,(R Z5380 u124 124),Z387,Z387⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z6178,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,Z2505,Z3854⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6674,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2902 u64 64),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5747 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z2067 100),(R u126 Z3206 126),(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u62 Z2354 62),Z3675⟩,⟨⟨Z456,(R (R Z5406 u114 114) u124 124),Z456,Z456⟩,⟨(R u126 Z1544 126),Z6354,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2633,Z3880⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1925,Z6911,Z1925,Z1925⟩,(R u121 Z2952 121),(R Z4716 u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z5768 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2138,Z3335,(R (R Z4939 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4958 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R Z5773 u127 127),Z907,Z907⟩,Z2151,Z3355⟩,⟨⟨Z270,(R Z5283 u124 124),Z270,Z270⟩,⟨(R u121 Z1265 121),(R (R Z5869 u120 120) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2364 62),Z3708⟩,⟨⟨Z469,(R Z5412 u120 120),Z469,Z469⟩,⟨(R u93 Z1590 93),Z6378,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2735,Z3885⟩,⟨⟨Z663,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),Z663,Z663⟩,⟨Z1937,Z7160,Z1937,Z1937⟩,(R u121 Z2961 121),(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5005,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5797 u115 115),Z1023,Z1023⟩,Z2190,Z3422⟩,⟨⟨(R u71 Z322 71),(R (R Z5314 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1305,Z5974,Z1305,Z1305⟩,Z2420,Z3762⟩,⟨⟨Z488,Z5457,Z488,Z488⟩,⟨Z1720,Z6502,Z1720,Z1720⟩,(R u62 Z2777 62),(R Z4308 u124 124)⟩,⟨⟨Z702,(R (R (R Z5647 u32 32) u96 96) u120 120),Z702,Z702⟩,⟨(R u7 Z1981 7),Z7561,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3029 57),(R (R Z4829 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5056 u124 124) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5818 u109 109) u115 115),Z1082,Z1082⟩,Z2245,Z3531⟩,⟨⟨(R u7 Z343 7),Z5363,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6047,Z1384,Z1384⟩,Z2488,Z3823⟩,⟨⟨(R u28 Z549 28),(R (R Z5598 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1792 100),Z6618,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2830,(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z783 u32 32),(R (R Z5730 u109 109) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u71 Z2019 71),(R u62 Z3190 62),(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1165 71),(R (R Z5846 u115 115) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2281,Z3613⟩,⟨⟨(R u65 Z418 65),(R Z5387 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6266,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z2518 57),Z3862⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5614 u32 32) u96 96) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,(R u57 Z2940 57),Z4564⟩,⟨⟨(R u65 Z849 65),(R Z5755 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,Z3231,(R (R Z4893 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4981 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5781 u115 115) u124 124),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z2160,Z3373⟩,⟨⟨Z290,(R Z5296 u124 124),Z290,Z290⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5879,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2386 126),Z3716⟩,⟨⟨Z476,(R (R Z5432 u32 32) u96 96),Z476,Z476⟩,⟨(R u1 Z1672 1),Z6398,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2744,Z4012⟩,⟨⟨Z678,(R (R Z5634 u32 32) u96 96),Z678,Z678⟩,⟨Z1954,Z7223,Z1954,Z1954⟩,Z2965,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5016 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R Z5801 u127 127),Z1053,Z1053⟩,Z2212,Z3447⟩,⟨⟨(R u71 Z329 71),(R Z5325 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1337 u92 92),Z5994,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3778⟩,⟨⟨Z503,(R Z5471 u124 124),Z503,Z503⟩,⟨(R u100 Z1739 100),Z6518,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u62 Z2786 62),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1990 7),(R u57 Z3033 57),(R (R (R Z4833 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1105,Z1105⟩,Z2252,Z3547⟩,⟨⟨(R u71 Z363 71),(R Z5370 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1391 u92 92),Z6071,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2495,Z3829⟩,⟨⟨Z557,(R (R (R Z5602 u32 32) u96 96) u114 114),Z557,Z557⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6638,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨Z802,(R Z5737 u127 127),Z802,Z802⟩,Z2030,(R (R u62 Z3194 62) u64 64),(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5262 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5852 u124 124) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2297,Z3642⟩,⟨⟨(R u65 Z427 65),(R (R Z5395 u109 109) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,Z6294,Z1500,Z1500⟩,Z2570,Z3873⟩,⟨⟨(R Z597 u92 92),(R (R Z5618 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1903,Z6760,Z1903,Z1903⟩,(R u57 Z2944 57),(R Z4624 u109 109)⟩,⟨⟨Z864,(R Z5760 u127 127),Z864,Z864⟩,(R u57 Z2102 57),(R Z3235 u64 64),(R (R Z4901 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4985 u32 32) u96 96) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u115 115),(R (R Z5787 u120 120) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2177,Z3382⟩,⟨⟨Z294,(R (R Z5301 u114 114) u124 124),Z294,Z294⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5911,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2393 126),Z3735⟩,⟨⟨Z480,(R (R Z5436 u32 32) u96 96),Z480,Z480⟩,⟨(R u65 Z1698 65),Z6438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2764,(R Z4116 u124 124)⟩,⟨⟨Z685,(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),Z685,Z685⟩,⟨Z1965,Z7266,Z1965,Z1965⟩,(R u62 (R u57 Z2972 57) 62),(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5034 u109 109) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1064 93),(R (R Z5806 u114 114) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2236,Z3472⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z6010,Z1341,Z1341⟩,Z2454,Z3786⟩,⟨⟨Z523,(R (R Z5482 u109 109) u114 114),Z523,Z523⟩,⟨(R u100 Z1751 100),Z6574,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u62 Z2792 62),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5712 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1996 7),(R u28 Z3081 28),(R (R (R Z4837 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5236 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5833 u109 109) u124 124),Z1124,Z1124⟩,Z2261,Z3566⟩,⟨⟨(R u71 Z369 71),(R Z5374 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1398 28),Z6090,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2501,Z3837⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1859 100),Z6658,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2888,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨Z811,(R (R Z5744 u115 115) u120 120),Z811,Z811⟩,(R u100 Z2057 100),(R u126 Z3203 126),(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5269 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R Z5858 u114 114) u124 124),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,Z2320,Z3663⟩,⟨⟨Z450,(R Z5401 u124 124),Z450,Z450⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6326,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2585,Z3877⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5622 u32 32) u96 96) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1922 u109 109),Z6858,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z2948 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z884,(R Z5764 u109 109),Z884,Z884⟩,(R u121 Z2123 121),Z3319,(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5793 u109 109) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2186,Z3388⟩,⟨⟨Z298,(R Z5307 u120 120),Z298,Z298⟩,⟨(R u28 Z1291 28),Z5958,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2404,Z3754⟩,⟨⟨Z484,(R (R (R Z5440 u32 32) u96 96) u120 120),Z484,Z484⟩,⟨(R u65 Z1704 65),Z6478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2770 u125 125),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z696,(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),Z696,Z696⟩,⟨Z1974,Z7508,Z1974,Z1974⟩,(R u57 Z3019 57),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u114 114) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5814 u120 120) u124 124),Z1077,Z1077⟩,Z2240,Z3503⟩,⟨⟨(R u7 Z339 7),(R (R Z5348 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),Z6041,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2477 u64 64),Z3803⟩,⟨⟨(R Z541 u79 79),(R Z5503 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1765,Z6598,Z1765,Z1765⟩,(R (R Z2821 u114 114) u120 120),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z771,(R Z5723 u124 124),Z771,Z771⟩,(R u71 Z2012 71),(R u62 (R u57 Z3130 57) 62),Z4861⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5240 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1128,(R (R Z5840 u114 114) u120 120),Z1128,Z1128⟩,(R u100 Z2273 100),Z3582⟩,⟨⟨(R u1 Z392 1),(R Z5381 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6190,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,Z2506,Z3858⟩,⟨⟨(R u28 Z566 28),(R (R Z5610 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1866 100),Z6690,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2904 u52 52) u64 64),(R Z4524 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5748 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2069 100),(R u126 Z3207 126),(R Z4888 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5275 u124 124),Z247,Z247⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5864 u115 115) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u62 Z2356 62),Z3677⟩,⟨⟨Z459,(R (R Z5407 u114 114) u127 127),Z459,Z459⟩,⟨(R u126 Z1545 126),Z6358,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2634 u52 52),Z3881⟩,⟨⟨Z652,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z652,Z652⟩,⟨Z1928,Z6912,Z1928,Z1928⟩,(R u121 Z2953 121),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z895,(R Z5769 u115 115),Z895,Z895⟩,Z2140,Z3337,(R Z4949 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4960 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u114 114),(R (R Z5776 u114 114) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2154,Z3357⟩,⟨⟨Z287,(R (R Z5290 u109 109) u124 124),Z287,Z287⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5871 u124 124) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u62 Z2365 62),Z3710⟩,⟨⟨Z470,(R Z5413 u124 124),Z470,Z470⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6383,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2740,Z3976⟩,⟨⟨Z666,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z666,Z666⟩,⟨Z1948,Z7193,Z1948,Z1948⟩,(R u121 Z2962 121),Z4780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5006 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u23 23) u29 29),Z5798,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,Z2191,Z3427⟩,⟨⟨(R u71 Z325 71),Z5318,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1313,Z5978,Z1313,Z1313⟩,Z2423,Z3763⟩,⟨⟨Z490,(R Z5462 u124 124),Z490,Z490⟩,⟨Z1729,Z6506,Z1729,Z1729⟩,(R u62 Z2780 62),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z703,(R (R (R Z5648 u32 32) u96 96) u124 124),Z703,Z703⟩,⟨(R u7 Z1984 7),Z7563,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3030 57),(R (R (R Z4830 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5193,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,(R (R Z5820 u109 109) u120 120),Z1087,Z1087⟩,Z2246,Z3534⟩,⟨⟨(R u7 Z344 7),Z5364,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1388 u92 92),Z6058,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2489,Z3826⟩,⟨⟨(R u28 Z552 28),(R (R Z5599 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1793 100),Z6626,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2836,(R (R (R Z4448 u32 32) u96 96) u114 114)⟩,⟨⟨Z795,(R (R Z5731 u109 109) u127 127),Z795,Z795⟩,(R u71 Z2021 71),(R u62 Z3191 62),Z4869⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u71 Z1167 71),(R Z5848 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 Z2283 100),Z3620⟩,⟨⟨(R u65 Z421 65),(R Z5388 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6270,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u121 Z2550 121),Z3863⟩,⟨⟨Z594,(R (R (R Z5615 u32 32) u96 96) u124 124),Z594,Z594⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,(R u57 Z2941 57),(R Z4584 u124 124)⟩,⟨⟨(R u65 Z854 65),Z5757,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),(R Z3232 u64 64),(R (R Z4895 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4982 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R (R Z5782 u115 115) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2161,Z3375⟩,⟨⟨Z291,(R (R Z5298 u114 114) u115 115),Z291,Z291⟩,⟨(R u121 Z1276 121),Z5883,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2388 126),Z3719⟩,⟨⟨Z477,(R (R Z5433 u32 32) u96 96),Z477,Z477⟩,⟨(R u65 Z1692 65),Z6406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2749,Z4060⟩,⟨⟨Z679,(R (R (R Z5635 u32 32) u96 96) u120 120),Z679,Z679⟩,⟨Z1957,Z7226,Z1957,Z1957⟩,(R u62 (R u57 Z2966 57) 62),(R Z4794 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5019 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),(R (R Z5802 u114 114) u115 115),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2213,Z3456⟩,⟨⟨(R u71 Z332 71),(R (R Z5341 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u92 92),Z5998,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3780⟩,⟨⟨Z512,(R Z5472 u127 127),Z512,Z512⟩,⟨(R u100 Z1740 100),Z6522,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 Z2787 62),Z4344⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1992 7),(R u57 Z3034 57),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5209 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1108,Z1108⟩,Z2254,Z3548⟩,⟨⟨(R u71 Z364 71),(R Z5371 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1392 u92 92),Z6074,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2497,Z3830⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6642,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z4458 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5739 u114 114),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,Z2044,(R u126 Z3200 126),(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5264,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2316,Z3644⟩,⟨⟨(R u65 Z428 65),(R (R Z5396 u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1518 62),Z6306,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2581 u52 52),Z3874⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1909,Z6784,Z1909,Z1909⟩,(R u57 Z2945 57),(R (R Z4644 u109 109) u124 124)⟩,⟨⟨Z871,(R Z5761 u109 109),Z871,Z871⟩,(R u121 Z2112 121),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z4902 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R (R Z5788 u124 124) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2180,Z3384⟩,⟨⟨Z295,(R (R Z5302 u114 114) u127 127),Z295,Z295⟩,⟨Z1288,Z5923,Z1288,Z1288⟩,(R u126 Z2394 126),Z3737⟩,⟨⟨Z481,(R (R (R Z5437 u32 32) u96 96) u114 114),Z481,Z481⟩,⟨(R u65 Z1700 65),Z6446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2766 u125 125),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z687,(R (R (R Z5639 u32 32) u96 96) u114 114),Z687,Z687⟩,⟨Z1971,Z7267,Z1971,Z1971⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5036 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R (R Z5809 u115 115) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2237,Z3475⟩,⟨⟨(R u7 Z336 7),(R (R Z5345 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1342 28),Z6014,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2459,Z3787⟩,⟨⟨Z529,(R Z5488 u114 114),Z529,Z529⟩,⟨(R u100 Z1753 100),Z6578,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z2806 126),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z758,(R Z5715 u124 124),Z758,Z758⟩,(R u7 Z1997 7),(R (R Z3092 u52 52) u64 64),(R Z4851 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5237 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R (R Z5835 u109 109) u120 120) u124 124),Z1125,Z1125⟩,Z2269,Z3568⟩,⟨⟨(R u71 Z370 71),(R Z5377 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1404 28),Z6114,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2502,Z3839⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6662,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R Z2899 u52 52) u64 64),(R (R (R Z4464 u32 32) u96 96) u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z5745 u115 115) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2058,(R u126 Z3204 126),(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,Z2348,Z3670⟩,⟨⟨Z452,(R Z5402 u127 127),Z452,Z452⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6334,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2586 u52 52),Z3878⟩,⟨⟨(R Z624 u29 29),(R (R (R Z5623 u32 32) u96 96) u124 124),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R Z1923 u109 109),Z6869,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u121 Z2949 121),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R Z885 u20 20),(R (R Z5766 u109 109) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 Z2125 121),Z3321,(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5794 u109 109) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2187,Z3390⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5308 u124 124),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1299 28),Z5962,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2407,Z3756⟩,⟨⟨Z485,(R (R (R Z5441 u32 32) u96 96) u124 124),Z485,Z485⟩,⟨Z1706,Z6482,Z1706,Z1706⟩,(R Z2771 u125 125),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z699,(R (R (R Z5643 u32 32) u96 96) u115 115),Z699,Z699⟩,⟨Z1975,Z7518,Z1975,Z1975⟩,(R u57 Z3020 57),(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5046 u114 114) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,(R (R Z5815 u120 120) u127 127),Z1078,Z1078⟩,Z2241,Z3505⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z6042,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2478 u64 64),Z3805⟩,⟨⟨(R Z544 u79 79),(R Z5504 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1787 u36 36),Z6602,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2825,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z773,(R Z5724 u127 127),Z773,Z773⟩,(R u71 Z2013 71),(R u62 Z3181 62),(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5241 u32 32) u96 96) u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1158 71),(R (R Z5841 u114 114) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2275,Z3585⟩,⟨⟨(R u1 Z398 1),(R Z5382 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1484 93),Z6218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2507,Z3859⟩,⟨⟨Z573,(R (R (R Z5611 u32 32) u96 96) u114 114),Z573,Z573⟩,⟨Z1871,Z6698,Z1871,Z1871⟩,(R u57 Z2933 57),Z4528⟩,⟨⟨(R u65 Z843 65),(R (R Z5750 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2071,(R u126 Z3208 126),(R (R Z4889 u114 114) u115 115)⟩⟩,⟨⟨⟨Z267,(R Z5276 u127 127),Z267,Z267⟩,⟨Z1235,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1235,Z1235⟩,(R u62 Z2358 62),Z3689⟩,⟨⟨Z460,(R Z5408 u115 115),Z460,Z460⟩,⟨(R u126 Z1546 126),Z6366,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2635 u52 52),Z3882⟩,⟨⟨Z654,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z654,Z654⟩,⟨Z1931,Z6955,Z1931,Z1931⟩,(R u121 Z2955 121),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u84 Z901 84),Z5770,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2145,Z3351,(R Z4950 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23735 ok23735)
