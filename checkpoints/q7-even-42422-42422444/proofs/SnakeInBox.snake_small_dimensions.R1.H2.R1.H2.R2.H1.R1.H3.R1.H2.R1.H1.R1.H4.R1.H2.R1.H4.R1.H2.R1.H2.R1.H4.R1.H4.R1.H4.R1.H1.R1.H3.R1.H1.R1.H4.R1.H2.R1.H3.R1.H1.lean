import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s40794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905573990584) (lf 7674584206371291693076) (lf 57349)) (node (lf 10805813393) (lf 1116987273641295883) (lf 10805813393) (lf 10805813393)) (node (lf 11732412989545260630046) (lf 8634031075386093895708) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232775720983) (lf 9150639029324633423974) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 109960827576454) (lf 3244321) (lf 7305631313796454940698) (lf 109960827576454)) (node (lf 7046897701) (lf 1053954470104891403) (lf 7046897701) (lf 7046897701)) (node (lf 117111747322053) (lf 7822239241346715402292) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772459235) (lf 5682272789415183171592) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3342673) (lf 7453367401470543560740) (lf 9731940489)) (node (lf 7449468971) (lf 98967589650476) (lf 7449468971) (lf 7449468971)) (node (lf 119311039013061) (lf 8486466144289054965814) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032805) (lf 882780300064096264) (lf 8121032805) (lf 8121032805))) (node (node (lf 85232590831888008332066826) (lf 3383707) (lf 972874283515314224) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 13893198023) (lf 8855464086054305038408) (lf 13893198023) (lf 13893198023)) (node (lf 7584211025) (lf 7010501415318493364236) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1138823) (lf 3227907) (lf 882786897804951572) (lf 1138823)) (node (lf 15235113123) (lf 1116991672963498036) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 7822230229749414133804) (lf 12819325087) (lf 12819325087)) (node (lf 1777753) (lf 1103483073708097556) (lf 1777753) (lf 1777753))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 7674593216869081333786) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 1035945571099918422) (lf 102816082665643) (lf 102816082665643)) (node (lf 56629748359235) (lf 8486403092794760036404) (lf 56629748359235) (lf 56629748359235)) (node (lf 1603338648727093284) (lf 7010456377123196321800) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3422740499) (lf 3490139) (lf 7231952430489609371686) (lf 3422740499)) (node (lf 7583703085) (lf 112162266251316) (lf 7583703085) (lf 7583703085)) (node (lf 120410416455883) (lf 7896107285733515526202) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245291) (lf 5534689831825006821388) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143888236557) (lf 13422878792) (lf 909828286778523704) (lf 18143888236557)) (node (lf 135802505322647) (lf 128658296356966) (lf 135802505322647) (lf 135802505322647)) (node (lf 132505178579145) (lf 8855464088253328293964) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506990543024) (lf 7305676342096147333132) (lf 132506990543024) (lf 132506990543024)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 7453178242589612261398) (lf 1409392645)) (node (lf 125906229436549) (lf 1026922976333217803) (lf 125906229436549) (lf 125906229436549)) (node (lf 104465954111648) (lf 7822320301741961707564) (lf 104465954111648) (lf 104465954111648)) (node (lf 136903762026697) (lf 1103500669115629636) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 647185) (lf 3309887) (lf 972862188887408666) (lf 647185)) (node (lf 1351106279510458404) (lf 1035953267949748324) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486466154191170060422) (lf 8855401024664405458996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 7453223270889304653832) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182981059645553156100) (lf 3408231) (lf 891803991993270310) (lf 10182981059645553156100)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (node (lf 1495239061920104460) (lf 9150611983537613340730) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933))) (node (node (lf 103914386137229) (lf 16107233392) (lf 8781560013969997512772) (lf 103914386137229)) (node (lf 16711622837) (lf 6715425576528734748700) (lf 16711622837) (lf 16711622837)) (node (lf 5839151123) (lf 8634103163766457532500) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 936825695286984716) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1105927) (lf 3277079) (lf 7969849206241004863510) (lf 1105927)) (node (lf 1035927981531652230) (lf 1026930675532202056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15235375299) (lf 8412679162496524402732) (lf 15235375299) (lf 15235375299)) (node (lf 1576312102422495310) (lf 7453115184498247565320) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1695879) (lf 3457353) (lf 7305658340891777351716) (lf 1695879)) (node (lf 130304007577741) (lf 1117024657037197323) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 8412616117599299239990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 6789194527430081380360) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 936842187961401386) (lf 10256777031044682629126)) (node (lf 101716973740181) (lf 131954818023496) (lf 101716973740181) (lf 101716973740181)) (node (lf 1062962225558880396) (lf 8486457146985404858440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058063) (lf 693631314737446924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6375858207) (lf 1053928081825431563) (lf 118754235891800) (lf 6375858207)) (node (lf 855787295844221082) (lf 8855256896282189807644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1531272257522516036) (lf 9150621006130030886998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 7305604288900155785236) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 155655) (lf 16376496316) (lf 7305658332095684329492) (lf 155655)) (node (lf 1335331) (lf 918833289358835764) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 8412679153700431380508) (lf 12819325103) (lf 12819325103)) (node (lf 119311441748167) (lf 1103464381204840456) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 221195) (lf 3457321) (lf 6272631660065350516762) (lf 221195)) (node (lf 7046832137) (lf 1117004865827602443) (lf 7046832137) (lf 7046832137)) (node (lf 125907571875973) (lf 8486322028001467220020) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3473749) (lf 936838889426518052) (lf 10805715081)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 972891882211819716) (lf 8855419040162426601526) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584161865) (lf 7969885227341442498568) (lf 7584161865) (lf 7584161865))) (node (node (lf 102814874558611) (lf 131950455947275) (lf 855785091249979448) (lf 102814874558611)) (node (lf 105015777091763) (lf 128657222615126) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843418185) (lf 9150620998433449492552) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161841) (lf 7969732107153134878732) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1204363) (lf 3350935) (lf 891794096388620308) (lf 1204363)) (node (lf 55528357404707) (lf 1026920777309929483) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819341489) (lf 8486313016404165951532) (lf 12819341489) (lf 12819341489)) (node (lf 66526426865737) (lf 1103472078994309146) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 95118293082253) (lf 3506485) (lf 6494019610548032061466) (lf 95118293082253)) (node (lf 102816082649251) (lf 1117010364392734806) (lf 102816082649251) (lf 102816082649251)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 6493974564656153624584) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161191059) (lf 3244383) (lf 7969822193439333613606) (lf 14161191059)) (node (lf 16174686383) (lf 125356405981236) (lf 16174686383) (lf 16174686383)) (node (lf 8043708269824413548682) (lf 8633977048683239768122) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1279039888305635348) (lf 14228185172) (lf 972878681561825336) (lf 1279039888305635348)) (node (lf 9076653869361651925142) (lf 136355146301546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579089) (lf 8855491109851092566092) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 765688909446594572) (lf 811091) (lf 811091)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1053944576715079738) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033730115) (lf 8486403088396713525292) (lf 5033730115) (lf 5033730115)) (node (lf 52232909840411) (lf 134704670769240) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 647215) (lf 3178821) (lf 7305658338692754096160) (lf 647215)) (node (lf 1351106279510409228) (lf 1080989264223535204) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120453701) (lf 8486529193584326639668) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 6789149491433807593480) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516339626117) (lf 3228009) (lf 936839988938145830) (lf 99516339626117)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (node (lf 130306155323595) (lf 9150666026733141884986) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301))) (node (node (lf 846763051944411276) (lf 16643981323) (lf 107759119614020) (lf 846763051944411276)) (node (lf 34638576050203) (lf 7822230220953321111580) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698586323) (lf 8855491114249139077204) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 6051207677487115059220) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3195163) (lf 891795195900248086) (lf 581639)) (node (lf 2617548809) (lf 1080973869248479243) (lf 2617548809) (lf 2617548809)) (node (lf 46734412161093) (lf 8855419034664868462636) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913148743045081579550) (lf 5903624711100845686792) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7600842271574581133446) (lf 3260747) (lf 7010528450110397169700) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 100066027552796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 9150485880549023481910) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 7305739390291907379208) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 118209782145171) (lf 3473779) (lf 7969822198936891752496) (lf 118209782145171)) (node (lf 101716973625493) (lf 119860458373196) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465223) (lf 8412679177889687191624) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 6272613637970259607564) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671579287) (lf 1116978477548142603) (lf 10671579287) (lf 10671579287)) (node (lf 1548475) (lf 9150422815860589019164) (lf 1548475) (lf 1548475)) (node (lf 1531272257522401300) (lf 9150612001129799385178) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023607) (lf 6125039689778361270292) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 548875) (lf 2015422) (lf 7453250299084138692628) (lf 548875)) (node (lf 11208532131) (lf 1026919677798285323) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 8855473069064303984668) (lf 12819292319) (lf 12819292319)) (node (lf 118211661586583) (lf 134699302060040) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1269899) (lf 3326251) (lf 738675008263716890) (lf 1269899)) (node (lf 32438747504683) (lf 1026937269984591883) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377182341) (lf 7896044232040197341236) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 7453160220494521352200) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027071633) (lf 3211609) (lf 6789167522324991524902) (lf 14027071633)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 972891882211819656) (lf 8855464076158700388406) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076604459) (lf 909801897828368392) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 120409073868947) (lf 10470121500) (lf 882806689014251576) (lf 120409073868947)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716465226540220432) (lf 8412670172889455689804) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192107217) (lf 6494001588452941152268) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597587) (lf 3211529) (lf 909808495569223700) (lf 1597587)) (node (lf 6778429477) (lf 1080963973643681803) (lf 6778429477) (lf 6778429477)) (node (lf 12819243169) (lf 7822239236948668891180) (lf 12819243169) (lf 12819243169)) (node (lf 1549304248486494280) (lf 1103490771363348516) (lf 1549304248486494280) (lf 1549304248486494280))) (node (node (lf 112711552966797) (lf 3359035) (lf 7010591495007622332442) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1026940571136852058) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217821735768159698950) (lf 7896161325630509187124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 7453205256490795139080) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 3514795) (lf 7305766428382346068006) (lf 12013756563)) (node (lf 1080961229026328720) (lf 136351522422836) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8634058124478159274122) (lf 8412670162993851039802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 7010429357724455305228) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88521223397525) (lf 14362435670) (lf 891817186803892286) (lf 88521223397525)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 16174948497) (lf 8412679184486756958292) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 792710507210866700) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 7969741119849947774998) (lf 11074084997)) (node (lf 3691307043) (lf 1116994971498381370) (lf 3691307043) (lf 3691307043)) (node (lf 13356277955) (lf 8043699245025388494892) (lf 13356277955) (lf 13356277955)) (node (lf 1558297154224209946) (lf 5682227753418909384712) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1302673) (lf 3342661) (lf 828750299346173984) (lf 1302673)) (node (lf 103915460059301) (lf 1080990361923141643) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933703852103) (lf 7379535399074901999670) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 7453232278088559411208) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 810733704834072708) (lf 3457387) (lf 7010555475006696325162) (lf 810733704834072708)) (node (lf 6863008549520194945170) (lf 136351925076026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130305886871693) (lf 8412634141893413404744) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897071) (lf 6272586616372495335436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214846487) (lf 819740903416971292) (lf 936857581124190278) (lf 2214846487)) (node (lf 1414164371814563866) (lf 8486313007608072929308) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14430134467) (lf 8486484176279750525014) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 675621314274443284) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1630343) (lf 3375389) (lf 972859989864153110) (lf 1630343)) (node (lf 7046832167) (lf 954875280248963148) (lf 7046832167) (lf 7046832167)) (node (lf 55530505150469) (lf 8634112148975479734316) (lf 55530505150469) (lf 55530505150469)) (node (lf 1704096) (lf 7010429355525432049672) (lf 1704096) (lf 1704096))) (node (node (lf 3288473613) (lf 3440973) (lf 6789194542823244169252) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 116558702215196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485877828) (lf 7896161326730020814902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161895) (lf 828737105206640648) (lf 7584161895) (lf 7584161895))) (node (node (lf 963870385950048390) (lf 3375481) (lf 7453367408067613327408) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 131955086458956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6375989323) (lf 9150548940839411433544) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7305631306099873546252) (lf 16040943791) (lf 16040943791))) (node (node (lf 1297054836638056464) (lf 954857688062918700) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1548469) (lf 8043681221830785957916) (lf 1548469) (lf 1548469)) (node (lf 119311307415701) (lf 9150639022727563657306) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 7231844334202947633172) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138821) (lf 25770786928) (lf 7305739396888977145876) (lf 1138821)) (node (lf 11476983971) (lf 1080962874132037639) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 6715425585324827770924) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108004270019068054) (lf 1103490769752735756) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 42333143965709) (lf 3457325) (lf 7010510430214329516058) (lf 42333143965709)) (node (lf 58827831861283) (lf 1117009263874179083) (lf 58827831861283) (lf 58827831861283)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 3359067) (lf 6789194543922755797030) (lf 1543675923)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 58829979623499) (lf 9150639002936354357302) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 972852292611670024) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 8043618171440365453450) (lf 12080734260) (lf 7969885253729721565240) (lf 8043618171440365453450)) (node (lf 105015642841239) (lf 126459138850916) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448521) (lf 8486466156383682871372) (lf 14027448521) (lf 14027448521)) (node (lf 132507124990160) (lf 747674510937079820) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 872488965) (lf 3178765) (lf 5903651740395191353366) (lf 872488965)) (node (lf 125905692565667) (lf 918836583665713163) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 8855256905078282829868) (lf 12416589985) (lf 12416589985)) (node (lf 14564384969) (lf 134701315325990) (lf 14564384969) (lf 14564384969))) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 882790196339834906) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 1080983766665396314) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 8855392017465150701620) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 6493992579054663139336) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 29139004465171) (lf 3457381) (lf 7969876236634862157862) (lf 29139004465171)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (node (lf 42336231399437) (lf 8855401027962940342330) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 7674512144379207122956) (lf 15906726117) (lf 15906726117))) (node (node (lf 103914386186381) (lf 15301959780) (lf 891820484667686980) (lf 103914386186381)) (node (lf 8120639541) (lf 8412490002516081475612) (lf 8120639541) (lf 8120639541)) (node (lf 6107603027) (lf 8634058127770183745620) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 792716004769005590) (lf 13221601413)) (node (lf 127005875298467) (lf 954873081494143048) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 8412670155297269645356) (lf 13624729795) (lf 13624729795)) (node (lf 14698561690) (lf 6272523563778688778248) (lf 14698561690) (lf 14698561690))) (node (node (lf 1433739) (lf 3260743) (lf 972865487422292000) (lf 1433739)) (node (lf 103915728511141) (lf 1080992560946429963) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 7527172402059630149686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846534) (lf 6494019600652427411464) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 828755796904312874) (lf 7822230220957683957892)) (node (lf 11363446580124630417428) (lf 119860189937736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 130305886822541) (lf 9150503904843137646664) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090855) (lf 7231817308207136849932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 4228112411) (lf 981870490002604060) (lf 972888577166475338) (lf 4228112411)) (node (lf 105015911276715) (lf 7822239228152575868956) (lf 105015911276715) (lf 105015911276715)) (node (lf 8043744303020015894674) (lf 8634103164865969160278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 6272586620770541846548) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 79174032212100) (lf 3490077) (lf 6272613645666841002010) (lf 79174032212100)) (node (lf 3825606693) (lf 1026932871938015243) (lf 3825606693) (lf 3825606693)) (node (lf 125907571876035) (lf 9150666019036560490540) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 7674512142180183867400) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3178833) (lf 7969786163542802956324) (lf 5435957257)) (node (lf 4228259887) (lf 126454307012636) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 8634031089679745056822) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 7305793433487435923464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 32437673631771) (lf 3539321) (lf 891809490222497840) (lf 32437673631771)) (node (lf 34638441930791) (lf 125358553464916) (lf 34638441930791) (lf 34638441930791)) (node (lf 7449862223) (lf 8855419050058031251528) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 6125057699778824273932) (lf 1974385) (lf 1974385))) (node (node (lf 158331889221648) (lf 1026915279751708683) (lf 158331889221648) (lf 158331889221648)) (node (lf 12685058205) (lf 8855337961075482624028) (lf 12685058205) (lf 12685058205)) (node (lf 1098995421161226388) (lf 8855491123045232099428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775325369) (lf 6272631656766815633428) (lf 136905775325369) (lf 136905775325369)))))) (node (node (node (node (node (lf 90117) (lf 2007277) (lf 6272640663966070390804) (lf 90117)) (node (lf 10805813393) (lf 1116987274916986924) (lf 10805813393) (lf 10805813393)) (node (lf 1432179320012783646) (lf 8855392004271011168284) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 48934106488855) (lf 9150666050922397696102) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 109960827576452) (lf 3277089) (lf 7969714100451206758426) (lf 109960827576452)) (node (lf 7046733833) (lf 1053954472319729740) (lf 7046733833) (lf 7046733833)) (node (lf 125907840344261) (lf 7896026217641687826484) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3375445) (lf 882795693897973796) (lf 10805715085)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 114912455598217) (lf 8855401025763917086774) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 882780300735184904) (lf 7047258185) (lf 7047258185))) (node (node (lf 85232590957989897410068490) (lf 3244417) (lf 96764003336240) (lf 85232590957989897410068490)) (node (lf 65424633159703) (lf 119861129461846) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 7231862344203410636812) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1204359) (lf 3260675) (lf 7453376399873705295892) (lf 1204359)) (node (lf 8338730055520019054755) (lf 837769595577647158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 48934106603593) (lf 1103496267847827476) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 7969741122048971030554) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1035945568885194763) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834058006599) (lf 8855337974269622157364) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497681093) (lf 7305604282303086018568) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10134659219) (lf 3539291) (lf 7305739406784581795878) (lf 10134659219)) (node (lf 7583703057) (lf 116560312827956) (lf 7583703057) (lf 7583703057)) (node (lf 129207314784459) (lf 8043681238323460374586) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 15944730714125) (lf 13422911560) (lf 7969930289725995352120) (lf 15944730714125)) (node (lf 135801968320663) (lf 131956831289446) (lf 135801968320663) (lf 135801968320663)) (node (lf 114912724066449) (lf 9150611993433217990732) (lf 114912724066449) (lf 114912724066449)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 693636812295585814) (lf 2483134469)) (node (lf 810742502000967812) (lf 1026922978950807610) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103366442483872) (lf 7896107278036934131756) (lf 103366442483872) (lf 103366442483872)) (node (lf 16711885001) (lf 134703328591940) (lf 16711885001) (lf 16711885001))) (node (node (lf 385031) (lf 3326271) (lf 6272631663363885400096) (lf 385031)) (node (lf 11068262641749675245580) (lf 1053967664244621323) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8486466157489772093574) (lf 8412697181293080428596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 738665112659066888) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 99516339626131) (lf 3424615) (lf 891803992664358950) (lf 99516339626131)) (node (lf 12148170915) (lf 136351656640566) (lf 12148170915) (lf 12148170915)) (node (lf 1495237412451287052) (lf 8855473085556978401338) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901))) (node (node (lf 6936696433977169445004) (lf 16107266160) (lf 7969930296323065118788) (lf 6936696433977169445004)) (node (lf 136351858475188) (lf 6862999529118679597084) (lf 136351858475188) (lf 136351858475188)) (node (lf 6107586627) (lf 8855464092651374805076) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 972854492306014220) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3293463) (lf 855766398881218582) (lf 73735)) (node (lf 8486322024707295297670) (lf 1035937872303685643) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 8634040091381441675308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 630578721601978376) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1433759) (lf 3162443) (lf 7453232293481722200100) (lf 1433759)) (node (lf 103915460010125) (lf 1117024658312331376) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 8486403093894271664182) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777044239291965446) (lf 3359091) (lf 972870984980430890) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 136352864600136) (lf 99517816152213) (lf 99517816152213)) (node (lf 1062963875027648652) (lf 8634031099575349706824) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805829787) (lf 1053928084040663068) (lf 130849266532446) (lf 10805829787)) (node (lf 855787295844155546) (lf 7379535384781250838556) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1531272257522515988) (lf 8855491115348650704982) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 548871) (lf 16577847487) (lf 7453232284685629177876) (lf 548871)) (node (lf 2617548835) (lf 963869285364187188) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 8412697168098940895260) (lf 12819325087) (lf 12819325087)) (node (lf 119311441748119) (lf 1103483072902791176) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 352267) (lf 3162411) (lf 6493992588950267789338) (lf 352267)) (node (lf 7046897673) (lf 1117004867103031372) (lf 7046897673) (lf 7046897673)) (node (lf 125908377247941) (lf 8855256909476329340980) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 6789077433839769534472) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3490133) (lf 972867686445547556) (lf 11879456905)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 7969930299079227113608) (lf 9150566945342316298294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032777) (lf 891787499318853640) (lf 8121032777) (lf 8121032777))) (node (node (lf 120407060603027) (lf 136348502523915) (lf 7305793459875714990136) (lf 120407060603027)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535388905489) (lf 8855491107652069310536) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 738667311682322444) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335435) (lf 3482023) (lf 891794097059708948) (lf 1335435)) (node (lf 55528894275619) (lf 1026920779927552054) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819341473) (lf 8855247897879028072492) (lf 12819341473) (lf 12819341473)) (node (lf 1549287205854937160) (lf 1103490770692259866) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 112710479126669) (lf 3522869) (lf 6789167515727921758234) (lf 112710479126669)) (node (lf 129205167022243) (lf 1117010363385823243) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217785703672605851654) (lf 8412634130898297126964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 6789122469836043321352) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403111059) (lf 3277151) (lf 828753597209968678) (lf 10403111059)) (node (lf 11879686289) (lf 126455917625396) (lf 11879686289) (lf 11879686289)) (node (lf 8634004080183119200394) (lf 8855337977568157040698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1279039888305635340) (lf 14227767307) (lf 101162049847352) (lf 1279039888305635340)) (node (lf 9076626847213796245654) (lf 136355548954736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174948553) (lf 9150639015030982262860) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059)))) (node (node (node (lf 4630814725) (lf 3260687) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1080966172666970123) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 8633977040986658373676) (lf 5033746499) (lf 5033746499)) (node (lf 50033349713947) (lf 16442523742) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 81605370723245044590002182) (lf 3195205) (lf 747685506053357600) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1117018059967332363) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 8855464075059188760628) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 7010510420318724866056) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525670533) (lf 3359083) (lf 972868785957175334) (lf 117108525670533)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 7822338331533634011208) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 675616916899020812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 846764701413179532) (lf 16644137080) (lf 1071964470836527172) (lf 846764701413179532)) (node (lf 32439015923739) (lf 7896017197248293535772) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916739) (lf 9150639019429028773972) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 6272568606372032331796) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1122439) (lf 3244315) (lf 891795196571336726) (lf 1122439)) (node (lf 7046750245) (lf 1080973871060746312) (lf 7046750245) (lf 7046750245)) (node (lf 55530505183301) (lf 9150566939844758159404) (lf 55530505183301) (lf 55530505183301)) (node (lf 14564335777) (lf 6124985639985762959368) (lf 14564335777) (lf 14564335777))) (node (node (lf 1187857) (lf 3342667) (lf 7453250307880231714852) (lf 1187857)) (node (lf 8707655931444491223180) (lf 102265050841116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 7822338321638029361206) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274597) (lf 7674674271766769500168) (lf 7047274597) (lf 7047274597))) (node (node (lf 118209782210711) (lf 3506547) (lf 828759095439196208) (lf 118209782210711)) (node (lf 103915996881045) (lf 125358016593996) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376005711) (lf 8486466154184659615816) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 6789122472035066576908) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12819095707) (lf 1116978478823964700) (lf 12819095707) (lf 12819095707)) (node (lf 12685107381) (lf 7527172387765978988572) (lf 12685107381) (lf 12685107381)) (node (lf 119311307530437) (lf 8855473103149164445786) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 6272613642368306118676) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548883) (lf 1949886) (lf 7305703368091958116372) (lf 548883)) (node (lf 11476967587) (lf 1026919680415924276) (lf 11476967587) (lf 11476967587)) (node (lf 1564855) (lf 8855491083462813499420) (lf 1564855) (lf 1564855)) (node (lf 135804116066455) (lf 1103463281961631756) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1400971) (lf 3375405) (lf 6272640667264605274138) (lf 1400971)) (node (lf 58826892337187) (lf 1035944469373550603) (lf 58826892337187) (lf 58826892337187)) (node (lf 8412670172896167502018) (lf 8412553066105004310580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3227993) (lf 7010528451209908797478) (lf 14027202705)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 972891882211803272) (lf 8855473083357955145782) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 58830516477995) (lf 909801898499457032) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6862900449933387776138) (lf 11543830572) (lf 8781532985775163473976) (lf 6862900449933387776138)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396716465226540187664) (lf 8855392030659290234956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192107185) (lf 6789149493632830849036) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1597603) (lf 3227913) (lf 936830093333495828) (lf 1597603)) (node (lf 55528894341157) (lf 1080963975456096310) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685090993) (lf 7896026213243641315372) (lf 12685090993) (lf 12685090993)) (node (lf 14564384981) (lf 134701181108260) (lf 14564384981) (lf 14564384981))) (node (node (lf 6346382602072256233604) (lf 3391803) (lf 7453313352777456877594) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 1035947767908483083) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127007083520195) (lf 8043735278220454035508) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008066820014244) (lf 720650714149552136) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161240211) (lf 3375461) (lf 7969849215037097885734) (lf 14161240211)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 8855392020763685584954) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 7231790286609372577804) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 88521223397517) (lf 14630871130) (lf 972881980096708670) (lf 88521223397517)) (node (lf 3825655861) (lf 7822194192156302082076) (lf 3825655861) (lf 3825655861)) (node (lf 8855378520966094717072) (lf 8855401042256591503444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 7305739392490930634764) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 747680008495218710) (lf 13221568645)) (node (lf 3691372583) (lf 918844284206678088) (lf 3691372583) (lf 3691372583)) (node (lf 13624713411) (lf 8412634126500250615852) (lf 13624713411) (lf 13624713411)) (node (lf 1558295504352788506) (lf 5903588682303826657288) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1433745) (lf 3162439) (lf 882793494874718240) (lf 1433745)) (node (lf 95119232770189) (lf 1080990363735162982) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 7822257256844736544822) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 747672311242735624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 954848892909928580) (lf 3506539) (lf 7969786166841337839658) (lf 954848892909928580)) (node (lf 1482805) (lf 112163608428616) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 8486421118188385828936) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 6493947545257412608012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228128799) (lf 837755301926486044) (lf 972886377472131142) (lf 4228128799)) (node (lf 1414162721943142426) (lf 8855247889082935050268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 675621314945531924) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122313) (lf 3391773) (lf 82470352175126) (lf 1122313)) (node (lf 3825524745) (lf 963882479503720524) (lf 3825524745) (lf 3825524745)) (node (lf 97926090784102505085681668) (lf 8855473077860397006892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14497218720) (lf 7231790284410349322248) (lf 14497218720) (lf 14497218720))) (node (node (lf 5435957261) (lf 3457357) (lf 7010555471708161441828) (lf 5435957261)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 8043735279319965663286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 8781478916191355863048) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 963870386419851398) (lf 3408249) (lf 7969876242132420296752) (lf 963870386419851398)) (node (lf 9002857884217955877012) (lf 136353133035596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449731147) (lf 8412697192288196706376) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 7453205258689818394636) (lf 16040911055) (lf 16040911055))) (node (node (lf 1297054836638056464) (lf 954857684640038923) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1548461) (lf 8412616103305648078876) (lf 1548461) (lf 1548461)) (node (lf 1098997070630109380) (lf 9150666044325327929434) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121032793) (lf 7305631310497920057364) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 828743702276407316) (lf 1204357)) (node (lf 12013854883) (lf 1080962874132037643) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 6862999537914772619308) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076770979996205891734) (lf 1103466581033435156) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 42333143932933) (lf 3506477) (lf 7231871359099246788634) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 1117009265149542484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 7896107282434980642868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 5903651732698609958920) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1812111379) (lf 3391835) (lf 7305703377987562766374) (lf 1812111379)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 972852293282758664) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 8043618172539877081226) (lf 12214919222) (lf 891813887597920312) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 128658162139236) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178595529) (lf 8855401037858544992332) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507124990128) (lf 6494019602851450667020) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 6125012669280108625942) (lf 1409359877)) (node (lf 125906229436579) (lf 918836587893719098) (lf 125906229436579) (lf 125906229436579)) (node (lf 104466222612656) (lf 7379535393577343860780) (lf 104466222612656) (lf 104466222612656)) (node (lf 16711885015) (lf 1103490772168654896) (lf 16711885015) (lf 16711885015))) (node (node (lf 7527046286980775231620) (lf 3522875) (lf 891797395594592282) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1117012562409111563) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393151171) (lf 8043744285419708792884) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616103) (lf 6789140484234552836104) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46732801187861) (lf 3506533) (lf 882796793409601574) (lf 46732801187861)) (node (lf 3557187603) (lf 119858981978166) (lf 3557187603) (lf 3557187603)) (node (lf 44535388872717) (lf 8412697184591615311930) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 7969660049559096819724) (lf 15906726093) (lf 15906726093))) (node (node (lf 88521223348365) (lf 15436144742) (lf 891820485338775620) (lf 88521223348365)) (node (lf 12416639157) (lf 8633850931400998748188) (lf 12416639157) (lf 12416639157)) (node (lf 5704933395) (lf 8855419056655101018196) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 882782499758440460) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 7305739397988488773654) (lf 11074183301)) (node (lf 819750800901554310) (lf 963880277192015879) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14161600707) (lf 8486457131592242069548) (lf 14161600707) (lf 14161600707)) (node (lf 14698496154) (lf 6493884492663606050824) (lf 14698496154) (lf 14698496154))) (node (node (lf 1695883) (lf 3293511) (lf 6272640672762163413028) (lf 1695883)) (node (lf 97318390243469) (lf 1080992562758418538) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 7822320307239519846454) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 7010528434717234380808) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 954862087519248516) (lf 3309935) (lf 7453340383171314171946) (lf 954862087519248516)) (node (lf 1387137825643986964) (lf 125357748158536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1062963875027697860) (lf 7896161336625625464904) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 7305604284502109274124) (lf 16175194347) (lf 16175194347))) (node (node (lf 6375596059) (lf 1026906483658555403) (lf 111057654497354) (lf 6375596059)) (node (lf 105015911276699) (lf 7896026204447548293148) (lf 105015911276699) (lf 105015911276699)) (node (lf 1744981) (lf 8855464093750886432854) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 6789095454835348815892) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 900799099506311300) (lf 3522845) (lf 6789122479731647971354) (lf 900799099506311300)) (node (lf 3288637449) (lf 1026932874555457612) (lf 3288637449) (lf 3288637449)) (node (lf 117111747289283) (lf 6863008549512073887796) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3211601) (lf 792723701350400036) (lf 3288604689)) (node (lf 7449485359) (lf 128653330300956) (lf 7449485359) (lf 7449485359)) (node (lf 119311039013063) (lf 8855392018564662329398) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129454227529) (lf 7453367386077380771848) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 32437539397651) (lf 3187075) (lf 909823888060923952) (lf 32437539397651)) (node (lf 34638441930775) (lf 126458065109076) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027448523) (lf 9150566955237920948296) (lf 14027448523) (lf 14027448523)) (node (lf 7584211049) (lf 6272631652368769122316) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805829789) (lf 1035922479140667403) (lf 10805829789) (lf 10805829789)) (node (lf 12684992669) (lf 9150485866255372320796) (lf 12684992669) (lf 12684992669)) (node (lf 1098997070629994644) (lf 9150639028225121796196) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136905708437720) (lf 6493992585651732906004) (lf 136905708437720) (lf 136905708437720)))))) (node (node (node (node (node (lf 155653) (lf 2007229) (lf 6494001592850987663380) (lf 155653)) (node (lf 1319069) (lf 819754097556504628) (lf 1319069) (lf 1319069)) (node (lf 11732412989545260630046) (lf 9150539909450900865052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 47834326425623) (lf 9150666053121420951658) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1138699) (lf 3260711) (lf 720660609754202138) (lf 1138699)) (node (lf 3825606665) (lf 1080976068271767563) (lf 3825606665) (lf 3825606665)) (node (lf 125908377215173) (lf 8043600170231632674868) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 6051207670890045292552) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3391829) (lf 891802892481642532) (lf 11879456909)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 119310502109321) (lf 9150548930943806783542) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 7453376393276635529224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 102815008792731) (lf 3342721) (lf 7305766438277950718008) (lf 102815008792731)) (node (lf 93696104730989123407855654) (lf 125358687682646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16040714439) (lf 8634112164368642523208) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 7305649320498383061004) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335431) (lf 3318163) (lf 7674737328758622568468) (lf 1335431)) (node (lf 1351717) (lf 918834388870463542) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8043591158634331406380) (lf 12819292319) (lf 12819292319)) (node (lf 66526426882133) (lf 1103489670912180246) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 81000834017453136398098442) (lf 3424565) (lf 747682207518474266) (lf 81000834017453136398098442)) (node (lf 129204227498147) (lf 1080981567373705302) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630151028807) (lf 9150485879449511854132) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497681061) (lf 693629116385280008) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403094675) (lf 3162463) (lf 7453313359374526644262) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 117659824472116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410416439491) (lf 8412616119798322495546) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 18143888187405) (lf 13691314252) (lf 936849884542795832) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 136354877866086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948557) (lf 8855473095452583051340) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 7674611223571009454092) (lf 974931) (lf 974931)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 693636812966674454) (lf 4630618117)) (node (lf 1026919682631049378) (lf 1035930175722176523) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 8043681230626878980140) (lf 1597507) (lf 1597507)) (node (lf 1117012018962530504) (lf 134703462809670) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 385055) (lf 3350935) (lf 6494001599448057430048) (lf 385055)) (node (lf 1351106279510458380) (lf 1053967666459263076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8486466157489704943750) (lf 8855419039062914973748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 6272640657369000624136) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117108525670547) (lf 3457383) (lf 909818391173873702) (lf 117108525670547)) (node (lf 12148170899) (lf 109963645616186) (lf 12148170899) (lf 12148170899)) (node (lf 1495239061920055308) (lf 8855491099955487916090) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676941) (lf 6051207673089068548108) (lf 15906676941) (lf 15906676941))) (node (node (lf 846764701413228692) (lf 16643981319) (lf 936856481612562500) (lf 846764701413228692)) (node (lf 1531963) (lf 7379508363183486566428) (lf 1531963) (lf 1531963)) (node (lf 6107586579) (lf 8855473099850629562452) (lf 6107586579) (lf 6107586579)) (node (lf 1108019663920054450) (lf 5682272796012252938260) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 188423) (lf 3326231) (lf 855766399552307222) (lf 188423)) (node (lf 3288653861) (lf 1035937874786959432) (lf 3288653861) (lf 3288653861)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 1576312102422429726) (lf 5534689829625983565832) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 1695903) (lf 3195211) (lf 747687705076613156) (lf 1695903)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 8633977046484216512566) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 792708308187611144) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517546408279781031942) (lf 3391859) (lf 93465468452906) (lf 84023517546408279781031942)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 6051252709085342334988) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805829783) (lf 1080949679992307723) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 8412553052910864777244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12544182333624451366932) (lf 9150666042126304673878) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 693635713455046676) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 155659) (lf 2015470) (lf 747678908983590932) (lf 155659)) (node (lf 2885984291) (lf 963869282075574283) (lf 2885984291) (lf 2885984291)) (node (lf 1564859) (lf 8486529180390187106332) (lf 1564859) (lf 1564859)) (node (lf 135804250415303) (lf 1103490769484300296) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 614411) (lf 3195179) (lf 6789140494130157486106) (lf 614411)) (node (lf 10920940896786848202788) (lf 963886877550231636) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 117111747289221) (lf 7379535397975390371892) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3539285) (lf 90166933569572) (lf 14026940553)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 936859236700815496) (lf 8486529194683838267446) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751488355205487820872) (lf 891787499989942280) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 120409073885339) (lf 10470088732) (lf 7453367412465659838520) (lf 120409073885339)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396576851988690042896) (lf 9150639012831959007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7583965233) (lf 8781388846397831544844) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7674755343157132083220) (lf 1597579)) (node (lf 3557138469) (lf 1053942377691824182) (lf 3557138469) (lf 3557138469)) (node (lf 12819308721) (lf 6863008545114027376684) (lf 12819308721) (lf 12819308721)) (node (lf 12691900403601495457864) (lf 134700510019610) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 112711552868493) (lf 3359031) (lf 765696606027989018) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 1117010364661170262) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821732469624815622) (lf 8486421107193269551156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820260004) (lf 7231844327605877866504) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 12013723795) (lf 3318163) (lf 828753597881057318) (lf 12013723795)) (node (lf 16174686381) (lf 128654940913716) (lf 16174686381) (lf 16174686381)) (node (lf 8634058124478226456714) (lf 9150485882748046737466) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690250) (lf 6493920523659648335884) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1279038238836817932) (lf 14228217940) (lf 1071957873766760504) (lf 1279038238836817932)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027399313) (lf 9150666036628746534988) (lf 14027399313) (lf 14027399313)) (node (lf 679987) (lf 7674638245168773726220) (lf 679987) (lf 679987)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 738672809240461334) (lf 9463472261)) (node (lf 1026919682631049348) (lf 1080966174479351866) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5570617411) (lf 8855337969871575646252) (lf 5570617411) (lf 5570617411)) (node (lf 1558297154224275530) (lf 5460866824533992112136) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1187979) (lf 3227973) (lf 792721502327144480) (lf 1187979)) (node (lf 97318390292621) (lf 1117018061242564708) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 9150611980239078457396) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 7231871349203642138632) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136348821) (lf 3391851) (lf 91266445197350) (lf 117110136348821)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 130305886871749) (lf 7896125307828606435400) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 6051225687487578062860) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 774704900767711243) (lf 909835983359918150) (lf 1302559)) (node (lf 1414164371814629418) (lf 8043591149838238384156) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 7010438369321756573716) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1237127) (lf 3277083) (lf 909809595080851478) (lf 1237127)) (node (lf 3825606695) (lf 1117002666804314123) (lf 3825606695) (lf 3825606695)) (node (lf 55531042054213) (lf 8855464070661142249516) (lf 55531042054213) (lf 55531042054213)) (node (lf 1769680) (lf 6493920521460625080328) (lf 1769680) (lf 1769680))) (node (node (lf 1140957193) (lf 3375437) (lf 7969759141945038684196) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 109961632350236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 8855355989767643299894) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 7969822176946659196936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 819742003734659206) (lf 3539315) (lf 855780693203468336) (lf 819742003734659206)) (node (lf 9002857885867424759972) (lf 126457528238156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449747535) (lf 8634040106774604464200) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 7010483400919983849484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12819095703) (lf 900814488306286603) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 7822320292945868685340) (lf 12685107373) (lf 12685107373)) (node (lf 119311307530389) (lf 9150621008329054142554) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 6789122476433113088020) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16510730430) (lf 7453277320681902964756) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1035926877187244043) (lf 12013838499) (lf 12013838499)) (node (lf 1564847) (lf 9150638988642703196188) (lf 1564847) (lf 1564847)) (node (lf 1108004270019068102) (lf 1103466580496564236) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 1663115) (lf 3391789) (lf 6494001596149522546714) (lf 1663115)) (node (lf 58827831877675) (lf 1053958868151468043) (lf 58827831877675) (lf 58827831877675)) (node (lf 7822338331541218279556) (lf 8855274923874838855732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 7969669054559328321544) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7674638256168252833928) (lf 3277145) (lf 7453250308979743342630) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 128654404042796) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 9150620988537844842550) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 7969930263337716285448) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 8043492070650799079562) (lf 11543863340) (lf 7453376419664914595896) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 131956025983066) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912858317001) (lf 9150539935839179931724) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 7305658327697637818380) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 972858890352525332) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 1116992772475125814) (lf 55528357404677) (lf 55528357404677)) (node (lf 12685090977) (lf 8043600165833586163756) (lf 12685090977) (lf 12685090977)) (node (lf 119311441764553) (lf 1103483074916057126) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7526974222789667537028) (lf 3440955) (lf 828747000811290650) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 1053962168901124186) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211393167559) (lf 8412670159695316156468) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 855775195645329446) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 44535388921925) (lf 9150539925943575281722) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 86322065875085) (lf 15301927012) (lf 7674737355146901635140) (lf 86322065875085)) (node (lf 66524279136309) (lf 7895981168451274506268) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728595) (lf 9150548947436481200212) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 828739304229896204) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 7453250300183650320406) (lf 10000375941)) (node (lf 6912663591) (lf 954873077803057159) (lf 6912663591) (lf 6912663591)) (node (lf 14161584323) (lf 7896161321232462676012) (lf 14161584323) (lf 14161584323)) (node (lf 120410684874907) (lf 6051162634893771505672) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1695889) (lf 3211591) (lf 891800694129475616) (lf 1695889)) (node (lf 130303739125925) (lf 1117019159478976523) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 8412553067204515938358) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 747672311913824264) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087519248530) (lf 3539307) (lf 792726999885283370) (lf 954862087519248530)) (node (lf 1387139475112869924) (lf 116561655005256) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 114912724033677) (lf 8633995070778330677320) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143398363182) (lf 6789095450437302304780) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6375612447) (lf 918820095219302428) (lf 972886378143219782) (lf 6375612447)) (node (lf 105016045559979) (lf 6863008536317934354460) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569923) (lf 9150566962934502342742) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4899086345) (lf 3440925) (lf 6051252716781923729434) (lf 4899086345)) (node (lf 7046897703) (lf 981896878281670732) (lf 7046897703) (lf 7046897703)) (node (lf 97926681079912863791333380) (lf 8855491092258906521644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14497218720) (lf 7305577260705321746440) (lf 14497218720) (lf 14497218720))) (node (node (lf 2214731785) (lf 3490125) (lf 7305703376888051138596) (lf 2214731785)) (node (lf 3288719403) (lf 119857237147676) (lf 3288719403) (lf 3288719403)) (node (lf 114912455614661) (lf 8412670160794827784246) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032807) (lf 7305766411889671651336) (lf 8121032807) (lf 8121032807))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 882802290967740464) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6375989319) (lf 8486484168583169130568) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7969714092754625363980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1297054836638056464) (lf 963864887317676076) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1548445) (lf 8486403079600620503068) (lf 1548445) (lf 1548445)) (node (lf 1098997070630109332) (lf 8855473108646722584676) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121032761) (lf 7969714097152671875092) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7305766418486741418004) (lf 1335429)) (node (lf 15235080355) (lf 1080962875944468532) (lf 15235080355) (lf 15235080355)) (node (lf 12819325111) (lf 7379508371979579588652) (lf 12819325111) (lf 12819325111)) (node (lf 1108004270018969750) (lf 1103472078591655956) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 42334217805837) (lf 3522861) (lf 7305658335394219212826) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1026938371845161046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167501956) (lf 8043681235024925491252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727339044) (lf 6125012661583527231496) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3422724115) (lf 3440987) (lf 792724800862027814) (lf 3422724115)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 99740291179273090748661770) (lf 7527172404258653405242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245347) (lf 74773770780680) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1286173) (lf 12214951990) (lf 891813888269008952) (lf 1286173)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948559) (lf 9150566957436944203852) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919390896) (lf 6789167508031340363788) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 99517413499013) (lf 954865384912748602) (lf 99517413499013) (lf 99517413499013)) (node (lf 104466222612640) (lf 8412553061706957799468) (lf 104466222612640) (lf 104466222612640)) (node (lf 14564368585) (lf 1103490772705525816) (lf 14564368585) (lf 14564368585))) (node (node (lf 253969) (lf 3211583) (lf 7674755346455666966554) (lf 253969)) (node (lf 24741897609229) (lf 1117012563684425818) (lf 24741897609229) (lf 24741897609229)) (node (lf 7896134315035445444742) (lf 8412679166894570913844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 7231862342004387381256) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836931262867980292) (lf 3539301) (lf 7674737338654227218470) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 1495239061920104516) (lf 9150566947541339553850) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 666609716973174796) (lf 15906726061) (lf 15906726061))) (node (node (lf 103914654638229) (lf 15436177510) (lf 7674755369545411149892) (lf 103914654638229)) (node (lf 136901614297269) (lf 8855211860285916020764) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107619411) (lf 9150566961834990714964) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 891789699013197836) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221666949) (lf 3211543) (lf 7969822184643240591382) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1026930675263766600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15235342531) (lf 8634031084182186917932) (lf 15235342531) (lf 15235342531)) (node (lf 120410617757850) (lf 6789032397843495747592) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302663) (lf 3342663) (lf 6494001601647080685604) (lf 1302663)) (node (lf 130304007577765) (lf 1117021358502264843) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852101) (lf 7896107283534492270646) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 7305676339897124077576) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 3342703) (lf 882798992432857130) (lf 1237015)) (node (lf 1387139475112755220) (lf 126457259802696) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 936861435992506508) (lf 8043735289215570313288) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 7453178237092054122508) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4228112407) (lf 1026906486276390940) (lf 972891875701358672) (lf 4228112407)) (node (lf 105015911211163) (lf 8412535038512355262492) (lf 105015911211163) (lf 105015911211163)) (node (lf 46734814781461) (lf 8634112172065223917654) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 7010456383720266088468) (lf 2040055) (lf 2040055)))) (node (node (node (lf 900799099506311300) (lf 3178785) (lf 7010483408616565243930) (lf 900799099506311300)) (node (lf 7046832165) (lf 1035940071326973963) (lf 7046832165) (lf 7046832165)) (node (lf 125907840311491) (lf 7379517383576880857140) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 666607517949919240) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436088337) (lf 3244369) (lf 7305739405685070168100) (lf 5436088337)) (node (lf 3154468903) (lf 131951865233436) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614601) (lf 8043744286519220420662) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161893) (lf 7674728314962298044424) (lf 7584161893) (lf 7584161893))) (node (node (lf 50031738724379) (lf 3219847) (lf 909823888732012592) (lf 50031738724379)) (node (lf 31339772698647) (lf 128657088397396) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448519) (lf 8486529204579442917448) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 6493992581253686394892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805829789) (lf 1053936877918584843) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 8412670146501176623132) (lf 1564735) (lf 1564735)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 7305649324896429572116) (lf 136905708437688) (lf 136905708437688)))))) (node (node (node (node (node (lf 548869) (lf 1941693) (lf 6789149498030877360148) (lf 548869)) (node (lf 1319057) (lf 837768496066019380) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 8043744272225569259548) (lf 12819325111) (lf 12819325111)) (node (lf 52232641372183) (lf 1103463281693196296) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 106507) (lf 3309863) (lf 6125057707475405668378) (lf 106507)) (node (lf 7046897713) (lf 1080976070084001868) (lf 7046897713) (lf 7046897713)) (node (lf 117111478853765) (lf 8412535051706494795828) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 6124994647185017716744) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940557) (lf 3424597) (lf 891802893152731172) (lf 14026940557)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 119311039013001) (lf 8412697182392592056374) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121098345) (lf 7674737322161552801800) (lf 8121098345) (lf 8121098345))) (node (node (lf 120407194837147) (lf 126452897726475) (lf 7969849224932702535736) (lf 120407194837147)) (node (lf 93696104703966975552176150) (lf 126458199326806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1712209) (lf 8855473093253559795784) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 7453223273088327909388) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1597575) (lf 3326211) (lf 7969885233938512265236) (lf 1597575)) (node (lf 3557072931) (lf 981884783653765174) (lf 3557072931) (lf 3557072931)) (node (lf 12819341497) (lf 8412526040109193527340) (lf 12819341497) (lf 12819341497)) (node (lf 66526426882121) (lf 1103469879971020826) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 81000834017453136196747268) (lf 3473717) (lf 8781397861293667696666) (lf 81000834017453136196747268)) (node (lf 129205167038635) (lf 1080981565829988363) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687899719) (lf 7822338320538517733428) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 6125039683181291503624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 3211615) (lf 7674674288259443916838) (lf 12013707411)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 129207314800843) (lf 8486403096093294919738) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10477894764999764770828) (lf 13691347020) (lf 972878680890736696) (lf 10477894764999764770828)) (node (lf 9076653869361651925158) (lf 131957099724906) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432081) (lf 9150621000632472748108) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 7969759128750899150860) (lf 974899) (lf 974899)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 720658410730946582) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1053944574500093963) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4765294659) (lf 8412616112101741101100) (lf 4765294659) (lf 4765294659)) (node (lf 1794139) (lf 134703731245130) (lf 1794139) (lf 1794139))) (node (node (lf 647199) (lf 3547567) (lf 6789149504627947126816) (lf 647199)) (node (lf 1351104630041640972) (lf 1080989262411497483) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646665) (lf 9150566944242804670516) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136283283) (lf 3539303) (lf 7969930279830390702118) (lf 117110136283283)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 114912724082885) (lf 9150639005135377612858) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 6272568601973985820684) (lf 15906676909) (lf 15906676909))) (node (node (lf 846764701413228684) (lf 16644104312) (lf 972885278631592004) (lf 846764701413228684)) (node (lf 34638576115739) (lf 7527082315773431414812) (lf 34638576115739) (lf 34638576115739)) (node (lf 14430150867) (lf 9150621005030519259220) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 5903633724897170210836) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3162395) (lf 882787997316579350) (lf 319495)) (node (lf 3825524773) (lf 1053952271081603083) (lf 3825524773) (lf 3825524773)) (node (lf 55530505150531) (lf 9150548925446248644652) (lf 55530505150531) (lf 55530505150531)) (node (lf 1576312102153994270) (lf 5682263782215928414216) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1695919) (lf 3244363) (lf 6494019616045590200356) (lf 1695919)) (node (lf 6936768500368374268044) (lf 98966515908636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 8855337975369133785142) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 7231952413996934955016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 118208171532435) (lf 3424627) (lf 7305739412282139934768) (lf 118208171532435)) (node (lf 103916265447573) (lf 117661435084876) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 16175194287) (lf 6125039685380314759180) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819112095) (lf 1080949681804935196) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8855274910680699322396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1531270608053633044) (lf 8855464095949909688410) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023639) (lf 6051252713483388846100) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 286731) (lf 16510730430) (lf 6494019607249497178132) (lf 286731)) (node (lf 2886000675) (lf 981883684142137396) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 8855464061865049227292) (lf 12819292335) (lf 12819292335)) (node (lf 119311441649815) (lf 1103500665089097736) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1155211) (lf 3309867) (lf 7305649328194964455450) (lf 1155211)) (node (lf 1400875) (lf 1026937272333533268) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 7822257255745224917044) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3178841) (lf 6494019617145101828134) (lf 11879587985)) (node (lf 16040468655) (lf 119858310889516) (lf 16040468655) (lf 16040468655)) (node (lf 972888033719779464) (lf 8634103147273783115830) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 8781541966586139164680) (lf 1925227) (lf 1925227))) (node (node (lf 120409073901723) (lf 10469212171) (lf 7674728341350577111096) (lf 120409073901723)) (node (lf 105015777091751) (lf 125358956118106) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553901283135817486237712) (lf 9150666034429723279432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488242360368) (lf 6272640659568023879692) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1335443) (lf 3178761) (lf 7969903248337021779988) (lf 1335443)) (node (lf 6778363941) (lf 1080963975187660854) (lf 6778363941) (lf 6778363941)) (node (lf 12819308705) (lf 7379517379178834346028) (lf 12819308705) (lf 12819308705)) (node (lf 1549304248486510664) (lf 1103475378200330276) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 95118293049477) (lf 3522871) (lf 792718203792261146) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1026940568519524363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768226848774) (lf 8855355988668131672116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099004218327990436) (lf 7305631303900850290696) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161207443) (lf 3342687) (lf 8781478932684030279718) (lf 14161207443)) (node (lf 16174686353) (lf 131953475846196) (lf 16174686353) (lf 16174686353)) (node (lf 8634058123378647646346) (lf 9150503897146556252218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690218) (lf 6789068428839538032652) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1279039888305586188) (lf 14362402902) (lf 882809987549134910) (lf 1279039888305586188)) (node (lf 9076653868811560468630) (lf 7379472334386467536924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 8043744303011894837332) (lf 132505178546321) (lf 132505178546321)) (node (lf 1666396739890462770) (lf 7969786150348663422988) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 6789149499130388987926) (lf 10000343173)) (node (lf 3154436131) (lf 1116994970222805003) (lf 3154436131) (lf 3154436131)) (node (lf 6644359235) (lf 9150485875051465343020) (lf 6644359235) (lf 6644359235)) (node (lf 1558297154224275482) (lf 5534653800828964536328) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1187975) (lf 3260741) (lf 7305739403486046912544) (lf 1187975)) (node (lf 130304007577771) (lf 1053968763756265483) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 8855473082258443518004) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 7305658325498614562824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283269) (lf 3441003) (lf 1071947978162110502) (lf 117110136283269)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 8043699260418551283784) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 6125012663782550487052) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214846491) (lf 810733704162213916) (lf 7969930297422576746566) (lf 2214846491)) (node (lf 1414164371814629402) (lf 8412526031313100505116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698602707) (lf 8412697199984778100822) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3326235) (lf 936831192845123606) (lf 1368199)) (node (lf 3288653833) (lf 1117002668079775816) (lf 3288653833) (lf 3288653833)) (node (lf 55531042086981) (lf 9150611975841031946284) (lf 55531042086981) (lf 55531042086981)) (node (lf 1769632) (lf 6789068426640514777096) (lf 1769632) (lf 1769632))) (node (node (lf 2214731789) (lf 3391821) (lf 765702103586127908) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 9150503894947532996662) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 828737104535552008) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 963857191810515078) (lf 3252619) (lf 7305793455477668479024) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 128656551526476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5302214727) (lf 8855401035659521736776) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7231844329804901122060) (lf 16040943823) (lf 16040943823))) (node (node (lf 1318945) (lf 918828887084204043) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 7896107269240841109532) (lf 12685107357) (lf 12685107357)) (node (lf 117112149942421) (lf 8855491117547673960538) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7010483405318030360596) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 991345) (lf 792714905257377812) (lf 1106053)) (node (lf 15235063971) (lf 1053941278180196404) (lf 15235063971) (lf 15235063971)) (node (lf 1564831) (lf 9150666010240467468316) (lf 1564831) (lf 1564831)) (node (lf 972895731106496662) (lf 1103475376589717516) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1155085) (lf 3440941) (lf 6789149501329412243482) (lf 1155085)) (node (lf 58827831894059) (lf 1080980466318344203) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 675614717204676616) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1204243) (lf 3342681) (lf 765703203097755686) (lf 1204243)) (node (lf 12819226791) (lf 131952938975276) (lf 12819226791) (lf 12819226791)) (node (lf 50033081294923) (lf 8855491097756464660534) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 936823496263729160) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 8043618172539944263818) (lf 12080021515) (lf 7674737348549831868472) (lf 8043618172539944263818)) (node (lf 105015642841255) (lf 136354072559706) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448525) (lf 8412679180088710447180) (lf 14027448525) (lf 14027448525)) (node (lf 132507057660081) (lf 7453232280287582666764) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 3326217) (lf 81370840547348) (lf 1089541)) (node (lf 99517413499043) (lf 900822189384204346) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 8412535047308448284716) (lf 12685025441) (lf 12685025441)) (node (lf 136903762043093) (lf 1103490771497566246) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 855768597904474138) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1080983764853276683) (lf 1417261) (lf 1417261)) (node (lf 127007486189767) (lf 8486457135990288580660) (lf 127007486189767) (lf 127007486189767)) (node (lf 65428391796839) (lf 6272631650169745866760) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1220629) (lf 3424613) (lf 7305793449980110340134) (lf 1220629)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921869) (lf 8412679170193105797178) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 7453151215494289850380) (lf 16175177963) (lf 16175177963))) (node (node (lf 103914386186389) (lf 15301640203) (lf 7969885260326791331908) (lf 103914386186389)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7453340366678639755276) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 7305703369191469744150) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 954873077803057163) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 14698561738) (lf 6124949611188743929864) (lf 14698561738) (lf 14698561738))) (node (node (lf 1302667) (lf 3227975) (lf 909815092638990368) (lf 1302667)) (node (lf 130303739125901) (lf 1117019160754192486) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 8855274924974350483510) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 8781397851398063046664) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 954862087049461892) (lf 3260783) (lf 7453313361573549899818) (lf 954862087049461892)) (node (lf 1387139475112869908) (lf 117661166649416) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 130306155323533) (lf 8855355999663247949896) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 7010456379322219577356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080595991) (lf 954848888546885643) (lf 108858631241798) (lf 2080595991)) (node (lf 105016045559963) (lf 7379517370382741323804) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569875) (lf 8486529212276024311894) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 6125012668180596998164) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9740205138888510980100) (lf 3473693) (lf 6125039693076896153626) (lf 9740205138888510980100)) (node (lf 7046750217) (lf 1026932874287022156) (lf 7046750217) (lf 7046750217)) (node (lf 117111478853827) (lf 9150638997438796218412) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 7453151213295266594824) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3539277) (lf 7453277329477995986980) (lf 3288473609)) (node (lf 3288719399) (lf 125354795368476) (lf 3288719399) (lf 3288719399)) (node (lf 119310502125765) (lf 8486457137089800208438) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274569) (lf 855758702970912776) (lf 7047274569) (lf 7047274569))) (node (node (lf 1269787) (lf 3473785) (lf 7969885249331675054128) (lf 1269787)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (node (lf 7449731143) (lf 8634058121173113978952) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 720652913172807692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 158331889238032) (lf 1026915282100977708) (lf 158331889238032) (lf 158331889238032)) (node (lf 12685058221) (lf 8633977032190565351452) (lf 12685058221) (lf 12685058221)) (node (lf 9002984002601856041108) (lf 9150621013826612281444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543862660726840) (lf 6125057704176870785044) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 855765300040679444) (lf 1597573)) (node (lf 12013887651) (lf 1116991671687872523) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 1108003719927611542) (lf 1103475377126588436) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 80999653353768227677749252) (lf 3326257) (lf 7453232287984164061210) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 1026938369496236043) (lf 96218878664867) (lf 96218878664867)) (node (lf 1630279) (lf 8412616116499787612212) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 6272586614173472079880) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1812127763) (lf 3473755) (lf 7010591501604692099110) (lf 1812127763)) (node (lf 3288702993) (lf 109963242962996) (lf 3288702993) (lf 3288702993)) (node (lf 99740291233317385788735498) (lf 7822320309438543102010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 1071931485487693832) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 18143888236565) (lf 12483387450) (lf 8781541992974418231352) (lf 18143888236565)) (node (lf 135802505322663) (lf 136354743648356) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 8486529206778466173004) (lf 14027432137) (lf 14027432137)) (node (lf 132507124760752) (lf 7231889365801174908940) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 7010456384819777716246) (lf 4630585349)) (node (lf 125906229502117) (lf 981886982677020730) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466222547104) (lf 7527172396562072010796) (lf 104466222547104) (lf 104466222547104)) (node (lf 16711885013) (lf 134702523285560) (lf 16711885013) (lf 16711885013))) (node (node (lf 385041) (lf 3277119) (lf 936833391868379162) (lf 385041)) (node (lf 26941055082509) (lf 1035953265466703883) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 8486466143189543338036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65428391780423) (lf 7305649318299359805448) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10182981046450943836164) (lf 3359079) (lf 7969885243834116915238) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 128655075131446) (lf 12282405043) (lf 12282405043)) (node (lf 12248998395249496195084) (lf 8855464078357723643962) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177957) (lf 666609717644263436) (lf 16175177957) (lf 16175177957))) (node (node (lf 103914654638221) (lf 15704342539) (lf 909834883848290372) (lf 103914654638221)) (node (lf 16711622839) (lf 9150359765465805717532) (lf 16711622839) (lf 16711622839)) (node (lf 5839151171) (lf 8486529211176512684116) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 909804097522712588) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221798021) (lf 3227927) (lf 828744801788035094) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1026930672914726923) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161633475) (lf 8855392013067104190508) (lf 14161633475) (lf 14161633475)) (node (lf 120410617757850) (lf 7305541231908302716936) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1433735) (lf 3408201) (lf 6789149506826970382372) (lf 1433735)) (node (lf 103915728511117) (lf 1117021359777448042) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 8043681236124437119030) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 765686710423339016) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 909820590197129258) (lf 10256632915856606773254)) (node (lf 101716973740197) (lf 128656283091016) (lf 101716973740197) (lf 101716973740197)) (node (lf 1062963875027697804) (lf 8412670170690432434248) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194343) (lf 7969687071156861091852) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375596055) (lf 1035913683047514123) (lf 114356189380688) (lf 6375596055)) (node (lf 855787295844221098) (lf 8486322014807327686684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 48933972254741) (lf 8855473100950141190230) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7231817312605183361044) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 109960357789828) (lf 3211553) (lf 7231844337501482516506) (lf 109960357789828)) (node (lf 3825508361) (lf 1035940073810214988) (lf 3825508361) (lf 3825508361)) (node (lf 125908377182403) (lf 7527091336166825705524) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 666607518621007880) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3260753) (lf 828752498369429540) (lf 5436219409)) (node (lf 4228243499) (lf 136349911810076) (lf 4228243499) (lf 4228243499)) (node (lf 119310502125705) (lf 8412679167994082541622) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738633) (lf 7969876220142187741192) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85231410240267290920763402) (lf 3416479) (lf 936845486496284720) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 131955623329876) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040730831) (lf 8634103157169387765832) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 6789140486433576091660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1319071) (lf 1080958476085461003) (lf 1319071) (lf 1319071)) (node (lf 34638576148527) (lf 8486457122796149047324) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232775721031) (lf 8855491124144743727206) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 7453223277486374420500) (lf 1121531563521802424) (lf 1121531563521802424)))))))
set_option maxRecDepth 524288 in
private def p40794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20229a5c103011e02d4059874926930b8c404534780da07940b641c387ea070a949c04d25254c363a4855a880b4c3420244c580e213129a2c3ed07c54d0e3ad8812a68304442d948c1925a230299fc7bb102123ae46288ea90cf25ec433533d8232057a99dc03109354ce60f280e8a66f00cc24d53358422091a8fbc09323ed4cce035805100f9212e4ac892b0cc901ee035807a8197212c06552a7809a01ac953533180a2487203dc63900f5491e0289246a65f044c2be80e880f3009400e8078a5a34b44051532d80da05bc00d92928107014c041485792b2215a995c5ab0f414ca6469882ea64f21a446a531988964c6295ec1ef0ce123964be88e491af024c18480e88a5b0254296484981964af40b0484581962114424897b12de20bc46b8077000e12a2298c0950a614c963c28592a64701bc18580e8a64313842c6531f8b4a1e8298ec06309aa12aa427c84f01954c6e0318160a6331c4428f5317906623f298ac84501954c3698680ca92cb25fc4b287ae90b7216c4bd887d03ed48a602d9228a62722040fb531192b2220c0f9530f80c600fc2738076a61b212c45fc959117d4aae06592ab03ed4c2e42f886aa55f005406592af103d23364b788cca613048c95048dd918a2372983d28925d14b4696880caa60b084c1214847908e032a907c0cb0b26483c4225303a5be07c295bc211256d4c0603180ed013e01dc97fc83310790a6e1e4829aa52f01bc94b48b392fe22ca97ec3fd25b54bee035804f25254bb603592ec911f240446288429083223c4968840a5af023c08282db25ad20a64148900a5f32cb497bcb7d02762bea97ac30b04b54bce453888992c2222294bc30b252d246e4bf891a909b2134065490592fe2412978c33706ad4bbe19b83cea5db042c96252eb840a10fa974c33706a94b9e221929b82064a6a429c85312fa20c2972c57f01d14b3e08092cea5c705f496d52a180da07b495052e186d2090a96dc33725b5222e4bd888aa5bf2204419c96f10654b7603280cb257a059296dc35524fe0f3a458c981116120ee4be883aa5b31a748f6c7af23da24ca96bc057016522364be888ca5ab081422152d381960284968c84512f620e2967c08f009a02ca966c04d009e0722414c0cb1052213a965c84901954b264b788d6a58f112c30384b0a58b013c03c52c3809e48da960c095257f15ec07452bba576032a42fc96f10bd4af642f896f10914aee425923302bd4a6e04781bb25354ae64bd885aa53b032c94e882ea56f0c5c95ac06f071e096a436c95910d94ace27a8496a563075c0af481d903a216a434c97d10d1234e4bd88d2a55f25f442352ad90da256447452aba53a21f20cbc091032d4aa60658845103b207443e81f2a54f040403c4885824605b2430c86112b22212952c85b12f620ba951c87f24d325f442951ed9302258a443d1ed24d2253a126c093049920964128886929b25fc4a652a1872205b2126c31305610916122801d04994a7e282807e83370244095819aa53b25ec422529b80aa02ca94cc06f062e4a5e108825a80ff01ac03f495f80de0c5c108825c905720ac4af5295803e00cc121520580a64812949c10900f14a46048819aa51f1d7c40748af8f9612042f9482d905a22ba93fd27f11614a3610d821d0f891fee3e386410ff54a2e0be81a8a51325cc451c97f11454a1e3e6833f06dd4a163f187c7077e1ffa941d22d00694a0602b8246915b2604456527f9302228293ec5b90bc5259e4b387ae8b5316a43ce490792ea241a48cc919130221c293dc7dd101d49e63ee87fd8f8e1ff293bc7dd24d549d62d28798a4e7248449888b8a4e3240c937c981123149b60be83d2a4d71f1c3fd526992ea259a933c3e107c60d341575261a4c21f12932c875114b25d44525263865e0ca40745261805e00c4348525f84420c5415740ab840202ac0e3525d86260ab292dc311055d49663a2848b0ab5495e3dc87b30c7e1fea92ac7c90be5494e31192518b6e1782927c01b00621252926c3e107ca492e049821306260aba168c21305a20ab2924c40d07c1491e035810b00f1483622c920ca48b02542c084590a61490e09181509b3f367c6d1cda30dca1be46d34da39b5a1b9c6d24d9f9b4636843768d9ea483490478a84d31e11490691d8f1709ae3c1a91fc3ed07c948f61f98808a47713a42688f0ca47301c425f87eb097948de035810900f548d646c923392b22182918c3eb06820db2917c0db01c200d2916c215042e1f1230bc7eb0c2e01c42c084bea45701c42c084bca4530da40a8522780e21fec3ef87e1098948963a0874918d9488e03581110a0e01ea910c1290bb1487e3dc87bf0c314876084921b80d601e290cc10900d6141403d492592f6249290bc12302a520063218800a42b1f1c3ee87fea42701ac085807ca4231634469920f92f623e2906c0950b0214a230ec61d0f76185a905c6190c2e1fac9045203812a114c90152098afa01c427a8451097d481e035857d09fa12fa902c06b021a140c03d52038a8e15ec29452018afa13f425e51ff8ba2174c3e187b506da47f6120823b006947ee1fd8808a3f30fd440451f7862a0ac28fac219055924d64bf8934a3e71ed48f8c749101147be28c8652a3db19ec3d751eb8b3216b407451e9826606528f3c7bf0f761b7c36c831904b547962e585cd0069) (q (ReplayFast.packedGroup 6 0x3a2a0dc3512833006c12150b788a213dc25e506380b202d2821c52d0a62114c2b1503fa07e075c831503fa08640fc0ef90b6a08707740ec81e12085418e0ed81d920c5505e41d88d49f5b03e407680f71f595056032860712fa48d40b25059a57220e282bd05909b6415aa09c1a5013d50463e687c90491503e343872c880b0be4202540d807e133c255940ba65201da8b7d40b22ee13948b7540b899e13648b953cd808e4f327b9d40b1d6203b47b9540b81ea03bc7305409809a02d2a03c30f0f2a50162bf8776a80707a40958192a8031d242b053ff8efa1ae43a953fd8fce203a9fdc1310682064a9fcc1e902d94fde0ee838102bd4fd62e78656a7e704940f181b103254fc6122824706860dba9f7c0f3008a14ec05153998e724e629f6c193032e04cc32b53eb8662039c2d953e98a0e02029aec68f26b91b4636586d10f8922fe45f8402a7cf1a443e253a5886e10e494d81bb00aa0b8416d93a50f964f5a9f2c7e910194f8e2cf807ca7c3117422d87c4a7bf0fe41b653dd861e204a9edc2df10114f6698d8494a7af10dc40453d58afa12fa9b6c2e126d94f4e3b2880ca7a30cfc1b653cf89fe01f29e6c22d02794f2e2b588e2a79300a40b653c7805e05429e2c43310114f0e3f38810a78300e4270853b277f01dc97fd2ff01414ef64808592a7771cec39953b98ede2032859c37d21654ede00d921aa76b006490d53b38d021aaa9d8c75b0e614ce60369338a75f13f403e5303a60601da9d6c30125954eae3cb8808a753102c07453a78e8220229d2c15302b6049c1b653a3888e12a29b1c1ed00da4d8a9d0c1f301424e7e41d887ea73b4c6c24c539b8ad64aaa9ccc6810e654e5e04f813d272b215441e53939256199a420c0fb034a01044205391866e0f329c7c53b0141210615d8840a71b12643a2855ea71715f425e5389a466208a9c3c45109294e160198496a70748b412353818f8e20229bfc60702c94df645d87aea6f7177c09f530b82c24c2c0c0537988a213129bbc58526eb114425f5373904e22829b8c44709554dbe2be84c4a6db155c05b42eb8b0a03a2173c2eb100e0b9a9b5c5a10f414d2e12182170e654c4604f9311107d4d262288496a67b041c2aa80b6a65f114424c53218e7a0bb2420c09f10820a7298ec1bf10114c6e22b84550f894c6602b82e50ab202da98ac2e526914c060ed88e2a5c31f9c40652d1809e486a963c3f5038d0eb61d6816ea58b014490d523b80aa4d2a45ec88d11790eb63f783a6874b0e943de83aca44f021c96846178c2e186214dc08b0535261607c9320930715ac2c94981811a4c624bfc5790cd125f62b892c692f7021c98049758f8e489a4b7c1d1267925b6038932e92cf074498d49618ad24c724aec05b25c1256e275923a90031f1c400407780c601da0bfc08902fd028e04380a2814f021c053429d81160a720c0c0890301060e0448182895b01a425644ab80d212aa04fc087013d1476046851c895301a425444b180d212c2257c069095d095e033825682cb01940b2416180ca05820b1c06502c5057e032815e8a37023428d40a1810e0282052c0870149147e046851e92a301b4962494992ea259a4a1c975128524de4ba893691df25fc477489592fe2252439c97f10e520864b78820926325bc4a4491392de244a42ac96f10a9238e4bd9314903725ec40d48c792f6238a45dc8c7117522ae46388aa913b231c44e487b918e21ea490c9311241242e498890a91eb24c447a4879926221e24a5c96112a125164b0894491e7258447948e192c2238249cc9611271209e4c08826927f26044a548c5930224fa40cc8c510312566462895c925f23144974917918a245a480c8c51201234646288d0925b24b44ad492b92b224aa48ac9591229220e4ac8882903f25f440f48cb92fa232a40cc985103125ae4c188188f5f25b43d7496992d61eba4b1c9690f5d209e4b187ae802b209c00a482390460052410c8210029207e40f80149037206c00a44018792076417f8400a563047c03292b0a6d3016c0a8535f839e4d7a97ac06f25e94d9e3ef87faa4bf024c92f525b8126496a92ec09324b948963a2922485a3024c168520180e24802294c0950a5102ee04780ba816f023c05b46ad8f921ab21b8c7cd06e10dce3e6837284b701bc12d452b812a14aa297c0950a5d098e037826284bf01bc12f425d80de0972130c06f04c10ad604982b4855b024c15642af81260aba158c093056147d604991f48567024c15945f58f9617d225fc071097d05b6036816c82e701b40b9417580da05d2040c06b010102d604780b48167023c05940b9811e02e20b8c06d02e105be036816e8d571f2435546b38f921aca357c7c90d5d1ac63e486b08bf71f2c2fd45f78f9617da2f9c7cb0be517e63e585f880fb01ac03e436f8f9a0dba1bac7cd06e90db63e6836c8fff1f1c3ff51e9812247a20cac0910329064e0488192833302440cc44c180e21302261c071098512f603884bca6cb1f7c93552318f9a48c2915c4592455484e0289212a433014c90c534b83764d2a9b1c31b25c94a4e0369292a6c306840f9488583ca01b4442535f8112046c0cf817ea6bb1a3401a535b8e7620229acc2c726af229c44cc96111314d562ab8808a6a71cdc3d0534b8206023c05a80b326961d249a8c3f305d14d3e123934d8e8a) (ReplayFast.packedGroup 6 0x238a84dd09f0a72426aa64c289296a44b2a63c0f101f6394aa62c105059a02daa61c1eb07ba064aa60c10f297f079c074454d8a9a2022a5ec585098552ee18482cb2973084c15654b5a96a3b94139911ca96f3ed4020901aa96b0a1c13682851da952ce37f86f91b0d52c637686f30dce3602a54c06d2951508e31985c7284529de33d869e94bb017c9ce4a5394ba294c2368a7694bb11bc2348a5ca95f14dc29a8f32a817502c25454ad8e6a1cec29454ab8fc218ec93554a980e21872a53c5851019529608881031e71528e26a84aea943192428d549f80b6055aa4ec6d504c54dee024937aa9371cec39754998bbe18aa429c4e50bbe01dc429813ea92f155ca31549582624a42424c0651091524e02f8034a9231a243f687c4a91f0cac1f98749015a0bb2a46c2f5041a0ae414e548b8aee1ae4255548981ce035412e801d00f9521e0f4812b02e951ae2c0946aa90b0f7492e54838c6618e424a548185c251fe08280b6a8fb101c1a383dea8f702c40e55051a2520dec82854798cf21a72a3bc8c512654b6633c92d8a8eb1f8c3fe54738b9e19620adc125032505560ad801b02a922be2e488aea8e317242f9546f862a0b42a36c737101151ae22c84bea8d31d1c40454678d3624dc4a754658e7e1e8224ec68504721ab2249c493003e1272a31c107016d51862298494a8bf22ac1aa545d8f821ac2a2bc91f11e6150aa28c5c90be9513e1a083e4a88f241449a869b0f521782a21c5c90bf150fe11f8372a8671fbc30f45f78b8e17daa17c4850bf550b62d58674a853241c2f054258f7e1ab4355805f08aa125292ac5c70be93d861f8880886e30cfc1b84ad587e20dba568c93f11252b3e24586b0957f49fc9784ab3854e48fa551c6810e592a4e102843c94fb148c32b4a63831a1962522c48524a927ee342803493bf052c2fc49878d0a1a0c01a43d78b92195a101c9870406247c4a5874d13be2b3c10183d715a2248c45d8a63148a1cf44fd4a638112022c531943f1011298e3e3942e948b080c48f8899010e022c50ac3210589277e046808b0e310f5e1eb89878406248c45d944710250f5e101891f129650921e8c3ed1011080e044808d040616d41e8865315650f4656a82030f7620343ad87650ece20444c3808501120234043808b0baa173c2eb84c515460f4432d852b0b4a19c40f3941d1ec23d6c303816f1e850f462eb87bb101a1d943b388110caa07ac29f80e9032616c41ee8671283a3e8a101cad5130e0214044808d04062a4c1eb89df28422acc32c83d1030e14fc40943d187fa0f5c4ef8ad5130e0214044808b0cb206340c38a450a7e20343d8945107a114fe3b3876501d207f42d8867087af080c5498ad5130e02140468087289e2acc32c83d70b0e16742d885ab0b4a298c53e84690a7e23c4483925315461f9c408880d03d621c63b380e887af513c559865915aa261c042867103de078c438942d07ae204c3b38765040e03a2438cad50112021c3d887c9101a2afc3ad81ab159e21dc4a5943687af0ff4a278ab30cb20224043808b101206ac1eb8871148a22c41e8420395aa1f2c50a88110406277ca16880928b62b5450a880d0eca1d9c4088987010a16c407481eb0cb2513c559420395aa1f2c50a880d0eca1d9c40883fd130e02140fe86710f222024a19944283fb080c0fe80e8942b1ef43e58ad5142a277ca16880928ae5094409945b285223b44589446a8b710ac338545795aa254c47a942912aa21ec044808728ae19c2a14c08d010e50a2a16c089011a021c3a0942d14fa25544a9887b11ea15040d58587257928563e5808701160fd4404873f0e8650b455f89fb12aa2274163822504662854a29c14d06e550ce3e59432a8a32b54a19c8b7129650b48fc543186361dda56acad1011a021c045944f1566514c53e8ad50cb6195c3da87bb0f7e2044406831b0e9a50c456787770e3215fc4a9866d11ea15042c48a630c8650baa18c1eb0636261c042808d010e022c3b780e928621c847d18107283a19c2a18c1eb0e6620241ea83f527d92b56568945115260224043943328622044406871f102e2b543e38809288e0fc41fa88b9142a277c43c9459827606b2a2bc1ef0355515644e82c6a8672b44a19858328a9514e568943328a6195c291852115a251563bb831b28622042a29c7bb1022203418d94530a4614843bb54538f762044406831b0e9a16d4a288a93130e0214044808d010e022c32d9453159e1ddc38c857f129e2554338866d120e21ec0f786210bc211942ae81b30356277aa29c7bb102207ac406831b0f6a1cec3b7880901d20f5c2d393ed040619c2a28cad12862172432c86570f96204440681eb0636160c3bb87250e3e1f1440483db02620fd40c9544f81120234a108653152616d42de8aa30fce18cc30a866d241217caa26c32d087d512e153872ea8931a0435654478112022c1fe83d1081a2912a22c2a707bd510e044808b07de0f44522544191e6247aa1fc3e907e2291450a943d866e0f4aa1dc3152873084c1575437811a022ca155435881a2042a19c80d28631f74a17c81715a95096046808b0e9a1d6ca12542d811a022c39f8737157e2b3ca15c67b0e3550a62c385410b4a29f2a13c7432479509638c8acea84705342fa54218b72194aa0fc089011a021c0d3854111e621daa0ec08f0206))) (q (ReplayFast.packedGroup 6 0x1f343e49411140e284c09d8e1c94770adc00c802b07e2109c21a8243140e3f74116813b1f920e047fb4a0f856e023c00c802b0f96540451f8a4310120fc421384330486281c1168a0f14f6205c52689dd147602747a283811ef1290e15b8095011e00640158817149a1cdc39f87411492290c1238a3b045e027428c8f869e8f18cc92a4edb8eaa3a7e496884c9c2b08cc7a64ac59fce06847934ab5819a4ed2507c09301224224507842f1f952ac67a18f4f07023d5a53fc1a52071273e9e4897513960adc00c802b139e10e490e8ab5158a0a5453f908b28222ac2562c0d90056096c0498091212642a41378e9e956b006490e84392a1e0364015825b01260f0c3e68ab5158a385476d8ec504f6443a76dc26904ca3b6270ac0d90056096c049903a958b2ad421a880900324874217843901b200ac12d82b7011e00a40499229048e4d3c354873f158a076470a817b1db63d4c72c8f8f1e8e3ea47cf80f7070253827a9c08f012602440d1809d1f8e400c1c08a249db7023c0498f9b0346403a70ac09313ce1c1c1909154958b024c8a8911304de3b6a55ac42f08720adc047829507922ad45588a7a956b0af415c8faa956310d440480950032024c015824727321cfc40b8ada94eb27540be8a7494ff023c04882bd05723d4a53dcf81057643ca4e7c975139e0fc41e14a13845a08bc50949dd812a023c2d2855e939f4f244ba89cb2a1e0adc00c802b139e29fc558864713ba385414a8a7b102e2b6c39f8741048e2b149d88a8294f705f415b80d9019a025400c809300564e6439b873b048e0cc4852908b045e29ea4eec0d90056096c15b80cd012a006404989d113ba278c9cc87370e76091c198950313a9277619e8295156a0ff41e688b5126e205c4f3873f13ba1c04713c22f1c3719ec34e4ab5856e03640668095012610fc82a83310e822752558d3c912ea272ca8789cf14fe2ac48ad89d9156a0a5470a4ab192ea272ca8789cf056e036406680950032024c01593990e6e1cec123833122b62ac47be8a749c2b024c7ec8e150342068c7f54e159fb2023c0498f2b033e3da2507c08f01263dec0d090c2939f025400c80930056024440487b50f9a1ecca7494110cba1ccc4e78e15141e386c55a49cf803200aca0887cd0126273c4f18e1b845a0a547174e15811e02440be8e151c3606947134a7fa22a540406692d100560adc4ae80d904b6023c0488a7f13a2289c0be9045144a02748748f4ca08b0364015825b056e03343a2873b0e8228ac198904494ff4454a8080cd25a200ac15b895d2146439c53f90450e6e3df44ea8a7502fa08bc8454f7d811e540c4ec8ab9013a0c841178f7caa07429440b89e6a14b023c049809102fa02748458f5305723d4253fd0e700560adc4ae80cd25a24454a8090a301b2024421683310f261cdc40787e52a06275453a8a7f02fa4292a81c09327620a541178fcaa763023c04889e31f9a02741178f4ca1cf00ac15b895d019a4b4488a9501214604dc06c80950126439c21683310e7e1cdc53d8ab120aa2b12873d0a3012a023c0498091087e0ff487393990e6e29ec4ee8ab1159202740be83211ea5439e047809121ce0a544f18a831f9a027484590e99e9e09a472850e7867a0f3445c887921ce1cfc40b90e8a1cf27748738ab0a1d3279c55c90e7812602440be81ad2a06422a851c2b701b203343a2873b0e820cc4822904b902e2b22822c093045e422c7e682952077439c75b826f21b53f369d889e292eb543c4ba4fcba1d2412c1c090da9d4319ec14a871693631464326497581b200ac12d93c91f9a3f2c4c89515133a54041e08999133e26cc0be89b11d4218fc4ba4ea1819a006490d809120763a0413b904492eb033400c921b0762036c01680911d42545c851860312ea4272a8bc38104d24b6a750c08f01223a747288381034a3a842178e9aaa2b18dc3f0926aaa03025404895009f9b0f044d68fcbaa2a26727e3cfcb1f8e10bc7e649ad9322266409d89acaa2b26444cf802900320f040a8915b2a293f1e7e28f2103423f1aa8ad3c907620f0406c802b04b654527e5cfcb07923f12a8ac33d012226644d9835702fa22847e28fd711620e041e7551382fa544655e915b812a024432d5115805200640a95055852a14648ad905507024452a87c3f5011e024410281c6aa1b19ec14a950b8a321c6aa84c5e32a0f0d5ca82c8ab1219540e15f90a8a117023c04980911e9a422415d908aaa03172432e54ff8b7a47baa7ec6fd0d394f2606b93c8a9f7023c04890771fae06947a754f987e6023c00c8093005648f4a0882eea9ef1d0c17654f5852a0f4c38b94f3929622daa78c9390d3553961179478a15b0a540be90aca14b1bd483cc25521493f66047809301223d4483c81a51fb14ec60be8ab4a0fb025404993b09fbb023c0488f6d9eda3f727f7c3b7077228127b6d4e51fde068c7b64fdd9fba41f2a77c2dd066153b6047809120f63d540d28fdaa9d720b44bc4f618f9a3d82a74c02900321f343e58158a9cf1f843ff4fdd9fba06947ab54e5833e06847984f7583463dd2a71c31104320972a70d30f29bf4a940af54dd821e0844185824706621cfc9eb54db8616534aa6cc059016d535e10f82210f89535604582f51099534e108825ca9a3518c1fd80b4a99f1b0425754cd823e2122a65c08d0ae2) (q (ReplayFast.packedGroup 6 0x3ae2754c3f910113a9e75382711d51431613b8289218953ee20683e9087d53de80b8e6d04ee4012a76d50525e153a64dd89a1094e26baa73c26f04d243c2a2ec747047e51741b6546f80e201bca33c67f0dbd43f6038806b1dd209a487e516780e201ac774826f22cd5186037806d08260e92a2fd21b003a096a9dac83511b21354254800700ed4ec6394872b0db14e3615a82af068e4dbe1f683e0a69f07a4307816ea697111c26584a886470134191529f80a64a7a99dd22f097d4bae2c284bea51f1a1c39a50cba19a09bc86551938a9e455e2298528a2a3046c0d18180a22b1fa44075113a51a096a887c3ef101143ce3248182a1d3075c08f8164a1cf10bc21a83dea18711843e24e9f824e00741a1815092b30bf412b4891836a056a3a9c52127e90c8e080807c863f0234388820f063e0a74448888d12b2211c1918752863f0c8418f8e9f0ea542ae0db815aa147081c851508d87f6345e0e381cb024a4a424f3c5830e4a11842954399a5c24f0c3198f470cde279c33688850732171c3e586150be6482436587c49a0707f43384c399296247a519c16f075d28be3e887d30faa1e9c3d18817211a255445d8d0327860ff45178fdd081a342466b947302ee0f3a517d3c325c20c6c1fe8fdd082e10346898a33145e335c3b98769079a0f3c0748d17052a05dc0be820718722f841fd90a98152071a846d08d1a073f7468150a587d251f2846d3c325c21d3418d908d1fba105c6898a33145e1dcc3b480e91a2e081c38a851919da428e2d38670a11b4f0c20992e10e9a344c684876927ea345c845c5150e291a5645088ab104e25e434a87f6a0fb2ca457b813b16f141561f48808a08b1d7c81ec7e5101940ee2e390398fde1f12287c50f26de144a7f7c04f00fd3fb623685e91212243449c88ab0d3e0d663d583589fd719ec34d47a58f4a1e9ca844fdd8fd23f6e20988109fb3173c32b946b0c3d3f362e4866b0cb24fcca284fcb900e4baa7e4c1c7038a015405b4fc78d024e64a37872c9f8b19fc3554fab8a7a3e7647a893a9f371ab4355805f28c13df63f786149ed319eca3387149eaf0d140a383729ea71d3c33e871488f311e424480349ea3006c99d4f4380b202ea779d1931de6133c8cf4ad39d9244842679122942f25d450b87fd0fba285e50b80d90056096c3988a0712ea3d0c5198ad3144a2b8a7a1c817139528961db8255225928863788ad6942f285c3988a0712ea288456986f50dee2b8c4008a6a94431c1c50b89750e121bc456b880114c9285e3f28731140e25d43fe8a2115c61c0450b8ac89443205c4ba87fd0e621bf45668a178e8e53e24d3c67b0d3a2676a2f893c932b023c0498747047e0bba4c8d1591f6a0aec8b54731933e267439889952a1e26444ba8a172a1e4f24510817d242a02440478f43013a00a400c863f0c86054c512866b134e0254047802d00324e342ae4a878fba2042510d15b13651cc6a87899d0e6225d49e48a0313d62a1ca888a032a1e27ac06c8093005602440be8a2115be0a54855903d06fa096c8494a21940602540478019012600ac04893990e76278c566855f0e661f2c2cf8687101229bc56b83f10dd22884125823321212a1e9e480d9012a023c049802b01222a2c04e8a87052a2b7c8ad8abd02fa3d0c1318ab98d0e1da439a4a87811e024c04895131ea12a0e1fe8a7f8fca4a3a53ac3fd101d28b61f8836c944f08bc3504a258122023c7a194fb29da0df453f8fc4943b1f7c3fe4a1781b22826015825a93ab18fc90a49d18c76539a398c9952a1e1cc44e889d522b6289a4eac17d011e024c048881714663e0451682951ea202744ee8a248e634f244ba899513aa1cc24f3c5c70fce18624ead50f13aa54043e5950f1412543c4f388089413205ca80808f0122282455c817d142e0a5456d873b150e02741db8f54942f024c0488f6894131cdc3a08f7c93cf201c1f889e7102e023c0488a09142e277450e809d1ea63fbc7aa4a1da0fa2a0a50bc095011e006404980911572287456d817d076a4d2c7aa82bd2119282640b80930122282455c8a1d02fa0ed48554a0993ba28241da8f81142d28260478093012242ac7ce809d14e9279e40b809301220a547ab89e7076a42ac0be8a7513ba2ae24f3ca1d13ba2822398c9952a1e279c4ba93c922b61cc440b8093012227744f18ab915b605f414a8f688e63205c06d80d9012a023c0168093005602447cd8a87157202740be8f511e860a541318adb0ed21a1ca5687309f373e047becf9b1efa3f3414a8f569f37024c0488a75076e2a0c14a90aa9efb0364047802b0122027412d8f429493167c33a49e3812a024c9cc808f005a00644f149e792ea27524f1c73b149127663a6881293ab205c4f389dd22b627544ec8f7d13c63e0639b907c9efb025404982950a320edc8ab4f69876e42aa7abc08f012602741db8f9c9e873d547a1837d1e9d3d4e83e8fcc9e8b11bc53dc969149b242c2f04a3d8e7e20224e7cfed1fb60684797497592ea272c4e78a3d132927763a089dc949315842af859f0931290e3a38a3f8f92202251eca071477205c4e14a238c7a17ca509c69d141f24e44534a0787e6023c049832d29ed274e19a8356939f25d44e593c901b200ac4e78a2304b6543c4e98a0f222a28f451d8a0722b628fa503ca0714862022503c0190056) (ReplayFast.packedGroup 6 0x139c27085e500e2474406f80cf00e209bc1349179220e1e5ca77498b857e028a4c4c989102e262a89bd559236938ee038844f0bca01bc89b82771c7526d637987050dfe26ec4e089b520671cfc7e24e3b889e179403891ba8bcb113c26784d509b617948e2807100de44ec13791750f2a1b84ab991ca8bcb113c26784db089a0e0c2ba8e3b0c0e26bc0ef86210c7618cc4e389a91cf625cc48285e50b7616e40b08e798cc624bc4324e3b80da419a547c8171381113e1c1844d098e01b40138017089e2a3c24a85f11c76136c7e98607290626ba71dc06b098e009c00b84950be201b47328e7f0c0e520c31f870b15512a3e1c184c7151e38ea737c06d00d607540ef8e829c7711342278e6f098e45040378e3b234639e426d9033201a55f413793c5202d39e630381df0aea01bc03580611cf239ac73f85470d7a39dc4be91b7a72623628d1c06b00da45be732902589b63f4a71dc44f00d613542698e7e905320a42c84aa58c662a92227c07100d6113c71d9555204938ee1c184c7151d264e038806d0f7e1ee430f444f870611342638a8f00e24504abe88090cd603740678023002e3fcc71d94d11e6a113c4d283f5131a064c04e83ed132538ee03580711cea01b47e780f503be01bc80480dd00c214cc2a3855520463cd42b880391c763f841f493ed033a4e8271dc0f51c7539be737806b00e254ec7744e6f898e01ac1c1916f151e39ba8b7d543098e557c035838300e217c4aa28e6ea2d321948b3c92f0ccd39ee51787f69c77047ca9c43838cda39ec1c18e3b09b613648b3826f2301459e037914a9c770e0c038806f1c7644fc27791429c7739ec1c19167098e01c48b4901322de38ecaba9556a2d309bc1c15167870639ec0379167225209bc8b4516780e201bc26c916722450e0e038806b236e01c403591a31e12383c1c19575098e3c6c26695571dfd468e1c19575098e5594abe84c72aca4504404519989ae138c77c438380e201ac1c15027901210d43374e7b80e201ac8cc9027070739d41c18e7aa04f466481384db09b240d2813c44d295201c40368fcf2346409a8ccd19900e25584aba953eaac35584abad5770cdd5586038806b236f3ba477684d71de14666263807100d639048cc91b71dd23bb470584cb1dce555eabe8808a36f01c4a9f51a38c0226ba8ccc0712aea466426c84d5234546668cc84eb232d469e038806b23a655e2882d105236e13bc8dd510589ca555a78cc4cf09b613648e34e41887219ba4aec023002e0fdcab0444d889a441478c895d1c8213643379577234d5606119835d2aff283c3504e41898e133c26c8e412afe474a720d1411c8155fe26c84db099e131c404957d238d474e26c84db09aa47724aed10523a63c6216cc2d912b955f607080cf0aa654542d9557b863a09bc88d51d380e2474c27791d6aaf3490478d807100d649042688f16aaef008c00b8367037a0542abac07100d63ba477684d11dd53c668828f18aae71b044dd55719d4655be1f68192aadb3c342658f02aad7033c00b94d128c655a63a18808aa7b033c00b953caacf556c784556580e201acab28ef909c63c32ab2c06b0996135c78155638046005c0a8556187f60542aa5c769101d450601380170f961f2424c4f1980d601c47858f1909ae3c72882c44d098e01c40358027002e44147858f1d099a4502547c5f1151d45068a08f00951f552c2f891b894e301ac78b4a5394a629c42358a8ea20b441426784e700e2475a882d1050899556627691baa373009c00b84990e8a12528a0c5f12ab14416038806f0046005cab091b9233645042f8815706d209a48825561898e136cab085f1239155868e4955f804e005caac4ea98f921d14754555d9de21334773555b9dfe133478d5559893212543a2954aaaaf139c8ea51cfa39e13ac27691d4a39f473c27791d0aaab39d4276902a889b1134aaa444f80e23f847f981c3089e3cd2aaac0712051113622684db206d54e60d09538889f06844c6444d80d639f21c1c4d71cfd0dfe360830525964b242588013089e113496e838306fe554e3fb882712e155461fa8150aa9f133477e554d8cfe1ab2a8cd5191da9552e011801702ae054caa4c7cd1d511b8637087b90db9551e3a4923caa8b4064aa1c4db203554fea9f84ef2a8313648ce553fa332136c8d4518ba316139c267919ca317462c26d9190aa7b0704059553b80e201bc8918277233954e60438039014220f441c885f11c6094c0af5395834a4e52840d5392102068c7b85539834a067c7ad5515804e005c3a0873f092d53363f295149d37038401395349cd3112c28d4e5383ae5332728ce511cd239340d08e669ca3394472981a31d3539460d2819f1ca154de11986a0a72b02849ca813eaa6b1d0439b852aaa6701c40358ee909a63bc2a98c07100da01ac74c84d31d1d545e1f79516aa5f1cfc355552d8cf21a6aa95c3f3065a110aa94d4170141549e3a3923caa4b1f8c1df87fcaa4713542698f1ca81b111ca06511b80e201bc0358ecf21c209ec88d5373a6e60d52a90c99d28f1547e19a82310cf251e43ec91ecaa3b232c239551b8046005c0a983f902ad059612b886102c954661328ee4a8f70feca3d5517831a0712a8ac07100de1d7c370551389b641baa88d46f093144f6038806f09b609dc89e5509937651bc4da550384e2)))) (q (q (ReplayFast.packedGroup 6 0x93c95d81d103ba434421891888707077c303816085c727c41c18071089e0b8c8ce84ed0cd6465a4f8c38300e254fc227c2e3070601c421c89f1089e45dc2779178889f27c41c1807100de2a84277844e954301c4037826f227d2a762a39203151b514424a49f187060b8c33589f094e30afc04f49f1887201c403789f113ef450c137917893e313b489e498da26e138427391d085c70e0c171807100de432413b90d4889f09bc8a142e385c619c206ec0dd019e008c00b81b92ade02ca171c07100da0b8c0e881d520d10dfe42f811912de094441042e387060b6409b80cf002e27c422782e306fe53442d2898d01be033c0388017004a51ec1fc8331048629c21bfc071098e01bc4fb8e3706fd27de263826906fe01c400b8025282238c2227c2d9026e27dc0e5844f131927de1c182d901ea00ec43f883b00e2201c40289f728260adca9d93c506ca29c6abd911b04d243d21b2c017004a0d9412149f780e201bc7ca82771f7927c61c1898981ea07da227c07105b20e0c17181a5098e113cabe8fb909ce3ef2227c0711c322022171c19f033a037401182e3089e06540678017016a152c4c487b50cad2626263837e889f01c42638e2b06fd0b8e067819d002e02cc0cf80dd00e201bc01182e307da064c847826921390e0e038806b05b2131c0368e0d1dd23a3c08c844f07063abc0e8816110be22044f88f07131203bc07d8e5f1dc627dc9e2498980d601c40368e8f03a238340f98989034a0dfc72f49f180d601c40368e8f03a204640b0885f11023834067801701fa07cc4c4819d034a397c05a91f10165264e0d280ef01410e0e035807114e23c24335899307062aa43858f0c870701c40358a711e1219ac2638633070601ac0388e0d13e129c6038806d0c4226ee30e89ae889f01ac038844f1e0e26ec4ad8f0894a701040d1813e9417215443549f1a372282a4ddc06b00e2113c77489bb13e2264e31f8435132527c6038806b1dd238344e389f1141710d440449f1898e01c403589f11df2205ca8a89c093e311941c149bb80d601c42278f071dd20b6475780fd1312264c31f82d900d601c47748eaf089e3c1c07e89891c1a131c40489bb134a16244e095151d363be429a8f049377271c3a08a8e932701ac0388e0d098e0e0c8dc8808931301ac038806d1d1e074408c806f1d9e26240f9888110be4fdc2138ef4931301c403581a51cbe0374067807100d6008c00b819d033e55c4059495d834a4e82227c44f00d601c47868ee912ba271c3fc863f131216944e086ef0df654224c4c9a9098e01c40358027002e269424a84691df12576038806b1e1a1bcc38289bb299a2702227c06b00e201b42278e8e8bcb01040779394889f3c2c3008f08889b1efc2fc438380e201ac1c1895d1df10e0e5398f0309923c5a16cc5e5089e0e0c038806b05b2113477c8eaf0cd6257678384df1e191136035844d1d5a19ac5398f02889b01ac266844d0cd63aca226c4cd099229c218fd3a525360b5c91d42d98bca113c038806b05b2557477442d99c7a1794227844d00e201ac4c982d91df239d418f8f0c86ff27dc404431f80e201ac26384df1e0e0c7c72f89f710122574a9e431f80d601c426f8f0703aa131c0778045063e27c4404431f81be01c40358061004a0dfc3cb87370e861e4474d8ee3055e3c3c78282f71dba15e435d831e86ff038406f80cf00e201ac03080250b6614cc3a4873b0a920abc7828edd0ae20bf491382bb06623b8a16cc383089e179422681ef1c7a01c40378a8d0ce2262431f863305b227d435e860715422aa437087050f222a9216cc4c7070617944c9844f089a2a340f7867113ee0b640ea806d00d63a6473180ef06fd27de07080cf0aae55ac2d94989889e179403589891ce6133473f49899c7a1794227806b0046005c0ab8369131213341358ebc93131794226806d00d626243038e989313113c2f2806b1e06131c1c1844f0bca113471e82d914161914011801702ae0d840a981ef151a19c42ba81d501be03740128a530b4a1d2439d85570a92262415781c727ea4a441ef8a9d085a07bc035806113ee213ca6380ef1cb527de17b89f6953b15d40ea916694a7131c07080cf0b661cfc5294a8d889a0e0c22785e505b2264c4044a7389a6553a529c4c714a5264e0358023002e1f343e581571c0d0dfe0438383089e17942268607141615d471e862100d601847088e7f1e06132478b8809132618cc554837f1e3e1e4440b8aa4932701ac7818045098e008c00b864502ae054c4c98369033a1abc52980df019e01ac03085330b4a1d242a480a106623c4c41c8ee505ee532a505c06b0f8e18ec31f8f03151a11b42348a9d269a29ca4fbc2fd1db127d6036806b1d1a133474c42d980da01ac4fa82d91d3127d603584cd1ce627c61b383f52ac50b6630380df00d600944f8836513ee39fc73195632a360b644ae83ef0c663b9415689f505763b7a4fbc365002e0094171824293e3181c403806b1cfe3c0c76186b306ce546c4ae863313e2282c1198a9c93e327d44c986330d6227c423689f69c7b1794227807100de01ac71dcecf1d9a133476a45e580e201bc2f28e3b09ce450c71d84e70bca01c48d18e45203238f440491b52ac60dac87e51b5802e00941fd83f9048643f2722c0710046005c722902b10120d9caa851a39c76) (q (ReplayFast.packedGroup 6 0x1ce4540873d15a23b8c2c4846b0a8223c449b8a849dc7205c5364ad18df61be45364a858d4208cc7a54a81902e2b2a52fc81715b928e631e866c942b08143384719811a022c38c8ee293db084412d471993de0234043895311ea15042c485870a86119440b895510f61c6404489ed142a29b4565846f153218f42fd8675026e08140d689e8942b0234043895311ea15042c485870a8619b4321863f14be11bc52b49ed8e8e27b450087838c8649da38cc08d010e022c3c1871912aa254c44e88f51e020b123c1c087011628543c182c4942b0234043889b11ea1e042a049ef81120234043808b15a21ce43a3873f0e8a2a0454289ef142a1c647a9871b0e9a080c3d587e5101e1e0c162889311620f4c51c4a15810e022c4aa889d14292b465688087011629e43a487410e7627e45638ac3142a02340458893127e3b8a568c08701163d7c7ba8ad10e821cec56c89ff286e08cca2a895495a33dd4043808b150a27bc39b823315020b1c56894369eeb1d0c3a48a849ebf3d7c7be873d0e923dd45404f5f810e022c11982c7112e224c452893f286e3d7c3d5867906aa080c40b83b1143a3ee27afc08b010e08cc1638f5f112d3ee656e873b15113df64f7873b13fa3dd6a1b867b129e3d7e49b8f0e9e97205c5004f0f846253f251cc40d14713c26102866e9e031e342a04ef5811a022c3c187189ddf3df44424eed8c7a167c3364ee38e323d4c3a6903d04053af61f583de9d5b1baca724eab8616098274dc02f00360922422c84500060044a054e978716097a74ac21104bd3a4e34087390d593a36a56872e9d171f0c1d54e8986820fac1f044ad888e12b2742c10701713a0e2c183150e521dda4acc20f12b13a0602d81589ce746848d6871122b139be2378a769cbb2bc4576862915fd093e1278f752105393e5ce8b7108de2dfa722c113021e19ca71ec6fb0dde1c146fb4e3789aa2632718c7070de2362270cce19248138ae1f282cb2499256e70c8f1712b63c6a712cc9f1abe04ec5f94e19a3a6473a708c7090e0e360a6d3cdc708de369a707c6e50df61be46c44e0d9b0652c46be4e0b8a0e0c8a704c10128112aa602792169543084c1234a8f8b921962538c7c5263627d63458034936b11449c549af889214d428d49a987d20f924d2c21924b525be1fb945c89e70fecab4444f8dc21b641d187eb02e90d96108826285d30a9c17442e38616097216cc2f901fe1e2c90740e180b202ca06ec08100fe035400f84bc80c301b417180e100c2037426c84db20e10376036806b1d2a135c74c4075834a29c2030c0e100c20b8c16c84c7089e037426784db06ca201c03a436586ca01b4404957d20cd0d9603691411c4901d626d866b00da01d41b281d520e50d96036904680eb136c335806d208e136c26784c700da0d94833806d00ea3d2a1b2c0f5100a00ec036806f034a4c4415b93c506ca13cc137827b209113ce038806d20ad0376227866b00da01ac07082e305b2131c7048e831d2e39bc279880901ba25bc72740dd8aea01b403580cf002e01d4a6880dd1d1a14cc2a58e81088e3a4408d819f0c92146c956818092df01b403580e1089e382417184f3101219ac74b8e6f1d060b6402080ef034a25bc15b931092df01ac070806d00de3a1c704806112de3a1413293c51d1125be1b2806089e7131cabe89f4889f01b403580e1089e54c4749444f85c6038403684d52a25038617184f3099e135426d8aa1238a038433582d909e60b8c26d84cf1542046426390d301ea25bc22748e1836602d2279caa101c20b8c03584f3138e18ec4d786071e02133478e44f39542038417182d9026e131c038806f0fe213cca7486450bf21eec3df86e30ebe2a3a279caa1136a038431082d902320b8c09b8f4713522aa44b9890509e613242b48aa50bfa01ac78081df1cf20e0a279c0e10c422a844da8aa912ee238416c81371e8e26a403084f308d2269440b89c10b4a4f0c703c42f0ce12aa63fb87d52786104c4cd4aa58b721782550c0e100c20b8c2638027002e2a843fc863b0c7e5444a744aa1954a131c8a08061138e2aa48dc8817138216945504aa985c60b6409b84c71e8e53a4a668a8e954b038417184c7004e005c24b948329d21f94a374aa1a78a1e824aec04112b90b461ea82d093e3074407d8848937703bc988444f83a20464227885f110207cc0d28fba92df074407a807510b6113e1c191c880eb450403a437f810e02347cb4251899e4712127c1a5033e3d7a070c2e301c252a44d7860705c6136c26c91e081c30384171860300e201b44dd40e180d60b8caad82e3098e01848d3806b1c1e55f4813406180d6018407095331dd50386035806105c65574128853305b201ac03084c71c1601d472e804100da3a2c08c824f1d5603840e889930bfa20f442f8160849f0184171806b0cd63bb4a54824e84a30b6409b84c7004e005c24a8f4701c1093e77785ff135d0386035806d00c23a2c17189af0c0e3bba03ad57d019e005c2aa94d11011018603a82e309b613548d280712316131c17184db01c2033c038806f004e005ca9f912d04de45ac03091a10a8e16cca4187950dc253a2030c2e309b60b64037912d04de45ac036905f023201c4a9f803b00c202342b7844b049e217433590d112de07441bf82532595093e036905f00de44b4030881f04a2) (ReplayFast.packedGroup 6 0xec493c54558c8649aaa26c057017550ce19a83b506a9430e22f90c2a8530fa49c0541f813a150aa0ac5ab0f31504e32c87b5101150462c180e8a8130d1c20383e0a7ff1eec32c4fc79f8e0aba9fcc05701694f0649d893d1156242c9d2835aa76b15ec33653a58f5a179a9d0c107016941262069048a72b1ef44cb53938af614aa839c13b20e54e3e20e87e910214db62379250a6d711642c0852aa69f142402985108e331c64408531187e6513248cc91928413bbe777861ca55b1f9c3e2527f8fbe1b8a92fc5310af6158a56cc095006a054456c525b8df21bec6c649df891a277a924c3f3270149064a789371fd548ee9f9866ea44f49cc1e951f5821a01f28f0c031003e055a8e9c01f0491168e2d180e8a39f06140e351b988c214c28dac41d2229469e3d8880ca34749fc9c8518b921624ea8bcc46108a61aaa8b3c17d2841457e2418fc4a28307a40958194a27b0894358513792e6228c48283570f5a178a7dcc40d1f71441633f9104a23719ec78751058fbe1b6287ec94f114a0d7270cc5d30f89256e70c895aa1ef16e4a1092710bc143d62e981692865246648c9458a1e71ec440450eb83c610fa865c02501be0ad2864c32b05e13f1e1848fc6a18b50f493f92e8a11f129c36150899292253c38d508388da494a839c8ab13a541a64a4894ea0af078c074504990121ec4408503b91760f4a7e3c3150f353eee10c831105693ee640988110fca3a0a7dbc3c308793e9606980d1056a00bc0c94fa18b6e50a44a74f9f8dca54827c6c073299101d607d807492bb03bc4ae4f8581f24ed27bec10901013dee86290ca944b1bd45124f7581ea07ca7b1c56b0ccd3d7e0ef94149c6f15dc9ff484185ea2102529c5871c6d0ba639e82e89317046c52940438086262a7aec27329cd29ce26d8a729e333c648824f5b900e3f1a7a5c1db21e53d263e5903a9e0315dca674ee38dce52ca75ec0f3271d3a5e18694c095a30104a094aa78e824daa551c0f327810a6e17f829a930703f44c149818ade26024bfc1e112fd25f6034897c92f700e44bd4a6984363a5a4d7c567135d264e020899293fb07940b743998fce0e624fcc12b269d27be372947893c30c64a4e49d7820e53424dfc12b27f126de083936c932f0fa4924499586823af247bc73915450b4618982d08c6b0fdc4ca437f8e4e497a0d5c31123e9069e0d58737034e1ce4563899713de021c046808b0e7a27fc11982c713ae226a0d5c1a7132e02240468087011623dc4fe81ab1f463d7431a89bf134a27fc1bf89b7116e273452583dd1f6e20443f487e71462521c1c08f48937f021c045808d1f4627bc3a382d5158e3e1ca1b895311ea150c34c8fbe8c6b27f40d586348dbb2b441574635810e02343a1873f132e18d41228f868c6b1cfc3a189f8835727f44cb81a713de14cc044808d010e022c4f086dd13fe26dc43b88b7123e273452581ab13ca26fc52f8ab7248a14b4297865328423e842bd845308be16f454b8fa51f3e17cc55384c90c6a29a20d5c089010e06ac0d6813b03de04dc54b8ec10af619c2760c52d0a56172456cc4530bf1299e4e68a40937f022404389a514c6039c2c18581055e0ac401982210a5e063432c8f4f1ec63d6c3dd89be94c714b4295803308be298c15946dd8dba27f4043808b132e069c4f0873f048a27e47bd46dd932e069c4f088f713de14cc04680870116269436e85870f2215ec2a0852b11da116453346dd932e069c4f089fd0dba2b4618a83090f3d1b764d2873f13de14cc04382af0066084c110852b0b0616044fc86dc950b203440987bb07ba196236ecf851f1a3de436086dd0405299e370893f040619f438d49fd932e069c4fe8a6711ee2a144f7853301120234a6c80b9016e015456889ff136e22dc48f89cd14962a5455b8653284216d42fc8a9695a327bc39f8533016e015c046808b15a227e48754ad18a6602dc02b804d003a2694157830913f2023487b8ec104de438a54ac18d0cb52a164f78803011a021c04587470e864c5416b8ac721d650dc4a988f50a861a648af49fd932e069c4fe8a67820e040c33849fd93de14cc044808b13c202e405b801d003e015c297852b01ce15ec1578a5f13fa27fc52589b7066e22dc1e94a5f900e063432c87c307c927f6044808b0e7e27e484481b30ce127e6118822d13f1278647b89ef011a021c3a38743158e50dc4a989d791ea150c2a0846f08d6161c54b8a3914d123de4f7808d010e022c56c88f70e7e2b0c11982c7113623d42a1854108de11ac2c38a951472299a4e6c089011650f24dfc6c10dc6080a4dbc0870116226411682c691ef2b643a189fc8e331ef41ef41a7932e1c644f78089011a021c4db866d0cde161c0f7811103fe08142a088f710f626fc4eb81a7035627820d3c08d010e27bc2c3854111ee227443d85330112022c39e87390172297c09b81a713b62734540c233058d297e044808d010e17d42fd945123d2480c7ae49bf8a66265c2ed8155137e1cf405c8a5f0276263a52fc08d010e022c79587231e6d26fe4f092f7283d26de38c8a5f13ae2a044db8739137d2a0631089ef011a021c237854311e224dc48385e10f523c3a4ebc9ef01120234043808b152a1cf439c89f3152208cc163889b10f223d42a085870ce207bc10281ab13ad297e38c89ef011a021c31e863f14be))) (q (ReplayFast.packedGroup 6 0x2a484656518bae1962b27c27105123b22b26c5bd0ca5592e445887ca75310249d456498e7a48f2b23c3fb01520cac176564596ee18945c156438baa14aab20c309066158fe3ee83c10ffd58e66608627194558c65be86251711333e6678b80ab272c2c3148b06aadf18a45ba4fb7961618945864ccf96c6188c5c6434fa872265206fd57f06a902ae05587cb07de2024b1c80df2ade1d2a06fc0df0c660d3c66740df8f960fbc40482050cea154c2f987c3081a037a667c63f1f6d277e480858e85531b9c37c8cce830b1e1441440df87de564c0c283df2c620aa418a880f0f7617cc4ef847b01bd58c6b18818f0cd958f622884c0ac7719ec38a563981560fbc1a0814d06e608140e58057048e084c20683deac6f1ba470156358b561442b19c5530cd93ede1f78205081a3edab16c9730fed55be10283ef2ade1edc3de962d101158be2dc85b71ba555bea87820507de1034b1783df087e1ec4194956f2c630094157562f840a0fbc2069623087d142631c8508aa3711bca8d562d881a10fc3c9880e815702ac3de9434ac571d3c84756298c7219b2055d5a5015549061479240ac4f1f8ca2a56258fbe51521bfc46d0df629320c4c643149102ae0c280ab03120fbcac98205081a10fc1ef8309055e007401280330bb227bca6281cb06fe1ec4404874b2c474eac50a49ef831e28521f0d1ed13dd06161f78421030a0f82a8dc46d1ab1289e2368703144d2a562378a9486ff10341bf87cd02ad2a562368d4e8a7f14fc4064a5f8b72546a20fc5b90b7a36d21bfc37f101d063e2d3859701d102ae1f79593031a0f84aa2818f152a504c20f802514be02ac2d180e8ac4330e48f7561f87722ca2940c213250158763d69564aadf0fbc2069267101e0614ab75605ac0a0d52b0dd263088526764ce869cac331fac3e289f58d1227d234ac7d50d295546aa88034ac2f11ec2fc561580be125cb09c033048d142625c8508aadf1d94ab756118dce47b4a3c560f911e1632920d2412be51a5619a83b5104e29ec34a897106aa1a643fb5373866a0ed49b955f7926a241470d95f70bc55836a8285e6aadf1d9c931956f01d1582e237846d1aad582693b893b2c0f18844858aa4ac0b283c53b5603a88214f2b00c465149957fe065892b0cc506261f7802f031157f62368a7aabf70cd43ed894891cf05dc0e24821904215cc473851aabf31f8c1de87fcabef04dc1128372abeb1d049c055f38cf61c5aaf8c233134d57be08481caabdb19f43ec874f2bd7095436245a38a42196a25ac4b50c3916562ca85a2abd330e438a42eb80e20baaaf3c0330bb1142e968850aabcb1ba4a3c55e38a3214f2af0c233298d577e98d849698e319e463855dda7c21312aedc46f154a462e8c586a0abb311bc526478f86421e3aaebc5890a7957560e281c72ba701540ab5571806655c2ae8c3192225573e355805f048557363eb95cb8b6e29eaae4c5d123f9571e0978170ab8b0f0493c55c38ba24ab2ae0c51508ca156aadfd26f02ee566aaded26911a956ee0a4824106e553be19a822d29dd56e638a95b78e9a5272244c4890d5d56d610886dea4cf103493355b388d2494aad8c74d101956be3b2859b0f3156b61099578ab5719fc35755a98e7e5532ad3c73f0d6556963f39434ab47563c32955a18a7a567e4798908ab3b07140e48103016d566e2dc91eeab3300740198494ab2f1bd43858d6099ef1f543e88cf6ab2b0c84160520b910a482a4d0c6f51941018603089a0aae300bc2ec9570a8130d341ef40df81be5022ac9c09100565512ac8c5832939563e0bb9394ab1b1f543e98c8281bf037c157558b83ce0712ac4c7070dea333aaa7c09101260f8aa04c3ef069a00d40c4c1892a890d3e1f7940903120fbca04954f030a05ba1a6c34d069e00d2ac3c091011e0722933c3e307c2024c3de9266ab0b039c06a8330a72b4e54a1a5583881a10f2abecb890a322d9aabdc3fd1021497e92f8560aaf30c241575267881a499c1f18315101d553e1a3841d0fd2553c1d7437f87be0dfc3e25577827e4a8c0f955758f9228f2ab9c4530a5555c63e4834d0d0a1f12ab7c201087d55ae39f93809467101c1a38a32aacb08b41aa55638dbe1b6cab0c5850979457e3a2915eaabf1f243a2910e94e31f9453854d188a614ba382d4d10df21c146bf54d19bf21bfc6c54fb987d23ee4a68499d8f4e2672aaec0550165556e3a183d0aab315ec8bc852aaaaf0c2c3cd55558062007c0a855518fda1a2e34587c4aa9f26941ef554587ca0f8418982aeaa871f2c3a09054aa7f11942fc553992aa254c43d88f52a7154f62d58a38aa771fac3e25539813a150c0d68465026e17e2a99c34708320f7aa98c05f00b617e2a8dc5bd18a954561a383e6949b3fac526893aaa2711bc9e055118b7254262db8dd4aa0f1d0c3cc50f788de43daa7ec7bd0ff953be1d98354a9cf15eca7354e988de511aa73c5a50a592a1608180b294c7181c79e4a5f94be298c2c18a84a9cb05b430f54d1881a1c62a67d5070bd14f0609d93c114ed063e0c78421267e1962a66c62124ed532e31094a8a9930cd43ec882693f71acc356848f13f5531e19a8354a983283c1ae54b38fda0eaaa09c3ef031a504aa58c7f50d3952b62d28670a953169433645a18b421e62a4ec7dd10191a7e2a18f9d0d3d51be3a68798a8bb) (q (ReplayFast.packedGroup 6 0xaba736c1ef0cde18cc8c292bd2f0617c426389b5034a39c47368e752056405e14490129cdb03bc04390171cfa39b42ba82f92f39405e03481d301de021c26d9037202e15d417c92aa9ce339c480e84db203d5e7603481d325555e6e25184a5170d5e660d081a52f2f399c7f2cfe109b63f92bcac4332f2320242a99790af0707bcbc197938be219babc8d3ab022616cabc3c4f513695e1601c8076af074af43e597850bea18f431f9783247a5e1c2d2978faf1a2d8abc1d2bd2f0a17d431e85532f065e1c3a1978d902e2d82bc5c7d50fa63372bc4c0d101ca16cabc3cb53013a2c1abc2c1ef0bd619babc1c1ef16c65e0631f866eaae715ecab9577f813a2c62bbec1932eeb006cbba577b8062006c39d8739092d5de619e83ceaeef235c4ca90a5078546160f78053230a043433a863d00fd5dd60188496aee300cc0189770aee72bfc40b8afcaee30d4498d576f83a2216c0af518583de5dba859d0b3213d44c6898912307024612898c37d06f644c2bb7c053240a01f4282867491a3234442153e9821a4fa2bb6c0510492090cbb5c7470d555da65fa86fb18215d9e07e81f2aecb0864188825aad4f04acb5357638b0211642625761848a4cd419f83bb07e2016c1b757258e725c923abc5790ead4d463a19350a7130e1cba8806527115d7e0918170aebb0c64130575b83da05ca9dad3b50cad5d661f493a9132a235c21d499d8276274a3d1c7a313390d9618c8364a66f017c99b824aaeaf159c2c7575580be092aba9c3eb06e55d461c2838703ba0582ba7c7c30f7a18627dbcfb716315a5e3e69696ae9b198c0c08869124d5d2e39d9380ae931a1c36d574387e25d0aba3c3e907c610fc0f196e2ae8b0eec943574387764f42ba0c05f1f4d5cfe3249096ae7b1b0435d919ca57f078c0488111257d5cee0f18192904711240258822ae734a3412f56c98076046c0cf80f52bbb0604b64807694d329a426295dd00660e5412f573783be1804b4957358aea4d2ab99c5690c064d2ab98c56f089612a2b97c11b039e06029dfc4e50a724efa110c2b1055a0884396572d83aa3dd2429c03b10a55cae2158808a6ff077c9bf5729888e132cb93c5df08e55c96340872eae471d6c3cd57218eb61cbab8fc2550d91237e48288dea30f0e048c3571d84625812b8dc2311f3d5c663a38fc4ae2f20d403b57158d0e512ab89c7290a554c0e07a9302ae231fa41e1570fa2465c36303912aae170ccc41357098e860cb43cd57078f961f142f68372a88b0fb4a2257058e8e539e22686b0a8971cf4a2550438a5a1d04a739042ae070c54a6b938cae031b54b314075808201d27c2c5691f090c7e401831e9f5f1cdc7d755bb87f256ea567c745159d0ba61f682e8808703c40214ad181de2b4224ec74709395a7e1f5969eadff048c4fe52bb80ca4aea202c1d308095bf60e89692a817138401f807692cf3e1426a923312ce004c002940a9ca7022472956fb86560c9c07456f980ba493c0a956f78fba203418d8a86adeb16c4b6d56f3809e01f2b78c7e50eea203ab77c79510255bb6a038812add704ec97856e987ee2022b73c05d09295b961a2836eadc70444972528ba516499497856e182620652b6fc2072db521c63b28870adbb2044b6dc417082a03a2b6cc415101e0c3c7e5558387d2560a864c0a921915b5e39781ab0dc55abeb578330adab023c04a8560ada7024404a865caacf3c64ab356d18f761ef409a56cf820202dab66c68308fe1aaab65c7c10f720ea2b64c86910615b1e36987c4ad8b0fd4b61c20503955b062dc85e6ad7f1fb436f565d89225972b5ec1e325215aee0e581c7024a527ab5cc05d02ad5ade34296a2ad6b174423156b3a2163c6c134914aacf30904b3c5697867e52428a9c295058143e645589790fed43b623f85cb0bf13ebe3ac872e9c331fac70c4fa7812a5a5a7c4cf8922a63ebc15e90f89f133e2415c82bf1f4d3e267c482bb21d9594629586831f35062e0c59650ad630c2415856af86120c3c39756ad86120ab2b55c29507995aa6029807ead4f07a40b756a586e60d1494856a38e7e1ab275ec0451d795a8610982b2ab9f1f0410a95cead3f0d041b7569d83d64a42b4dc295218950660179418ad33017c355569788a600d2b4ac7c10d595a4e08c8160ad230cb41785173a2723bfc1379172ad1f0f0ca95568d86260ad2b45c71105395a2622f8528ad0f0eac1d381ed02dd57263e490390f9259acae4567987f259e2b42c31704b95a0e3038e52a0730cfc81c43ad875a0e92b40d3d525d61e7ab3fc5d70cae1964295818b245d542620f95091b7959f60c38658acf347f4b309678acf71fb41a487c4acf3050c1b75677807601dab3ac93f0e2d3d7622896609dc33b8475d8f5d21bd59ce116828cace308b4974566f8756548e09787c4a3bf475ca9191deacdb134c2768ee8acd71fbc70c56698d5a1f041b6475d8e661d741565667828600d2b30c343068a00d2b2ec3f908fe59821a4c3492ccd4cf602c933c9dc359747705667869600d28b6d16d1dee09bc89a56659d32181c786566386320972b30c14d2cbf3d5c1b983430069597613d82651d91596e778916b04de44b2770d1191eba3b82b2cc3510f8921160348844a96b52d4145828704ea3b1ab2bc12702521f12b2ac73d1011593eb27911904ee3b82b29c1fd01d2) (ReplayFast.packedGroup 6 0x4e02beec5bd0a3257ec4a78714afb70fd4aba57d987e23d5a226c48b089a2b3a345c7e50d15432e17782f12196235abebc5210cad0cee049809527310ba615383ed05d20bbc08280b484731a1411c8ace82730cec09c8356855748c4b4f805b05555f263e487cd2f915f562378fea859b0b3496757d382124ccabe8ca070e615f3e08c81df02c15f361089700aa530674a9457cb8a8a3e7435057c985b609124a3c7ab06a920b64168946af8f234c487461b840a0712036c06d0c354ca69949730adc7152c083857b0b65186e9e192e10cda19bc18d861b2dc55f1633c91eda3da1a6abe1d3c325c25f06336866f2f7f105420b96e2af7b205c59757bb9aca205c6b357b991a62322bdbc56924225cc2bdac55520c554a607997310a6e54a2bd9c0f92815186e3d887b503ca1862036c7b10f6a01b4038861a8b5f16bc3d057b18ec65b8ab94c0492e515ebe19b97ad852a0f4abd5c73d0d0e1cba155c2a70556091aaf5c7d92bd55ea63ad949cace75d74755879aa31344b482f838123114bce9799672af4f0f0c51257a583c64e52bd1c7cb23f55e8611883b3066a269abcfc31722255e76206843a872f4a341cb579b83561b6abccc7690db14e1600e9384872f0c5c1cb825aaf2f015405d57958ed24f92bc9c747047e5532bc8c48b0be55e0e3b4949caef71f943b486daaedf173cb4456cf89e2237c55256b184aa0cf41c2562b8dde58aaabbc7c9263a15643a394d8aa3355dca8c8ec2aaef55dc137826921f555de872827b223953ae24d863d092d52ee03180f705ea032aa24c807038d0096019802b004a00741f79408a73f1be460652bd8f962022955c11903a255da944c04d2d9d461602b9462a0ff3d1c319907b80ba17ca4d8c5bd13613ebe3438fae9eab41fc7aa81a320f545be092913182521962878c759281d421604983152dc541fe0d28f549e9f06940cf8f4ea06f0c5c12d5029862a0ad213cc57d098509b613c902904da45ac132912ca05340a413e826b223140a6878827121bd09e613c8287050209d486e427984da099c13c911ca04752d4770426da1f6439413690fe9feb19b4088866e9edf18fc9354f599eb2068c0cf8f6e9eb33d640d2907e9faf3f5c79a4f6b9ed63ca27f4d38b1fc7007c03e4fe19e763f8c0d08ff49faf3fcc0d08fe09ed73f5c0d08fe89eab3dac0cf8f54a03b408c80e5025834a068c8424ccd845a08bc6664c37a04a321c1168c36a04b08c41178c18a0471bd438087071be9407680e8dfd0de237da80ec6eb0dfa380a80cc7031bf907e607781a513264e7c0fc4a09941203a280bc26f1f31404e01e80769fcb07bc3374fd384c209741ca928c9fa300b424b4fcf902e2ef2785c11f02c139c6b2b81509ccf047c0c0411d83de5e4c08e44a3a9ae0ab20fac1eb07ba4fb20a0c6470cc9048678586491e0904760778121012e5b140fa80410bb6128c0f78f4715e607e457f888110fe215441d813f0282027c08e866f0c7a094c57644a383de5e02129c6270fa61c2c1dc87f7251255920fac1ef0ce2048404b96c503de07d4337863d15d907d60f780ef230a025cb628f470242128cb53866f0c7e399c12981f51ce221f47328e7d124a15d430386669ce3399c57984db2d4e131c4da8e6da04a3f4a733d6a7098e26d47e78af315fe1c2c81244a39e8e131c4da80ef230a048425181cf03ea21f44928e6d151e40a490190230ae2399a736c0ef024246147a384a3039e07d443f88691ce245bc08f81810c8e480c7364e7181de04848c28f470946073c0fa887f10d22a3c9018e6d0302045c7ee81709cdb39b426d8e7d0c9239da736d0370c9240c2733c6490cc9128e26389b52f2d04860f7866f1cce4af4bc184c7203a3d1c4da91851cda06840d287cb0c4218fc7f281a52d4e0484129c1d503a23f42090d6a7098e26d40d2812104a63f442ba8fce84a7131c2b28e71136a06941298b8d0e1640dc2ba902a84a7128c80b902482435a9c26389b50242094c81284db051240642169012a04b40dc303902a82435a9c26389b507fa0484129d0251f9d048603180ef010e07dc5c6888110fa217c471816102c61c2c12981210faa0edc3fb94eb0709399e95e9783098e40747a389b501de4614736819d0342069473a8e672d4e07ac73281d11cfa15d430381f7110221f442f892502c2198c08b86470329407e27784d920d540760f797929ce310a4bc84e6d83de5e4c95e9783098e06940d091851e8e26d4bcb81ef0cde07bc07791851e8e4af4bc184c7136a0694736843d07d20fcc4038441033a021c2f5901d203e44c40c9819901c6073432b81f70a8e114cab9887d2f12125c3ca801d1ce21cbc343825d25564064034979b11c5406673a9019051640aa898c113098e006c01884970b4a151c9f680e30661407e0ce92bd2f06131c0f78e6d088210f440383f307d217ac80e80ef230a3d1cb5389b5034a0fc4043848b203e195c9f6819901c60734bc4802f022e07dc43e8e71283256a412e913100d25e6c47192ab86060bfc80151319f9e44c4bb7501f822615ecab985b30d021e54397501d861252ecb5882ad003a00bc01981990cae148ca2484969cdb46140ce9783098e4af40f787cb0cde18cc2f585f1136a5e647368433278a5e542a980e701ca15ec32b93ed032a00bc00d80312ef604c424b83df0e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x8479f4e379e46076c79e48db89f201f244fd4e31e550c9613d8f2685b315a403484d305120a1c138827d1c9a3cbc7948f2726624adc7928f3103a60c94a45801105b10c9644f827d1e4e0a2472682871e5e4cc479282711e524adc79881d30f0a03fc17d8325056e15a403488db259224b49658e3701161c3c4d28f2a913f134c3c280ff0ad24ef444f5095822e4d1a849cf3f210f09ac9238f26a1031b04223857709612afe55f92eea0eb0b6c99e40a987f602a40e5504186da4a1c7aac05b02a5273e7aa89cea05b0a2413d910aa02f183430487c49d970fb4765416b82d618663f78618a01b2c2c572813b160119362de864ca00b401481685391e71401629d85351e6d400e223948a9ff71614b8086d5006613126d3cda71bed3f9e0e8860302c53f862b484d10b253f5e00f84be9fab017c24d4faf80aa05627cbc5351f221c447cac8fb11ca14727c8c5352ead0926047824905dd3e3e07c84eb0b263dee98b80769ecf223c2c74f658a964daa769c7592e913b3e00984a89d9b3aec87f912d04d23bc275dcecd04ee09ac75d4ecda1be0a0c7644eb59d9a43941458eb49d9b09fc1408ed49d9748fc0f583de9cb75a2429497e30f89395e7658ecd1cb609c472b4ecd84ee0a247c84ecb9f62405c7314ec7a96a593cb2d4ea79ef63a9c7594ec5ab9e091274ed3e902f505d6a7b81751cfe09bc80649bd8262064a0bac17504e239aa0bdd5191d3a05ec4de4eb9821a5bca74ed51904fa0a0c1358ec69d0f13542648f029cb3042c0414ae38216020256fcf9b09252b5e2e3953a959b19ec560c7d526e52ab60a683f92b0d2a2e2db86250bc5270e3a289c294a31cfc7b0424f849e3f8251ac63d2859270e24596d4804300844e14a098c7a50ba124c019005609224dcc63d0be9008650480210e0226e2504c7c90e7e281c82a8fdd0e6127ae12195a89387008438389c2924f0eec20983a88c9b1464af4864c8b431d042d0417584ee0a248024121857a0aec7fd40218242036c0168021295612f4b1284c48043249c8228fdd004103663a491fa8043249c01087691581008609080db01b2035c01080cd005a00a456f8acd097a2ab40ba950f13d6456c55e8a3507fa3a8c504873115162b8a51ad50f13d616f451a8ad7081a2944398817d2ef22a2c72ad2730ca52a2e767851915152b8e51a8095012229444ba817d2166410256bc0db01b2035c01080cd01223a8c5048a5112ea05f4858827521312a2e3a48a8a959b2b8c493812109721c2453749278242036c01684c5003200ac014933b124e2b162d5962895830254049928e956b1ef43e086d894cb454c14a96751125151604e8544931b0fcc1f4873082f3136c4c6412182f20482501c08f0126280c1764a2b958a3f52510cf6520ea068c7f34a03811e0064049802b0e8e09241734179aa4a05e44ba8a1d142d05ee13b828905064372090d50f024229440bcc40d1d4504860bd8adf02420a2c141828904ee036401581791fba096a34cd67126ae454a0bdc09306762b3437586fd15ae3ebc5714179878a27ac090869902f6280c510817912e928860478029012602448498f8f21b6068c91490029407025404780290122438c7cb909f034648a4805417b811e00a40488f95213a43840d19229201105e614a8a030242023c26d8a6f02f23e447bc82dd1d9d05e6225856f0e220a6414a829700c6021404880ed007205e48539095210e05ec051883d10665e120bdc70f012a0244299853721364284a8086a72d7e501a0bcc17902f64aba34cc063012a023c0428093012244947c9909722464444076803902f205ec2b7844b052e0a6495743bd83463d9a090c1212a4a272a090c1210d320ef40908a2101b2033400c809300560244198873f1db2285c2148eb707ca090cb4a4a21942e103495a492794422b8a45ed0811fad0ef61de88bd081a285a45ec1210d330364015825b0fca519a334ca2b0cd2395415c8e5a8cd30aec15e8eb8877b048404780931d461cc43a383f305d90a6e79386991e65048655a89271cb2048453297e90d7a0ddc06c808f0032024c015809124f20ef412e82491d6a3b1474e8e57041a0af43348ecb080222f414d4669872219a47434a658fd22b0456b870328aa29924ded5031d69249e72c8121124e1af44de492781b200ac131892727923a1a493c0d90056098c334ced301223a740eb80951da2112c2b7802d0032181c32486691252249c96488e50952146c26384cd0a66125c7664ed79d8a1c4476b5327a59212aa76cd7d11d47024c04883e29cb3396453f8ed91d454ad6049809126893b66049809124f20efc4ba83e387d20f8a751cea31599396672c9279159a3a8c38197e714dd3ade049809107d6513a72cce59077e10344ba497d92fa4c9c7a54e59959a39643af8ea38dfa2b8a72cc0d900564ad43704a2b9cb23adc15f8ed893531f943439798824328ac4d480911d4602540904ecf812a023c8ad8abd0a322a2c2cf855e93531f7c3fe95250fbe0364049802b0122096c36f87c1135225d2515c9bd2fd21bac93c80d9003200ac12e8ecf04d6095475f8a2b077a0922bf4c6eb1599540601680191516126c28c950115795f9e01680190b56277428894eb0a19048632d8121157927ee3a289faafcb51ac9ea855eafc700cc0188350afc31d1435557df8e86) (q (ReplayFast.packedGroup 6 0x1b342c28f411e7a0c047a58f2b07ba3c8a366c2f3004600a403c94b501d109661798023005201e412c8f3912da15f4796950301d1096606283d5000e0e747908377022e0e3c0af9233106a5a7c28a802f04b25c047a0425982c6006c017874d060223dc79582a72ffe092c12c43d5800e0bcc17bc02f04b5058e00382f3005e096c00381631e820c047958fbb060e10747984163800e0bcc08b802f05ee15fc2c285831e723cd479e8f3707aa098c1bb83e702c63c84303937f246a5cc20b1c02f000e0bcc1ea82631c2604ac09783a3073a3cc4b81816287cf135484e8e4c85fb0d2c095839d05f90f563b982f7800e0bcc0118029005e01e407482f7056a3cac17a82ff1e5a3cc4a278e4d2ae63cfc79390b1252d0bde01482f30046001c018801b005e384c1a682f704ba0c1636696c685ef00c41e2800705e6045c017812f0bae04cc79085311e463cdc17b86b50daa3cd44be8f3c85fb4dbc4d283e685ef098c20e938d2a29001e17980310036008c01480791e520c0c17b82fd1e623cb47959803289e3934c02834d07ba0f540038e2b04d23c9a003cf3d1e520bf479583051e821ca479b870f06063cc4c0283dd1e460f1417b8f2d00f200a41799803289e39340118e971e4a03240628117006219247a5886b10de20cc475892f0a3e198c003844b0bfa3cd4ab084c72fe1601679482f71e5a01e401482f330060c0c798802301d20bf4795802f06564972c01cf29060a3d042c18f371e7a0bf479583031e62032406282f3022e00bc3b782b5078a0f7479186491e9621bc4978664b003202c39387c4afeb20343dc872ca41f10b4796500580f205ba7cac56d0b0e3cdc80297f50e2211247ca4ffb83aa483a4b0c37d07023cbc2168f3084af0c1430386c104ad227e2b685770ae63ce479a8f37012a25b20b1c2ff1e5500160ee806505120014bff882f1066234c95c816302be17f400680132ffa3d047fd8f350ad22584a1686b5113d5ffe14497edafda01da002c1dd00ca0a240018007000a00f40af8f2710ca217ca6d88dd0d6a258479a86d51e825ff62b6830725955fee79a97fb0d723cfabfdcf35088e15a426384ab259223f4a6a8982aff3131c79e856b2fef429c79f57f58512161c79b90052fe7159c2c650998b0a01e41879099289d4b9618792e4afe303d403b568b86025a2abf7c10d010109ae13582711e4e484c79657ed89da3cfabf5c9010b195fa679490872fcd0a2607c80fd05115e66bcc8f28afcf3934bccc2771e7d4b1626493a280f301e479492c52f315f362ff8f3ca8bf09c479452c59e7e01e4874c2771e514396a6b82b4908b03ec07b82899e4a1dfc7264259807a3c9a03cc0d101c60a24a2f828900f23c8406883931e5e486c02890e91e4d01e612c80790511096606880e304b60074108921b2ab6393203cc84501a209640ae8f3f00f23cb413e92c51e4d211606880e321c90a2679f8e4d01c60a0c14582891e4e3cbc79689ed07260e3c790884508723c92aadd55b1e4d5e6672680d124360144793826b1e7d46de2ff91b72e695d5e0088f2b09621ad4a7148459c9a3cc44ec8f4105063c9cbe68f35108a3cf24b3c2891c99211607a81cd01a2038c26d86070aea21144b3830705f20bfc79c8f411e5a3cac3ca974985960cc2b5fc37704b54ec62c284c4a1630e3c1458f2e85030864bb2828100f13f9e17c83071e5a3d04089857f264512b60ee942c80f3042c185825d24361fb4790877f1e4a573c79f801f006e0144029829b21620e3c79884ad1e663cfc79c84df0efe3c9407e80650216020433984ff1e6a15a4223807911aa236496488cb125650b423a8f2b0a6640149d8852f1e7a191c3038662895b014c79986b50efe3c940858f3f06ee4fa479d84e3010213f479a86031fce48d425650b180a242c479342819e7e0e4c79796bf00a20a0479356bf8226486ab4ac10f267159d63be8592acb7159c224851ca9ab1df479f50e985023cfa3bfcf3f21d23cbc140877ea1d33cfc9988f2704fa10e47964fe389fa3f8c90350879e523cfc84f90871e593b6e1388f2c8eff4cc479347558d6a0c44795830b1e5a0c647a0806505e6535449687550efe3cfa0b2c3111e56022c1858f2d06323d0403282f301fe15b43c28eda801f0034007816484af095c43090e8ac533d04af4c5791e79573e0e881d31e420e7479855739e7e035406880d3019a556c726944f247d556e1418f3eaa4704b4a9153bd82264ef479c553b862e384c01781312a761f14b3587eb04c554ee01783170d9a0972a8cc4db1e7d483e2b5920eaa073ce408695019c9a53de1448f3ea96b042c7968f3f04e20a1c13e8f291e5e4adc79354938d763cfaa45cae31e59513e035810b01d150be1e2819d032550b604582ff259548069f09200a77b15ac79e537388b248029abc28b1e7d4d1698d949280f312aca4586b50d7a3d0479480792cc54cee07f84c911fa3e443c58f3ea13b1324799805321394ad635e8f3ea51f15b47a052739e4e48fe13e8f2c8437384c00e8033043a086c91f8109021a19ca91fc4ff202e12f406a807ca45315d479e51fb83be3cf2872c07904b943760f2932ca167006c91b50b185023cba853c0ff0f16164a741c3150b061ca4741852b00660ad4aad82aea14313e4041509f84e23cfa84ec4c700fd426e2a39572a133) (ReplayFast.packedGroup 6 0x3cc4107838104ae3cf20b2c15f1e6a032479486c100ce3c840b2884505c62584796416581923ca41d180671e420324794896102be3cd42bb816485c7057c79a80671e42045c011802900f203ac14480e91e7215ec79e8f5f1e6d032601780c905fa21141718f2c85fb03241e4802f05fa05921e4c15f24523cd2064c0c91e7d05960af8f3500ce3c8404481d7022e001c53192dc819305dc0af8f3500ce008c014807902ca0c641e485650ad2032407443c980ce057c0bb816506320e7479081d701123cd40328007022e032c91983c926fe3cf20b2d6d1156a1b643df813482bf101c79480671e42057c1c08f3106fa3cbc907816504de3932203c1651c9a057c1bb802f25ea1c9a0b2c4070d6a057c1bb80671e4200bc3bf8f2503a2147c79883811e52131412d84fd02ca3ce228fc4c5080e008c0148079096e52d479f80e9061a0c5ca2f8f2c898b006c03f440780ce3c8408b8031080e131425f85fd0eae3ce427e8e4d0a3e031c0608161254a1b5a28fc031080e12fc3ab8f3909fa39340338f3f1e42008c01480791e7a077c28f80eb01ee03a4796830b21d11d5e79e82890b0e00c420384bf00ce3c840ef856b0a3e39343bf86cd89fe19ca28fc031080e12fc26384c50bfa019c7908007022e0584424923300065c5a203c0671e42001c08b85650b0215f479e8f371e72077c0468289109215f479c828900ce3c8403285651e7a077c00385811e6e0234471882f006217f430084c11e7613dc27f8f33281639320afc0671e42019400381170062057c2b285810afa161479e8f371e723d040ef808d0512213c96e89010bfa180479d84070982131c27b8f331e7e1df47c8440782be3cf40338f210aca077c2be8f390512001c2c08f37011a019442789010b0a3d0406a801b096e01f47268f3f09da59d20afc01b02be101c79c851f23ea393228fc51f1e5a00c40af84bd0ba617f425f8f3d108a019c79080071c2609bc79481630daa04c47a08f230af2394a28fc4071e72008c01480790a3e044c9729628880f3cf4144803102be12fc35a84bd0ba617f40338f21000e045c70981df0ad64b74044800f1e463ca4098816282bf057c72686cd1e52101c393d4f71e591b5e27a8f3f261e3cca203c02f00f2147c18584068d9b5f9c0afc15f10ca240427e8f392ff23cb428f9099251d057e0338f2123f6019c790811702bd147e0338f21022e147c187830b061a0c247a08f291e623cac79f86bb12b2209443193f68b2b21844ac451f80ce3c840038117004600a403c80e912da513c075810f1e72393479281d102be4aec9198003106a5fb2203c89f1e821b5412e440186160f2601796be85fb0ddc12f406780ce0bf47a083191e520c3c1d1d09f1e590bf603382fd1e5a0c2c79490932fcd0bf603380e7025e04b4018802f1c26427c79482fd1e6a058c262816904bd0bf60958f2300ce427c79483171e620c4479583c905fa21140448007074639340318577117e032a1d1c06701a64eda17ec12b1c6d09662008f2880cf019c79882591e52427c79690931c9a09cc17bc42d1e5d019e12c8f2900ce04ac7918089025a001c08b802f07fa076417e839d074621b420385650b0a160c4278f351e7a3cdc47586491e96112c1e482f70a3d101e12c8f290052100679f83d580f209c413b8f2d289e39321d1c2fd073a04ac79181d904b23ca40338089000e008c0148079019615940748f3d0ad63ce408995031e590e76011802900f203ac14480e90afe3ce217ec12b1e4607641fe82591e5204b40038023005200bc03c8f4105fa03ac14480e91e7215f42bd8f351e7a3cdc3608649073a255c474875713020bde38782f71e550e761448f391e7a15ec79b86490182212a17ecf4102563c8c0ec82591e52019c044800705fa57a406592cb12564b241ce85fd07463cd48408f011e66131cb5495191c990e8e2fe812b1e4607640188023005201e479e897f1ec6191c3248f391e6e4f542ca920c873b04ac7918089000e076412c8f2900ce57a4426892d104a3cf4a4983fd04b23ca4096812b000e00bc03c87570e1e0bdc795895906ee05ca17ec07914ea1fac3f6817285ef0ad49b782ae84b304ac7918089025e04b40038e1305ee0ddc1d1839d07261f147988f2f03b20f5479a806904b20c143438f4105fa3eec2bb8f2b080e21344608400880f006c075921b26ae39321eac2f7025a04bc70983a30f8a00bc367825c82c71b3c36b87c481933ce4089810d12ce3cb2003c0c91e82058c3b4800705e60966017825c8193058c00382f3005e1d3418383011e623cac064825b04ba503c39e84070559032600382f3005e096c0b183011e561cac1838f310e9a032400382f3005e0e7c36c825c8193058c0038e1304b23cdc1ea8f41060e032479843d5806200bc4f086d50e4a0d2c36640c985e6001c017825b00520bcc03c82fb1e5a25b479c82591e6e16040b183011e561cac00380c9018a02fc08b80311c260ddc1a5839d073e59ac3e28f21097a175c0af84c7241a2194a6a853313bd09660b1800705e600bc28a83d506961c9c798839d04b221ac7a083011e56497439e940f04b921ae01886d52762174ca9d81348e4f0d2c0b180070062384c18382ff1e823cac36a87270d9b59ac9d84259878a0f541bb8007018a045c1ce8f2104b239340af885d10d2))) (q (ReplayFast.packedGroup 6 0x1c9a12bc03d1e42077410d80eb00a23934031800700f23ce4a5281131e4a3cb495884051e4650bc7ba400580a2393401e8f2106ee001201ed7e9007a01447268393004500f616c831104360144726803d1e52095c3f582ea807b086c16c8311007a3cd43078e44807b00f4469821b05b2044c79c83110bfa014472684d50ad24ad425742eb807a234c10d82d902263ce418885fd01a601447268e1304ae1ad488986111e6a4ef4a51403d84360b6418880511c9a384c1718f2904ae1fac01e8f3b0c164a3497a821b05b2043c79282e31e5221f407595cf03ed00f6188821b00a2393416c82e31e52095c3f5882f02263ce407580cf019a001c70984eb007a502c7938f33252e08441cd934485c70144bf342d980a21c9c726429b88a212f210dc21b05130144a80421b9e5a086c79f4287aa8e16ca13fc5470b6509f6184974884e30c3c175421b80a2393410d806f21d1086e0288e4d043609dc141828b1e523c9c7979297072a4adc40a426ba51a097210dc02100f20c3c074877300a2393413b82831e52536c793405184fe1ad4028821b05123cb210dc05104363d0479f802100d601e41358f390afe09c2135c05104fe1ad41358f3504363d0479f802100d601e42b484d305b20c64074858305c63cdc47e844b264d014613f86b504d63cd410d8f411e7e008403580071c26034c085810d1e5a3ce42b484d305363ca4369827d050e3c9c797805113da08441c58035060a4d14222845f1e6612ac79b92c926750a6e79f80d501a600841ea427f9e7e008413f8f290536034c06a83d485b3427c794429b84d63cd479f827f1e521af476d828984d63cd410d8f411e7e00840358079001e0e7479c8f37051215a4269844b09564b2447e858d295e0a06029921a84ff086c7a083192cc6534c00e8f2724363cfc085923e84e303a418c945e84373cfc010806b000e09c435a86bb0d723ca479a94e31e5609fc79c82890ada1df410d8f2700a20844a69803501a61114228845905023ccc79b84c71f2d086e79f82710d723cd435d8f290d6a0a6c069821b04b90a6e79f82710d6a1ae479a827f1e721aec79494e31e56008403c8281098e13e47998f950b024c8c91f428180fa52247eb427f821a3f8a138d0870502080c1358f350aee3cfc1388f39240a3ccc266844709562374034877f1e4a538c79583010536573c42788451e5a536c13f429b9e7e3aac74a9272850309ac79a85771e7e09c479c92051e66133422384ab259201a43a680210efe3c94035800700f21b841408051042200d434486d9089e1fb479092972eca4a640e88f2d1e563cc4422942c85031d3413586e11e7e09c479c8f2704fe0a0491f427f9e7e09c479c92051e4e09fc1358f350aee3ccc266844709562354446810d004201e47959273041a4c8c185857b0b363cdc19882b72d1509fe13897ef1e7109c61358f351e7e134c3be82890aee09c413f8f330a0a3cec7f088fd25925f34257427f84d63cd4138877f1e4a5fec79e42719e7e0b64a45426b9e7e0e7c06a857d0b023ce479b82711e5a09ac25b921301063ccc2ae94af2b560a6c26f8d5084d70e7c79f857d0efe19cc27f826b29123ca2138c39f063a03540738f3f04e209f47948f2704fe12dc999439f9e7e008403580071c260e7c796827104fa0a1c7948f271e5e0144108803508a2116c22e976d06be058c3e2825f0fde29a21cfcf3f004201e4085932321263ca21cec583061e513a188c00720090bf6028807e85ef15a4264937085c715a484e97f684ff3cb412e821104fa3c9a12bceab29b63c9c0898f3902bf032413f8f2e81930ddc1c9838f1e420014798403d807a5fc4792827b021e3cb2033c6810d61008e9ab8f2e802342c479f400f82264b92003c15f1e6a48a479e802f001e3ca406483172d7e003c79480c9062e019c79081df02be3cd430380231e4604cc0988007022e00bc709937f10ca237412b92dd011602340088f2b1e6e12c41ee86b51f76098c395839f0f89095e01782e28193003c794802f0192095c4228f2d06160b8e17186b504b9095e798825702be3cd408b80671e4203249bf886511ba217c0078f2903be181c0118f2302620194003802f25ba50b40088f2b09620c4435a82630fd20ea212bc15f1e6a045c0338f2101924dfc43288dd10be003c79481df0c0e0194003825725ba50b4bab425780463c8c0998e13108a3cb41858fd30d6a0b8a064c00f1e521004796884506ee019c79081df005e097c3aa825a801f019c790800f07020bdc798400fa13e3cb40af8f3501923d04360825700ce3c840ef8607000e045c171800f25b90bde84f8f2d00ce3c841be82f684af057c79a80671e42045c184830d1e563cc41c0859526fd032684f8f2d061e095c0118f23006200bc045808d1e56032479b4257a13e3cb4187839d00ce3c840ef815f1e6a181c00381171091059639490288193160c39482b5032214c2011c16501923d040338f210112057c79a8007004600a403c830f073a095c07481131e7215a4b418f3c84af03247a080671e42075c044815f1e6a019400385650b0615fc4278f371e7a3ce446e844b0c0e0f9c25441659e5a21140338f2103ae001c04480650792213c4978f3d02be3cd40338f210c0e075c33340c981923ca41d1816502be3cd40648f2900ce3c84184830d1e56) (q (ReplayFast.packedGroup 6 0x19c2991d40328e54c2e3ad92e0a5cb1ef43db87c321c94b7e3e087bd0f86535c7dd90290db54b766fe865ca1d3073c8744f358d0e3cd2962c1cf2d9125f601f897c9fc303f47f04e8789a63a1a56bc7cb15ad249e3f48926a56b022ca5d520b805e482a864c3f5219102ae34980aa9f1b09bc7c64e698ade39a2959c5352cb5212e3d9884aa56315a4962528185a64a0212bc3f704ad0e7604a839ca54b1a1cbbd52a381da5e12947c32d26a14a362ff9734a507067cb9752738e6e5c82797c7431e5d21860dd8860a4cf141c75c48638362218a924c739276548fe3f393d2a1e31cdc878507f8b8e41fa0cdc1e9033548a608397b486970d2cb37475d8e6e1d72907c7df0db5482e00d967e9f1b0c747c650398f9a40e2797c3f32d21333e7978ccea3f70fa493351f588a2116c2fc4e799cf25a4a4dad22b136a157a8aac10320c5238608188e0a1f7016c94150e981de4d82785c1d71e1542c602c84530a9e125a13fc57b04fd427e2148808a13b0c543949438a00713348014e8b8f763a2a425c7b90f82212a84cc31704c13d8e33c86e70c4a3d8a849c45125653b6e31b8eda9fa71bdc7e950878e061f6c253867904aa1b1a840c7d92d6116be197873f0b5d40163af93e49fcf1f7c88294672a9a0c644f64f639ec649427f1c51326f214427ebc3fb2fbd3f4e3ed84a72e3d3ea63a497a291cf04dc4734f978e920f427cac6792bd53e469e180cf25c13cae79585f29eeb0edc3fb4f63a9e224227afc6790dd21b0a7aec6f71e9709548a143e787e60f9a7a0cff50b6619b279fc13b0bd13cf609d81a89e7708cca3c4a0f8d3a283c7914f398cb6195c9f687bb28693cde9dc96dc9e6b1da4a0787350e7a06aa799c7e92d0d3cc6241952e9e5f3cbc313956e9e5f2d543128b569e5b50647404f2b8cda482c3374f298de257b2793c40d0ed249ea792c05d0be2493c0ab4f23866e0d6a1d4c3a907560c5c1354f21862e098a780c5192c421c52771c41309553b6e2e392550be6017424b84510c293b3619f95c89d871cec88740678e72019a4a3c3e92f39163e2b4858e91a3011423988d101411bce11989351146251c34e42678de6099a75ad60b1aca11ac6c94e8d88de037a729c1d103e539363c988089c7b19e43eb87ae81bf0cdc06f4e37adb64f0a715c7e51c271dcc4064e0f8dce5482706c0711eb937f632b8198993f4f8425e4a93803a00bc0a94a75805e00ccacc89fb093129a664f8c9708de3262532c369293d298e57c8b7b02762caa4f0c1030171031e3ad93e4818318ac487891311a6220425480c7018207ca4efc5750bfe12a4be3862a93631f94408498191aa20c425480c100ed25fe2bd852892fb1394b9692df2fe1259ebb392a326f5214e08d885292c315c4a504959838e01540e2495780b6015c0e4492d8ce623a62be861c905b5ac441695ea91831cf492448bf867e5a5caa8489f930e08fc192488d87ee08fcb2f487d824a0652435c0552741218e09281e303292186081884d80aa02d2425d3e1098121163e687fd06be1f12412c5d70baa47f23abc7cd2cc21f12184c0e7061e0c2474646f39d9a09d475a400d801a38f43ab86ff0de637d23abce3d0eae37f2133cecd1d6a09cc1338ec28eff1ec4aa347578d2638f4b1b47558e821d6c29197f48e4f00bc00d82468daf261c35742ef8e7a0a9c1f682ee86b324d445183590d391b56237971c8da71d6c40746678e860cb43d0459b87ee59841b945958d5e1acc3e0880706e515de237869a891b12342fc44898cfe122228fc3f12e86016cba244c5851e0f3225bc3fb038912c61fb943e89571f341f8833f2e860eecba2843b087a0e9c02d94dc88bf158c2af84530a61117620993c280df02540378319282100f601e8fb11f160ae47d4444f900e10ea203c59f0ac510163dd87c3075110061fa8a9287cf0cb421d43d58e861d242d943c98a32580c4d843a3866e08ccbd782951502068c1ad439f8b8e5e421cac7cd2dd10e4e24085fa864b1d1c358431187f2514a185c855027d0bae08f930a85c718949b642d9852a458a144c73d054e1cca12cc5232775095e11e814f06e5086e08380b284331d3c33e8a6482bf15ac0f088e2819f0c6ca5f40c9a3f24b5a03cc3f5087d014602793ce807b00f48aa82bd21f500f615f82bb21dd008e07e93ca80230fc4ba2400d9c1a3b8c7078d8e800b086c06a80d3019a0964002821b019a0144726807900223cc417c8fe71e5a3ce400680c90045004602880111c9900160678f2d00a239341378f29019e3cb400280511c9a00f419240cf800a4ef410d403d8422086c06980511c9a0974393821b01a601e4089889f1e723d042b486d51e6900160288e4d000a0b8c79480118022014472692992ab5001e1a09752800b01447269799000e3cb4002800d80a2393494b955a800f00140288e4d04f609bc0038f2704223ca2003c21b01a60144726826f04b63ca2002cf310436033c0288e4d000e0b8c7948005011602347958f370432003479997411e4e00f479c811302bd00f6003808b1e5608640468f370436033cba08f2700a2393401e815f84f63cb201ec05102be3932006c005001a000c1bb803d1e42077410d80eb00a239341448f2d02263ce427094df00ed00161bb803d1e42077410d80eb00a2393403188e3259621f442f8257000a) (ReplayFast.packedGroup 6 0x2ecae443cb8b7234946958d2708de1b9433c90a923da24ec3ec890b19a22a9431092848357472410f920d1352087c9068f9f2f7606ac00684930b721afc6958d8f1b0e360475a87d10cf242e48ae83cb23d91afe2dc81ab001a124c110846f217246ec8ae86c1079605f435f8723902e362235fce430cf247b4b9186bf10121c7c8e546c188de34b46938f632152348449d87e72c0e18520d5c7290e561c8cbdd800d092616e40d58d8f1b0e360475a8f630cf21f447218d6f23da0ccc95641ab801a124c110846f1c8642e48dd91cb157206ac89d86c11a4e05f4b918808957311bc721923c843f087c7238b5311822d6455c8b5b29ae347c6b28d61188219e493b863b1ab616f43eb95c519320cdc11983e0a9af11bca6b8c4d1b0e49dc3108aa5121224e475654d7a4ee18845528909127242a45ae51bf8ede5272723c21f23922ae48df421f843e391c3e387dd24f6535c3b888c10559391e8e4821f1f3e391caa5c7e52a955cbe2378e2c878f34ac6c78d87078e1f44be25723902e0fd45fd5721902e34b2251c81717f1087e189821f10061cf425187e50fba46fc8e4cd59102e355a8dfce471f3f35e4725c8171af5391e00684931c5a546c72388171ac9391e23782209c5b47248df8649217108866c188171b01087e18984931c8e0ab4110821f0ed260043e38e2c9c8f2304249923d0f661cb43b48e2d801a391c7168e4b1c8619246b98a951ab93d0e05d8f4300ae019a12cc2331f3d07d6291825903ea196aa8dcd672a36360a392c7bf0f72195c392880cae3f2c7c1198b5aae3b2f141198bf2ae2f02745a957158fba18fc9bf535d802e4d729bfc01722b64dfab89c7692e293ce62938f38ae071dc440757018e6e5c8a7dcc13b17d53a0ea1a87b10f7610344d8881307d21c6432b88091f721d047414fd98c8a1f9ca3989bf1fb15ba63b4903cad7b5af40e556c98e8a158ab63c7410ac55afe1c79764ad630f740cb53ef8c0e4fbab33c0170292599ab4bc12302dd548ea91816eac5719f4b15569187aa0cc2b45c7451ec15a0e39d8f60accb1d0495e52d587ea4b52b1ad66506e5572e0a696650621009e0a68027062151863a08f60938f009c1b9499b82a60dca00bc017076249e44e38017076251841db899a86ff16dc1bf49c18cf2572a030c09d0591005e0309635138e205c4e085ab0ce2005c2188437102620443d88e4cac6b1e0c030551f868252ba038c6eb2a3d01ae33c86eb0d35009e3e185f4802f01ac03885ab0a1a58d40138017154e5194a75567f9ede18fc3dd85f4acdf3a9c0d28e56acd715a425456658f8617e2b2dc7472f45070e0e289d7038558d6038806b2c694e969d28356ac6f0fec058874905e158a605e8076ac1705341fc96038bf21f0c1b751358e860e521bdc37b06f2414a832d065226957b609b85faaba3189492850a98cf21b9434d4201840242a21d1c933127a22c444e88ab074528cea01812b290e07a45194df78b062032529ca531bee1c0c6c44a538dee1bac6c1425194a63c5c12891d0a5cb445c1398ede956b1f043de87c30dbe574455a4e8786264b92529ca531d0e3c32af5d75b150d496e24197e0a0af04ccace4a458f7619045224a2b8d0a08443564a21944228aa6fdd0d32172067c81047058e0a37ec92d8e049e9b024482b4a21944206940cf8f4cabd33ed40d290d0a033033403e4e11a0321c04708870b1b014066af490191b1d57a637e8e10ab9f1604bb7922aab93027400250cda4aa126424a87452a9942be79f813b26753ec68668fb1034242baab9cdf91bce370cacd8da0aadf146487b488f8ace14dc2c6888f0145556e70d893912ee39eaaa8c63d0bf554ee8f285f8aa431d0c99555198632096aa8ac5df13bd540eb429501acc64452a7bc7c50bae175401a44078e92101aa78c3f3087d4c962b69324a9db18ec33654df8bde4882a25c2890b06512aa6ec46b2bad53563138b8aa9a716c43ce472f894e22f2347d6651e390a9639e868f054a1cbaa5fc62516fd52ee2c19712a7df4ac4a0b93eea603022498054b58c023c2a4dec1eb07b626f2983d3070fed52be20683e907bd411e0ea81df208d41961be9064a2c3014c24d4b3995fa04ec5974b37966e2d0c3128b38824304840024fc1a2c23f0415d917ea72f046c0d193969ee303d40768f70a94b103403c54a3889e5b7c22154a18b4a1e842af810501c11b6e3de87c10db503862af80e10ab5524e1eb852b2aaa3b0246fc5bd02fa3c02278c62324a6237c278548b8b0e19c2a44c2310dfa037aa2fc58322ad514e0bb8658a87f5bfc33a542f88465bc2a16d7910f7e2b3a9b8d26b0c424dc43fe54118dd6283a31bd50524f90e7e31b839e88bf201c22f540ba1f24bc29fbc7e708a2529c25f53cf8ed2503a1a4c349006a1a3c7a44fd180323f429e5c67d2bd54ef604782e6a76f0a3cbd55265900a56a433f847f2cae43ea79ec17d2dd6499479e4e8b880a0c5c7454c7b98f62f5409d8cd2a767022432485712bfd4e865bb813b164d4e362e385f2a6e30ec49b8537f901a4de6be08810a6e353b493e536f97022bfc09d8b30a4c326f49308192a6c30b9ca71817aa6af201c19196a927d2158a5f3cd3317ce04ec64a5351856a0b9a9a2d7750bf10bfe18182ff2221279e4f38656a67754141ad5323a6463f62993d4732e76)))) (q (q (ReplayFast.packedGroup 6 0x41146a9446788e219ec37587050fb2119c3a6927b07fa1312100cb55002a01acbd4871d2a4a08043278d7719be0cf493c83b107821b5464e464f88de193c35b952519c91ade2dc86b70d891c766b98d251afe16e428c90451fba35f467087058cfa0cf43ec8949129e56e2362d0451b091ade33c833d0fb2533453d42019a46193c694401580d600546a78d1d1a96411410044c58cf6252445a86b708cd080623885b91aa235646a986790dce1f441008d5512d2209c233890b12e21d349f28cd9098a203235bc711079913163de87e71a9a189454587f7026e0ec41da8ad5192d11c619e8fdd19b1119e4a48827129e24ccaf98e1b051e0a54112928f187d08066ac8d530fa2354433c85b9018e336419e8949116a031c66c833d0eb64d0c40683fd0f721314939401580d60804822801484170cf43ea8948802b2d6438e872b0d6e358c6b38d610dce1f4400a93e519b60cf4460867b0a3225244b1894f12721c6ca869479051e3104112928e802b005c6b1867b0a32295452c8a570e9a1d9428b963b0a5a119c238894f126e250ca3c86c30d8a082c38285bd0b8a356c00a8e3711ba0cbc254857504ca45ea35bc5b90e4636346c4867b0f1223d43a686b727ca5c246748c4f067a41a4a8648f58cf61464b1d894f1fba33a419e87d912911e2633d85b908de3fac1cb89330f9e1fa4413833d19d11c8e38085b908de1e2428b95d9072e1d3431287e90fce1c8c6b5478988de361433c87d11ec647b46b6833d08ba3392395c75b0e561e24460c5bd25c2356a3c4c0c719b60cf46b38d610dce19e467b875b12c624e4a3c9709045e31023bdc6e71ee91cae063846f0b721cac6c48ce90cf20cf43ec8a5323d91cae06387370eb61c042dc846f0e46338c19e87d523da19dc39692e10a2a35ac1718625121243dc479817d0e551c8e23786790fa23d8c8f6833d25c2337238ecd731abe1c746bf8723208a35f2391c5190b72360c33e87d10e461d349f28ce1067a258c4a5871b052a5c2462347238a321c544a78fdd12920cf4670471da08a360c6be86f51afa031c67087371b0659ccb808255144a38e49e245178a323da210fc7370eb65fd2100c06b1a4a347c6918d2d08de087c694820108de3d8c3738d21079f1f9c1cb421f9a3e1d6c9708d211ec608068228d2680d72d4c0358b58835716dc526406b840201ac0d58517079e19ec3278a590e3a087c5f6817d0e4616f4a558d5a8e473c048f7874d124649ec9f288bb07fa5de466d471d9aca14646b092771ea618ec4a78d5b0b7a1f5c382c949067a3f7466d464f8a3211bc93b8621154a24244a595b72c750f3e0358b5e843f005c71587dd07ea4e043a596d9043d080603581ab0a2e35cc6af8d7f0b72193c100959b124622ec1e7874d24f64f941fe977919c10f3eacd892311761f742dc8f010f5655ec1e7420194c21f1c0bb817d17e60fd49c082010e95193e6c08d7f1afa1d3c33e8f0102fa5274b7b8bf30eee15fc50a45179a52349468f8d231a561bf423785192b6e3da20d5d1c92f7601ac24981ab0fca088428b8d791b1638441cbc51908de0e5a28bce4b002e01ac24981ab044211bc28b80210e0a1464715852d0f0e1e243bd91bd22e24704bc4800e8a2f11bc1e385191fd63da43c08faa878f205c6c64397ab623da210fd65301a25b72100c0171c5648f4102820112b25124b6d9481087d06ae006821f044211bc0d58d791b16363c6c385191ec63da46b7874d25c106ae72587230b7211bc85481ab02ee0f1a0d5d0b90356066c833421f9a5234946918d2b1a4e1464237874f1ed101ae035821f0fba1f1ca4e8a872d3a07ac0988133032e1f141fa871d2701087eb7491c92f7601ac006819b02ee124c110846f20ce087c2378d791b0e06aca96421f833611bc833872308de05dc8548e4b035724ec485893324de16e4a108aa50c9e179c28b860103be45a4b9b406b83561efc10f846100d61da479a920e80d706ac10f85b500d635446a992792a4a0f0466c8071192d01ae0d5821f0b6a01ac6af8d6124f254941e08cdb00e23262035c1ab043e16d45ad846f072e361c93b862100d617821cbc46f072e49dc31085e124f224241d883c1127242a4a448ca08d7f00bcaf343979a4a0e5c68f421f8d7e087a360d7211a551afe4d492a50c37483479a421fa3925eec0d5800d092608842378461043e38b46bc44618f764ee4b4443c7a17211846c78d87078e1f4433c91af23da104c19e8ce688c31c8c85c90a9102e24ec6bd890b02fa179cb918bfb026e186a1e5c76f25c10e5e2378d231a56349cb0490a8843f5cbc72541ab843e48340d587c70fba564429484610f8a0ccc1cb83cb1a3a355c6a58d511aa61b9433c88c1187e1afc38f949c8d7f20247b083f5192e2fac119813b141d0e5e3e387dd0f8a1da493f839724f50f2eac8852908c2007c01987dd0f8e0f2c6ae8d1f11821b046208d5f10120fd47b08bed01763264125809d02fa38521e5c515079635cc6bc8d75152a42a449d88f50a86025c4608c45013a2fc410292c6879714541e586bf08de2ae46c392770c422a94035c909127201aa55cc46f24ee188487b8aa502fa242449c88f321521cae29e8bf50b0e285235fd5910a52118400f80310fba1f1c46086bf0d831c7cae293e51cb51afe62388091ec20fd45f98e2502b2) (q (ReplayFast.packedGroup 6 0x46cc838846f0702336200bc0172a753ce600b8f4c9e6f005ca7b4f35802e4de21a4c01706913b8e00b90fa9d9b005c9324ec3802e528a75ac0171f213a5e00b97be9cb7005c79b488d802e223236bc0170dad166e00b859a904b005c412489f802e227a53ac01714e9340e00b8d0293eb005c4fa4e4b802e58623abc0170ead22fe00b88be9c6f005c71b4e47802e4b02721c0172e81003e00b800e819f005c0674e39802e5f0a716c0172cf5261e00b89869c4b005cbbb4e15802e5b726c7c0172f61362600b90849b07005ca044d81802e5bea6bfc0172db535de00b96de9ae7005cbac4871802e21c26b1c0172e8d355600b8fa69aa3005cb3c4d4f802e3b326a5c017275114fe00b853e9a4b005cb304d1f802e59720c7c017031d347600b965e99c3005cb294ca3802e586a1a6c017069929c600b8a7093f7005c4fd4ad9802e2b6223cc01708f1235e00b88d6988f005c74b41fd802e07f25f9c01724c52fc600b91fc97db005c8ff40e9802e03a25f1c01723d500d600b80349573005c8f24a95802e479a537c75b101929ae3a683fd27f929864a6894094b30fbc279946d0155295620e93c2949b04ec58f468d8d1a570a460c46f16a50e563a4839484c715fc7a042019f2e3b0c0554015949a080400a82631182005c3ee93d30f8e456c408904514aa28dc3a085a5295a3a5c3d04a5583d6064c2eb9260946f1964b21865a91830804bd482628e57242c5454263802a0804131872b208a52a44f786448e57005413182010e561914a544263802e28dc100801522b641147ee88c10b621674b6d96dd10261eec3d887670f2a1e4432c8657247a4afc7b0852b0cde00cc00f826304963a7251bca4d0402005451b8a5494af3a1405c81050f391b8e91586e294ab005c7c0875b207a4d0cb7a88c0949b00541008963802e0fd48ad8a1512c620243cb85b10b3a5b6c7e54a3781ca3ce24f7c7e7264525a600b87e91022109429f472b802e456c2e787e70e55258e00b915b0f6a1ec4395d67d0a7d14f63e683f928d9080600a82010a7a1b068ad872a87c319e43eb83e08a7b080436080150a7a2d524a4d3ed0cb514f63aa862116b62d4c8ad869508de14f46b7927907620f04a448c9a8a7b11bc3ee8811082e0ff48ad949d26da242448188f3116214f432d817727da4bbc4a183c11292328a29ec0170fba20448ad85152b2214f4b6f948a92930ec41e09489163d250e00b8a15001e4b523c4c01701ca5e2468142018d82005411087891286005c7ee8ce9067a29bc85182010e3a362446086790b2e5b6cb6e828710261eec627874d0cb229f40bb94f51b19250e40b878904421b0400a80171fba339c19e8a6b2146080438e8d87118219e42cb96dd2db60a1c3dd8813189a196453e874d02ee53d46c548c19fba3f643364789af76088400a87550c421e246ab8d8f145e230470888f5a9d258b2460cfdd076e339a3c4c0150eaa088440b8d592a3638443108789207a5ba43a68d8d1ed2576428a85b50cad1e267ee8fd88eab4dfc7a087bb27691c7600b87e51c565b72360c71d1a4a411469386eb1a4a1c7436080150f12347468f80170fba4f4c2d2937f2dee2a1c3aa94ad29da188469481e71a4250742db96012d8d1e2668f87dd293a4dfc822875b0c4218ec6938d291a4216dc37595d88e3b1b0468f8d25146e0054695871d1a3a1cae00b87dd2dee2a1c85184172dba063cac8865b142a4fb238ec46f0fba28dc34a937f1a4218842db9251121224e48548d272f0634a437e95d88d830054360871d0e4741147ee8fd929511c7600a8d250d82347400b8d1f08de34b451b90451fba349c7b18d211fb25f0a233c7cd067e327a100c0170f621ed4beb90a32db901c600b90a3142a10042cb96da802b2d545a280150402119ca9295c516b61adc822807117e232746ba8231027619e4a0840718b72411459a8b1f00e22d7235bc3f52be9119e00a82010d6e119c6ae8d1f1abe359c62087410d8a3d845f68c9902fa08cc1dc83371c1e4b6c5418d6088cf00541008467002e18844ee97c3199d1c1610992728dab19dc14792728da71ef43e083430da649749394467802a080435b86d50e0a1d042d28f6108ce35cc6228bf1193a08cc09d8337215e3c8c23288a92d8e21e404b81af03de52b2233c01504021adc36a87050e823d842334705802a1b1410046d59a4a348c6968c3b0d8a2f8c36a946119191b56119813b24fa2424486893911560d6c1ae87ab29611b162d28a148c9f1d04327923c8d6f005410086978b4a199a327c75b234d13162d287410eb61e621d1c7c72a8d08065b08201074649e2233cb07163e2bb4b8f813b0c6e3c8a1d1c0150402193c5a284c516b6119c12283bf0f8e0e8c39d974b278a109c93d876924ee5d749ab817a87472c1c58f8aed16be0e8c88d4695802e18ecbe14467877e1cc42338a868c9f08043e3954700291316ae2820088e348acb6b4201af7638441008b6288cf005c20a841713dd080600a82210d82080440b8d791946119c7ee8ce688cf16e43ea83b508ce1a543fb930712e61a5ca234467802e29ac31086252f8635ba100c6c10f9a0fc440b8d790b723f74673833d0faa202439d87491b16313433d88271266389a035c7e91dc5005603580152f5208046aa8d4f1a3a352c6a884672a4a3362233c5b908ce) (ReplayFast.packedGroup 6 0x325eb6687c900421aac3df87b9192d479e1c693d8a3cb008423c89870d5535362c28d4ca3970974b319556a39317ac3e2508ba7f20bb274bc0210d661ab424889869a9f2fc43418d4e87cf5c243338e9707cd10963f484251021336666c8741211652825fbcbf71709470657b8b6b013a2c425bdcb7b0c4a2e1a845c74d211546f648295d0a35700cc00f8246880b006c05b426b880a09aa878c5cf2cf942e601982aca1131c043858d7ca0f7113c3cd503ba8865df45474fcb8b92197696e81250cb93dd6bb0839187220eaa795cab90f89392e010879f1adb2fcc6b4c1ff0ce1359e01080e9040e19c26afc7cb0b921f1220dc8070f35106620c841b01d10ebe19f83af2d4e3a226a6c511269e486a1c8c33f072205bc091836e985f053c6174d2988a25582691cd690c4a357a690c0af039533963df86cf0c3d33663a0927499a341ec2fa4c979dc617e2621cb230c4a2c9261fc125033130be0a3803497ef18945bc45258cae5f5c50a85250a4e4e4a1a5c34b2d0d2fbe2db813b2676178a2e8c5d11c952fae0928152959b0c745664bd799c60ed46504acd87fa1b52560c1ef0ed92a0e3a0931e8f5f171c3d748878c664e323d7cf470c663caa0d4c1a9023a06b23b6c5a50ce91dae28a93f48dc71d04aa446d5840a01e2362c76b0eda03a22dac6e3281d16a619e820b852a46ca00ac015235e082a238c32f0b51082e5b1820b217200542389543081a3a8c1f487cb10123a0ca3691fb0b6a39247e591e9032a21f49a245b5881a0fa4bd288131c9a10fa238c0152172082c1f487432579082e5ad86c5168a082c2da8fdd002a42e436a8b35067a11c43d7833d04660ed41aa8e0f114222c48228d851aea5ebc2e494528f5f2cb45eb8c9c88e31f2ca13839908e22c7c19e8233076a383c3d78d7488e31cdc3ad87e50d0e11c487847af8b9219649a1817725f91b563e59427160d16d67ee8b5b0d8a2d1410580150f9642e4a1383992f1616d444386d5150605f43d785bd193635b411983b52d351ebe0be833d208a1ebc5968d8504660ed47074a83978a2fbcb8e8bf70b7a2b3236acb4521722d6c00a83990d8a082c3e594270b6a221c19e8beb02fa1b542de8c9b04660ed47078a8325b51b560be90b90daa0ed458f46d5963e08cc56086d521892fae85c87370eb62f145f7971d076a16f45608e0f0cee46ac5fa4887af1631f466e8337046616f48228ce30cf258422dad78b183a310c61785bd076a411462486790dce359ca64862117d5082e00a87cb2172509c1cc83f100d64e9ca36820b160e16d419e87cb284e2c1c61f8295110e2d6261fc7cb07e251b45af4bd7852a221e2e4865907ae05dc28a83d329e650aa2dacbd719b2339466f82950b9219641eb81770a2a54e4a15420b8f96509c035978b041630fc4438bef1a9a35b40be950d207614642da9538910f0cf42de888702fa2d7c3d7c67b052a1eba5f5c9710fed221e5f5888717ed312e14a9088987f2f5c66e8cd919ca30ee0be85bd2075082e5d78c43187e312c617817d0b7a47bc33d820b12391b1600a87cb2172509c1cc8b5b0d8a258c1fa8f7528da3f7461d8c9716b20cdcbc58b07046633441da95e1114e252c5af867b2a1a2b042de8d4c99a3337466c8ce50b7a221e443950c992f326c60e8c97193a2cb463e85bd2a1a19ec105894e9877348461d8d23191a34a466885bd04662b328ddc7cb23f135f637a8d7ca36714642de817d244e194a7bad13507e2258c102814d1eea07143dd85cd1f7135ae02f8ab89acf1f4c19b86790dce359a541ca831ad540eeb10950c8f5f40ec3d751af8c7e49da5ebcfdd17ad46ae9e787e508e1469e2068e892a3e1f2c4048e83059e0b5421f8863000d45ee3f294349e6b3cd440651718b92514491d8658a2bb0fdc2fc96350b9a172c11e82370069446e0f28172a1f746747da91ab234a417c9f7919087c75c44a1a42d7881a0b8416b94a503660f8a87bc3372be142e6bc79277002a18fcbc750af885e49e271bce37102142a620987311afd421607290698eee204a7dcd69d1021384e3f38e129f575af40e44fa7ad8a155c50a4f9fa7ea1c7c9704f91a5224b1a7bad6c50bf24cf450a4f69a8c65a749634f4d8ede293271ec3c325a938de1eb969c9acf38f48f688ab08ca57b49784d5d8fba3cd4a4e4d5b8ed247da64cd7e3193d293668181fd01d2041c0e540d781ae038c07281eb03ce1e246818557289108860f5958a802b00542068a8704411dee5268aec844308846b38015081a3d3453f8d610fa2357c33c95a51d0638dc7ee8d5b199e357464c8cdb0ef616f4a6489709e9b5eec110c0152b4a08827a0ca9306e5392619784a2844300541108e491fba38dc1e14e49881a3a8c4a39583065e07fc2514e379d063d0420683e90f9a3a24322956914d207fc21f96ef0ce529a60ca887d0e4e001a4d2d23f1c6d128e438881284430054ad28ccf0442269400a95a514d23924708864502aa128c52690349c9356941008e110c8a3922534c221134a0054ad28e111e82124c3228155238e40d42378fb914d13d06ad286451e11128e2518bfa934b0054ad2840d07d21f347ee951f1d12191466789bf1e8220247cb873b134a38448a591b320e20e04673881719d13d0600a95a5081a3f743228ccf1d1226fc5ad951f09263844bb291c72296))) (q (ReplayFast.packedGroup 6 0x5a9bcc22506d254fc350448dac2e121e1a18c2f091a3492210c421136111de2438477185e2ae44dc523b8e0e48ea99dc2052d8a049496350578f8a595c82b531f9c960dba244c8170911488611d8c489f470cf4bd64f41937e3d02761c14d2b9617e412094089a0718f47844ab58c7a05340139551040a5b1499d8f6101524c623bace2b207a1dd468147f5876e2d02385c2db28fd12262448ec30e160084380d4cd14291bd650a85011e11122638580210fea1c042448485263e483a244c79315fa1c043fa87cd0f261c2c7ee8021174e1bd433f915f2f26122455a87e51c5645ec5b880bb162e1f145a7809d052a4884b508825172a14b428c8fa2a4431f3433f87e50f8a0084a6683f1145a31246f59220915f18f4a3888af0b924ed49f784770a551c063c987009bd718e46f547018e022e729abc7011b852ad63e68021156912261208488956b2ad42598d249bd74f0c21786728feb1e4c3fa97bc9b37574464146ed9b361bb49cf47f59bd61c2c31e87f50cd937ae40b8deb1d871e4c37ac6f5174537ae40b879316fe3f743c98deb0fe20f0c1dc8b41066a1fd40108b390fe6533c2328fc50ce238ac4038ec3086226c26f5c8170fe61e4ca7183b90fea1c2c38083351b86303c09d899d299e22a4232890b0a122a2c6ed4d9fa97e2e2a639c7e526fd1fd63fa87930e16528cac488170e161fd4a5180210f26522c31e85ad18e61214504922727be016c90d4c738f26535c38587f529464de4010948b0b3e1f2c3f894f11b3e1d2c19a90551b3631cc6fc86e71bfd366e60886e7181d31ce63986e71bb631b46f3820b1a7d31ce6398ddf1bd637d461d8d428feb1c2c2cf88170f261c2c0108d9b0fea5334ac44d9b8f261c2c01094cd25811fd6385879329ae0084a4587f51d0a519c6cd94cd29c9366e4ce813b1152242c5458c651b3602749ab54678f261c2c01094cd28cd522e2cc948b286153c67ee8d110dce344aa76c13b1515535e1f98a4329ad53a6b76843ea9cb1bd460854679fba519aa6bc70b0f261fc401094d6a9c73f743808d10a9af4074a66c5ad0e3952c62bf880ca94718f401087e51e6952863dd8f34a6f3167c9bc5493ac5e1782a18d3c328624b82a45c5ad09724f0c970863926c61872a33c6f51a254f7e31e850f0b96288a9e7c33519ad4de61eb857b292512062408562a2271f0c3de91130db5422e3ea87d11a1941de1f9874321164a3a7b5c32d2a41392e3db8ab49adb1b9c5c24d678cfa53d2680c7bb1c290ef67b58f4f077a41da5ebc67d0a322f5a3c9c70b1a0216ac6b68e4b0f261e7c3b38d691acd1e4e3c99359885a204a725cf610e1634047ee87f1078635b2680c5ab0eca204c68086709adb16ac0108d6d100e3b0c3c98e4a9adb16ac0108d6d0f4147f620b8d77194526863e889a0a1e31f041a1834508f254ba4cdc0330062007c123899a9eab173ca39865728063d069b5861c9afb43c42e7818b29c935861fc93df06ea05246924d2787f2599c692836e9a0310c43cf4ce380b600d2625c36d06de1c9c7aa440b81c60abc2054c4986863d025fad5b51529102e20589948e174de43858d8697af0cf4625470b8e1629449e749a18fa61f546804723ab3e150a385d3791b0e4de44d08d7d0e461f2ca1386f50e164de45fa8c491ac2354c04e8fdd0e46361400a873f19c60cd45eb87cb20aa349c1169565052a4d626b0c7230e16358400a4d7dafb64f3a6b0c73f0b4a122c541856325ae569a391d3791b0e35846be937923fa1c8cacb51fda6f22682391c6f50e164f3c9bc8fdd19c62f5c5fa8335133a22a448587f302761fc4796927d08ca35d439189e72a5d3cb609d94ce9afb0fecaba93ce9ac31fcc9bc89a126f2361c3858f2d26f235841f780ab2aea35f26b0cfdd26f23cb438586f519c62f5c6b08bf502762674454890b2b4a3a0c545927d1ba147ae6a5843e93cf1ee44f34f2d8fe64de46c390892fb64de44d0870b28ce0cd41da90891b0e1cfcacb802123d604ec4ce94cf1152119448595a72a5e49f4a0c8f2d0f7e1ee44c393d300ae0014a4591fd2ca2027496e8c44a9171694b6454679fba1bd4671545387ee4af2a23c747283b1f2c91e5411aac612f4a07c0e704b5502611d8ab8a7fb053487680270bea17345f8526d867a0a5493653ef9f9651429e7c70b00293c1e3a492bc9df30f0c2004a73937a20420bcc17914e63be426f8f06a32f59b477584db232d4ee608393f8a7531d1c9c6c7c924794de640b9378a69b1f249a653798e1641145b0536d80ba054a9abcb39269f05540025345a786428c6bf533b8cda4cf4b62434f81c6102c1a7472badd604ec39588a8a647189c3148db0a63f08ec1208ab9144547263e486a72391279e3df89e710194c6e1fd8a4288fb11f4bf052fdae4a4e643b78528875f1fa420e83eb28fa538c1d752efacae054a960c6f51b894afe6c0820729e149fe02b805b039549d633f946708a2558a4d0c70b1341445621187672229499624597e0a4c732bc59685191989488633f87c9004256ac244837326363cdc91052618b2e19c291dc6f518e5489e35787bf0be5483e01086af0b2a1a0c3428c2ea3ff038c06883309c63044c1984d878e161fc471886f51b0d109e2138808911b30bc4464e97a7ae19c264bc01b0922325c74b51fd8dea354a8f5c6f517e9) (q (ReplayFast.packedGroup 6 0x22363108e4102f65d94173803d163112c64e5862107e256847738f61096217cc3e185cb0b9a0db45f8938b1c223c6477844b187e25684bc391131c225504778431f86fe567c1f887cd09620eec779831f111a4a1cb1a836127d60e54435920f26c215f48e85361afb225d41f89635029e27d41b095670fca5c1a907d20f26c215fc9ac53eb911a25d4bec83f12c6a053c36b83bb1de63d843a585a70b2e1c74907c4c32ace19ac907937f9d3a426421f528792ea0fc47b083690bf617e433587bb0b9617348ae8bf1250d25d61dd8eb712e94a1e3a585a70b2e4a1a5fac7bf0f762fd2943d287085a2042943d089087d22361f88ef32452478c943847f091612444468c671a3a2eac2f88709205b3c6c8169180a50f0eecbc383f11de63d842a9874b250e392c3f293dea50f4d84907c42d2dd9478e8f191f58d523d828f1c05f06d20fc47798f610aa61d2c9c28fd105ba2ae42fa866b087e4adc8efcea7023a395a633c11327d50c7e1f8837f2b3e12c477983bb18ce45241288f6122b258d48b295ab04a248ac18f8670a3a31f9464f431f88720c7c2ae874b05ce5d940bd5165a97a19c42178812a2b30da42fc91f50f761efc26084bd2ac6039c4f6514980423844907823b04824dfa633cc672c7a114471584bc9bab478c8b2871123b5319e7b083f11de6256c2f88c6708fe12443548d1c98cf0fc4779895b0be2319c1b987bd0ce210bc4084c6787e23bcc3e6835f00be319c6ea8395046e5dd47e88f2a9bab017c4ad85eb0d16091a633c05f1c220fc4779895b0bd63d841dd8e9518ce0e5416e82d5046e5dd46aa81712a3e4b746fe91df1baa27dc8a4826f22fd319e1dd8e9500be256c2f58f6107e21f343a58727154215642a681712a3e4b746fe8c670ce141be759811d1cc5319e21c91df1baa27dc8378fc123a2181c6334dd59e261a3c75286491ba927de26a89f69de73fbc17e96a92c6912c61f88f611dce12c49c5857d2f0e172c2f9866b088610f4089830d2d2112c61f895a11ec21f3494395670cd6110c21e8113061a0cc425882cf050e38448ac857f0af646843888ef2a50f3d8491491131c2246a47da866b023a4342889c3f10d5211fc2488a2d27a248c46928e4b142d3b9e1f895a1232e444c4b7c96f250e13b426f8ee6a50f3bc42709190a2271f34b1e8451097a5584073866d0be20dbc9439112890f17c423d84869a3b0eec1f88d1d000e25d2ad0cfef05fa0dd2acfc63f2c7d3a7e1f8929725ea28b474f8374a32f465c77891a509aa46727bac3f12e860cfc2088f74ab1730bc1b75589a97a52721bfc37f0c4258fc667437fab8a0dfc5b15577802241043f6965686ff55dcae2864507e256246398b8106fe4d34ac55597aeb62042ac5cb8d16e62e5c2c484692b661464ad055898c8a56249a6875517022e345d28b73172e1bbc253858908d25b3aac4cb8106ff2e341bf8b9eaaef57145d552598cf657f28d6c36d06de016c90b44b5896a35da367c6cf0755463e1878776a3171f9471594cd102235dc33a50ed97520f044005083a33e44bc35e91ac9dd711b48c590829c6f57145d4496fa34a3bac273918e896325bc2f884b089e31bbc2c4846909e108e611c844c9387173471b42399386122c3a290ed24be015c00b823901660354083853124b155a63138b849b2f365c3128d90aaaf00c40c95549926a25347f595c12c755246607817d1bcd38b6a4889f51c5944f633b913c99e308941634cdb99e2189c66d553f89163b0aa9dc62511e93d567aa947327ea06449b5866f268e1872124c74301260922839d07312793d06a398f4127e954e612a8f98a87750ec40954e78f7a40a4743880ea647201ca734db3a1da58d42488d1c9acb36cc3138d649a474c8c691489f94e61f1231ac48b288512c631a823f113e12c487684911a4911deaa88477046e271a243c48706dd5486a9e8014aa3708c4a634d518da2187a556d60b155a11fc6a8550d81020c8c7f795eea77f052c0a2898696732ce45bf4f578c723ae671c80db2861343e75c84cf1de11e260718788913f0fdc7ab889f064a1f0412b488d8c6a1d1cb66849d0d6612444464d0d9a22343468794e519fd42a607693be890f1f0c2434775a2b61dd2238c74108e133963dc8ce4a113103485446c19d061b02529d08914a54c9607f9324a7ef4fdcb1e52df8f6e4b7a53ac02b14e927ee23e89fa9a3f347c7614a738f7a29ca761caad1d854ff655693fca9ef07acb5854f58b4a5b1aa6fc45529bd529e3f394a6924f0cfc493520b8062482a23ec68308f93a1e1ec8e869db7172cb0b4e259a963892416c7d91059358e7518d628fc31f8476d48bf8f9a22fa820c33f208135ce75b8d72a77f01149df54f383b65d3253ac01d14e9008e0ea8022a36f15d48db42e98e7a0ba25bdcb7b174953c6081957690470234411489f8c6a227a6c1d54f1b0553963eb962a9aa335446b054e3a322467426491a4a9af5d7c0b8834515a9533e33d94ce9a3f2ab468f54cf8b6e5c2cafb54bf8e8a1ab2a51cb470c4a2d225c4c627171112363e18361091935f69fa936b1af93f2e7e5852b01ca056c547548b902e367a539c7c314e61962a3fd0290dc1519e02e849aa81311b42358b64a7df039481d4f2b8fca3caa9efc7cd04ae577a9dac7731c294e7e23b8a229e5727d4795537f86d2) (ReplayFast.packedGroup 6 0x44c1868330952b4b5c9734a7f80be125a231c2790a92118a51ec23b08fe1c421bac05f0be24fc2145c3f10f9a0a2c51683750f7a29fc91e8395152a113c51e8442952b2044218914f0ce129fe1f8828b06ea28b41a192312e860e5496f8a7f088621841734a7f8f821ef419592f52ac600b48a24a3d90c23a1c173428b85161f3491e82dd089e257c76348bfa45605e23b6c8170fe91c46692958a87cf0f9ca95428b847a08dc11f802907e21f3414587110e923f44bba8497157222fc228876d0bea0d8c538476d8be24c7a145c6bb047a08dc11f802907e21f34388844f2c06051c1b1876d0be61eec145841315291db61f880292c06110c33587cd028e0d8c00a81790fca0a2a388d45300511aee3e682dd24791ace91595610e69093e12786bb0d7a467a127d1230d7244ba014c02907e2093c19186b305fa3fbc0408c491e5e0dcc00380d30f820ab493946b3849e00a41f882fd2b425aa406e80812e8631241e0806701a6042c0868645199e0054708825b22161acc13291808d6744fc89c84c9228d093e01483f10f9a51b401483f1049e5d0c62486b30c8a333c7498e110e251ace127876c850b448c26a912684eb1ce482a424f80521accae28275199e093c21c83bb0c8a00a470880151e364604137914b1d2a5d944f6868706321cd4b41922b0926559a13ac0290d6657146678711049e191470891a91e360a141399181229610c494b94db2d9609d2233c3150559093eae280290f9a093c1b4835f0d66333c3228e11002a436481a9773034a3f0c02b9281147a119c39993bb0e7a02ea233c7b90d0e4e742334a3da45642c4ab3424f849e00a4359c7391ec1093e63987112b8a333c1f88e111e364364221907103a246a41f892d71f8600e4127872720824a5c139914a849f0adc11e89bb034206948608beb206907e612a83bc805307e401486b306463cbc1f88c492b423fbc04083c106e6001c068832f0212191466793fb0566093c7c48ae48d6707e4014974307e2312453f817b03f200a4ba183f118921acc53f8439147a1cfcb344a7f84be40dc53f47938e261c0c3c98c6e8f2f4a3c81497088d670fc40fc80292e86312436d876d199e19143598796947b00a43b68a3d03f11ace01481f907e21cfc35996a30f821a0c1b9968b2dcd28f666786450f2f1e5c00a4a25a38e470c2768efe8f2f5acc3818793173d1db61e08fce8db74bd481b843e88230d8402e899b093100a617e81f907e200a43b68a2508220d7c21c86db0f3e51944cd956112b6005236dc1f907e21f3451e876d144a58fc66787cd07e207e420886db06be1e5cab380148f2f4e2c2be84c32066266a36dc05f147a2bb2208c76d144a19b43b68a252c7e333c0fc83f10f9a3d8439f87410f221e5c625849320f61f0c3de833f2f3e005436d8410944b07e41f8864507821ff43de956b18951db689a81f885b3081c438402980520f04322867503f20b641f8843f226a16c42ce9088882309e4ab342d980520f043228673005210b4b7781f8805300a40fc83f12a56110c21e969f06de4b5c74389bd0f7a1ff43228ccf049e2bfc57d8aeb15ca1e4c16c402983f20fc41b4805b06c654ac21e8153189600a401884112532417490a876d199e5be481984c12ace289282ed2790c8910461f8843d2bf210443228ca30b3a19ca512cb5d16c6289459a43e7940e0f9a739c2511ce54146267914286fb437c7c982bd22210de68288379230e41721bcc37d06f24182828d05122651c4e78d8713221507e60fc8c732c7e2ea46c5c817174d09d61dd8274878f0f1c6c54fcfa9fa28b2639d5c50c892dbe5be8b9b1726576c5b74aedac2612621bfd297253210ea0fcc1f906460dfc3f88ccf0c8a0fc47f782fd00fe02040038c490036034c068810902160ad40c9824f05ce3e247e74467a38e3c6cab384e104f247720fcc37f0fe2333c32283f108ce48840fc84891e36442cba1871384f6460497a96b283f307e48fa84668d131f3440441f987e2119c910837f0fe2333c322848903f25d0cad5825f2d6507e6233837f0fe2333c2448645048208fcb4580bb1f8607e4583971715d907e68e38f1b2ace138491591dd23b24e2c2be8539006216cc0a98111206a07e486c446786fe1fc43228ccf0912005423392e506fe1fc466784890c8a0fc46248f1b0f9a471cab384e1245647748ec8279271615f43f2868918e6007c64f92ef06660d04a73837522c60ec43898e7b102e25cc517922e88cf483c00a8f1b0f9a471cab384e123ba09e49c5857d0fca00cc00f8467193e091c1af82871022044c94c8ec6a5cb124c943d6331ec148be4b2962f16fd483e02f849309320e54b0951e38062007c0a951d189c24e2c8ee5173849e45cc5768af108d22bba8a7d407101933b640b8ceca29320240c7874aa28b1ef49da86da8e230fc4a6b833f235912c60bc801485970b2cad6439187e20cfc3f683a708220cfc3f6839085174f849178c9e84eb0fc43e6957684a30a2c258827504a10a2e145827325ca453c38891449e3f19ac221421996c22d74583821916893b5e01d80390009094676b8ed082f305e4128488d80ba017c1ba44b19e263b7c3888f1e863f0dfcacf83f1063e18842588ef3111a45242f985cb222719b49c58ee79e3255b2446c62107760fc4779866d2452478c44687091755)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a22131c34107e25514205887c841f098c107428b87e25994aba938484c71cfc34286b0841f1cfc35887c10d06083a00bc01704c60e041468263005208641dd8017068600cc00e83c11a3a00542f8849d09163a4c1e3875516b2118c4cb828b1a5a33a45fd8d711ab216a4627446390c621f4bc48674851b098c00b828d070308ec00a428d843200bc00e89750dae0052145cb45102e339c6ab8c4d17f216a46b742638052086400b803304c608ec1b482170422118c9c2828b0bea1eecab1963d13ea256a145c029002e098c11d8463270a08641e08e110426084411b8225077600bc0b8834307621f3431085eb1ec25a0c91685530ab20a2c3e787f712e625dc49a8889128a4de423f8d0d051a58f418e8380851b0a3412a8b988703477c217916d070227dc7e08b1088ff17ac34544638432098c1b480290bf600a410c826306d2510c1e08017047638441098211042e08dc1dd802f02e200744ba85db07e23d848ac85f902f22fd4335846302f25e2405d8c6723d205d472b8ea7008203bc812896f25561acc74c44638a924eec23f4263802e098c39a8463270a27d62a98f6088c7098c39a80290432005c019801d1a3a17c424e848b1d26319c1458463205a205ca6a4735802e098c01482190066007468e85f10cd9098e00b8033005e007410c897507821b5c708826322260c7a248d38b0cd90c7e8e3956723a23c6a131c0290432098cb418017003a25d40198d1d06860fc43e6831f0e4219ac23fc5a708f7165c1c8cd7f29d10c7e2f6868a84c708644ba83bb07e2098c390866b2f1228f49bf42638432005c00e8029006634742f683430f9a1a2a00bc0170722005200bc0290432005c4ba826300be0da455c85f50722005c131805f0432091c15b802912ea2ae41af8369078238441dd83b107e21f341a986211ec24c5416e87490e7a5dd424b93df051605c472184510f9e1fdc4b98977126a25149bc831f1d2a34348d38e5702ea477c6fe8041085e19ac8b683811f5a27dc9cb90be863f00a4131821912ea005c02f83911ec20d7c12387492eea1f34795426388fe086413183bb04be39040bd4263805208641dd83f104c6007c0a783730f7a1f04a088e4a84c711fc1f88029043225d418f97d9002e0e441dd87cd1aaa00d44fa845108f6392c4ad92291c823d841319765060a0b9c39a874a84c7256c13186e088ff00a410c83bb002e0f041c88e1112ea0fc42f88f6106e61234248801f00b2165412f817b087241bcbb9847f27f65e246b445958f821ef47259563281e42da248c97507e20dcc246800707765f6418f83c11aaa38346fe8e4b04be05ec21c948120de5dcc23fca2104d20ef2231c48905150e4600b8029043211fc2488975185e47d468e4017843225d401480172fb2165400a8219005225d400b839107e20c7c54a85f9185e3d8439084630b4e165c3dc8e14952b08644ba801707760e443909789108228f600793589083097c0bd4721843245940bc45958b2a053c36b43819d320e0476a43918432005c1f8802912ea5f643e69635029e0d84795431f8f86172c107cc2f06e5005e10c802906d217ec10c83c1005225d41b48017048238441dd801b02e208f402b80372886176c7b091590bf21eec5fa8e95063e0e443879683002a05e4bc4866b032a2034390876f0b6603ac4b786b31c7639fc7318ee51d663b7c107884092df419c8108dfb2556434a359c4cf1ee241ac81588bd255643521c8c21906d200a42fc87bb077645647b089750e9600545728178863f08641b48029077645644ba8017047a090418f968318ce12c218fc219085a0eec014915906d217e45fa87bb12ea005c120801502f2501c407428b84320ec418f8e3684330fc4ad0828b072200a410c83f10e6e4af21c8c21900520fc44b786b300be0e446b98a3d15291ace014896f04320fc492483751ae61c9c8d5968306fe580c0a78aa126ba1acc00a817918ce3b1a54ad6832c2925be035839184320dd63e6964884330864145d743050b28b43de87c304ce0fc43e68e9f2f3e10ea128c2851d91086614583911ae6086401483f104a2017c1ba8a3d295258521bad57506e909461f8839106fe086401487cd04a217cc3dd87bf0b9655d4ab184c1002a05e49d58ec684a308641f8828b00520e443e682512aea0052128caeb04a255d48d588bf82f255843cf425195d622fc194943906fe2bac31f8e4d12de09446374391843200a414583f100220e442f894a92aea58521c8c21907e255d41458029072217cc3dd8f7509550e46014863f04320fc41458011152a53d428f87cd2ec246ac5508391214a13045298fcb0a5e2bac0bc8ec71c9a39ca575d3ab1e3d0866145802907e2086402f8aeb1ae628f414580290432017c57692872c292bb61f885f100220dbc6b98d25090e3d8423f874a843300a414583f12c06051c54a82190be6172c0358d7317e22bb26b9ceb70e612bb62f987bb1ec20fc4b01814f048e2bb43a5802b15cb169c2cb8e1484332b940148aeb07e2580c2f6828b152a0d8c112837f15da08ec6398d731d0e547c763831d04322d7a739ce7316bd3a1e0bc84c301ce03541988ec69ae70a2c57687cd0cfe1f943e24c73855e0acc06980e301ce35ca637cb3f076e2ea2576cf610e96157491584b095d70a2c0354ae585160fc43358443087a) (q (ReplayFast.packedGroup 6 0x814a52440b802e25d420544918aae4f12246c5492789121e2f896f888ff18cc24944119e8e124a107c20f002900a6014842d069f4f0c00b4029869e00a2131cb41102e2d0a014c3f1087e098c014836907820eec1f887cd25324e9c7b086710aae1042107c491041e13bc27184e91df90f1eab38f1923323b9a131c263069f11fc00b42638ce200a41a787cd002e0d7c1b4824112ea08ec13183c70816118e970857f2861102e2d889a4878f3d1c3408739284a4ab21a7c02907e210fc1b480171e8e0d7c4ba83c10f9a124c205834f046e0f1c708801508c6121c0bc820f0c1a182480b93e10d221b4481e4463878225d41f8843f08160d3c0148237078e0eec1b49299277210462469772878f0f1c333434f881600a41b4801707760fc421f9299044a25d43e687272356513492592a1069e10443a58808882319c44048621087e3d1c9c9879108c64fd400a969d0822395c38191c088232dbc6ea904702ea395c75390252382257457895db15e90d3e1f8843f00521c9ca26840b07764a641b480171e8e0d7c1e08f55082249341a78a688823124c00a969d22e6397472884e509de37ea205c3f10f9a59540148369002e3d1c24983bb07e210fc94c835f07821f3439391ab289a4a84a368e110816104400a849d02f251ac25f93f501ca0654bb983bd1f6209bc728449d805246ac3e6801706be0eec1f8843f25320f041b48727289a4a84a36840b08224f547a384932b4a3f64b4e80ff2ee51236b37817488231fac34390170dbd102e49692a5097e18721e3c5b10b3a41dc6a5968c862308ec131c67f04c50a3612a8af881ff22f472884cf1eb2001407f81a11fbd098e70c85d1006903fe7f884cf1fe500a6014968b0776005c1f880ff1e8e31242f540ff8052005c07f86332df256ac35787bf0f721a0c23f83f1087e4c2413193d50ce1098e30f801681ff005c23f801700520fc421f9309243e1abc1cc96f880530f041dd80170bfa0fc41318e1108165a0c7b08395051a18cc624802906e6001c3e187bd068a00541598595085e4d1c335973b0c3e4c9c92280ff062212342ac803d162e205c58c40ffa07e3b947528f131dee3c5c74c8f1d01fe0be42fa431189c20c42014c017051a18cc205839507760fc43e6836108220f1c10381ff110a19ac94d855d02f600a403787eb19ca405c36c43c787e2005c146863318920eec2ca428d8782098c708840b072a3d84b4183bb002e0fc41468f47000e312400a849d0ab2155c248428d8782098c708840b072a5a0c1dd801707e20d841e38c49133619bc21788852536127414685cf0c2e4fd224ec2b3007a127438945f580ca4eca205c017081618cc1f88c49077617ae2ca847f885e4f0a205c3c104c638441dd801707e217ac7a3837309260d1400a847f040e4d1c20545eb8782098c70883bb002e0fc41e38c49092616541038885002a102e2058491841e121e24384e509ba3c5a243cf0309d64712205c8e90b650f1e1dd87af002d098e54183f1081631244ba83bb0f9a098c243800728da1e5c2ca81ff0cd627843cf83c72eba05ea243c2630816124c1f88c4912ea0eec3e6836109220054a368797133616540ff88610cd6121a2cac6db02f512461b0897507e21f3489a88090e6e118c36e90e70ce1098e1f883bb002e098c1b9834508fe4d1cba7447f887e4a84ba7426387e2102c62483c10776005c3e6913508fe10fc43088090e6e3d0413180150566124424e803d09de19a224ed593163112467c48792891b3c0c881827b22e9121e0bc83c72d0111fe20583bb07e2312481b817a88170e6400b438180621262188d10904f645fa014c25f043a405c25840178052005c1f8950c80535714014801707e21f3418882052a1e4b54322814d2c16072c44691f9090e5202188c029002e1914205953f002e00a4322897508161234188814d2d8a0eec3e691f90ab2155c1c0440b802e00a4322814d12ea0fc43e6840b1d8636cc354880888170fc400b80290c8a053410281c52d8a25d41dd87cd23f2102c02c90b129021b54110847f262a585223fc645029a0c4400383d72929102e0a695cb22ba46141c0d1590961009e2498fd1270a05340138d6b0be90a2e0a483690dad08668c283692d89083e512820f09be138478d420f9e2a139c8ee40299e12005e1f880291de60fc400b95750052083c10c801707e20a2c33396652c290a2e1078219002e169489a96148433083c00b8219077600a41f887cd051617c41b987bd06860e0412f817b085a393440743819c9611442ca428b8052083c1f889c70bde08641b0814f002e1f34bec897507760a2c720817b14e2097a107c017043225d41dd802907e21f34107836928da45642fc85fb17ea172caba8015081611fa107c017043225d41e0802907e2083c1c086210be61eec3df85cb1ec20054310866d0f224e2c36c8a531dcd0e061f88029043225d400b820f070200521e3c79f0ec21d8c074820702290e063e683f1002e00a410c838112ea51b4b1a85ed06c20f1c617847f0b3a16c4335868b072111fe45f84390ce1118e2ce85b10cd64eac8f543c78432005c1f887cd28da00a41c08975078e1c84205c59d0b6219ac1c843c7afb20fc43e696350066053c1b089751e550e0610c83f10052005c4ba820f0be6172c00a84912acd0a361f8843f10c6) (ReplayFast.packedGroup 6 0x2dbc70d8b6b17322cf45888bd716951e4e5be8e1b16f11d8e24487f712e624d43b18b6f171e5f545b447639b72386c6db46d9802e08942d782412436005c2d7873f2b5e35fc4d083b10f9a4e9c99585ab0bd60c747f184890c4220443fb87b912e654bc44a890508ca1b645528b7d168e454c58546d9970657445bb42ef8e0a0fc41b78373044a0ec4177901d0db25a0c3b082219c6e08845d547618e5e205c5ce955b174d1b661f8837305de1c14112828b0ec22cdc24e8b7b17022d445c68b9f2a221b623b0c70505de0a2c3aec6bb173d0bbe38283f106de0ec4b4582ef0e5a1cd671b85a98b52088657f8ba516a22d0c5cb822116311cce07180e5082e41a2396c72d0e5f205c24e472d891226843fb89731236205c3968d8b172a14645b842ef8e0a0fc41b783b12d160dcca2682410476005c74a87cd0e721c943b894b925fa4e640188515218605c40cc91e510161cbc24e881705dd1cbea268e950e5e0bbe5b98aff16a22d0c5cb82ef16311cbe4d087f712e6246c40b872d96fe2e545a7916715f91c96b92925d10251c1600b85d18ba226e21b0ca6f06c21ee438247218fca3544970471395ee2e643978b848dbf3a24842887c88c71f9c2318f57286219c400a939d294e4b0c0bc43e1974a2eac1f08b8c84430cf40be82208dbb46748c88d0f29c5197632e852b01ca056c32c43bb894e0eea204c4092eea4b7206bc0d71b591b6619e83e08daf371c33e82848d9f1ccc396877129711b0e4f3915b1e6d165654985948d772d0c5a8833d0d672d0c5b98ba5171a2e043ec86790b6e3d122f5c21f14de17ac3dc92728b5338146d68d1b1bca31e460b8df30b523522351c86110d619d2348d1f7049a203a345c1e7102119a6156925d2e05156e0cb81eb10210bbe04e866885d30ba402a82ee8437497c02a821b0166156c06a91b88cd305f4558465382423fe2319c05502a517d62de85f486c31cdc3ad836114de1e743dc96ad24e50d86537897f06c1187eab48b5a8c2f359431286291add18366d28ddf05c637122fac17d0ca517ae39b875b2e021e64b56803312fd174631e94a083eb1c9453e81f5267d12ae3f284aa8b372c3c93e8b0a8b2b55142ae887c87bf0f941ef887c8ac717cc66893488abb038c15783de8a3f36346ac85191af512ee7dd947e896359f407444ab8d0e5e6ca4d43df87be07ac1f2449d9b3e2eaa248cb9f08da2e0213cd4bd04f21e6223fd333242611fa246cb5511822d6a23fc5b10f41102e2d6867486c7053c1b14409a9a24fbc76043c19f5602dc0689290877719e436194770d390d863dc836086c72ae49cf402983ca00a21b0c7370eba1cb21a7cba915fe2e345cb8b51173e2dcc61d8b1886231a84a3c846f1b490a2e40b8e4f17162e8c5bf8f6317390a166028dbd1a6a365446f8db48433370c93e8de681af11bc6e640a98a0a158a00bc017010204240868670804f0b9c178873d21c9005e05480172846009c20092d52a1e0fc43e691f92c46035c1888395050a0cac98d8d8109760a2c10c43118f9a0fc496a962308020c341028331022619c2142cd61046e08f469342738cfa20b2110c74f1acd02a6013801707e202a4ba180110a3e09cc3f7833f0f9a0e5411f8285208246b42e9861f04420ea2142d3df110d09ce1f8802704e610ec00b80a90fde0cfc28f80112e861f3414283ab04220c44b42867f15ae4bba188c0a92e86005c3f78027067e0a14bb083aa850b0fc400b97430fde0cfc28f87cd235a171c4438f49245a1a9c1234273802e02a43f7833f2e86009c142843104e612ac4438395047e4f7a142c0a9004e005c14382738fde0cfc28f80112e860fc43e692ef235a0eac67294da81530fc401382730152005c196832f1ae62692054c02707e20a141bf8ec7050a1aec1f88027015209ce142837f1d8d02a613983f1004e0dbc142801725ae4a5c4e8834f137a10c4054977284e70a146b98027002e0d8c02d9585069e10c414383112d1609ccb7c924928610c461f88c4a851716cc2bf92e0850b009c14242878c6619ba139c7cd062102a605489ce84430cfc3e692ef235a1b3a10cc493096102a67288273077900a644296e502d9009e01489750782005c3e6802728c23d841ca80a9142a56141028113091a124419893f5267651240718e25252102a601380291ec23e9c00b89750052009c7b086d528c2035cb4583952d060fc43e68143142a08148a485570a924fd420492912891009e013802907e21f348fc962304325b1417080a884331f341f880170052009cb11843923f210b40a4948101520cac1678995142a16cc2bd978927ea4232054cc671429009e01483bb002e0fc43e680270152081436a91f92fb6035c35486a30e72086414381c484331f3400b942306c2570cb7340a9804e00a41dd801707e21f3405482050daa47e40e2931b04421ce4143821914290a1e00383730f7a35f4a4a40a98052009c4ba81430515009e0148017015211fc01340a98052285401480170daa08144ba83f10f9a2024205849d0aba1d2c2ca96c50152348417296e3050e166c1b987c10afa5ad22cac3f10f9a005c014880908161b5424e855d0e965e2410283bb06d21654019939327ea4234083817b050e0c5c70982608abb5e24102801707e21cf410c8f9f0aba5a940e2455d828605247b4449d8052))) (q (ReplayFast.packedGroup 6 0x2ad400b42399a3e2ab49fe8ec306be4722111d47928ee3e52105c4152de1035e00b80d7041612e400b863900524f2430e420b81ae285c014c3f1002e4b849e186390636105c5f18deb0ce600a425a41ab8ed24b820a7c28f0a2a4e6206bc0d7208a035c0d5915b029d06ae11c82230356095c37e849c835708e4111820b01ae06ac1ca96e92f261f9414282571c6e0a2c24e867b002e5ba471583950a5a1f941308397172d09863f2855b04c10a166a38d351a7a34bc1cb8d40847308e406b81ab072a5ba4111979304160a1412b86fd1be6305c6e68e051b5a05f4ab742859a921bf46a0423981ae06acb748e2b072a14b4111820b2a1208e412b80171c6e0a2caec82851b990a2e1ca8b72850b19ec3f2855b2a125764130ca9b180a36f414294cd02fa14643c090bc84af035c0d5979304162e7a11cd5091a8e34d469795d92f263502111c20b01ae005c31e89cb2315082e06b8017041608668ad94cd0431082e111948b03560e5406b96e92f26088c24488170fea39ec4b989351236082c5d38e4f1fd5088e06b80170c7a28ec8c542198ce2085e103871c841734fca4895728357035c398814f9362005ca668e2b1aee19c206bc14f226a095c1058219042e053c1ca87331c6e2d4411c901d173e088c4a4851516860cf406b8bab04c22dea06bc28b01ae09846f08da703550a2e6e38dcd04c33d4c5308f2884af053c10b83950516053c11cc3f70f9a51a210bc14f0432285c1fb8f07002e1f3491e863d0e8611dc351873306c600cc1a18237042e08e4173829f17c628e211cc32708722f8c33a40d79c06379406b89c084472d0c1059509067a1aec5bd867923da2e042378b728443205c69f421986ea053a10bc25707ee0db411b87108417082c68287d71a29082e3ec87db1bc1053e1f887cd029e29cc1059683274e08843e683f104164e9c3b682170f9a0fc410593a7203a5a0c00b8731029e0d0c3e1939f14e60ccc3b0872f134239ec4b98971043208bc40b8c7518be533c632421993420bbc40b8dc28417053c539820b0432085c1a7421984161cc400b814f06861f0c9cf8a73042e1b4c1998b97173e107c3598fb7045e0f82105c14f14e61cc41f882170f9a1f0c3de9739044608e49e9820b23fa2042105c3430566268439880170f864e7c19983b106be098424487f712e625c449a820b0612086452f88270cf631c2184c22f1c362dba105c2ef04163162177cb8f0b72209c5cd867d1731082e6db8d9117fa36c4698820b1b8108e61118731002e053c1a187c3273e29cc18b42238e62005c0a783430f864e7c10b86d30515085eb458223042e053c53980170e6243c439a42238e62053c00b87c3068a0d0c23c8a2314e6085c8788316842f053c3988345002e0d0c23c924883f318d411c414f829e1f34177801707e21cc4516872703f2085c1b741f985de053c1f8801703f2085ea9e8c4a83f30fc4177814f18960bbc0fc814f145a016c123821723560fc41bf80170f9a18f4776880904461d2c763866f0612081c19843678eb65052177c14f03f2005c3988a2d00b608ec1b18beb02a644c40fc80170e62053c516823b06c65a2c8f182ef14a21cd418bc76d0e590bbe34087390e4a1b3ca5d92fc829f25d400b82ef029d09867db8b3717ee2deca519631052a08bc12a90da8433314447a8c56829f07e40a7801712ea0d9c1d881370f9a100c13096831dda088480e87610e5e39ec4b989050b3608bc40b821884c307e41b3814f12ea40741b4801704c2478c549946704be0c5c5d5875d0c423edc59b8b7b0a1e0c8412a92ed2239100e8b7836e862f053c1454261a03a1f34bec836f187e0c5c58c8b9f15fe2d441308b96862f205c58b8b9d15fa2d3c5ca8261845e05f48484223a5f6102c90d414f83f20d9c3e6934d029e088caba91e3002e0ec4399815b04c21cb42d490ec84c3197451b865b0f7637da111c7391011053e00b897506d20d9c3e697d9029e20241b18485130e1ce451187bb0d22088c130975d062d0f4e12f9765043a49ca18bc317101d07e60fc8ad486e7148c7ad41f983f2285c00b82ef8b5619c46b48207085e128a0fcca1703f20fc41b987cd05de1c9c1b7c80906de1ccc3a581930b46428c680865886df0dbc38f880d10264ffc1dec41703250dbe96e89490f76105c40842ef942e07e41f88373104a0bba1b0cbab0de22e92177d68b07e2005c3e688090cb2195c35487392ec61ccc0c98031272619c4998850c83f30fc41b783730e0a0bbc1e981f923561f349d38361069d07e61e980171d2a08942d7823b048202cc90d80170b5e1cfcad78d7f0d261de426387cd274e16aca0a932b0bd63f8c3a6902910e20c7421c8621102207343dc87cf2a5e119423c86d703f254442f0890912d622644a589310e1a0ef4201867d14f61c5428c8cef067a34ba201cc77182a01846d543bd9a7a31ac8a98df083f3192c20f8aa51212240c40c889924de230c36c89bf03f21d8c1de8f6d0606100c8a98b188ec72efc8a98be883f3380468c81f918291b66b68817716e647bc5d446d78dae372a325cd0b1bda34f46358df104aa0a5488b43d387621f3436c91ab134208949d3836109121d8c7db8b3717ee2decb2294a32c620cf433d9479052a24cc458893f104e0f4c325942a8ec712244d087f712e624d43b187930b72) (q (ReplayFast.packedGroup 6 0x5d442c581dd10be5ff21bacb2d2b521cfc2d595a706c61e6423286390e9a49449e58cbe86db053431086290c4a0d8c1c78c9a86c71cfc2d596a30b5e1e6433387b907520db21a2ce930faa0a3cad4823f2d6e05340a483750fee25cc4bb88a3128a0d8c1a292e10e9a274c97b93cb14c50d160a487d50fee25cc451899d120a1cfc3e4833f247a0d121b1c1490faa1fdc4b988a3133a24142d596a32b4e199c2328aa513ce0d8a1d4c5ab1a990dd61ba8621072f1fc4667838fab4a4b843b3837f056a4a3a1bfd3c325c2569491f8731048242242d8867286eb1cfc2d596a30b5e199c1b7c7b92b5e0db68448810851f205c5a0823f102e3a4c0a687c906da32e46c995271806372462f94ef013a08b44538899058e0a3c14a8d3322f647ec74194af0e665b821b6c14d102e2cbc7498817174e08fc749881715fa05243ea899d115625e43fb88a124de0dd41b686211d72367a1b6d5ab08ca0dbc10c836c86eb18a43108d570c2e1d546bc95a50b7247bc0be8d2a86e3205c1dc83b719150dbe09d960d13390db62dc8b9486d70954116809d1ef10d8ea778bb686c30f0c221434387863b8219fc7d521f253ba184c25512e222b44bb89450d923f4c2509388847f08fc242863d244d08fe9d4823f060b0534177c3b705b30ee458d423f902e05340a487c9047e2b8c16c867f2b5228bc17788ab12f21fdc11b907f1e8e1fac73842ef962e2cbca778b4085b308fc3f8814d1d560ab61e1826685435bbc338427d997605f45e5425d991a189c648424183fe0b6211fc14d02921fc41e1823f0481091e19b8cd6848343fc8b5827b1de108feb5480811fde04249918442847b55547e5423b97a2027465642398c42456c71c8c42846f53545b0421d97922ecca778bd8829b1fc400841499d2612220a1c7370eb25052099c1df1cf101aeb9288f7055a039c8ab4011800e4e3c00387e9067e1f34035839506c208f411b86c3028e01ac0088e2b000e1094a17950f19c10046003827d06c200441b48147029205340a1821d02661b8c1508007067e1f341ca8463266a3cca10ec1331d52051a099c007028e0d8409983f90fd21f3421284f32aea08740a48247005625a210ed5870a7d07260bc850d002904ce10e82a106c2001c0a383f90fd20cfc3e688090e9608f411b93150266050c0a6836908c6540c7994133ab0e072411c8fb9006204cc184423993ce3cda10ec361047608fc0a380070fd208e419f95bb05420fe43e68809084a1a943e29057043a0da412e82411d710976b4b825c843b0bbcac3821c8543051c00382a106c10bbe1778fab00ae0f02150c3f90fd20cfc3e688090e7a1ce439382a102920da41239335068600ac1d596870c1638e2150c4252b0e4f943b88f4c84fb29541d7421d930e3cda0a3c7cd000e0cfc0a3821d00d609f411e801106d20fdc3f4839925de46b43df872084fb01ac1fb8007028e0c1413e93d0843b001c182821d0422257ca80421d800e087418282a11526540a150c007060a051c1b8827d871e4f0a10ec305028e001c3f4833f1e92171c10e82a104f90c160088147000e1fa419f806b07ee0d841b483ab073246b2120c241000e1fa419f87cd0c724f64924943101b6529c87a8d4e828f0044003833f0f9a051c1b1836106d6016c1b48153235a04a4a59830520790d8e0a38011000e1fa419f87cd06c20dac02d836902a646b409483a886c35d0c00342b38cd20aca0a3c011028e001c212816f124d0d2e3a2925e86871f349c1406b80d6001a18bc33b04c109763df833f0f9a0d2c745825c859f063c211881085431f34182966284fb5a14407420f93c23a1433a40d7972e14645b940118022001a014c015078e4f54107400781ae001c75b8028800f035c1a083eb0f9a52bc2068007054209f2160c57f10250a8640482cf0da909f606b8007002e0fac14f400781ae001c1ca8341002e0fac1b68341295e084c1f587cd2d164d6c7418342800f035c1a094af04fa001c16a87cd20a9001e13e80d7081a001c150931110c23cba150c0d7000e09f47418341295e0a84153840d132e21f421086de84fb035c1a08997295e0fac1b7821304fa016c1b48aa117d631cc39c92bc84fb035c1a094af06de0d8cad6840d05824d0c1a094af1c8a09f2160c0d7068252bc1b783632b5a10343109343002e035c75b8e830ba20d04a57836f06c656b4b4f831d076210344d889972eca0a3c13e80d114d24924a26822508ca0b041b08b1916e62d0c5d2831715fd0b061ba923b0582225c483881729264b021bace7b102e25cc5c591bd16fd0d8e06b836f081a0fac21f97a5040e103475b836304c2204a1b7c0d70682005c1f5836d800e10344cb8e8310fa218c07180d1087e204c198875b2a7a16521b1d43b13290d7e4c890fa85d30ba4003434f8d0e16d21a2cbb317622ed4ad98bae86870d041f595450aba29a218bc09d2a710c2691693e685df255cace42618ee21dbc07440d784c2035c8ad82ef0eea533400b42ef84c2456c177830901ae0fe400b8205142a16b42cc83908613035c1fc87cd2ca9098600b80d72a1e0bbc38080d70f9a47e439e84f3040a0982177c0d7002e0fe414fd50f040a2854a6685ad0b5616641c890890daa204c3b883308517015c3854285a10229ac7ca42618e66423498a82e1254e05ec84c86d484af) (ReplayFast.packedGroup 6 0xdfc20f874d04761fc40088b2d102e19ec6608cc524c616f438a8c392b45088619f803d07e61fc4008804708360ebc1e9874d102e08845648c0f1a220fc46fc842107fa105c1398df51c5635dc6c08360884326c468887f100225d74bd38df487e310141788dc327861cac6ed42f1882e0fcc39e87690ede285cbae8d7f1b0205ec08082f087a7011c19f87f10022205c409903d1a221fc46fa90992f4d0ebe1f9840d2b4a3a0c20f874d06fe205c6d08d111bb6379c6fc97dd0cfa45ec6fa437f854e1c6219fcfdd007a0b663f882ad940e0044b8482412d1d00f67ee803c84bb34e43128d32807b00f43f88011067e08ee11882d8807b1fc401e8011067e08ec11782d88477205c615403d8fe2004419f8047007a1e9c3ea87d1186e08ec59f89a7208a322201ec33f007a08c43f8801105b108ee9a19701085a43fa01ec7f1002208ec59682ad067e0ebc713822f127225dc3fb862106fe00f412683d32a7a097414a90ee807b1884398820f102609048fb82a100790f4e3f8801118850ebe3f88011160108ee3f88011067e0ab4398875b0e6e4b8452b904507a60ebc9a184172e0210b42188bf3047616744b986730c421fda1d7cc19183630a46118c21067a19e422142ad8fe210a420683f106d6552c755958523fe3a8c008841f061e513c156433f9fba011c19f842086d70fa42068e8323f610a48ff8195005e006c01895791b050cfe7ee90450fe2011c1b583f1075e422c19f839916960cdc588822d2ce24c1c4508621116245c421182532a41108e6048dd919fe49b46e7433f8846118c21f843308ee2fdc19f447798c21cac62c44638fe200441bf862120fa502a211cc3d19aa108c19f862106fd0ebe3f8804706d60fc40088c2719562f3c5968c8719260a5419e83af073232f48d9823d19850ebe02387f106d60fc40088c93190e0cf45968cc90cfa422c65a8443197a0dfc31c83c3075d110e31285b72aa50fc600883e9081a3a8c7ee84291c9203941e183f0885300441e1894686d73f74023836b0843106c40b804718da36846888c0f045a027419f8f8b0c42083a20fc40d1025106e3f88011102e332a1b5c0c70eb61cdc9708a57083e10841b583d3a57a106c21b842905410dae82280470846011c21f83d306d510fe5ee8cf50e5633fa1b5c04708660dac6298d97067d10ce5dc8bfd1812189419f436b88661cac62c836b1b7d10ce630836b1bad108e5f28d311a6e18941ba44218fe2011c39b875b14ae00446138cab179e027421092bd208a031c0088c870eb60f4c664841b04aa10cc7c94421818e1fc4008875b25c256340238cbd196a18943fb8973120a41f4545441f881a4d0a205cbf32e01102604b96c48687543c29284b085130a24a258528847b1724457823d08120d0a202c7cb2c91100e235801487ef11bc350423b926a08bc3798ead04763dfa0c2c2fb03090fc676c843d03fe2fca1f0c31b087d0f1ebf190c2875f055452990ff203641f4117900c8757205c59c4397901a5014338438f81e6223a1c2d3a115e90dbe09d93a486db1efc9df85f886c710141924345840a0fd47e44343847a510a192c20526763e42023cfdd008d0c263dd89c2853f0c949df970484bf0a7c12f42d9878643fa0eec4852b55011e023931b03b90a3e1fa8a3e83bb077402383f5053e011c0a687f104bf08143388c671c7908feacd88e724f9087640b8cae83bb5f6c0234139902e32e2023c139008e053416c4139876e011e11f814d02920a3cad496b703ba33dc0238c8119d63a4c10e93a9027108763108363071e336a09ccc31045a33e43fb930712e6334c451891b23f63a0cab2817719e61eb48f740478272011c3108363051d04e614780471d26188411f96b7072d011e14780471e5e3824ad496b7029a0cb412f87f10685011e1a28e9302920a3cad4823f03ba33dc3fb897311461cfc0a6821d008e5a8c2d7836e808f05243fb89731146531c4e98047067e31043fb8973114604e419a8971115a25dc4a2833f044e316c62e89f30612095433e874d070e532436392e10c0a31521a2ce9302920a3cad4823f03ba33dc3fb8977128a5adc12f814d196e2cb412a93cb0e9a0db47978e0906890db66538bc90e7e308452b809d1f3107761b686250c52188474981dd051e5adc1b18621071e33721b6c28f2b525adc12f814d0fe20db41968f2f1c120d0a1bac13b07090db61b681dd051e56a40a4837508ca569a1c2c7a5226e1fda1bac37512e61fdc3d387d11e5a2f7a1bac8a3120a3cfc2f0961d17590db60ee828f029a0db4310862906c631f21b6c14d03ba31fc1478bc1029a1cfc3e4836d247a30621b6c149029a56a464487d10fee25cc48288ef140a0db463e85af2b4e26942328d9a86db11a49298aa5283e320c3b58c84868b0cb4ad4884083bb05341a2828f2d6e07745e38e93029a56a45e887d502922cb41b687f712e625dc482894506ea4f2c5e2874d08d2494c9708bca83bb3a4c0a4814d051e0d1411f96b706da1f543fb8973120a25dc4a2837512e222b44778b2d2b521cfc3e48385247a07721d4c59d072107769e5874d25c2077460f8c1d2b66308a1c2ccad194211a453185e883bb1cfc12a867d27961b1c3a6806925c2077423286b10f72203c9e99089065e534a0eed2510bc232a464d8a0d0f5a16ec2a28387070a)))) (q (q (ReplayFast.packedGroup 6 0xcdc70d8c7b298108f661a8c2d047a30c479e862115810b8ebd08bad21ee2f5213ec2190e620ab433d870f04fa0d0473d82e312e62534851871d0e66252428a85210e2a35fc4ec427d855a19ec10c873105b20f2cac684a101c209f46108c8f196232cc19e817d0b7a128a13ec67b04fa0cf460d843f192109f62218c91184632ec13e85b909474df47d144a1ab1a30646408c83087f1894214c7f712e624d471343cbab1a2f0c5e08bc917960dbe19e844285b338e49a28621247e1d4c17142ad84320ab43a4941d055a0b6410c83598efe50d216cc2ad05b20d6410c874929f2205c34b8dc91826351439583751bc6188471c435987e60dbc10c864f13c60ebca458e7b06b225ca144c74913c648f43db87b305110b6615682d916590dbe206837e85b30b6410c89e306dd0ebe1e5934485b3193c10c42ad855a086416c8693075e10a41cc8eed002a10fc40b8c74887f1bcc40b89731bc6189c73d442984321f2c39d90550852205c58b44298466205c1888355114e5ba449c843e875f5ef4156c2ad04320b64aa187310d260e641558eed167e00543ea8b890fee25cc3798b1486e308cc3d142ad85b22cb410c954305590b6616c821906e20fa421483af081a553c201834117760dd462e43af88520b6410c83af102e278c56d442986e20864596840387d24d6c1efc7b128690dc616c873106e20f4e1d78341102e317c1ba8bbc875f1bcc4b98a2f06821fda1b8c73105b20864596836f83ea0d9e17183418c4238e4a4542e3902e39ec65c8cc512e616e44828b390bc50b6616c821906820d9c59f82e317763174ad283750c4a318a171c7d50de625cc1714367898a08621a0c21913ba0aac59642d984320b6459692f7167e1f544e988ab12f20b8ea6587f685b30864156c73105571694a56935303fe10c472440e18b4a0384120867081c316946b489dd0e8211c43ce80e10a422fca144c2a7288a512ca478d4a847b2eb41ba8c3084331a4c0a6821884430d041538ab305123b2c0188194843b5a7c155834107bd086610e86ff0912088421687f1047a368c10c8014847b1bfc3738489048a5c247b587591aa5087610e8221047a0ab416c842d044a33b419a8817134e36a2156d6e9047a087411082ad05b30ed467642ad885a089467683351c1e205c6d2421d8442087411ec42d0fe20ab412242398e6e0d9a110c221047210b43f88245055a0dc211cc23905c610b411288170fe20b643e58245080a0f3c91e82dd085208f41888e0f134e37fc1d787e52af50c4619b93ce85b310b41128817048a0b64517836f06222d0419a94c7134e229c455893912f21a843fb846f1b921da4b8983d286233714689907306210dbe40b8e0f28f20cd449d893d19f6242c455846f06dd0b8e21688170fe209141568b2e847308e437f848908c6005410c86ec847308e4201823905c610b41128ae909460cd44d38afa85c70b8c201c3b515d10b8e216822508060b8c19a94c7134e229c600893907ed100e216822505c60cd470794c7102e229c49c86a108de100c5ff814318050b8e5ec846f01be1a845ea893b2b4a242c1718bda847308e437c846317a508e65e083b717821f54216822509422cb470d8939102e25dc5e987f704720f3e3e59427048908e65e482392a762f341e78bca89432f043ea84a1094710b4202824489432f24a9d881717964c2c5e94261884a1fa4130880c893b11bc2f3448d845e0b1a23cc7cb0b92279c44f44778fe2001a231c21f091110fe5d18f3b162d10b67ee842c886750242464219aa9626a49528219081a186a216c3050079108e3cf85b10b3a422440944038d26100a210c6eb1f29107e1d9951a883729143fd440b9d9a40ca1d4c0cd257d0cfe0ed93b285e303f47fd4071aa1e01c2064d7c90191097e54790ab207508eeaab9392807b3f740238221007a097c178823b067e0cac218840b0ed21dcc1d4440b808e088401e82f1081a0cfc11d842d082e285c4a143f180220f0a1d4c40d082e0fd46bf8091011e5124865423b808e088401e825f05e2103411d833f085a105c71f82e1864a0b848fc433f808e088401e87f1002238f2194c1cb024a5a7211dc047044200f412f823b05e2105c20a840d06520814a87880d0ce21eec5f186570686149429596e3065600cc9a843298e7a432491e94f90f62396a178c047044200f43f8827380223be212fc7f1008e088401e823b07ea004412f425da7fe203211dcfdd008e088401e950f040a0fd43f8801104760bc4409825d082e38ac13942f18ebe0972139c3c319450976a87820507ea28542d883a8847751b49a187b1082e4f4c20542218fe2122410f96e92039087e10f97010eb61cdc194832f0f32391c20b9342807b3f7419f8047044208ec1398231102e00f412e839905e225cc73d8621048e2cfc56d8de3066a189c7078015231637fa123c2312f42091c4d343af982635149718dee85e308c449a88a31c360eba12ec23116825e846e48da91d1a351201ec03d067e088411d8273102e08c43f88011080a0d644b98e7b07a61da417893c304ba0cdc9748e0f1152242c30643d3880a4b8440983fd04ba0cdc9748e0f114222a4458890b27224edc30643598462228c1ac92e92a3631ea1d7d51b167d09ce19f88170fe20044597423b84420cfc01e83f30fe2004420695a51d06) (q (ReplayFast.packedGroup 6 0x3b2486386bb224e0f64075806311fa23e44198023000601da304c3d90d7613a489340018d76449c895856b07b203ac06a80870002413c03281df11c6213c47c892f0b1a14cc29d85372242449490686470cc617f430090b72251000606a80d3019a000486381092d2a1bb2274d0a72259002e764803900c6446404386bb224e15ac1ec80eb01a614dc1c7858d056e0aec47c902322224c040af94b9212e0f7488f4001810e1aec893912b0ad60f6406981ef09d217f430488c70046018c000800b1d92042c88c86cd224a14dc1c7851d056e0afc15d870f21be50e488846cd80c63b2435d86cd245518261ec86bb224e03ac41788f90b1a14ec29b9121224a48ac27c97851d9113a689581d5010e1aec893856b07b203ac27488e32bfe23e4323858d0a6614dc38044e983de0f6435d80631d921b3452d860f0ce50f6635d912707b244a426fc4e922590f6626386bb224e035471a86f3225a13b426f8ec92242042c080810908a242dc88c8f93218e12fc2fe860f0c1244ac3c581d5209e019438282f905f60bd488f912f22221b441ec86fe8e0b1aec893856b010e03ac41495ff0a6614dc3238701a41a449237fc2f522221da496f46f9834a2074b7e46f3898e1aec893825122461324b5491208ddb4464373cf8d1d911b8e76491230dbf136c89646d989ce44b236bc4ef22591b4eb9886c98bfe44aa35dc10d1d92044c35d46c787ba4442051c0a301420aec0ce94c322211b0e0ea912a8d773e3488c44819326401a203ca2b2a310b8e1ca820501621d2424082e3080d091e7ee82472c3d18660189775288614a22e3c7df0fd6191218bc3170eed053eb7588a124de22c4a10814f287905a62e381690c310d8e07a92a8863741f41a0936e85db1dec5aa41f5a34a52dc8d0838f1f6907ae0fa87490f6a20143d88659101a20440f5831b06c6063c0568fa50ce2043c17646538be25ae21e0c3c10331001600286528d6700749e346a59fba0d02351c08b27590dee8c4837b20c91a6668d82471a211a4632494f28cd3003c338465da4fe090a327d1ff21d5192e1fa934c8c6b005c58f83b31fba2cd2147c739051d18a68d192f08c4f19fc3ef956313da039c18c84bd22090ea606883a88c371bc4190825525e653ba30bc693002918361189595112e229449b95650f563c3a1a7c73d2f565d941a7460ba97e011a2f5c22d0d3117a626a85d08bcf006480c45e18ad2164a2e8ced700ed1706ae386588b7f005c1e141318f8a48b40988e428b774d0c39f91790a56160c40945b980d202342b792ca8b6b023c04a855e8b5f326425e43938c7a0e4a240c59f090116a658c829516a1168e37586790d8d168629d921105ed166e2b3853513090f6e1ed83508b1f13242c74599a572234c30385751d9e0e0a2cac6bf2459162eb9d86588ac31e54a4e455d961e2c2428c8b14851b0a34574438180360e022a2c55d032a551229fd0992eba49ea291c06300d23ba2290d4bd101913c62bf949c898b113402344b5999a2c62258d1230aea44aa015c0190056281c4f544ab95de2d9c5b28bef16410ee640b83b88243548c09044a3894e13c2250d7630982116c32b449996322dcc0aa936f0172572457f43b98772332a23dc057150911de6aa855e874b08f4013426b846208bc61241218fc61f1c13583a4800b001409082bf201d110e1178231160110feaaa8eda8853430c297441d8a4225221e5c63f25090eee37483ba869311b41e5416982d20d221f5c6232b990f2e25387d724a224244a283cb10190f7e91589b50ac10d1e1a3841d28890f4e08980e90b3a0cc21e5c74d1ebd0dc6253910686df1d2416e842c86d7024c04782ec859f10943f482ce86cf006401684992da90d8eb6997d701d10d1604993bc85c702c41fd947b05c6071a1a0c7f10022091e1778246865b1eec29242e3824a5ae2156d1e12d72497a123c247000e0b641fa935b0f620ab216cd50f040a0fd450a90a30e3a11ea156d50f15ca2852123c693043a00f400387f1048e46ec16e8e3c848f001c349821d007a1fc412342a98066474a13ed6471a95091e10283f507865aec16d92d4847b4c54b5d4229868a0d8c948421d848a00f2003c47705de001a10cc3eb0439001e10c800709125a0c00384890dfe1be410c87f10d2608a411e83f30e761014404815516720f0c710423d865a2a9c00a4229843208a400342358eb61682114c6930dfe005424486e70df200841d782390806167c07082a91a8630446ef872b14723712070c7690955001e3f88007043203843e5954701c20ab438782190fe208a41cc8247046a08f2123c7d30faa0dc4619423d902e0ab410c822904fa091a114c0e1055a1c3c10c87f1045208d6aa1836a8453086415680e107321a4c7768015102e08f4ac6867b0a6609f450d8c2b198258e450c8c951cf6556c14a833d12e608d41148965129a16fc2e085bd0e2e2084a15427d8e821694a5486210fee25cca379548847b563460c8c830c4e10a2070c0e104320d6407083e9081a553c10c813907a6086407083e9081a3a0caa7836702730fa41ef93a681c3038415681392f42086434b8817168104e607082190e920ab433d823d0d2e53e416c81390faa205c64a836f198108f610c8697102e322a070c73104fa0f4c13e82190e620ab407082e32f42086411e95f10466) (ReplayFast.packedGroup 6 0x67400080b702d20b6ca6290df222244ac025820d251a235440f8951018905a688c80fb03e62204964876c815b01147c981bb218e06d484b81cf038201540ce8001015a15541fc81690363481476441699c6a03d40f9888302d2437c13d9119136e20220b4d33d20ea0b4c88c911109624ad2001c5330a9e000a056c0451f2606ec338404582d219c40d89097036e05a486380ad1d920114890805d1c6a07f489485f10a0220242a984930d52099a0fec19d000207f41fc912309b206f695181bd10690fe627a857d212655d42d941fd807203b429980a1107e06f689588832e5906c60b490c7015a3b2401c80ed008a448404b819d02ee43a40e3888110fe0fe4419883b2546028426385331e4a1b5c8944169815a3b2401c8045224201740ce81b1037a425c366904f02462214b7f85fd28e607f48938455067e1dac29985372906449404a852f241a05a4777815717da519a19fd1271d9213ac128860f225107f607680630cd6480c8959129224a1bfc19f864922460bcc4d9857d03f91b360eb86cd0cd644ac89494b510ba21a473386470c92480c89246cd9d92449c89681d7007203b4276876b254614cc29b882f106e449443389011cce191c8ab945f0aca59d489740ad8d9a1cb40229121015a07bc33a472d808a48148904051a40a449a022c04501da03bc3668ec8808b0674000804522521cb4827877324ce0144b7991272246131c2b480cc8ee706747648aa3224e19ac86382eb1ca51cb60229129033a000489589511d922a8c893866b218e075430ac1f305d71cb44404045833a0004175904f0eea1dcc84b8621008a13943b58aa321524a8c2999127224a20d42bd888321d2431c44296ff0fde5dbca39920d0c291dd6175904f033a00040d890c712a23b244be912a8ee72544764476f91061c1636181f285d71c84022819d0ede236441f876d1d7a028489191270a6614e4892920d0c8e1c1484b81d705d51c169b5857d033a000471a81b1036e44ac863946d12fa1c142d9476f833a48cc4418f0b1ca6425c0d890c68edb4a34895476ba54603b497f47639d924a8c763826725ae3e4a3b0c8d3257212a400981608ebb075447f8759910626223aad0591e151d4e02783a08e973b24000883325463e4c763873584ce4c64064472f800214cc29d884d1f251cb6419872ba61e44b2393ce1122591c9690b904e8e4318048954711af6620dc4808835122a18ac2cd85fd0e211c669688ec88e2348ac892470daf6614d4224951d10611c2eabe8b828e0b13f4764462daf8e18b2380c48917491bfe26c86ec89af135c89646f389b2180c376d32925451b9e6b68b8c8da319ac86346cda5f6431a094c15502a204a42f946bb9c12551c9674665809a0e82304c1e51fba05ca2d0c8db1d91115e187858326711156764803900ba17f42c3845508ae114c2289039224a448c12895292485146e276912c871f0adc1c744e981e63d9c050448193fa413a1ecc56b22550e86000921a85e314ec4684165a25205060f7811f0a0e19c208fc00101010406010912c81d7583c05040cd8a76583c75e40c5823e413a056c5051fdd0296962909680874a7c89440238bfa4ac2005c023224d000ebf99124800344ac000912300063e4c00590c7021e446408486e68017021c03486bb224e15ac1ec80eb03aa002c17892cb019a3b2408580232231002e00586bb224e15ac1ec80ad1d92042c88c82f905ea447c888860911fa23ec96488e51076010c892844b0a6e5cc44b0851b0c0e425c323904f07ba066a021c6bb224e03ac0698729018a010c86f82132872059415b83dd0d9a0292062c5330a7652ec2299120815b075435d91270ad60f6407580d5019a23f4494858d0a6614dc29d9125224205048ab400b8d76449c2b583d901d644bc005911902163b2405691250a6e163406688fc815b44bc005911902163b2408790c700d20f6435d9127015a04044c180c511f904060059119021e431c0ea810b1d921aec893856b07b203ac06a87510b42448406688fd1252163433285330c8e455a066c3d9018b20cc95140ada18e44bc04386bb224e0f6417880a38efa44b2005c08700d21aec893856b07b203ac06a80d11c6a0c7417d8785264a0bc447d88f9218e20ec471815f2602042481181df223e425c764800b209e00e4892812b014614cc29d816d2d4e44841d0976f245a390a011c78b2259000e0828022800344ac0008003224a11640628f930202041488c82fb05ea44bc88894bb015a427481140c5a2561aec893856b07b2031441e8843106624043049119021613a2062d12b0002000c8928459019a0314764810b0212446486382fb05ea44bc88894bb0e5214cc92280431326437c803916f0426338a062c003224a031435d91270ad60f640758481105e20dc49289010b1a14cc0a0920c8d9b068484b448187b24a8a001c6bb224e15ac1ec800311fa23ec41988e51076120488c810502163e4c274d2a31d91120635d91271c6a0be417d82f5223e44bc88884e91f2614dc02190df04261b44890805f1f1a3b2408486cd0902431a368c9af1d7a191c324819d29ee425a366c0d5019a114427c8035097e48e4365965689d30c74011c1011d8d000e1ec86bb224e03ac2c685371f260414274911880031aec893912b0ad60f640008f9302020414081911909d2))) (q (ReplayFast.packedGroup 6 0x5a9c827404580020114850804508a2449c01c90071d9200ec07c804b097a03942b2912d09da3dec02e404ba24e3b2407c8039200e00ec00084c709ee01dc896882f106e008495c8901009601742b2856d01d244bc1878ec680bb00840008593214e1df488c8271225d012e8948039200e44ac339973703ca413a022cd69008a44848938001225615ac0258ec900ab13fc040404b80021384bd980f9009e20dc8928901012a5d8c4c285930a6644b4025936a809f5ecc98b859a808b01148278039200e448489485df225618045ba404b8efa1b1489740458cea07949969121224e44a426e8039200e177c764803f8a261c4201cc04500aa00e4890804f209e048c01f91270e5e012c5548ec9036e18cc7c9404b910e50fa01fc04b224600e402a80451c6a15f401f805d110e17cc3dd87c32402327c263876280bb013c82781230072448402a9129008a2aa476484e500b900fe02591230afa013c82781230072011471a803f015a12f491c88870c222aa48968021018902b602280550072012c891845b0be6007c0278724807f20c4465804b224600e48908055008a000426384fd0b3e16ac764884d225a485401f8f93015a111422c84b3224a14e46d18474815b012c891912d004213f4027904f024638d405687c30f7a03167718266815b013c827800100aa012c891912d004219bc2be96ff26722214309840f074d013e02a9129008a013c0929097015a1d4c0628762815b00e489080552252138c896404f8072448402a91290002013c26384e52de63b22027d12b009e425c02a912900021804a5a88652466245c41a862b0bb61c6402ec04500024a8c7c9955d015a2132027c03900aa0114027886327e651c40a9404fa256077c02a804b224600e48908001218e19cc0278ec900ba1d6441a404f809e4eba0a9c15502a6016c918405d807e5fc2028c5992255012e025803900aa176c89084472252132c4ef912a80970114000805100963e4caae805d209e048c056c3951f5d0176028800100aa44a401c91210996127c301805d16ae167c285405d80aa057424f861c8097014402a912900724484265849f0096449c2cf805d209e180c30e8b5680a30004022884d1f26127c02e904f0962014202ec055225200e489084cb008a2aa476492a3105e234c3b64051808a015489480392242132c30193a311b248cc48a892b1e1618bc84b842d024a3a04895912d03be198c2448647249208640cc404b80aa44a401c91210996011400085690e5e03cc025858d1d9223f44a892c92e66413a01cc0552252011401c9123015a449c9148f9300ba44940288ec90d921bfa028c0ad00a1017605691270072448c02a9129240a3b2426c8055015a449c9028ec908a6151c84d8095008a48a47c980392246017489492a3105e20d495c891502d2176c24d8e9302b2048c092904f212e180c785415997e205620b4c05522520406364862a815b00e489180552252011400084d1015a23f44198101224a05a47c992a30e3105a62a7884c815b00e489180ad02d2015489484d10ad2161c3a98ec901f2163429985112dcd05a602291e28203015489484d125921b4a056c0ad0bb6448c02a912909a215a43648b570c562004242890f225a234c37384ae815b17bc02a85871dde19ca01cc05d000216840568055008a00e4893978709ea27449b685ef02021694bc88726820302b402284f526da17bc90497870fd615f402e8001212616ccaba8101081500e60b48f930072015489484eb254620dc48081b70a6e449404a858107b23e3c0dd80a3814644ba0ddc587000244b48539119061e35a407441b780aa44a427592a3106e240407681a187b216320b4c05522520114914912703423b2407c84eb02d223f4419901321be4b5c76341a1808a48a402a84f9258619d2056c0552252000408b8123024a413c84b81d7015a3e4c093872102c22194480816901063b220b4c0452452449c000884d00aa44a407c84eb0005049e00084f9225a1cd4b2740ad8246413c092909700aa44a405684c709f23b2495180c5905e4ae4a5a912a815b048c8278125212e075c08b805522521c840b0885f2466220441a90e9218e4b0c76486d7254501560228e35015a031402a8169224201742f8845126da4cbcb7381270e8a0f7cbf2867f1c3105a600092d11d9203147c98169224e19ac863912b03aa262407682ea82d300049688ec907b2012a062c001008a4b447648e352aba21343a480c521be202416f827b2231031600080452aba38d498a40ad80024b44764912300aa02b489382510ad203e402591210be20314299858d0e9623f2062c04b224203e4022800120c65b9c7c984532546449441b85372fd502b602a80ad224201149148f930be20174895866b218e121c5f581530a8e425c8b791250342192457a40ad8cd6431c895800125a23b2407a84b12246133c01f8077105e234c2cc93a3209e17f4091975f084a05ba02ac0450c8618f400881548097011439797b3262e2612022c19d008a3e4c02a81bb036a431c84b81cf015a4484025912701fa07cc44088332f660e84764404b815a44840228f930376431c0da9097039e06740258ec901ea1852025c0451f26015400093af008a3e4c02a800122464f8c0569121088e499c8948069008a3e4c0dd90c7036a425c0e7808900aa) (q (ReplayFast.packedGroup 6 0x20c079859311fa244c3f9862e81d7449c89185690026008c894806b010603cc01c9007008203aa041c4d10262448a035c0232252004c8938039200e010400091250a6e01ac764817f098e020a0bfc039200e010489391250a6e03cc050884312025fca035c4eb0ed5008e8938039200e01040118ec900d6449429b851b0ed501ae0118ec90026449c0798039200e010404b804304f6448c12885e90ed625ec41788310a660adc95c886724d204fc2ed81bd218e44ac1c1904f13fa5a9c0178f51025e425c0ed817f0cb20f1403594d080474a7c009d1270072401c020912115463af4764883d2592215400984c909ba448c89482db004604fc2ed80448027449c8908ebd107a21549648aa31d9200e48038041050244a400985db0bba008c09e822b22460b6c022422b9d7a20f446692c9107214ec043806905a6111c95882f708ea206c3eb822b0dca0ce496c40238072401c08c811b209e425c4fc96a70046448a009cebd107a2154079804105e2004c09f42819d7a20f442a80f30bbe4dec00982f08433449c0798039200e010410c91290502448426e85df1d7a0bc441e801306150a0610c91290ef2449c01c900700820a0489285370ace137c27442818502114410c91290ef2449c01c9007008204c4895856b09d23e3c2998ec9241a014c27c8a8c8503086401c90070082449c891856922521de40008f8f05023b22148c0f31fc21dbc47f42198ef2449c01c90070082086414882db22460b4c94f912085a715a416942db81e600e4803804109fe183c895904f03e2046442e883b24d23af4050813f224214cc2ed8053270d0a4610c8779224e03cc01c900700820a4489184ff2456449429b85670142210c480859085231de48938039200e01042b4829122420b4e29d84c909d10a4610c80010a0a020a10cc779224e03cc01c900700823b24551912104324a8c3b588370a6e2404892804304f61784891427b89ee48aa10cd1270a363b220f8c039200e17f430797cf209d057e0af803924aa01642a78453093638d4000854f2a4e53620afc54f00b2114ca4140438bfa025400080870086131c27b85050a02448c7648523224e44b407c92a30ad220bc46984a9095e004c12781f10b06413c8958271218e057c99c40438bfa00e480380430262183c895904f03be5a4c919883525464a7c76440438086449c099c54702b21b42021c04302663b22021c0f30086448c2b48039200e01042fe8f8500ee215c436882f1062234c41d84a9002644ac13890c70432425c0ed81a313164544050897b02fe176c3238533056e0f14a689599092601aea2f806a84e300e480381a5037908662fe9123008603cc01c9007008201dc2b4882f11a612a400981f1209e07a48958069010e025400082190b0603a40afc0cf05e6057c88f4219a24615a42fe8039200e01040798077105e234c25781fd849e44b20f8cf85039f48cc0e1c383225504ce00080828087161c89184d100860942098c4c7000244ac0988083038504c626384530b0248e4a35922b0072000471a81cf241a4dacae786470d0e04c4099912704fe56a420841338bfa00e480385870ad607c4099904e83e3131c01c860f067e49540298494839f131c91585fd0b02000429985470a9e449c7c980f30ad6073c8278083067d073e0438039200e000408c81df10925a4c179885d1e7220ec4c990c683873b24263922b0bfa00e4803803b212e070c29985470a9e449c19f8f9301e6413c0d187550141070e91594732419070601c9007212e068c76480ed22422a8c4299127037719ac89441b783b644aa0ccc1d10072401c07786f882d300e4803854b02d23e4c41e883f1076021c077885f110643a484b819913f24dcc82785fd2df9066689180690072401c000912b0962075402588472d260bcc82781e91c8d0566891857b000238d40ac81991d92141c2d9912b013e3e4c02680b709e638220ccc159224615ec01c9007000201cc07a8199105e20d446988830e0a06740d28f93016a48a4742801f22422b4c295912b0962111c2cc84a9209e17f40f49403290e391c15383ed2a65066607a8039200e00ec89186df00ed056689181ef0072401c84b811b033e073c0cc8ec9007603d40db888110fe20cc43480770302056456941b783de448c0cc8ec901ea00e48039097039e067c0f94199a12e00e4000912b02463e4c02681c3016905a601c90070a66152c4c98f9282a70c3c0a9911882bb114c029850315390566323920282a703ec0f840bd8232181c8b48382813f15ec04a8039200e00040208153218e19ac0f18f3905e6056405e81e103be447c8278313019e311c095911122320aec0ae809f033a064c20c934682bb44448948039107a20e4964888b251a448422992032136151ca28870f2e4a52347ea90de82b344a4043857b012a00e4000815901da03c47649119001e235c8db912108a6480c84d854728a25c948b041598bfe15d403492cb2bfe4b24323928d240644820a9c0870aea01a401c90070002075407781a5255207cc17988811c8e217c0f4904f0c0e5a4a091c039200e0104043857500d2046c0ed81a3018a44a433590c701de43a44dd92a910fe0adc179886903024d7c32383c5052225fc85c9110818b00e4803811b0aea17fca79864724064484056d28d2b7a4dea025c5fd0c0e) (ReplayFast.packedGroup 6 0x70a060c039200e045c08c84808147010c8908083105e5ecc03d8ec8810717f402191210046234c95c92b1224607c4895407b80a219947c940518086448401180510bfa01ec041912327d2449c079853b256215a42649210810701ec0008055004501ee0288097008644840118ec901da01ec89581f1246620d4395407b9d9217f402191210072448c56985d1105e234c25893a280a300e40118043200e014484b81a300124fa40e040518086448401c9007013e413c08c912b00a200fc89184b10706181c43288dd27461334896403f80461454915807b007d0146011809f209e44ac0ef8039200e04640328087008644840009127001203cc0ce80510ad6448c2c0922b1e72131c27f82f3253a1d8a028c4c90ad201161c1860710ca23749d14043804600e480380451f26010c13d91230106449c00480f3034a068c863909724323b2412885d1105e027c028904e813f04ac4fe4083804601147c9804304f604ca022c02300b200042a780b529b2114c98d94ea804700e404f8f930046013404180452242153c27c8100808b01140ce808308b2160401180a3212e44ac0ed8039200e046c04f8f9322524dec42892b910ce5cdc0c0904f0c8e14a42a5912712ce047a022c083013e3e4c011804d2256028c84b91290072401c00080b50a96153c2fd9127224213742ef80c10c5617f402240c18072401c08d8911121e49a495c937b2e6e067c0914083813e3e4c011804d225644a401c90070002448c2ff8083016a14cc2a5854f224e448495897b92e51020e8959129224617fc2588039200e028c84b811b013e3e4c0ce80ad2242057c2a794f30c8e44b4a2f824f0dc22e1a011d12b0146425c04f8f93225214547648023018203dc89391190a96020c145912309b204c40ce80c4826317fc01c9007245210b489085df0c5a4a32091d04f023f4a4c86340a3814619b2060cec901f2008a051c09f1f2614540008e350af6152c89580a3033a382405a8e851d92008c00f80f70a56446439e93da8147028c32a809f1f2644ac2a59129018259f40f18e092452431c764897d22410306051803928a2000404f8f930a9615ec89490071c8e030405a8e8524524fe400d801f224210b40c9852b0bbe30141f6873d27010306051809f1f2644ac2a5857b2252025428a81b30316431c0ea80c10a56047c76480f50045047e38782f3009a4a2401a82b7054608241529111053a592c0a940c18072401c222845308b2448489185df099617fc06040a3813e3e4c895854b0af644a401c9007232648342949121224611142ef84cb13bd027e28a80a3013e44aa051c0a30cda03ae27e811e814b000485040a3a24644a401c90070cda057489085df0146413c895928d11aa49a44c590971fba26fa051d1230072401c8959737246a4a3204fcec901da008a041c083218e38d42a5809f09fa44b476480f722320a2c75d409f8a9611642c096e32a6a202498e83f3041d020e22c858101ea03bc7648f9309fa481c7b2807dadc648e4769407b800213ec915866b218e03d40778ec91f26013403d403f89f613f4011d129224a00e48038ec90076008c89384eb0ad601dc7c7882f11a6020c03e91210bbe4a3401f9122810744942c180a280fb44a401191271d9213ac2b58039200e00ec03b88371202163429991570c8e3b24894912709d600e4803803b00ee20bc95c9737209e01ac41b8901124a15ac03e91230bfe198203ec05d225901ae01c900703ca07a405290c6804744a401c90071d92008c2cf85470bf6448427280538bbe2d52011c57b1d9200e4000805324065144011827f1d8e099c27a828b22463e4c04f8123212d014e8948039200e00ec89085fb09ca177c03b882f106a234c48a928d0c5618c489185fd26d611649c585ab225a492438393568047114c2d5953515be124c353826680274ca403b400980fa3b1c03e8039200e008c08c904f0026086403582b70012131c128833f08a2561425e400980fa3b24009805300be00e480380230236425c0488119209e002408b912701e60104000876b254614dc41991251aaa084c89591110ad609c48638457086244bc88f81e10d4501f6009805300be00e480380230232413c08d909703d208648938041000244b403e84c701061df43c5912f22320e741879125071e0cc2041d12700260004029805f00fa13e489185052252487414890c680a7086404b800121be014c15b837d057e590488c40538072401c02080130106014c90e90c70d8626ea041c219204604c4035cec90072401c0118119209e046c84b81170026086404b897b098e094419f8451098212f4a4389fd0fda561451983fb0395008e0098219224e00e48038041004644a40358453010603ac764876b254625ec299883124d204fc2ed817f0262017c288849482ff00e48038041224e004c011912900d6020c0758ec9254620c4934813d06a604fc2ed897b056e1dac299821926d604c402f93370d4e05fc88c82bb260a44420bfc73900025aba098c2b7012e0004811964106f903ae0098001214203aa080c453151a4832075d1270026008c894806b010600e48038041224603ac09f8859122e0402075d123004644a4364912700d6004c22980eb0a66176c896916102621df43c5912f2232160c29592471d2504c689391230ad2004c011912900d6))))) (q (q (q (ReplayFast.packedGroup 6 0x448c02191210092112429a804f0b1a3b2447e84ff119a5c9c89440438006448c009804b024e3e4a001c4c70026012c7c9912b224e03f40ea8023224a000422580652242010c89485ff2cd623649648883000501960119125089644ac009912701fa15c429a804f0b1a3b2447e8083259259aa021c4c70026012c7c9912b224e03f40ea80010a0a1d2c440800391fa000c0f94013a256075401191250072401c03e91210092004c7f28043098e141c27d8ec9224603d403b88330b71010e03e91212256075401191250072401c02180951f25010e7f2807d00ca448c0218e0b15a501960358fe50026008c892912b0ae2075404680011c6a024c30781f1209e48cc03280730195010e0098039200e01f48908049225607540119125008616e4964883300ee5cc40418ec881274e2c22d801f006215f403d8809037237f41e880b2812315f403d89d7101101ee2ab83d528c501ae0358023224a01f48908449225600e480390970c924a0c43788eb12c214e42348f93258a00fa035c039200e01f489080492256008c892807b212e046c0cf864900d604fa03dc07d224244ac0ea8023224a00e48038e35012a3e4c03d80f501f63b2488c804d136e202416f809080f700e48038023224a44ac0ea807d224202547c98fe500f6413c7058092812b14e44ae4093802600e4803807d224201240119125225615c40ea808d1d92018c1b192cb033a20cc8a0807727ea195c56985d5271501ee0098039200e01f4890804900464494895857103aa02340008e3502324aac03d8849033a3e4c2fe860722464e2c018801f08b637f405a8f97016502460dc92ce80e703d401f406b94164a0a009d12b0002004c2fe806b1d9201cc0418fe92245020e89585ff02c901ce27e8507224617fc894406b817e0bcc01c900700fa44840248023224a44ac2b8808300e6131c03b882f0122448ca068599209e028c035912d22320084007824e8123131c01c9007000213ec2be9129225a5cdc010904f00d603a2039c07d22421b6403e8073015a004c2fe8039224244ac04891230afa4e2c261845b0bf2171c2fc87fd0c89024601c9007009202fc03b882f05e6008c89285710002127ca0685990d6a413c051911900d607f42bf8795062e0052035c023224a07a4b9f806a802702fc01c900700fa44840248023224a025482780911d92024c05680c322462b4c00940c38c1e1b645ab40ad9d92448401c90072252177c27285fb16a9024e01c900700fa44840248023224a44ac2b884c700ee20bc41a88d3122a4e8c89184fb293244a2048c023224a01f48908449225600e48038091098e13f428391232a2a44a2048c095209e008c01c90070122045c08d909703d203140cd93f502dd024604a904f0146446490990df018602fc03e91212256075401191250072401c000809322220bfc180820d223e44bc4119363110602440478f4f03e5024e04a904f01464464179807d224244ac01191250072401c04980e3225e0c1c88f81ed12da448c07780ad2252382c7c98539225a264ca0b900281df00e4803819d034a0b347c940e38046449489585710072401c00781e9212e067c34840a380020be417a82fb223e4444897809326c5025603e91210072401c89596fd01063b240cc8f93064600e48038119004644942b884c709fa01148914083a46620d405f807d0e56448203ed12b0072401c03e80a3209e0254b7e885f1102020c05f8e52810744ac051904f012a00e480381190106131c01191250ae20754046884913e203d488c8e591d9102562fe86070129028e04192051d92028c89640c58122000417980e90afe44bc18383010d8e447a051c4ef09b644a4891860f2f0d0256bc39122810701f40d8912b03aa00e4803803b260501f601c9007033a06949148f9280070674001906280f714e42f240518236425a025c039200e0694004404381de03d47c9803f86463b22011c023007e44aa011c04b1f2601448638039200e069400480432242012401181590a6605a47648ad30ed500fe02890c703aa012c7c98039200e069400480ef004600fc2fe860f0df2413a025c051218e44ac0ea807b0a96449c2a88043224238d404a819d0096020c41797b31d9248f4967404b80f6152c8938051218e44ac2b5804b224603f4299802300fa48ac2c684ff0eba3b2204ac051218e03f404a81f2809701ec2a5912700864484264856900a2431c07e85330072401c895809503aa07cc2c6819f11fa425c964804b256101ee02890c700f6449c07e912b03aa07dc04ac0432242220441997b31d9201448638141004501f60219121098e1324915912280f7014486380230af6056422c8f6509f601f4a354051804619ac0219121012a000489380a300f63b2403180f92f6620bc43380c100a2448c2c08459225a182482780c501d23ce40e681e72256425ca70911f0ad64c0418382ff07fe44bc39481830c8e14c2062d127014601ec02891230b021824827804322423b24bd9883301f2018c76380e300020f6418688d7223e12b488840518086448403d8ec92f6620dc480882f11a620cc07c8063014601447c982f7018a413c4fe809f03ca006c84b8089036e15a40219121012a000496582f301d2160c89786a30ea20bec888858f223214cca6240c581460304021912100f63b24bd9882f2572) (q (ReplayFast.packedGroup 6 0x4c2638039200e00ec0048001224213d489380f900ee20dc48081a0800300fc8948013098e00e4803800b1d9200ec00190c70046449471a85df0e1a449c896828321be000441892a30ec63e4c76381bf26aa0a2a000c039200e00fc89485df00163b2401191250892004c01d84c7225a0a0c86f8003218e0004465926908e614cc29c8f9327f206740d9805126f500fe009800b1d920024011912509f613dc893804f2241004e0058ec90026448436c912b007e004c890800b1d92002400190c7008207c491988352f6619ac8934041807e004c8908039200e44a42fb8052807f00fc009912100161b64764403f8082449c004803f097a007c0058ec90006431c0008e3500864a8c7c9807b263a1d8a021c023224a010c0099121089200e4803800b1d9200ec41888cb0c2e11d2021c041224e002401f84bd003e004c8908023224a000471a85330a7202447c940418046449400991210016013c764403f802644840058ec90012008c892857d009e449a009c00908a2004c2fe9561207a58f2009c00b1d92002400190c7000238d4896803f224e010482780431f26004c27781ba802700e4803811900163b24951882f2572004c0b040438aaa01640484041801215f4896802108a2002c00190c703ca0104021800f1d8d010e004923910290106004857d225a00840058003218e311c763403fa25a00e4803800b1d9200ec0048003218e008c892856701f213b403b8837120200fc82781e500b900fe0058ec9225a13b401c9007007603e403b882f25725a4c009c1df2255002e00480a5002644a400591270046449401c90072242012422484dd0a6a177c23988c9119e231c48a92b30e1e44b42448630802700240008054801703ac004c003218e008c8928039200e448c2b7800b002600fc0ce80090082481489093e922524d2c46a926926f63f7484a4041a2463b2436f8039200e00ec004803f033a004c01191252246112c0348003218e023471a86ed2e6226047c988dd24d206cc41b90972cee046c07b881f027a4464113931d21be015c4db4009808200fc00190c7033a00247c981bf0366131c12892cd246d010601f8003218e06740048f93224e002c02180f90081010e01191250026448cb9888dd106e00fc00190c7033a00247c9800b0072401cb3b8041a5263b2201fc03f224e004c8918023224a38d402086bb1f2603cc29b97b709a644b2020c03f224e008c89291230ade3b241288040807f002c00190c70cd644ac7ee8003218e079401191250072401c0b9816d137e49549fa812d212e2b5432483848027004c01f40418006431c01191250072401c01d80f9009e01dc890883712021634299853722aa3e4a009c0130bfa000c863800b0046449401c900713fa027c00d812f025a425c56a912b0cbe19ac90e864904a22d6457a863d2741004e2fe8003218e002c01191250072401c0ce80131d9200ec01f80c1013e425c335912b224e09440ed864901f2577201fd1230d9244a2009c5fd0006431c86e800ba246413cb868013001600e4803904f0232008c8929123089615bc0348003218e023401f973100862174472883b1cd21474323870f2256192484b8045033a06cc7c98041014203c4053881f22320adc10482932af24442022c003218e078c26390b30329010e891904f0072401c08c81c2807f00e48038119039e2362009d04f2246008c8928039200e3b2401d80130dc6010cb984013ae1e413a005c039200e413c08c8023224a448c2b785330016449c00991210a723e4c01f8ad3008a44aa021c8d911ba48cc41b96292d2500fe01c90070232008c892856f0006431c0268e0911c2488c0ce90972252075c265860326f61d844284013a09e002c893912300263e4c89581df0006431c01f8ec9243244a43018039200e008c892969310ca237426b9730807f008c892803f0de644a201fc0030da1004e827800b224e008c89291230ade000c8638039200e38d491481b3212e075c0099119240a3b2401d80f70376136430180770ec220ba009d22900b226dc98e400b8a66008c8928003218e14dc29a8f93224201648aa88e1033a425c0eb8039200e046401191250016217443481810c9244aa005c039200e04640e191228007000489581d50026449c02580fd1f26010c890800b0a66418c0ce81f3110201f4009804b1f26010c8908001001614cc8318059016e0fec00184511486125a005c01300963e4c001800b00c600fa005d12b0026449c07e8023224a0754046939b0026012c7c9804322420164001808f0072000471a82f30016413c032807d00e644bc17d806b223101f6001801300963e4c891807d0646094203ec023224a112c41992c90026449c07e8039200e59ac04196771d9101ce22893770b0a55843f586cb01d2183c30887570f8a05ac0b390cd069a08541a84065802644ac89380fd03aa4c4a005c0132256449c07e81d500164464035912f10b600e48038119008644840018065225501ae009804b1f26010c89080591c6a0c1c180911f222253142ac909e801700e4803811900864484001912b0026449c07e8023224a15c40ea808d030a44bc005859111fa217c032d6fd070617f469491228017004c00540438006004c0258f93224e008c892804f007d000e8958013224e03f401191250ae200e480384c70006) (ReplayFast.packedGroup 6 0x20c03b80ad29a20274a5580a1013e00ec0278279016a4734b3f924f01821c2c02c926b23aa1f8c0b8809280b3020c03b80ad29a200ec04e94ab0e7e027c01b80a30142013c13c91cd0056435405a902b1e1a1c2c060967f092a03d48eb81d50ae20234029919d002e5a8c11284650f9218843fc93d906660164bb8910f14c64be4255867d0a320fac5bb405986ee0e341c4838b20d646c48a1811906064aea027d4ab01061cfc3e48a1d26ca1f7c31f927527b20e2c011403b8e7e00dc051809d010602b4a55809f0f92008401d8a1d26ca1f7c31f9275284a008c927838b1c5900ee04e92770e7e1f2440480370f92020c04f873f013a52ac13c80b52cfe509402c80ad249e00ec3fc87c5009e0e24543404f8e7e00dc05180830f92027c04e94ab04f202d4b3f8059015a493c01d87f9002e12541f497708077028439f80370146020c03b80ad29a20274a558053013e00ac3e49475232a433c774919b02e203d401d81d520b603048cb880913ae3ecc0d2895d1ca6013c05240b5813a00dcb5180ad2956027c041802b29be02d43ee8844816b3c94337405981420274a55873f013e09e404180ad2cfe39d4acc873f239609dc8044037810602b404e809f0f72495c3fe924f017e02d4056809d24ae020c3e487c1013e1ee49ec8059006e1a0cb73867f2956212c3538685014200ac03b873f016e030c06280c91cfa399430380d70d7a032a06bcddd1ba214646cc40cba39639aa064c73f050609dc8e58ff6818b39d41418ffc81871cfc03b802b0106028404e94ab0d0a19fc05686a7013e212c3dc868324ae5b9c3e487c127b200dc02c80b5016e1c2c06080c3018a129c5d08b910a322db2062ce5f1d5e3a3c75f81a503a226ec15b82bd1f8e3b72061c4db050609dc8e590e081832d645af851916a502de385868f1cda02dc07a80ed1eed02de05b910d04d2472c8a640b7a08e02dc30381191f7a435488381a503e626ec4408855279902de82682692396414a05ac09d2956027c3dc87fd015a495c04187c90f824f6402c924f0d065b9c33f884b0d4e1a1403b94d1014200ac39f8f73017e02dc81891db21ae47347df906d208e02d205fd2a1150d02de05b82770506472c87140b79ee63ac47888e771e0a398474881d5016b181c37c40ad813a1cfc3e486ab0f721ff42138a86814b2cfc28c8b3a813b02740158670813b5f6c052808300ee029c39f808300ee55640528011014200ac05b809d050e05549b78e76813b1cfc04180772ab20294008809f013a4dbc66780be813b028439f808300ee556405b802b1d6202b42d880a5013e1f24b668c97271602d47828e61013a133408e8efa813b2fec6ac809d247a313a05fc1550c8a40ba05bc0ad0e7e020c03b9559014a014c04f9045016e2d8c27384db231a4fdc8ca40b7813e02da056c09f015a02de7ee85be815b1cfc04180772ab2029402991a1014f035c5d440a5814a004401580912a55029639f80a50eca16743cc40a58056028404180470f921cfc8fc944d014e027c84493c30cde029432240a78b620cbc08a40a58106011c3e4873f014247e4a268fdd208a00ac95e8671131a16742d88d7f1c2a204c15087b906ca477c35540a3ad321ab2050c09f00561cfc23f95a7240a19c204fc02b012b16ac33840919fba0f0a041d4ad00571cfc048873f0f9255d4b9584350e7e19b42d5859d1fea020c3e4933303fe10dc00b90550f3600acbe880e906323b1a015c3e70e7e506476283ad0422598c0158d8e81271a3c80f84d90c02475a048c66b0f421f2474b408f8a32402a041c08f010610d4aba4083ab52251c04182411fba285a041c73f0f925cac83d407780ee2a0c041808f8e7e1f249eb408381061a0403b87c926b61cfc04782df019204148fc86b1091e02ca047c0770b4a19d4a7a848b0d023cc4985875b293a1912041ca8300ed01f65b9977f15fd01de11c80770d021cfc74986ab0b762b7c95e82d124e501ee0be814e80ef1d6c47b400b8886002a034c8050f6e0f92029cfdd076201a402992791685014e0348053076651740a38b3080e71fc4031406ba6de4d3a034cfdd060901960e38959020e01ea029c0531429018e7ee82ef00c62cc2029c3b108024b54a878053022635fa031c3b316850176406822900ab1eec1a140538762039496a8a150afe039c06d83d300a620343dd87b10a4a0b82029c3b100a31034200404f8232220443f883310aa217c41d8077027e04f4b7e899315a256cca8294ee809b010c597404b96620116bde80439506012c58d8741208a2cac021967304aa000402283c2809744543f489990b4a10949e980e9021e19c2022c74115061f1c9e2927880873f74a2e82ef16610106591803f16520104a558b2480832c7c38187dd0bfa16dc3118041164257647758b2d08861da4bca834e80831c0c3e3954708863baa01fc7dd293a19fc82295250e9a52ac5978b25007e1d1423e84072ac500fe58f870916462c8401195b30b121d1c4848b0110561e3a01cd625163d008e7e2954d1fce017c9c34013937e1702005cb11045a2ca2004c3f502ae072a001c00b2e7a420a000c003218e00fc29980012242002400984f5224e008c89285371f264554228805900163b242638039200e00ec07c8077106249a40ce88e1212e046c09f85db29e2126a01fc00b1d92))) (q (ReplayFast.packedGroup 6 0x434539866f0c423f7400a805502aa3f6401d84930f8e1f1432a871301fe2bcc578834915f1015612f92bc809f012c0019089150e0044026809108810136338804b0f2a0c3c71840098ce2002436a881110260c3c0898054801319c4001804b1fba42242d6811325aa0024a4e85be801301348ad841507ea000c20b8a4d0ce2012c84485ad002e428c4f38fdd1d06202c004804f2376357c38f809c809f19c433791e10c8a3f640d5939280130fd4338804b0006422408381c7009a19542d680172146279c0c58fdd0f8e5c5400487c5003a0f6a026c6710096000c84485ad0cde456c20a83f5082e293400b811325aa062c7ee83d702ae299400e86db1d39000e0258e8301ce035407280030ce215ec2cb857f00ba2522001ce2b01ca0354073804b1fba3a0c102841d129202e42bd85270b061604ac88df70cda0ac4970825d102600443dd858b290e10bc218802f00363c8400192370099000e026850500050136a0c902280973a0c8ad83f314860134025804f0106195c03b80e50af6149c2c19591032619c44098011005e006c47084312d1a3a6c17340038a1a014c1af80030e0101de741804d0096013c32b915b01060fcc03b96550f6220444068e5b1aee1ca41958671020e4c82025c04d1fba456c50a8187009610545f1808f1b024b5404987dd0b7d024e049915b142a01340c3804b082a0fcc7418fdd011e29346c092d511222f8c00b8205012a16fa04ed7e30a5502563e397150749024e8ad8a15009a061c025841507e63a0c7ee808f149a36044488be3002e258c102818b0f6a1eec2e485cf2c9216bc11e8157072e0b9c00e84ba811f0cb4a5840839d0607acaa340779d060134027865707e614ac01881932e7603446b4871d0721013e3dd85d7077a2042026c3f30cb2196c12e87b50baa47cc2c196490a55012e36a82c11b0101161ad8fdd066a2d0a020cacf008d00e601f80391652192c020848b00861884a16804f0bf5010e01f803916521f240209547160201340218b310fba0c843a2848b1f8a2cac1cf8b2508362c7c25385210c7e27549e291768087011401f4041807e012c8af80410085012e01f864b15ce1d143e480430fba1b0482a8b270ab62c740be92791656012c1df8b1b0a7e41e2025c03f0de20132021c04b007f00fc01c8b28807f00fc0158b2e807f205c5988b21007e010c595403f902e2cc4b12803e808749dc3ee863f28aa18ec5918b1f09462c9201fc7df1ede00fa01cc04300722cc2021c08f0682031cbde40398d261f1c01c8b2b0dd601dc59080430e9a49e41df8b1b0842250449a8ead2a8e2c02021c69300862c7c01c8b2b0dd601dc590880124f610bc0c440398072010e4cc84c700862cac020863f1ab9010e34986e901061a4c37487c70086024c5804043856e1a4c374804313321a543608b250fae025439d8b2d0e9e002c1dd4095964a129c59386b5098e562437487dd0f8e50a48fc8b1d0ab62b9c0be90ba81270fcc03b91f11641023e2448693102e010e597804301072c8403bcb29012a02742068b292a4a49ec58d874d00ee002c041808f08d62c7c9b382231655020e206927b0e9a549458d8b2308de020c5959625008101de049807716450276594809d013e002c03b91af164501de3ee80a500ed027e04e8b1d1652027c05080ad16462c04237949d0d421d34499893f1d422cb43b48b2b0106589c58d409f813a2ca42998b1f08d6027c591849300ee091488140778fba176c03b8041165502b604e87dd1652028459180a580ee589459540a1813a1f7458e8b29079619049b38b1b0ffe2cac19e83b10fb20954a3c92d9126622b44628285070e168c3028b24813f46bc04ecb29012b1a945984093a71e2c6c1a08b310fba024c047846b0ff62c7a049c70324ee190458f408f881a49ec3a6808316563c9c59685172e2a2c9a041c42128ee54b203bc67907e611bc2bb8933118a01dc58e840d101e1d3404184211635020e1a3947d24822cb203bcfdd118a19e458d87d9067a209c2db8b2525c21d342104059890a282431e804f80b604a201dc7dd0fce191201bc23b27d900ae0158095007600dc041873f009e195a01dc73f22f200ea027c5c9284900ee041802b00ee4e4c3384037813e00ac39f809d015a00dc051804f2f021cfc04e8037015a027c0419599239602943e4807729a2028c05b805900761194a5580a1016a02f404980bf09b636146ba8d5304ee023a05fce7d0c0e3992049c4a7012502f65ab84db1cee39ac35e80d6814b020c04f809d015a1cfc01b80a32b32013c8e5809f013a02b439f803701460284a55808300ee5344052804f00b200ec5ab84db0e162e1c35e8ed0814b00ec05e84a7013e0274056873f006e028c02780832b325a8c00b80a514c502f604f809d015a1cfc01b80a301065664b51801705da02967eb8242812703045ae8b5916aa2d7c5a9867d0d72193438a85ff1f41016601d849f0e7e00dc051808300ee02b4a688465013a52ac02980a1013e00ac3e4804f016a59fc0498059016e029434780bf018202f48ed40bf894e13545d08b9116da0f2428c80bd8c0e41b2052c0a516ad02de92794ab02e251d43f191e6814b1c2c5c391db21ae41b425281d50179016692794d12062406c3fc93d900b20e340b84093805619ba02cce6d0e1500ee39f80370146) (q (ReplayFast.packedGroup 6 0x1cf4153827c817f004450f80b701822b2ca1b89551176273405f40c1a63602f605b8a01017a2b7405c8087011608b40608893058d030604488b12f5e02fe2068a4e817b28041478acb016e0fd4043808b045e02f496a83b1017e2b8419086fd0c1a0b0c50f889704ae5a0c49b8a9907ee2a2205fc089011614f4a368a1f048a38bc8628e2907ba293a05ec28f1596280411783f5010e022c18e82c3112e24dc7568203017a050c39b8a6d257a289c54c40bd816e0c34102808523fe0f4c33840b7816e02e60088a1e816f0224046800327862aec55585bd016e293c72a89cc816f0d4c1fa81a7209102d6232808d010e022c5408acb283e122c544407b8c4249dc03140498c4249dc5c685b70072333c97888a912160124102866d149216b45b9849d173e4c6c05a40498c4249dc1e28ccf00922dcc05b8a4880932bfc01c92f11152242c5c685b71392271424e8b9f00062e5c024807b175102de310927716a208140f7806300062bfc5cb928b007102d63108f09093102ce01c92f1009900be008802e815b0d54597407983f601e2054c0390c520132050d0991d5610ea048c6a50142205c04840a181421a943e580a9015a205ca138b9c815b02a40508eed014a10b2054c0a10022188404d8f0900b102960088244814302843528bf6814300aca454091846e00ac30f4071887e086a005c59f0ce2002c3ee87e90f620e4c03893a7086e2a0a038c0110786407403880908017167c05280030016201c2da80a927a6028433882350206117a054d45500160e4c008901d01523f74048c063012102a6402880723f1002e1c9945500164e9c9ad901d0022018c7ee82d901230f0c18d901a80170044a2a80630b3e002c9e9901d102219c42178e3e8017167c40185b528aa02940018091001608d433881032086157a005c01100c6407471f83c308260ea4122800b1c650246401801100c6028480e80911c7d02963458670814321c4074880f061a1e72008d5c5002101360268b4b01421a945a840a1809a2d2cae28039014202941188b47169a589402787031dd652ac5a440a5809a2d2c3758039046251e449e88ab083e3f74599404d814a2d443c194ab002e02840118fdd0f06013c5a48b4d094e5624599853f1eb9008e00b867f0416549401186af009a29d412d40a181422d2c05291af16a1029640b802b169d02863e5899f0d2646bc5a88817169e0e641a0942716924f94802800b0fa61d341208b4d077628d4027409f8cf2107c11886eb1425012e1d1804b16261f7c1a98443009e027458b86fb013e1a842368f6f1615027e0258b1306a6110c49e809f11564ba48bd8b048097027c1a98443009e19e4af28933127a52ac46288ab161a012c84392e90e9a2c0c8da8b04813b015404e8737162a19ec0278741161211ac3498353048a110c381869d1276242c050936b014a2c343f093f50926157488040a59612013c2fe95b3161618fc2b1936508b61302050c055013a1cdc58a867b009e1c0c1a984430d3a24ec4858693048a1d0458494ab161a56cc585863f26ca0dc4589409f9fba0ecc581409d809e0154a558b0d013a2c4c13c86e9094e1a4c1a98231048a441a04ec05500a61f1c1a9804f0fbe4d947b78621161611b422187031fda037c806910f160901563e39426809f005402a8b630f8e013c5af89a30d0200ac5b087dd2f0652ac00b8b5d00720284583808f166a098421283bf0826034c090404f81522cd40278b61014a2c1c1908635013a00543ee80032956005c01c85eb011e2d145ae91af2ae2082c011825b013d02a6a92809c814b0054050c74707e64e0404e409f8cfe013204ec05516c5026ea168046813341f42638432812b19b4102933d258d024eb2d8747293e5ae4358408f8766186a041c405051101de26386dc80df2b147ab405d827605f4abd8abe80ab013cbc640238c4e11f494a87472d9a008a027c02b002901363ef92750d5d012e3eb86f7211d012628c817d25162afc97881d3114e2284454894b24de22c443c91ef0ca250f40d687a90b86171414b82990136026438a8579255d00de119867b066e0a5497490c52c0a229c45080491132252c4588a8122a61c5c38d939101e2068c29c83070ae60764969402fafc61a32009c46b0e0608c4abf841e80130024bb48c0c80131ba43778c0e800b03cc0664003a2b63a0c7ee804b0006002410281ff1aee081c75a894901d22a1c408881300de1dc4187831500221eec3d8865927e65cec017801b006202cc29580130cda00dc776800509065b22002c24b000a113c0549022800b10d418d90f3000a2c641a08817244900de10286450bf207e42a69755086a09b2009c0030012081474181ff1292456c6bb8813040e03a43b888110f761964b9d80310a561ec43b3806f150e3f7475a80130cd63f342cf8549204e333c1bc82628013000c0258e830cde19c4004804d293a4b84406825d10261eec20b90890cae064c0ad90a30b5a00bc01b94852e4a1864322404d801219c40018e83009e0344851804d2dd200dc51b404d8ce2013c2d680091d0627bc851804d0cde3f7402a864508f2202c2df844080ab19c402785ad00123a0c02a80d11292034c00185b10eee1c7c85189e72e2a3e6a02ac0091d06013c068894901a6000c33885b10eee1c7c2d689ef0942005c85189e7020e) (ReplayFast.packedGroup 6 0x4ea491e8b9f00b708c470e403781162ea40088039138a04dc9b781f9173e016c0268037163201861f98f0680b7022c5d4813700224dbc0fc8b9f0cf63d1c5c68393009e1f2c7cb9543096a2eac708869d12662314a72808880930294024813700b6018405896c480c3004405283f300b61d2402492bd26dd016e11280110072016c49e88ab017a016c49e88ab009202941128011007201849b7941d05aa0b748528b43298e0ec44a3406180b624cc9378b73009204dc052808b17520814b6284b72a2e0b940bb8b972f46566c5c04049844a004401c804900b624f445580448093012402680a507e6022c5d48061173e089400880391e0e3e5c5c080b5175601a457f81552782011424888a716c624e42cf8e1b0f0e388a034c3f3040a01a4a3d40b58d2e0292024c0a5044a004401c8f23114e24e402d8697014a0fcc0088039044a022c5d48061173e19ec5078f23114e24e402d91f314ee11940298337203a384451182e30b3e2e0457f850900922fbc5c6405b80c22e7c0458ba9044a29dc232801116e639bc2358b8116c6026c31e805b1e1204a2052c0610149026e232846b2aa22d8a01bc067006d0236026803780a600da030c2250f9200ac5d5808d026e02e445388a1114a226447988b1013601341f493a920aa4d3458c86a900c2102405a406196e62c6409b808b00222bfc03e936f00c2510c3c680a70a81026e3e480110136004401c8337078a022c5d48b190b52454cbd796ab058e0c741fe81a30daa2bfa05ec04d00c64ba205cc0110072089402994c7016f3f745a1409b8e8e47e4a0e936e811b08940088039011a2294022408da75224743e4822501162ea40088b19011a01341f4934d16e6026c8fc82050d5202d404b94492d7605dc0c68887172e53fc5c640b5840a225c164831d29f5026e5b98b19112e21d457f807d00c206bc18e81ef29f5023658c889701162ea40158bab044a0c848a9408b802200e40458b9f011a013404d80bd044a03049b78f23114249bc05a80b7017202fc1b98b96818302f411280110072023402683370182229403183548183022c5cf8739017a026c57f808d009a1a0448e80b500060e643678b97171a14542fa40bf81362bfc046804d02fa02f40458b9f0e721a044e586cf075e1454b268b8c817b022c7498b9e8173026c0458b9f002201f47a1806a816f022c5cf8739147d02d60458b9f0e724e3204dc08b051e2e7a046c08b173e1f2413a408badd2004401c8fdd16860cd410f8bab174a018cb8d4089a2f62e92043c3690d66016c9d48242810b205c5978a2f21f20d72041cb61102e2e946c6851f194a1d3c33e90fd0e2901a6783815501625aea033c0670112022c0348083010a023424480b91fba28a404387d50fee02440088a112b4a4314520408d811a019c065806701063f7451487d5010e023439b808500d2022404580111422431452083e9257a4c2c5488a9f08c618943fb40858136020c0338fdd068228a43ea808700d2021424487f70c4238e4048409b8106019c7ee8341010e08940468085055600f2046c0b700ce0304041c02b00d2014c0338083029200f40a680b700062adc50d864b1cf6279431080b501362a5a041c0530f9202dc044808b044a00ac008808314360fa48628a4a810f019c1db8a2880d325cc05b80bf018601a400888b3010e1f2c05c80c9034e4152043c8b310e602e4044808714220324548945913b6069ca09406992e6246c0338089011a02f47ee834100d22aba05ec9731166246c4a6801100ce02f4352808901162abc0648ac32a8629e48f787a92a1502f64b98011017a089445180c700ce0d045149433142102f64a6891b1166019c06280c9286e02f4065c0c7068103265338a10818b019c35283e900ce02240468aaf28422a44b32842c8187019c060c6a5158d02fe0088973114621cc7ee802b143628c405f94ef13fd02fe03383b50112021ca1989d3044a04dc023931b089a2794a2c8a96817b2cb44e68a4681731a9403340b7902e019a05ac089011a021c48c4069a8422a42033c06900cd020e0d3880880d349dc31f89ab24ee1884321801700d2263c1fa81a7270101a60348875114a241c01c813b0bc61eb4029835680d3022404394590071019e05b89e900ce2b740348acb00562b8405e8a0101062a6405c8089010e022ca2c88771132252c77a82c4810702dc4f480bd1402019c56e806915961f240418089011a021c0458f6120aa287c52797af116e2264479894b016a0b1c89e871a817b01a456587c9010648f2034c08300ce2b74a1b895300d228041f980bf283a2a62034d43712aa227403440838022069a034c08701161232033c0b9016e27a40348a010112021c0458353034e020c1f48a4f139a22dc45c889911e621e4540945915962a6405a8cf100cd020e0348a011012021c04587cd10061f2c40287c9143e2a6456580bf11362a02034c0b713d2021c04583f3080a1cf454c80bf117202f45278083054e030440487cd00d2385c50f81911f5e04ec70f40c1951227a4044808d010e2aeca10892310f6516450f822105d219dc3408225159611bc34f40bd87e6273405e40bf816e27a4044808710f2516405ec689143d02de0428089011a02dc05e8011143e02fc56e84052c922a643d980c1149e273445c89212842000c55d40c1a896)))) (q (q (ReplayFast.packedGroup 6 0x38ac10580ad016b0fcc0088413084a0ea40748a0306de53e2056c341208a412c1f98e2b0fca1fc40088217008a0d82055c0111cf602a64b98817114601a2052ce2b0fca1d7c4ee80a4814f00441e38530814b203c2388d7e81430044123406980d22cba04dd13b20a23b5204ad29528321762049c809262a525a047c13b0c6e0d6a040d0e50d7e0ad2007c00f2939008e93b863f00d6131ca558b9501022e3c5c180231722562438484a71fba2e4459d853f1e9502068d78081011e2ddc008826b00d61bec23686a1127a22ac01c8b0f29de3f7459d408f810246bc0358011198a36ec634846d0e0654dc49e88ab1fba53bc6844081972a46bc008803916ee014c035846d0df608c4350893b121649dc3108f3f07e652247f68af5009a04dc9c082d72d8901ae0358081011e37cc3c18b60811f01ac040802b002a1e0c01b408daf4a53ea040cb95005600542d58a1500560044040842d208a022e0058eed02a9020656286a5044a020401580111a76330c6058dcf066e02246db862517dd02260158011079d020601580112b4a3f741a08d071986302c6e794331152242ca76953d1b6d009620680112636009203ecfdd076a3422035c81700d501ee06980d519c101d674d819480d701ac01b402587d20a3c36a82050596009432e406b8f0600548d794ab004635d47ee801519be004464e808f2752311200ec3c70a510016002808102124344085916b01aa034c1918fb51c7e01fc17e8fef01ba007400f90ff203617f425f8075107a099442f80012dfa096c82f839b0c22058a002c081021204348d283231f6a46742b48fef2d52406c8c894e32bd20012034c311015901463f287e9014210ec21e80510fba00440ff911b1c9201a480e837b0d32205c01b406988761f943f48051087a07fc72493a9021e4f7419840618cd2204a02dcfdd1a160ecc66340519d46285a024c40d1026003ca7d40458656385201bc08b0022012401b80450006029c0288b1900fa016c9b78155093201ac06980d501760414296801d202a3ffc15782b92021016e022803700a201f40458003014e2e5c5b98aff17520124030802b1756016c3d4867d174a077402785890a8223b493791ef02ee05f48fd804c80b701840158bab00a22c6404580370006029c5cb804515fe2dcc5d4805b08ca507c476893f2a163d4c04485a880b701840158bab008a00dc028807d0116000c0538b9716e6004401c8887171a16f402d8a09009e16242a088f12bf602da02dc011000600dc045804500b6014403e8b19014e012401c9797045a3e1a030c011011600dc022800300b6014403e80a716e601245d48b9f096a19ec34f8f872f2e026a028c08b006e000c0538b9716e6011457f8ba913960144a238b9f0cf650743a18bab00c20e6431e8b8d0b7a462c5d2874f11be3c04ac7804c80c3013c708846b29ba3e7434d405b8a5e00cc018801f0b962b62028c05127522e7a028cb81008a004401b8b7315fe022c5d480390462544a022c003008a00ac5d5803716e601240458ba9172e029c0288b8100b60184ad58ba480c308141fa8f53129e254c48389211e12188411f405b972e01445c0808b006e029c022802b175608141fa8b731752004437a8465009e493caeb95d52b7e23b2028c08b006e029c022802b175608141fa8b73175200440288465090a013caeb88ed24de24fc0308f5302ee2e940e2867f028a194c049809480a3011401587c9006e01240458ba90022272c14f836d0d62016c2fc8a23026e052c02885a900ce520436a92d507fa0ec405440678f120c92028c3e300a1016e10283f50f761f0cb6c842900b600744ac82af295e0c2202dc5cd040a0fd478485ed2d8a07141e0948129f5011601b8b73173e016c022846b1a062d8a022c003008a04dc045820507ea00dc5b98011014e019c0e380970a8623c402988a5272a02ca033c08b006e029c5cb805b008a2e7c1028b7300922ea40088177036a018448e891f126e23cc4a58a771fd6578cb1d84b50efa3cbc5d54061811600dc5cb8b73175247bc2de82871719016e0228137173e081401b8b7301162ea45c0846f00b6025c963817700062e5cb6092712b35016e022803700224784a338b9f16e62e0423781370092022c01c805b2416574c1188f8280b72dcc0458b97014e1c8cb60404581162ea45cf820507ea00dc5b996c5038a025c0bb805b1702000c5cb80a70089016e1fa8205038a05dcb628097006e2dcc1cc809b171a000c0458ba916e62e5c05385bd0a8651048f7404588de515cacd403780ce01240458ba9002200e44e2803700b62c640308b9f008a02ac04640618c9600da022c0110072022c024803700b62c645d48b9f096a02ac022804d0b52229c4508337113222c48a98acd0799016e10283f52c6e1d248f980b1219251ec193933b06863ea415640378092004401c803700c201341f4934d173e01a47cb8f0702aa016a034c08b1752018402683e9269a2e7c33d8037002200e40248b19096a011445389391296389c66c8bab1c22167c77681550f0e4002030c003002200dc0308b1900d210fc01c8aff01162ea45cb817d2f5e22d445c88a510f201140d681a9096a025c1a5406995fe022c5d4801100722e040018b9702fa5ebc45a88a5120e4bc403d927c80c300dc008874900c2055402480110072) (q (ReplayFast.packedGroup 6 0xbc30580011fb6001400087c10f7e00a400180250c9600bc00a855b0e6227ecacb813480530014012864b0022000c014802f02aa1d1402084c5091601c2017c029000a00943258011283200bc9b481f8805f004494a8029000a00943a280010f92000c2ca8243091e015c92f40299fba0004a1a80051d260094002833b0052000c3e48001005e0ebc2ca402f800a1a04932802480530094002868124ca001434080010f92000c01480050d0200943a2802f0d9e174c72197e0805f001434080010f920044a0d87c4804b000400287c9000600440238015005e009439c86810d9e11841e3922d05664bf2012c02507320244002802b002a12240178047044a00c2012c00500560054244802f008e08940008025296219b4310803180a602aa012c015005e1cc4002802b008e089400087c9000600440188d77006650c42ca802507ea1972019c033000a00ac00a8489005e1cc40238225002238e43108073015500ce002867f002a00bc02380010f92000c0144025802228bc0124031800a00ac00a802f008e089400087c90006004440793c3006219fc01440319342463c36a8024805f104c000881080530044a0c8595012a596200ad4350003005400040258122205c5978311004a00a403e83b5011e33ea012cb2f01221224042930717cd00560188005002a011c01587e500060fd4147802524fe1ccc68b9463142900060028015008e004494a8005002a011c01587e90fca1f9c3de87bb000600440199531007600f497e8733032e05cc04884890f76011ca988059289a089401587b90fe2014c04281372da217e401a86a904220f0c0178000807b001400a8051008d00ce0028015008e1f9c3dc8003002200cc0518053260a012201dc011260a52ba019c011000a0054023822500561f9c3e787390912024402987f712e6228c01f83ab06b900c60028015008e1fa43f287e70f9e1ef400187f100220814103847b00ba201c39c86a90912024402987f712e600c4297803300b2055499884c700a6143c335850d2762204c206842f086209344c881f48067014c112802b0fca1f9c3dd80112666130401985f9026e021c03b808280671f9c008815500760c7c17690348063228c0238225005600cc0188545007900d639881972da200d202ec7e70fd207fc0028015008e081423d802b0fca1ee43de80030fe2004494a941900c63a541e181950002265c017805900920146a5c821308ce10544094049808e0894015801125fa122404883ab010900be3f883c300c6361c05190b51f6a054480d81a3051900563f38091000a4d34017805307d2089401587e90fca1f3c3dc8011002a02a43fb403d902e01a2017c0050f72182a014cb2f076a2f8200ad25b1b0d002e1fa8329258d00160028a150fe200147ee800b002a0814a878003009201ec01494b11c2900a67ee80052a1e002c3f8801500060814024908d015e02c405083f50f62024c01e4015882e09ca005c0052a1e0044123821d0016005420a818f142900563f880051fba09ca005c205082e01e415091fe800b3f740088247000a0d0440b8b9c800b002c00280110b561d6c7c0950705560872005c0290912000c00284c700d600440058ac501223f741a0908b002a10b4112808906821fc4123831b0fee25cc451890506ba49f465a40158022022a005cfdd0052002c0028341005e3d5c00a402f80220d040148489000a3bb4123806f012200ba014c4890016001400889b108260d048228029012200547768247005d00a625c86390c3a4f2431c918a802b122400a400d8b3e16d2005d17b001a001400180112b4a00a48fd80510762087402e887d00150176008800d2b4a00a402883b1043a47ec20683e903c652b43274051881a0fa40284029ab4a10341f4802900a30144a1a4029876200340088403043900361f4840d06fe000c0088359085a50d43de94af001a265a002c05d000a50d43bf8005000601741f9840d06fe50d43de8997295e0044216800d8596023403a4005800a4f941a0805d07e600a4783800d25c2348a006c011048e004402e802907e63c1c00293e5068202b43f880b9001a00be40b8c0f165e0dd46e14029800a4f941a080ad0fe202e400692e1002b004404883b90175001605680b900520014216801500225f4c15492eb14fe072200ac57f2681001601480ad0fe202e4006805d07e600443a480050872091c71f8808800b01743a4802907e60dac002857f02221dfc70a40059fba017405680050b0a51ac9ba930c800b02b43f880b9001a005400882470b7e0012014c67100ba0fcc01780b90052105cbc4877f102100be18783e0805315fc05c805d015a1ddc05a8a1700ba02d41a0873d283a02b43f880b9001a03a40c7810d0142124c05d86211a4601b40178028817710b411280aa817301741f980110cce0924b84857f01724c442d88d7e81730174b84801107e6092412040b7881a358ca7d808d1b11017600880a100ba02dc09c821c816f3f74398805d016e09042118431102502de02e80a1002252b410e405d814200447ee8341002a000c3f888170d32303c6f38c6d165e0cd405b8d3f04a6376c3f3839900ba370a05bc011165e0cd4ad282531bb500160029196815b3f748bd8003068240f43b48489015a1d7c3f2855b1ab6205c6078de71a7e37e48568c6c815b) (ReplayFast.packedGroup 5 0x11da002c005065649dc00280130fba036c0728811001e516c00340138c86013c31d863f0026006401685e7097a008c24a81790ac216ca009c7dd00890026008863f02aa18ecaf58643009e0adc00187dd280203fc0149783006e00240274007a93a1f7440880070c86004c06783d50ce1004ea4e87dd102203942188668800b000c3ee8345000a0b9c34a8f352dee18fc00991bf286a00ca009c3450fba385493b8013000a1f7440882e724f25afc0bd40138026000c321807f003e00147be83450d2a006c31f85d901a61f7440394fb004d00de008863f02aa000c00087dd0072013401a93711cda2dd201ac0390c7e190c025907c800b008c02a9277006a001433840358c86041c27885b2805300a4053401580520052019c029010100c60148594805f00a452e40278052009a015c029084d009601491f8804700a4aa3401780524c52009c0292479001e0148808800300a4003800124ee18840118017004a013c31d863f167600e45bb8b83066a1f6cad985b7121a22aca778b0f2c922e4c92c93a9171d001e5b4801300021adc0034025aa4a0002011c7830001004e01180018002004c0128de9002208c4663401380d6004c0158df28027004c6ce80251bd211ac0038abd0ef21bec2c497cb040a00cc206809700620184a52402b805200ac279800680570044663802b1a7a00946f48c6b0466004c6ce806b08d600cc01a80df0dd200ba01ac01100b500ce0098d9d004a37a423584c7157a001c6f986fb0b125f2c04b8066805700a400383ef0022331c0128de918d608cc0098d9d00d611ac0298a591be61bec2c495812f9604dc04b96c2804b00a4a93806b098e00940158013157a001c03380332f12041c1144033942a001a012cfdd07e20092018c3ef03f6473a009c013000e192c0148d3d000e00c46f9801100a603646358cc7066e01ac6f486fb04b257c45d280e11be100c6014801100a6001c06c8c6b198e01ac0158de904664ba445389392bca00be8228ba4802700a400382012abe37a2003cfdd006200dc40b8031005e004c6f980071bcd004e000802f006600c46f480311a16027c5d280a500d6004c6ce402f806200040174033802200c40008cc68063004493b8621008600c493b863b0c7e1e0c0278621006633f46038daf1ba60cd4029802b1e5a11b46e74033806249dc3c1862100662bd459d8b95066a00ac5f78b8f04660272019d2770c7e2dda018c779004500be0158df280531f1c00e400d801a0d9a012d583000a00760008036800b42bc5434001800a4ea4000401580220072000c00108ba00140128001002a1cc49a69345278610ac9304001800a))) (q (ReplayFast.packedGroup 4 0x143ee8811293a001c2bf83fd0c86013c31f80030002004401c8013135a003c59c9525286a385402685a70e120c8411692db002a45f432491828027004400280530fba2044a4e80072dee004c05b80b28027000c93b863f24f252743a685870c86013c3108001114e22a4415890b24fa003c5bf87090f1d003ea4e87dd10221e44015400d802249dc31f8005201a1f740018001001200e402693711615002600287dd1022527400396f7016d001e2bf81132111001693b80050c860bf49d4863f00220014003866b002e003c00186430c761f7401880090022124c1c0802f06b21d2400682cf06a1003e1fd96ba80131f740038811000a49e495b86430c7e18ec009804f056e0044004907d001e1bec3748b39208a298a007c0110c7e41f44d68643009e026c01c809d006a5e2404c800f1e0609bc8ba40098c7e00440aa80050c8618ec0038013009e002473f9021099e40aa004c055004218ec3ee80071022000c00286430c7e19ac009949d0afe005c00c8359059e156c0044019a4f24adc008815500425e2400781748027527400895892f0e4e2c365976b0551001e31d8643000e5624715829b2e320014321863b000e56247158011055212f2003c7dd1022516c0028017000618ec3ee863f0062190c0278a4302f2124c02f83810e92) (q (ReplayFast.packedGroup 1 0x52743ee801102aa15fc3358003024a00944038064800700440aa88110006574c00540018fba52742bf80012a1e385408396c48003003493c927700a6) (ReplayFast.packedGroup 0 0x743ee88110002381c93c40018012000493b863f0c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40794 : (runProg 6 (evenMask 217) (s40794,get4 s40794 0) p40794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h96 h110 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3123 u116 116) u128 128),Z7090,(R u1 Z3 1)⟩,⟨(R u96 Z798 96),Z4247,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1574 u32 32),Z5017,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2196,Z5864,Z2196,Z2196⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3471,Z7300,(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z985 20),Z4539,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1749,Z5317,Z1749,Z1749⟩,⟨(R u121 Z2538 121),Z6748,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3696,Z7540,(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z4768 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1855,Z5476,Z1855,Z1855⟩,⟨(R u20 Z2681 20),(R Z6860 u111 111),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z621,Z3881,(R Z7728 u116 116),Z621⟩,⟨Z1358,(R (R Z4866 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u71 Z2016 71),Z5695,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2886 64),Z6950,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3321,(R Z7150 u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z4308,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1595 127),Z5198,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2242,Z6130,Z2242,Z2242⟩⟩,⟨⟨Z269,Z3563,Z7327,Z269⟩,⟨Z1051,Z4602,Z1051,Z1051⟩,⟨Z1768,Z5358,Z1768,Z1768⟩,⟨(R (R Z2586 u54 54) u58 58),Z6770,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z401 1),Z3739,Z7589,(R u1 Z401 1)⟩,⟨(R u20 Z1195 20),(R (R Z4788 u12 12) u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1899,Z5523,Z1899,Z1899⟩,⟨Z2749,Z6884,Z2749,Z2749⟩⟩,⟨⟨Z654,(R (R Z4002 u12 12) u76 76),(R Z7757 u116 116),Z654⟩,⟨Z1386,(R (R Z4894 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2068,Z5740,Z2068,Z2068⟩,⟨(R (R Z2930 u116 116) u128 128),Z6975,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7182,(R u1 Z40 1)⟩,⟨Z910,Z4399,Z910,Z910⟩,⟨(R (R u96 Z1657 96) u128 128),Z5248,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2282,Z6614,Z2282,Z2282⟩⟩,⟨⟨(R u7 Z306 7),Z3611,(R Z7393 u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4676,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨Z2632,Z6800,Z2632,Z2632⟩⟩,⟨⟨(R Z466 u12 12),Z3786,(R Z7615 u111 111),(R Z466 u12 12)⟩,⟨(R u121 Z1268 121),(R (R Z4810 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5575,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z695,(R (R Z4038 u12 12) u76 76),Z7807,Z695⟩,⟨(R u96 Z1433 96),Z4937,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 Z2099 57),Z5775,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),(R Z7029 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7261,Z88⟩,⟨(R Z968 u84 84),Z4492,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u65 Z1704 65),Z5279,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6725,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z3656,Z7494,(R u71 Z329 71)⟩,⟨Z1118,Z4723,Z1118,Z1118⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨(R Z2664 u116 116),Z6829,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),Z3830,(R Z7680 u116 116),(R Z515 u12 12)⟩,⟨Z1317,(R (R Z4846 u12 12) u76 76),Z1317,Z1317⟩,⟨(R Z1975 u110 110),Z5667,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2857,(R Z6929 u111 111),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z725 7),Z4107,(R (R Z7849 u111 111) u116 116),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),Z4963,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5809,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7061,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7100,(R u1 Z9 1)⟩,⟨Z811,Z4272,Z811,Z811⟩,⟨(R u96 Z1581 96),Z5023,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2217,Z5962,Z2217,Z2217⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3512,Z7308,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z989 20),Z4547,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1754,Z5322,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3712,(R Z7559 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R (R Z4773 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1865 u116 116),Z5485,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u20 Z2685 20),Z6865,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z631,Z3963,(R Z7739 u116 116),Z631⟩,⟨Z1368,(R (R Z4872 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨(R u64 Z2896 64),Z6955,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z7155 u111 111),(R u65 Z28 65)⟩,⟨Z871,Z4347,Z871,Z871⟩,⟨(R u96 Z1634 96),Z5203,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2256,Z6238,Z2256,Z2256⟩⟩,⟨⟨Z287,Z3569,Z7332,Z287⟩,⟨Z1060,Z4614,Z1060,Z1060⟩,⟨Z1787,Z5364,Z1787,Z1787⟩,⟨Z2605,Z6782,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z422 65),Z3753,Z7593,(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R (R Z4793 u12 12) u76 76),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1919,Z5528,Z1919,Z1919⟩,⟨Z2761,Z6888,Z2761,Z2761⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4010 u12 12) u76 76),(R Z7764 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1390,(R (R Z4899 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2072,Z5747,Z2072,Z2072⟩,⟨(R u57 Z2945 57),(R Z6980 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7202,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),Z4408,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u1 Z1666 1),Z5253,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2310,(R Z6694 u116 116),Z2310,Z2310⟩⟩,⟨⟨(R u7 Z316 7),Z3632,Z7416,(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4684,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨Z2638,Z6808,Z2638,Z2638⟩⟩,⟨⟨Z483,Z3795,(R Z7625 u116 116),Z483⟩,⟨(R u121 Z1276 121),(R (R Z4817 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1953,Z5584,Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4043 u12 12) u76 76),(R (R Z7815 u111 111) u116 116),(R Z703 u110 110)⟩,⟨Z1461,Z4942,Z1461,Z1461⟩,⟨(R u121 Z2115 121),Z5783,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7039,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R Z7275 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),Z4503,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1723,Z5289,Z1723,Z1723⟩,⟨(R Z2427 u63 63),Z6733,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z3666,Z7503,(R u71 Z333 71)⟩,⟨Z1124,(R (R Z4736 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1835,Z5452,Z1835,Z1835⟩,⟨Z2669,Z6841,Z2669,Z2669⟩⟩,⟨⟨Z535,Z3839,Z7693,Z535⟩,⟨Z1328,(R (R Z4851 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u7 Z1984 7),Z5674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),Z6934,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4115,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z4977,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5826,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7069,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7112,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4291,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1585 96),Z5048,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2230,(R Z6022 u116 116),Z2230,Z2230⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3525,(R Z7318 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,Z4567,Z1025,Z1025⟩,⟨Z1758,Z5331,Z1758,Z1758⟩,⟨Z2556,Z6758,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z369 71),Z3726,Z7568,(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z4778 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1869 u116 116),Z5496,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2735,(R Z6871 u111 111),Z2735,Z2735⟩⟩,⟨⟨Z644,(R (R Z3976 u12 12) u76 76),(R Z7746 u116 116),Z644⟩,⟨Z1373,(R (R Z4878 u12 12) u76 76),Z1373,Z1373⟩,⟨(R Z2054 u48 48),Z5711,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2907,Z6960,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7161 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z879 20),Z4359,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u96 Z1640 96),Z5212,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6374,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩⟩,⟨⟨Z293,Z3589,Z7353,Z293⟩,⟨Z1073,Z4628,Z1073,Z1073⟩,⟨Z1791,Z5373,Z1791,Z1791⟩,⟨Z2611,Z6787,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),Z3763,Z7598,(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),(R (R Z4797 u12 12) u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1923,Z5545,Z1923,Z1923⟩,⟨(R Z2769 u125 125),Z6892,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z679,(R (R Z4016 u12 12) u76 76),(R Z7780 u116 116),Z679⟩,⟨Z1394,Z4926,Z1394,Z1394⟩,⟨(R u112 Z2076 112),Z5755,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2949 121),(R Z6990 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,Z7223,(R u65 Z64 65)⟩,⟨(R u20 Z919 20),Z4416,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u65 Z1689 65),Z5260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6715,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3641,(R Z7451 u116 116),(R u71 Z320 71)⟩,⟨Z1107,Z4699,Z1107,Z1107⟩,⟨Z1823,Z5419,Z1823,Z1823⟩,⟨Z2656,Z6812,Z2656,Z2656⟩⟩,⟨⟨(R Z487 u76 76),Z3806,Z7634,(R Z487 u76 76)⟩,⟨Z1282,(R (R Z4824 u12 12) u76 76),Z1282,Z1282⟩,⟨Z1960,Z5657,Z1960,Z1960⟩,⟨Z2832,Z6920,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z710 7),Z4064,(R Z7825 u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4947,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2123 121),Z5791,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),(R Z7050 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3451,(R Z7288 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z977 20),Z4514,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1731,Z5303,Z1731,Z1731⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z6739,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z3674,Z7512,(R u7 Z337 7)⟩,⟨Z1128,(R (R Z4741 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1839,Z5464,Z1839,Z1839⟩,⟨(R u20 Z2673 20),(R Z6846 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R Z543 u76 76),Z3858,Z7706,(R Z543 u76 76)⟩,⟨Z1338,(R (R Z4856 u12 12) u76 76),Z1338,Z1338⟩,⟨(R u7 Z1992 7),Z5678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),Z6939,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4214,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z4994,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2177,Z5833,Z2177,Z2177⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),Z7130,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5193,Z1590,Z1590⟩,⟨(R Z2238 u111 111),Z6074,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z262,Z3531,Z7323,Z262⟩,⟨Z1041,Z4583,Z1041,Z1041⟩,⟨Z1762,Z5353,Z1762,Z1762⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),Z3733,Z7578,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z4782 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1879,Z5504,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6878 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z650,(R (R Z3988 u12 12) u76 76),Z7750,Z650⟩,⟨Z1379,(R (R Z4889 u12 12) u76 76),Z1379,Z1379⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6969 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7173,(R u1 Z36 1)⟩,⟨Z897,Z4379,Z897,Z897⟩,⟨(R u96 Z1649 96),Z5219,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2273 112),(R Z6442 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z297,Z3595,(R Z7375 u116 116),Z297⟩,⟨Z1077,Z4640,Z1077,Z1077⟩,⟨Z1799,Z5379,Z1799,Z1799⟩,⟨Z2619,Z6795,Z2619,Z2619⟩⟩,⟨⟨Z446,Z3780,Z7608,Z446⟩,⟨(R u57 Z1244 57),(R (R Z4804 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1931,Z5556,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6896,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z686,(R (R Z4028 u12 12) u76 76),(R Z7800 u111 111),Z686⟩,⟨(R u20 Z1409 20),Z4931,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u57 Z2089 57),Z5764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7009,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R Z7246 u116 116),(R u65 Z68 65)⟩,⟨Z958,Z4476,Z958,Z958⟩,⟨(R u65 Z1698 65),Z5271,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6719,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3647,(R Z7484 u116 116),(R u71 Z325 71)⟩,⟨Z1113,Z4711,Z1113,Z1113⟩,⟨Z1827,Z5443,Z1827,Z1827⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z491,Z3823,(R Z7650 u116 116),Z491⟩,⟨(R Z1312 u58 58),(R (R Z4841 u12 12) u76 76),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨Z2852,Z6924,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z719 7),Z4092,(R Z7838 u116 116),(R u7 Z719 7)⟩,⟨Z1484,Z4956,Z1484,Z1484⟩,⟨Z2131,Z5803,Z2131,Z2131⟩,⟨(R u57 Z3033 57),Z7056,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3456,Z7295,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z981 20),Z4531,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1741,Z5310,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6743,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3689,Z7518,(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z4746 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨Z2677,Z6856,Z2677,Z2677⟩⟩,⟨⟨Z602,Z3864,(R Z7716 u116 116),Z602⟩,⟨Z1346,(R (R Z4862 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u7 Z1997 7),Z5684,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z6946,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z4231,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R u126 Z1545 126),Z4999,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2187 u110 110),Z5857,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3107,Z7083,Z3107,Z3107⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3204 126),Z7095,(R u1 Z4 1)⟩,⟨(R u112 Z799 112),Z4248,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5018,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2198,Z5866,Z2198,Z2198⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3472,Z7303,(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z986 20),Z4540,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1750,Z5318,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3707,(R Z7544 u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R Z4769 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1857,Z5478,Z1857,Z1857⟩,⟨(R u20 Z2682 20),(R Z6861 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z625,Z3889,(R (R Z7730 u111 111) u116 116),Z625⟩,⟨Z1361,(R (R Z4868 u12 12) u76 76),Z1361,Z1361⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2887 64),Z6951,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,Z7152,(R u65 Z25 65)⟩,⟨Z859,Z4316,Z859,Z859⟩,⟨(R u127 Z1597 127),Z5199,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2244,Z6150,Z2244,Z2244⟩⟩,⟨⟨Z270,Z3564,Z7328,Z270⟩,⟨Z1053,Z4603,Z1053,Z1053⟩,⟨Z1770,Z5360,Z1770,Z1770⟩,⟨Z2592,Z6772,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z415 65),Z3741,Z7590,(R u65 Z415 65)⟩,⟨(R u20 Z1201 20),(R (R Z4789 u12 12) u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1905,Z5524,Z1905,Z1905⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨Z657,(R (R Z4004 u12 12) u76 76),Z7759,Z657⟩,⟨Z1387,(R (R Z4895 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2069,Z5741,Z2069,Z2069⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7185 u111 111),(R u1 Z41 1)⟩,⟨(R Z911 u84 84),Z4400,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5249,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2285 112),(R Z6622 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R u7 Z312 7),Z3612,Z7399,(R u7 Z312 7)⟩,⟨(R Z1099 u54 54),Z4679,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1816,Z5391,Z1816,Z1816⟩,⟨Z2634,(R Z6804 u116 116),Z2634,Z2634⟩⟩,⟨⟨Z472,Z3787,(R Z7616 u116 116),Z472⟩,⟨(R u121 Z1270 121),(R (R Z4811 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5578,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z699,(R (R Z4040 u12 12) u76 76),Z7808,Z699⟩,⟨(R (R Z1444 u76 76) u84 84),Z4938,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u57 Z2100 57),Z5776,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),(R Z7032 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3428,(R Z7262 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4495,Z969,Z969⟩,⟨Z1706,Z5281,Z1706,Z1706⟩,⟨(R Z2423 u48 48),(R Z6729 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u71 Z330 71),Z3661,Z7495,(R u71 Z330 71)⟩,⟨Z1119,Z4724,Z1119,Z1119⟩,⟨Z1832,Z5449,Z1832,Z1832⟩,⟨Z2665,Z6832,Z2665,Z2665⟩⟩,⟨⟨(R Z518 u12 12),Z3833,(R Z7683 u116 116),(R Z518 u12 12)⟩,⟨Z1322,(R (R Z4847 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z1976 u110 110),Z5668,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2858,Z6931,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z733 71),Z4108,(R (R Z7852 u111 111) u116 116),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),Z4967,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5811,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3255 127),Z7101,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4278,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1582 96),Z5030,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3517,Z7309,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z990 20),Z4548,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1755,Z5324,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6754,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3713,(R Z7562 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R Z4774 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1866,Z5486,Z1866,Z1866⟩,⟨(R u20 Z2686 20),(R Z6866 u111 111),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z632,Z3967,Z7741,Z632⟩,⟨Z1369,(R (R Z4873 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2043,Z5702,Z2043,Z2043⟩,⟨Z2897,(R Z6957 u116 116),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z7156 u116 116),(R u65 Z29 65)⟩,⟨Z873,Z4348,Z873,Z873⟩,⟨(R u96 Z1635 96),Z5205,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6266,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩⟩,⟨⟨Z288,Z3570,Z7333,Z288⟩,⟨Z1067,Z4615,Z1067,Z1067⟩,⟨Z1788,Z5367,Z1788,Z1788⟩,⟨(R Z2607 u116 116),Z6783,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3754,(R Z7594 u111 111),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R (R Z4794 u12 12) u76 76),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1920,Z5529,Z1920,Z1920⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4011 u12 12) u76 76),(R (R Z7766 u111 111) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1391,(R (R Z4901 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u112 Z2073 112),Z5748,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2946 57),Z6983,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3386,Z7203,(R u1 Z45 1)⟩,⟨Z915,Z4411,Z915,Z915⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2313,(R (R Z6702 u111 111) u116 116),Z2313,Z2313⟩⟩,⟨⟨(R u7 Z317 7),Z3633,(R Z7421 u116 116),(R u7 Z317 7)⟩,⟨Z1103,Z4687,Z1103,Z1103⟩,⟨Z1820,Z5405,Z1820,Z1820⟩,⟨Z2651,Z6809,Z2651,Z2651⟩⟩,⟨⟨Z484,Z3801,(R Z7628 u116 116),Z484⟩,⟨(R u121 Z1277 121),(R (R Z4820 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨Z2821,(R Z6915 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4044 u12 12) u76 76),(R Z7817 u116 116),(R Z704 u110 110)⟩,⟨Z1464,Z4943,Z1464,Z1464⟩,⟨(R u121 Z2117 121),Z5784,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7041,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R Z7276 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z974 20),Z4504,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1724,Z5290,Z1724,Z1724⟩,⟨(R u112 Z2498 112),Z6735,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z334,Z3670,Z7506,Z334⟩,⟨Z1125,(R (R Z4737 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1836,Z5454,Z1836,Z1836⟩,⟨(R u20 Z2670 20),Z6843,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z538,Z3840,(R Z7695 u116 116),Z538⟩,⟨Z1331,(R (R Z4853 u12 12) u76 76),Z1331,Z1331⟩,⟨(R u7 Z1986 7),Z5675,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,Z6936,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z745 71),Z4116,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1533 126),Z4991,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2164,Z5829,Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z7070,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7121,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5051,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3527,Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,Z4571,Z1030,Z1030⟩,⟨Z1759,Z5334,Z1759,Z1759⟩,⟨Z2560,Z6759,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3727,Z7569,(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z4779 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1870 u116 116),Z5500,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2738,(R Z6872 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z646,(R (R Z3982 u12 12) u76 76),Z7747,Z646⟩,⟨Z1375,(R (R Z4879 u12 12) u76 76),Z1375,Z1375⟩,⟨(R Z2055 u48 48),Z5714,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2908,Z6961,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R Z7165 u116 116),(R u65 Z33 65)⟩,⟨Z882,Z4360,Z882,Z882⟩,⟨(R u96 Z1643 96),Z5213,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2269 112),(R Z6394 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z294,Z3591,Z7356,Z294⟩,⟨Z1074,Z4631,Z1074,Z1074⟩,⟨Z1794,Z5374,Z1794,Z1794⟩,⟨(R Z2612 u116 116),(R Z6791 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3775,Z7601,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z4799 u12 12) u76 76),Z1235,Z1235⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R Z2770 u125 125),Z6893,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z680,(R (R Z4020 u12 12) u76 76),(R Z7792 u116 116),Z680⟩,⟨(R u20 Z1396 20),Z4927,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2079,Z5758,Z2079,Z2079⟩,⟨(R u121 Z2951 121),Z6994,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R Z7225 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z922 20),Z4470,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u65 Z1692 65),Z5262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6716,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3642,(R Z7466 u116 116),(R u71 Z321 71)⟩,⟨Z1108,Z4700,Z1108,Z1108⟩,⟨Z1824,Z5421,Z1824,Z1824⟩,⟨Z2657,(R Z6815 u111 111),Z2657,Z2657⟩⟩,⟨⟨(R Z488 u76 76),Z3808,Z7639,(R Z488 u76 76)⟩,⟨Z1288,(R (R Z4838 u12 12) u76 76),Z1288,Z1288⟩,⟨Z1962,Z5658,Z1962,Z1962⟩,⟨Z2848,Z6921,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z713 7),Z4068,(R Z7827 u111 111),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4949,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2125 121),Z5793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),(R Z7051 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R (R Z7290 u111 111) u116 116),Z141⟩,⟨(R u20 Z978 20),Z4518,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1734,Z5304,Z1734,Z1734⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z6740,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z3675,Z7513,(R u7 Z338 7)⟩,⟨Z1129,(R (R Z4742 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1844,Z5465,Z1844,Z1844⟩,⟨Z2674,Z6847,Z2674,Z2674⟩⟩,⟨⟨(R Z544 u76 76),Z3859,Z7708,(R Z544 u76 76)⟩,⟨Z1339,(R (R Z4857 u12 12) u76 76),Z1339,Z1339⟩,⟨(R u7 Z1993 7),Z5681,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),Z6940,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4215,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z4996,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2183 u110 110),Z5835,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u64 Z3088 64),Z7075,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z7135 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4303,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,Z5194,Z1591,Z1591⟩,⟨Z2239,Z6106,Z2239,Z2239⟩⟩,⟨⟨Z265,Z3533,Z7324,Z265⟩,⟨Z1044,Z4584,Z1044,Z1044⟩,⟨Z1763,Z5354,Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),Z6764,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3735,Z7581,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z4784 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1893,Z5506,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6879 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z651,(R (R Z3990 u12 12) u76 76),(R Z7751 u111 111),Z651⟩,⟨Z1381,(R (R Z4890 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2062,Z5722,Z2062,Z2062⟩,⟨(R (R Z2926 u116 116) u128 128),Z6971,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7175,(R u1 Z37 1)⟩,⟨Z899,Z4380,Z899,Z899⟩,⟨(R (R u96 Z1654 96) u128 128),Z5223,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u112 Z2274 112),Z6506,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z298,Z3596,(R Z7381 u116 116),Z298⟩,⟨Z1079,Z4643,Z1079,Z1079⟩,⟨Z1802,Z5382,Z1802,Z1802⟩,⟨Z2620,Z6796,Z2620,Z2620⟩⟩,⟨⟨Z459,Z3782,(R Z7610 u116 116),Z459⟩,⟨(R u57 Z1245 57),(R (R Z4805 u12 12) u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1937,Z5560,Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z6897,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z689,(R (R Z4030 u12 12) u76 76),(R Z7801 u116 116),Z689⟩,⟨(R u96 Z1421 96),Z4933,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u57 Z2093 57),Z5765,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z7014 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,Z7250,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z4477,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u65 Z1700 65),Z5272,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6720,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3649,Z7489,(R u71 Z326 71)⟩,⟨Z1114,Z4712,Z1114,Z1114⟩,⟨Z1828,Z5444,Z1828,Z1828⟩,⟨(R Z2661 u116 116),Z6820,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z492 u76 76),Z3824,Z7654,(R Z492 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4843 u12 12) u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z1971 u110 110),Z5663,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z2853 127),Z6925,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4099,(R (R Z7840 u111 111) u116 116),(R u7 Z720 7)⟩,⟨Z1485,Z4957,Z1485,Z1485⟩,⟨Z2136,Z5804,Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z7058,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3458,Z7297,(R Z189 u76 76)⟩,⟨(R u20 Z982 20),Z4532,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1743,Z5313,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3690,(R Z7520 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z4747 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1849,Z5470,Z1849,Z1849⟩,⟨Z2678,Z6857,Z2678,Z2678⟩⟩,⟨⟨Z605,Z3866,(R Z7720 u111 111),Z605⟩,⟨Z1347,(R (R Z4863 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u71 Z2007 71),Z5685,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2883 64),Z6947,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u96 Z787 96),Z4235,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u126 Z1546 126),Z5000,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2188 u110 110),Z5858,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7084,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3206 126),Z7096,(R u1 Z5 1)⟩,⟨(R u112 (R u96 Z800 96) 112),Z4256,(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨(R Z1579 u63 63),Z5019,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩⟩,⟨⟨Z194,Z3503,(R Z7305 u116 116),Z194⟩,⟨(R u20 Z987 20),Z4543,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1752,Z5319,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6750,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3708,(R Z7549 u111 111),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z4770 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1859,Z5479,Z1859,Z1859⟩,⟨Z2683,Z6863,Z2683,Z2683⟩⟩,⟨⟨Z628,Z3892,Z7734,Z628⟩,⟨Z1363,(R (R Z4870 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u71 Z2022 71),Z5698,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z6952,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,Z7153,(R u65 Z26 65)⟩,⟨Z864,Z4328,Z864,Z864⟩,⟨(R u127 Z1598 127),Z5200,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2245,Z6202,Z2245,Z2245⟩⟩,⟨⟨Z271,Z3566,(R Z7330 u116 116),Z271⟩,⟨Z1056,Z4610,Z1056,Z1056⟩,⟨Z1771,Z5361,Z1771,Z1771⟩,⟨Z2593,(R Z6777 u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z418 65),Z3750,Z7591,(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R (R Z4790 u12 12) u76 76),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1908,Z5526,Z1908,Z1908⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨Z663,(R (R Z4006 u12 12) u76 76),(R Z7761 u116 116),Z663⟩,⟨Z1388,(R (R Z4896 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u112 Z2070 112),Z5744,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2940 57),Z6977,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7186 u116 116),(R u1 Z42 1)⟩,⟨(R Z912 u84 84),Z4403,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1659,Z5250,Z1659,Z1659⟩,⟨(R Z2292 u76 76),(R Z6646 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩⟩,⟨⟨(R u7 Z314 7),Z3613,Z7412,(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4680,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1817,Z5394,Z1817,Z1817⟩,⟨Z2635,Z6806,Z2635,Z2635⟩⟩,⟨⟨Z473,Z3789,(R Z7621 u116 116),Z473⟩,⟨(R u121 Z1271 121),(R (R Z4814 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5581,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6903,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4041 u12 12) u76 76),(R Z7810 u116 116),(R Z701 u110 110)⟩,⟨Z1447,Z4940,Z1447,Z1447⟩,⟨(R u57 Z2102 57),Z5780,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7037,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3430,(R Z7263 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),Z4496,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1712,Z5282,Z1712,Z1712⟩,⟨(R (R Z2425 u48 48) u63 63),Z6731,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z3663,(R Z7499 u116 116),(R u71 Z331 71)⟩,⟨Z1121,(R (R Z4734 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1833,Z5450,Z1833,Z1833⟩,⟨Z2667,(R Z6837 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z519,Z3835,(R (R Z7685 u111 111) u116 116),Z519⟩,⟨Z1325,(R (R Z4849 u12 12) u76 76),Z1325,Z1325⟩,⟨Z1977,Z5669,Z1977,Z1977⟩,⟨(R u127 Z2859 127),Z6932,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4111,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),Z4973,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2160 u58 58),Z5814,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7066 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7105 u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4279,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5042,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2223,Z6002,Z2223,Z2223⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3519,Z7310,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z992 20),Z4554,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1756,Z5328,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3715,(R (R Z7564 u111 111) u116 116),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z4775 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1867 u116 116),Z5494,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2687,(R Z6867 u116 116),Z2687,Z2687⟩⟩,⟨⟨Z635,(R (R Z3974 u12 12) u76 76),Z7742,Z635⟩,⟨Z1370,(R (R Z4874 u12 12) u76 76),Z1370,Z1370⟩,⟨(R Z2052 u48 48),Z5703,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2898 64),Z6958,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z7158,(R u65 Z30 65)⟩,⟨(R u20 Z875 20),Z4356,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u96 Z1637 96),Z5208,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2266 u12 12),(R Z6286 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z289,Z3572,(R Z7341 u116 116),Z289⟩,⟨Z1070,Z4616,Z1070,Z1070⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨(R Z2608 u116 116),Z6785,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3756,(R Z7595 u116 116),(R u65 Z427 65)⟩,⟨(R u96 Z1223 96),(R (R Z4795 u12 12) u76 76),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1921,Z5530,Z1921,Z1921⟩,⟨(R Z2766 u125 125),Z6890,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4012 u12 12) u76 76),(R Z7768 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1392,Z4922,Z1392,Z1392⟩,⟨(R u112 Z2074 112),Z5750,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z2947 57),Z6987,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R Z7213 u116 116),(R u65 Z62 65)⟩,⟨(R Z916 u84 84),Z4412,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u1 Z1674 1),Z5255,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z3635,(R Z7442 u116 116),(R u71 Z318 71)⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨Z1821,Z5406,Z1821,Z1821⟩,⟨Z2652,Z6810,Z2652,Z2652⟩⟩,⟨⟨Z485,Z3803,(R (R Z7630 u111 111) u116 116),Z485⟩,⟨(R u121 Z1279 121),(R (R Z4821 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨Z2825,Z6918,Z2825,Z2825⟩⟩,⟨⟨Z705,Z4055,(R Z7821 u116 116),Z705⟩,⟨(R (R Z1469 u30 30) u61 61),Z4944,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2119 121),Z5786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7044,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R Z7281 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z975 20),Z4507,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1726,Z5300,Z1726,Z1726⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z6737,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3671,Z7508,(R u7 Z335 7)⟩,⟨Z1126,(R (R Z4739 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1837,Z5461,Z1837,Z1837⟩,⟨Z2671,Z6844,Z2671,Z2671⟩⟩,⟨⟨(R Z540 u76 76),Z3841,(R Z7703 u116 116),(R Z540 u76 76)⟩,⟨Z1336,(R (R Z4854 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u7 Z1987 7),Z5676,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z6937,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z748 71),Z4207,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),Z4992,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2166,Z5830,Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z7072,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7122,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4295,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5052,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R Z2236 u111 111),Z6038,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3528,Z7321,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4575,Z1032,Z1032⟩,⟨Z1760,Z5337,Z1760,Z1760⟩,⟨Z2563,Z6760,Z2563,Z2563⟩⟩,⟨⟨Z386,Z3729,Z7572,Z386⟩,⟨(R u71 Z1171 71),(R (R Z4780 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6874,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z647,(R (R Z3984 u12 12) u76 76),Z7748,Z647⟩,⟨Z1376,(R (R Z4880 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2057,Z5715,Z2057,Z2057⟩,⟨Z2914,Z6964,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,(R Z7168 u116 116),(R u65 Z34 65)⟩,⟨Z883,Z4364,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5214,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2270,Z6410,Z2270,Z2270⟩⟩,⟨⟨Z295,Z3593,(R Z7360 u116 116),Z295⟩,⟨Z1075,Z4636,Z1075,Z1075⟩,⟨Z1796,Z5376,Z1796,Z1796⟩,⟨Z2613,Z6793,Z2613,Z2613⟩⟩,⟨⟨Z436,Z3776,(R Z7603 u116 116),Z436⟩,⟨(R u57 Z1239 57),(R (R Z4801 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z683,(R (R Z4026 u12 12) u76 76),Z7798,Z683⟩,⟨Z1398,Z4928,Z1398,Z1398⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6999 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,Z7232,(R u65 Z66 65)⟩,⟨(R u20 Z926 20),Z4473,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u65 Z1694 65),Z5268,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2339,Z6717,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z322 71),Z3644,(R Z7472 u116 116),(R u71 Z322 71)⟩,⟨Z1109,Z4703,Z1109,Z1109⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨Z2658,(R Z6816 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z489 u76 76),Z3809,(R Z7641 u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4839 u12 12) u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1963,Z5659,Z1963,Z1963⟩,⟨(R Z2850 u63 63),Z6922,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4080,(R Z7828 u116 116),(R u7 Z714 7)⟩,⟨Z1475,Z4952,Z1475,Z1475⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3454,Z7293,(R u20 Z160 20)⟩,⟨(R u20 Z979 20),Z4524,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1735,Z5307,Z1735,Z1735⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6741,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z3677,Z7515,(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z4743 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨(R u20 Z2675 20),Z6849,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z545,Z3861,(R Z7710 u116 116),Z545⟩,⟨Z1340,(R (R Z4859 u12 12) u76 76),Z1340,Z1340⟩,⟨(R u7 Z1995 7),Z5682,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2869 127),Z6942,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4218,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z4997,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2185 u110 110),Z5854,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u64 Z3089 64),Z7078,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z7138,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4304,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1592 127),Z5196,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2240 u111 111),Z6114,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z267,Z3534,Z7325,Z267⟩,⟨Z1046,Z4598,Z1046,Z1046⟩,⟨Z1764,Z5355,Z1764,Z1764⟩,⟨(R (R Z2582 u54 54) u58 58),Z6766,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z395 1),Z3737,(R Z7586 u116 116),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z4785 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1894,Z5521,Z1894,Z1894⟩,⟨Z2746,(R (R Z6881 u111 111) u116 116),Z2746,Z2746⟩⟩,⟨⟨Z652,(R (R Z3992 u12 12) u76 76),(R Z7752 u116 116),Z652⟩,⟨Z1384,(R (R Z4891 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u112 Z2064 112),Z5730,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2928 u128 128),Z6972,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7176,(R u1 Z38 1)⟩,⟨Z907,Z4384,Z907,Z907⟩,⟨(R (R u96 Z1655 96) u128 128),Z5229,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u112 Z2279 112),Z6542,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3608,Z7383,(R u7 Z304 7)⟩,⟨Z1082,Z4644,Z1082,Z1082⟩,⟨Z1813,Z5384,Z1813,Z1813⟩,⟨Z2623,Z6798,Z2623,Z2623⟩⟩,⟨⟨(R Z461 u12 12),Z3783,Z7613,(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z4807 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5564,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z6898 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z690,(R (R Z4032 u12 12) u76 76),Z7803,Z690⟩,⟨Z1424,Z4934,Z1424,Z1424⟩,⟨(R u57 Z2095 57),Z5766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7020 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,Z7253,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4490,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u65 Z1701 65),Z5273,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6721,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3651,Z7490,(R u71 Z327 71)⟩,⟨Z1115,Z4715,Z1115,Z1115⟩,⟨Z1829,Z5445,Z1829,Z1829⟩,⟨(R Z2662 u116 116),Z6822,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,Z3825,(R Z7665 u116 116),Z493⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4844 u12 12) u76 76),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z1972 u110 110),Z5664,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2855,Z6926,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z722 7),Z4100,(R Z7844 u116 116),(R u7 Z722 7)⟩,⟨Z1487,Z4960,Z1487,Z1487⟩,⟨Z2145,Z5807,Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7059,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3469,Z7298,(R Z190 u84 84)⟩,⟨(R u20 Z983 20),Z4535,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1744,Z5315,Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R Z6745 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3691,Z7524,(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z4748 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1851,Z5473,Z1851,Z1851⟩,⟨(R u20 Z2679 20),Z6858,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z609,Z3868,(R Z7721 u116 116),Z609⟩,⟨Z1349,(R (R Z4864 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u71 Z2010 71),Z5693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,Z6948,Z2884,Z2884⟩⟩,⟨⟨(R u112 Z788 112),Z4239,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1553,Z5015,Z1553,Z1553⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R (R Z3119 u116 116) u128 128),Z7088,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3208 126),Z7097,(R u1 Z7 1)⟩,⟨(R u112 (R u96 Z804 96) 112),Z4260,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 Z1580 96),Z5021,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2207,Z5958,Z2207,Z2207⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3505,Z7307,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z988 20),Z4544,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1753,Z5321,Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z6751,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3710,(R Z7550 u116 116),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z4772 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1862,Z5482,Z1862,Z1862⟩,⟨(R u20 Z2684 20),Z6864,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z629,Z3955,Z7737,Z629⟩,⟨Z1365,(R (R Z4871 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨(R u64 Z2895 64),Z6953,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,Z7154,(R u65 Z27 65)⟩,⟨(R u20 Z866 20),Z4340,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u96 Z1633 96),Z5202,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2250,Z6234,Z2250,Z2250⟩⟩,⟨⟨Z272,Z3568,Z7331,Z272⟩,⟨Z1058,Z4611,Z1058,Z1058⟩,⟨Z1773,Z5363,Z1773,Z1773⟩,⟨Z2596,Z6780,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),Z3752,Z7592,(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R (R Z4791 u12 12) u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1911,Z5527,Z1911,Z1911⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4008 u12 12) u76 76),(R Z7763 u111 111),(R Z674 u46 46)⟩,⟨Z1389,(R (R Z4898 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u112 Z2071 112),Z5745,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2941 57),Z6978,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R Z7200 u116 116),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),Z4407,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1663 1),Z5252,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2295,(R Z6666 u116 116),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z315 7),Z3620,Z7413,(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4683,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1818,Z5395,Z1818,Z1818⟩,⟨Z2637,Z6807,Z2637,Z2637⟩⟩,⟨⟨Z476,Z3792,Z7623,Z476⟩,⟨(R u121 Z1274 121),(R (R Z4816 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z6905,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4042 u12 12) u76 76),(R Z7813 u116 116),(R Z702 u110 110)⟩,⟨Z1459,Z4941,Z1459,Z1459⟩,⟨(R u121 Z2112 121),Z5781,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7038,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R Z7270 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z972 20),Z4499,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1718,Z5283,Z1718,Z1718⟩,⟨(R (R Z2426 u48 48) u63 63),Z6732,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z3665,Z7501,(R u71 Z332 71)⟩,⟨Z1123,(R (R Z4735 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1834,Z5451,Z1834,Z1834⟩,⟨Z2668,Z6840,Z2668,Z2668⟩⟩,⟨⟨Z532,Z3837,Z7690,Z532⟩,⟨Z1326,(R (R Z4850 u12 12) u76 76),Z1326,Z1326⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2860 127),Z6933,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z4976,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5825,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7068,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7107,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4284,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1584 96),Z5044,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2224,Z6014,Z2224,Z2224⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3524,Z7313,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4566,Z1023,Z1023⟩,⟨Z1757,Z5330,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3725,Z7567,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z4776 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1868 u116 116),Z5495,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2719,Z6868,Z2719,Z2719⟩⟩,⟨⟨Z641,(R (R Z3975 u12 12) u76 76),Z7743,Z641⟩,⟨Z1372,(R (R Z4877 u12 12) u76 76),Z1372,Z1372⟩,⟨Z2053,Z5705,Z2053,Z2053⟩,⟨(R Z2901 u54 54),Z6959,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z7159,(R u65 Z31 65)⟩,⟨(R u20 Z877 20),Z4358,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u96 Z1638 96),Z5210,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6354,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩⟩,⟨⟨Z290,Z3579,(R Z7351 u116 116),Z290⟩,⟨Z1072,Z4627,Z1072,Z1072⟩,⟨Z1790,Z5370,Z1790,Z1790⟩,⟨(R Z2610 u116 116),Z6786,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3757,Z7596,(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),(R (R Z4796 u12 12) u76 76),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1922,Z5540,Z1922,Z1922⟩,⟨(R Z2767 u125 125),Z6891,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4014 u12 12) u76 76),(R Z7774 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1393,Z4925,Z1393,Z1393⟩,⟨Z2075,Z5753,Z2075,Z2075⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7217,(R u65 Z63 65)⟩,⟨(R u20 Z918 20),Z4415,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u1 Z1675 1),Z5256,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6714,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3637,Z7446,(R u71 Z319 71)⟩,⟨Z1106,Z4695,Z1106,Z1106⟩,⟨Z1822,Z5409,Z1822,Z1822⟩,⟨Z2655,Z6811,Z2655,Z2655⟩⟩,⟨⟨Z486,Z3805,(R Z7632 u116 116),Z486⟩,⟨(R u121 Z1280 121),(R (R Z4823 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1957,Z5655,Z1957,Z1957⟩,⟨Z2826,Z6919,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z707 7),Z4060,Z7823,(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z4946,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2121 121),Z5790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3449,(R Z7285 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z976 20),Z4508,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z6738,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3672,(R Z7510 u116 116),(R u7 Z336 7)⟩,⟨Z1127,(R (R Z4740 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1838,Z5462,Z1838,Z1838⟩,⟨Z2672,(R Z6845 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R Z541 u76 76),Z3854,Z7705,(R Z541 u76 76)⟩,⟨Z1337,(R (R Z4855 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u7 Z1990 7),Z5677,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z6938,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z758,Z4211,Z758,Z758⟩,⟨(R u126 Z1536 126),Z4993,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2171,Z5832,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z7073,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u62 Z3275 62) 64),(R Z7126 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5054,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R Z2237 u111 111),Z6054,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z247,Z3530,Z7322,Z247⟩,⟨Z1038,Z4579,Z1038,Z1038⟩,⟨Z1761,Z5352,Z1761,Z1761⟩,⟨Z2570,(R Z6761 u111 111),Z2570,Z2570⟩⟩,⟨⟨Z387,Z3732,(R Z7576 u116 116),Z387⟩,⟨(R u71 Z1172 71),(R (R Z4781 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1873,Z5503,Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6876 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z649,(R (R Z3987 u12 12) u76 76),Z7749,Z649⟩,⟨Z1378,(R (R Z4881 u12 12) u76 76),Z1378,Z1378⟩,⟨(R u112 Z2058 112),Z5719,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2920,Z6965,Z2920,Z2920⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R Z7170 u111 111) u116 116),Z35⟩,⟨Z895,Z4376,Z895,Z895⟩,⟨(R u96 Z1646 96),Z5216,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2271,Z6422,Z2271,Z2271⟩⟩,⟨⟨Z296,Z3594,(R Z7367 u111 111),Z296⟩,⟨Z1076,Z4639,Z1076,Z1076⟩,⟨Z1797,Z5377,Z1797,Z1797⟩,⟨Z2618,Z6794,Z2618,Z2618⟩⟩,⟨⟨Z440,Z3778,Z7605,Z440⟩,⟨(R u57 Z1242 57),(R (R Z4803 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1928,Z5553,Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z6895,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z684,(R (R Z4027 u12 12) u76 76),Z7799,Z684⟩,⟨(R u20 Z1403 20),Z4929,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z7003,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7241,(R u65 Z67 65)⟩,⟨Z943,Z4475,Z943,Z943⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6718,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3645,(R Z7477 u116 116),(R u71 Z324 71)⟩,⟨Z1112,Z4704,Z1112,Z1112⟩,⟨Z1826,Z5428,Z1826,Z1826⟩,⟨Z2659,Z6817,Z2659,Z2659⟩⟩,⟨⟨(R Z490 u76 76),Z3822,Z7646,(R Z490 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4840 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1966,Z5660,Z1966,Z1966⟩,⟨(R Z2851 u63 63),Z6923,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4083,(R (R Z7830 u111 111) u116 116),(R u7 Z716 7)⟩,⟨Z1476,Z4954,Z1476,Z1476⟩,⟨(R u121 Z2128 121),Z5802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z7055,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3455,Z7294,(R Z163 u12 12)⟩,⟨(R u20 Z980 20),Z4530,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1740,Z5308,Z1740,Z1740⟩,⟨Z2507,Z6742,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3679,Z7516,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z4745 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1846,Z5468,Z1846,Z1846⟩,⟨(R u20 Z2676 20),(R Z6854 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z599,Z3862,Z7714,Z599⟩,⟨Z1341,(R (R Z4860 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u7 Z1996 7),Z5683,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R Z6944 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z4230,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R u126 Z1544 126),Z4998,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2186,Z5855,Z2186,Z2186⟩,⟨(R Z3095 u58 58),Z7082,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7143 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4307,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1594 127),Z5197,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2241 u111 111),Z6122,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z268,Z3551,Z7326,Z268⟩,⟨Z1050,Z4599,Z1050,Z1050⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6767,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3738,Z7588,(R u1 Z398 1)⟩,⟨(R u20 Z1194 20),(R (R Z4787 u12 12) u76 76),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1897,Z5522,Z1897,Z1897⟩,⟨Z2748,(R Z6883 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z653,(R (R Z3996 u12 12) u76 76),Z7753,Z653⟩,⟨Z1385,(R (R Z4892 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u112 Z2067 112),Z5738,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6974,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,Z7179,(R u1 Z39 1)⟩,⟨Z908,Z4392,Z908,Z908⟩,⟨(R (R u96 Z1656 96) u128 128),Z5247,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u112 Z2280 112),(R Z6562 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u7 Z305 7),Z3610,(R Z7390 u116 116),(R u7 Z305 7)⟩,⟨Z1088,Z4675,Z1088,Z1088⟩,⟨Z1814,Z5385,Z1814,Z1814⟩,⟨Z2630,Z6799,Z2630,Z2630⟩⟩,⟨⟨(R Z462 u12 12),Z3784,Z7614,(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),(R (R Z4809 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1946 u46 46),Z5574,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2809 126),(R Z6899 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z692,(R (R Z4035 u12 12) u76 76),(R Z7806 u116 116),Z692⟩,⟨(R u96 Z1427 96),Z4935,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u57 Z2097 57),Z5774,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),(R Z7025 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3425,(R Z7255 u116 116),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4491,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u65 Z1703 65),Z5274,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6724,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3653,Z7491,(R u71 Z328 71)⟩,⟨Z1116,Z4716,Z1116,Z1116⟩,⟨Z1830,Z5446,Z1830,Z1830⟩,⟨(R Z2663 u116 116),(R Z6827 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),Z3829,(R Z7676 u116 116),(R Z514 u12 12)⟩,⟨Z1316,(R (R Z4845 u12 12) u76 76),Z1316,Z1316⟩,⟨(R Z1974 u110 110),Z5666,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u127 Z2856 127),Z6928,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4103,(R (R Z7846 u111 111) u116 116),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),Z4961,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2151,Z5808,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7060,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3470,Z7299,(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z984 20),Z4536,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1746,Z5316,Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R Z6746 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3692,(R Z7529 u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z4749 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1853,Z5475,Z1853,Z1853⟩,⟨Z2680,Z6859,Z2680,Z2680⟩⟩,⟨⟨Z620,Z3875,(R Z7725 u116 116),Z620⟩,⟨Z1355,(R (R Z4865 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u71 Z2013 71),Z5694,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,Z6949,Z2885,Z2885⟩⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4243,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1564,Z5016,Z1564,Z1564⟩,⟨Z2194,Z5863,Z2194,Z2194⟩,⟨(R Z3120 u128 128),Z7089,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40794 ok40794)
