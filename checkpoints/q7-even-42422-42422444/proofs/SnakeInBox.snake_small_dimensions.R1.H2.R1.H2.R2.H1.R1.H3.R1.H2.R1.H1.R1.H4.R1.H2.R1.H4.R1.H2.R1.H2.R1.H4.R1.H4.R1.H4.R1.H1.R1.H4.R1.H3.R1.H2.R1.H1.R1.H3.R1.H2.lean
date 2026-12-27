import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s27598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328825388) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 810733702350274588) (lf 15503581351) (lf 15503581351)) (node (lf 954875284410613892) (lf 9150611997831264501844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712130743) (lf 747678907372978196) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 4832362507) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8633995055385167888428) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 6789077433839769534472) (lf 7449747535) (lf 7449747535)) (node (lf 3178785) (lf 7453367393773962166294) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 136348502523994) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1116991671688364084) (lf 34638441930775) (lf 34638441930775)) (node (lf 13134550210374361710628) (lf 7010591485112017682440) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162443) (lf 828755793682972708) (lf 3162443) (lf 3162443))) (node (node (lf 102265051635850) (lf 1026922976333217816) (lf 102265051635850) (lf 102265051635850)) (node (lf 12685107381) (lf 1117004865827602496) (lf 12685107381) (lf 12685107381)) (node (lf 131407411962027) (lf 909804095509102604) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539321) (lf 882809985938522174) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138823) (lf 918833289090400308) (lf 1138823) (lf 1138823)) (node (lf 127555161342088) (lf 1035913683047874588) (lf 127555161342088) (lf 127555161342088)) (node (lf 126457193447558) (lf 136347495825498) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958079) (lf 7305793440084505690132) (lf 1958079) (lf 1958079))) (node (node (lf 112711552868493) (lf 128651921014848) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1035922479812231212) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 891797393312579610) (lf 3244331) (lf 3244331))) (node (node (lf 83417800140907063963435012) (lf 1117021359777448042) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 954863184077553718) (lf 105015642742935) (lf 105015642742935)) (node (lf 56631493189671) (lf 8560181037701221892104) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 6789194543922755797030) (lf 3490133) (lf 3490133))) (node (node (lf 103914386137229) (lf 7516782616) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732417495893667069982) (lf 128649974726720) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129856929895) (lf 8560081960708442816524) (lf 62129856929895) (lf 62129856929895)) (node (lf 100064618266648) (lf 1044946171204337738) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 2483134469) (lf 100064618348598) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 8486529180390187106332) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101532530700077006856) (lf 5682227753418909384712) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3178761) (lf 828744798566613014) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1026919677798383668) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 855758700152127496) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3506485) (lf 8560181047596826542106) (lf 3506485) (lf 3506485))) (node (node (lf 30238650343447) (lf 85769423388696) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136281) (lf 1116994970222854202) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870068535266394278) (lf 7453151215494289850380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 1044926379995037734) (lf 3457381) (lf 3457381))) (node (node (lf 10625612834976808796176) (lf 126450683002904) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 116555749425224) (lf 4765294659) (lf 4765294659)) (node (lf 62129454063665) (lf 6789077440436839301140) (lf 62129454063665) (lf 62129454063665)) (lf 125351036649483))) (node (node (node (lf 1122439) (lf 100064887177270) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 837764096207568940) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 6124985639985762959368) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293455) (lf 8560036930209727168534) (lf 3293455) (lf 3293455))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 8634031088580233429044) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15504023779) (lf 8781397851398063046664) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 891813885987192864) (lf 3244351) (lf 3244351))) (node (node (lf 18143619751945) (lf 98960878764056) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 1116994970223247418) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196226605860044900) (lf 6272586616372495335436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309935) (lf 8560181059691454447664) (lf 3309935) (lf 3309935))) (node (node (lf 55528894275619) (lf 136347495825432) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 747678904554356756) (lf 1859795) (lf 1859795)) (lf 954848888546885643)))) (node (node (node (node (lf 155659) (lf 94567060602924) (lf 155659) (lf 155659)) (node (lf 12416589991) (lf 8486322014807327686684) (lf 12416589991) (lf 12416589991)) (node (lf 1026937276964839556) (lf 9150639019429028773972) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2039929) (lf 8781415872393642328084) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 112159514787904) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 7453160220494521352200) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293473) (lf 891795194960723990) (lf 3293473) (lf 3293473))) (node (node (lf 14161207443) (lf 125351842578443) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 954863182198341686) (lf 34638307581975) (lf 34638307581975)) (node (lf 130307766132933) (lf 8560117987306438590472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 1044931877552914468) (lf 3440973) (lf 3440973))) (node (node (lf 18143888236565) (lf 4832362520) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 1035944469373550656) (lf 12685058205) (lf 12685058205)) (node (lf 1071986469458690218) (lf 855760899175383052) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3383707) (lf 1044939574134571070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 98965106901044) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 918820093407363100) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1117018059967430756) (lf 57729259987013) (lf 57729259987013)) (node (lf 925761) (lf 8781532965983954173972) (lf 925761) (lf 925761))) (node (node (lf 6346382602072256233604) (lf 9329049664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 819754092523339828) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 747672307484590088) (lf 186922681647172) (lf 186922681647172)) (node (lf 3457325) (lf 6789149501329412243482) (lf 3457325) (lf 3457325))) (node (node (lf 117110136283283) (lf 136348770959472) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 100063075057718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798918) (lf 1044909887320621064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 7453313359374526644262) (lf 3424599) (lf 3424599))) (node (node (lf 846763051944411276) (lf 1053954470104891416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 125351842578496) (lf 12819292335) (lf 12819292335)) (node (lf 13503516619794991923246) (lf 8560117989505461846028) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 4295163915))) (node (node (node (lf 4630814725) (lf 918834388602028086) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 9150620974244193681436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 6272523563778688778248) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293449) (lf 909809593067241494) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 7516782603) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 1116991671687970868) (lf 3959873587) (lf 3959873587)) (node (lf 2031828) (lf 74772159692808) (lf 2031828) (lf 2031828)) (node (lf 3424567) (lf 91264834125856) (lf 3424567) (lf 3424567))) (node (node (lf 84022336846697872777953286) (lf 918828887084204056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524816023577) (lf 102260621770810) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076870067985174806694) (lf 5682272791614206427148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 8560081977201117233194) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 126450683035672) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 125351037190216) (lf 5570617411) (lf 5570617411)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931)) (lf 128649974185995))) (node (node (node (lf 1122313) (lf 102263910105146) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 954857684640202796) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495239061920055308) (lf 7231790284410349322248) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3293461) (lf 7305703369191469744150) (lf 3293461) (lf 3293461))) (node (node (lf 11879456905) (lf 1053958868151468043) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112755220) (lf 98963563397172) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15772475619) (lf 7231889363602151653384) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 891817184522125344) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598996) (lf 1026919677798285336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105016045559979) (lf 6040387648) (lf 105016045559979) (lf 105016045559979)) (node (lf 16712016103) (lf 7231817308207136849932) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 7305793459875714990136) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923200854310916) (lf 8486276978811053899804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 1026932871938129996) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040053) (lf 855765297221861396) (lf 2040053) (lf 2040053)) (lf 85771235835932)))) (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 15637880999) (lf 85766739329052) (lf 15637880999) (lf 15637880999)) (node (lf 47834058006599) (lf 1117018059967332438) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016057) (lf 7010591491709087449108) (lf 16712016057) (lf 16712016057))) (node (node (lf 42334217805837) (lf 9060401216) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1026915279752052780) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 693629111553441800) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162407) (lf 1044917583902015510) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 126451354222603) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1035927976698970166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1099008066820260036) (lf 855758701360300040) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178833) (lf 891820483057057828) (lf 3178833) (lf 3178833))) (node (node (lf 10477894764999764770828) (lf 6040322072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356244535) (lf 6040502336) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906726117) (lf 6789167508031340363788) (lf 15906726117) (lf 15906726117)) (node (lf 136348502523915) (lf 8560199085085080240196) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1597587) (lf 1026919680147488820) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1103490769484300296) (lf 57729259986953) (lf 57729259986953)) (node (lf 3227907) (lf 1044916484390387732) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980775231620) (lf 136348770959424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150404814656219037748) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 891787497707929608) (lf 14295916741) (lf 14295916741)) (node (lf 3211569) (lf 7305703371390492999706) (lf 3211569) (lf 3211569))) (node (node (lf 117110136283269) (lf 85766202163224) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1053942375879884854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608413863) (lf 666609713080860684) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 7305766428382346068006) (lf 3440987) (lf 3440987))) (node (node (lf 4228128799) (lf 116554273030168) (lf 4228128799) (lf 4228128799)) (node (lf 4362592313) (lf 1117019159478976576) (lf 4362592313) (lf 4362592313)) (node (lf 131407344877742) (lf 882782498147827724) (lf 131407344877742) (lf 131407344877742)) (lf 112159246352408))) (node (node (node (lf 10000375941) (lf 100064618561590) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 810742496698466348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112163810721930) (lf 7305541231908302716936) (lf 112163810721930) (lf 112163810721930)) (node (lf 3244301) (lf 792716001010810902) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 136348770959432) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 98963563282484) (lf 12148170899) (lf 12148170899)) (node (lf 190221619118106) (lf 6494001586253917896712) (lf 190221619118106) (lf 190221619118106)) (node (lf 3277113) (lf 909820588183601184) (lf 3277113) (lf 3277113))) (node (node (lf 10134634630) (lf 1026915279751708696) (lf 10134634630) (lf 10134634630)) (node (lf 12416639157) (lf 1116994970222919738) (lf 12416639157) (lf 12416639157)) (node (lf 57731273498697) (lf 6493929530858903093260) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 7231952435987167510576) (lf 3391851) (lf 3391851))) (node (node (lf 6644097059) (lf 1053967664244621336) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1035953265466703944) (lf 14161584323) (lf 14161584323)) (node (lf 679987) (lf 6272586620770541846548) (lf 679987) (lf 679987)) (lf 136348770959384))) (node (node (node (lf 9740205143287027277830) (lf 102263641817146) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 1053936877918748716) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 8559955857719852957704) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293463) (lf 7231952421693516349462) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 126453166162006) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1116991671688183860) (lf 103916265447573) (lf 103916265447573)) (node (lf 15772442787) (lf 8560054936911655288840) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 108857020432416) (lf 3162439) (lf 3162439))) (node (node (lf 50031738724379) (lf 1116991671687872536) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 7516782656) (lf 105015911276699) (lf 105015911276699)) (node (lf 61030076604459) (lf 76968230125580) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 8781532985775163473976) (lf 3473779) (lf 3473779))) (node (node (lf 10847144907794593103878) (lf 6715425576528734748700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289283) (lf 9150621000632472748108) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121147495) (lf 81369229426708) (lf 8121147495) (lf 8121147495)) (lf 819749699509993516)))) (node (node (node (node (lf 1138821) (lf 98960341893131) (lf 1138821) (lf 1138821)) (node (lf 15637815433) (lf 1035913683047809052) (lf 15637815433) (lf 15637815433)) (node (lf 98530627489893313900199942) (lf 125351842578522) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941693) (lf 828743700665794580) (lf 1941693) (lf 1941693))) (node (node (lf 81000834017453136398098442) (lf 125353386082368) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 6493947543058389352456) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 792718200034033690) (lf 3309863) (lf 3309863))) (node (node (lf 29138736029701) (lf 128651921064042) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091751) (lf 100063074910262) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029942616103) (lf 882780299124572168) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 1044943972181000228) (lf 3375445) (lf 3375445))) (node (node (lf 1279039888305586188) (lf 136347495432216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 7516897344) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676909) (lf 765688907835981836) (lf 15906676909) (lf 15906676909)) (node (lf 94567060045848) (lf 909835981749305414) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1409359877) (lf 98965375549492) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 85767947468828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 1103483074916057126) (lf 57729796874249) (lf 57729796874249)) (node (lf 3326211) (lf 6272586621870053474326) (lf 3326211) (lf 3326211))) (node (node (lf 385031) (lf 116553870278667) (lf 385031) (lf 385031)) (node (lf 11216124835161333678096) (lf 918833285130879028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098995421161226388) (lf 747672307484622856) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3375413) (lf 7305793443383040573466) (lf 3375413) (lf 3375413))) (node (node (lf 954862087049461892) (lf 85767678558232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 954865381221597242) (lf 31339772813337) (lf 31339772813337)) (node (lf 135805726941383) (lf 6789068428839538032652) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795))) (node (node (lf 35736342749209) (lf 116555749425176) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953509409) (lf 112156226453576) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584211025) (lf 1044912086343876620) (lf 7584211025) (lf 7584211025)) (lf 9060401176))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 819749696221659180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 5534689829625983565832) (lf 1679437) (lf 1679437)) (node (lf 3162383) (lf 6789149499130388987926) (lf 3162383) (lf 3162383))) (node (node (lf 2214731785) (lf 1053954470104891403) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 9150503893848021368884) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 1044931877552914464) (lf 3473723) (lf 3473723))) (node (node (lf 31337759301653) (lf 1116987273641295896) (lf 31337759301653) (lf 31337759301653)) (node (lf 136351858475188) (lf 102262098313274) (lf 136351858475188) (lf 136351858475188)) (node (lf 66528037642341) (lf 675616915288408076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539307) (lf 7305793455477668479024) (lf 3539307) (lf 3539307))) (node (node (lf 12013887651) (lf 126451354222616) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1117019159478976584) (lf 15235342531) (lf 15235342531)) (node (lf 2007219) (lf 7305604288900155785236) (lf 2007219) (lf 2007219)) (lf 819740903416971292))) (node (node (node (lf 106507) (lf 102263910432826) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 94564040376364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 675614713312362504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293467) (lf 8560117995003019984918) (lf 3293467) (lf 3293467))) (node (node (lf 3422740499) (lf 125353386082394) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574676) (lf 1035926877858742324) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 57731139264549) (lf 7305703361494888349704) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 130849266335776) (lf 3342663) (lf 3342663))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 112156226453568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1630361895557480490) (lf 828739301008474124) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375481) (lf 909828285167910968) (lf 3375481) (lf 3375481))) (node (node (lf 11745419427) (lf 7822230220953321111580) (lf 11745419427) (lf 11745419427)) (node (lf 117111747289221) (lf 1117009263874195540) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798647) (lf 828743699055018004) (lf 7986798647) (lf 7986798647)) (lf 94562832187403))))) (node (node (node (node (node (lf 155653) (lf 94564040146955) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 9150395794262824747036) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 1035944470044786772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023655) (lf 8560036929110215540756) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 9328721984) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 918828889500385324) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (node (lf 3211553) (lf 882787995705966614) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 136348770959450) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9150422830154240180278) (lf 31339772698647) (lf 31339772698647)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 1044928579017981988) (lf 3342667) (lf 3342667))) (node (node (lf 837755303000948874) (lf 1035930175722176536) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685107373) (lf 116554004594752) (lf 12685107373) (lf 12685107373)) (node (lf 131407411765419) (lf 76971182915596) (lf 131407411765419) (lf 131407411765419)) (node (lf 3187075) (lf 8560172060188781084734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 954862086109429812) (lf 1204359) (lf 1204359)) (node (lf 127555698213000) (lf 85769423749148) (lf 127555698213000) (lf 127555698213000)) (node (lf 15436669062) (lf 1035953266137808996) (lf 15436669062) (lf 15436669062)) (node (lf 16510730430) (lf 7453367392674450538516) (lf 16510730430) (lf 16510730430))) (node (node (lf 95118293049477) (lf 128652189450304) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1053936878321745964) (lf 12819226791) (lf 12819226791)) (node (lf 116562394103954) (lf 7453178234893030866952) (lf 116562394103954) (lf 116562394103954)) (node (lf 3309867) (lf 84667764310042) (lf 3309867) (lf 3309867))) (node (node (lf 83418980732527781374738436) (lf 136347495825415) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 9150539923744552026166) (lf 135802505322663) (lf 135802505322663)) (node (lf 65428391780423) (lf 8781541966586139164680) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 7010591501604692099110) (lf 3539285) (lf 3539285))) (node (node (lf 86321998758028) (lf 136347495497752) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732412989545260630046) (lf 7516930112) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129856929871) (lf 7231952416195958210572) (lf 62129856929871) (lf 62129856929871)) (node (lf 102258473893899) (lf 1071984262045827152) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 4630618117) (lf 100059853537291) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1026906484464451612) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 630578716770140168) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 855766396733489174) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 126453166161992) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 1035926877187342388) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 882780298319003656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522869) (lf 108856349065248) (lf 3522869) (lf 3522869))) (node (node (lf 47830836387863) (lf 1116978477548142616) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 918836583665827898) (lf 35737953542169) (lf 35737953542169)) (node (lf 8781695141208057757862) (lf 666609716033650700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506533) (lf 1071947978161913894) (lf 3506533) (lf 3506533))) (node (node (lf 10625612834976808763408) (lf 7516897304) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 7583965233) (lf 7010438369321756573716) (lf 7583965233) (lf 7583965233)) (lf 125353654517784))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 9150422824656682041388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920104516) (lf 6493920521460625080328) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326223) (lf 6494019608349008805910) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 116554004594699) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869908) (lf 954862084565925940) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15772459235) (lf 6494019600652427411464) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 101160438923296) (lf 3277119) (lf 3277119))) (node (node (lf 31338296188949) (lf 918833285130780696) (lf 31338296188949) (lf 31338296188949)) (node (lf 1414164371814629418) (lf 112155286896704) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13282196226605860044872) (lf 6493947545257412608012) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342703) (lf 1044931877553176624) (lf 3342703) (lf 3342703))) (node (node (lf 29140078338053) (lf 6641602571436743295004) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 954875278705459276) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859763) (lf 765693303332274196) (lf 1859763) (lf 1859763)) (lf 954848892238331932)))) (node (node (node (node (lf 286731) (lf 94565516541963) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 819740901605031964) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 1117009263874408532) (lf 1630279) (lf 1630279)) (node (lf 8121032761) (lf 6789194534027151147028) (lf 8121032761) (lf 8121032761))) (node (node (lf 42334217707533) (lf 116557292929088) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243499) (lf 954857686519414828) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 675614716265152520) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195173) (lf 8560181045397803286550) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 125353654616164) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 100061330014262) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003074085041039229124) (lf 7231979435594699227144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457357) (lf 882806686598234148) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236557) (lf 112155286831128) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 1053958868151468096) (lf 12684992669) (lf 12684992669)) (node (lf 1071986469458493610) (lf 1044912086343516172) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 9059893259) (lf 7453376426261984362564) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1335435) (lf 98961818288139) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 9150503880653881835548) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 1117019159479058534) (lf 40136939708425) (lf 40136939708425)) (node (lf 3162371) (lf 891794095449096212) (lf 3162371) (lf 3162371))) (node (node (lf 7526974222789667537028) (lf 136347495432199) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 7822239241346715402292) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647124) (lf 792708304429383688) (lf 186922681647124) (lf 186922681647124)) (node (lf 3506477) (lf 7010510430214329516058) (lf 3506477) (lf 3506477))) (node (node (lf 99516339626117) (lf 774704900767711256) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1116992771199811638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473751) (lf 828753596270444582) (lf 3473751) (lf 3473751))) (node (node (lf 103364630315148) (lf 112157702848536) (lf 103364630315148) (lf 103364630315148)) (node (lf 105015844192430) (lf 1117018059967332416) (lf 105015844192430) (lf 105015844192430)) (node (lf 16040943847) (lf 7305766414088694906892) (lf 16040943847) (lf 16040943847)) (lf 9328656408))) (node (node (node (lf 9463472261) (lf 954863185621057590) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1116978477548830748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 6493884492663606050824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3326217) (lf 82468741054486) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 9329049672) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 954862082686779444) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 1044909887320260616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506487) (lf 1044926379994693664) (lf 3506487) (lf 3506487))) (node (node (lf 84023517438318590189256710) (lf 954857684640038936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511056563710617616408) (lf 1026922976333332538) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1908841) (lf 675616912335618060) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 828755795293700138) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 7516930072) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 126450683035720) (lf 6644359235) (lf 6644359235)) (node (lf 974899) (lf 693635708623208468) (lf 974899) (lf 974899)) (lf 9060614168))) (node (node (node (lf 9739988966106397196292) (lf 918836587625283642) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 94563771875372) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 3162391) (lf 792716003158392854) (lf 3162391) (lf 3162391))) (node (node (lf 96766755176584) (lf 116557293158484) (lf 96766755176584) (lf 96766755176584)) (node (lf 103916265447603) (lf 1116991671688151092) (lf 103916265447603) (lf 103916265447603)) (node (lf 15504007363) (lf 7305676339897124077576) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 891820483057057824) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 1035926877187244056) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 125351037042752) (lf 105016045559963) (lf 105016045559963)) (node (lf 16712016101) (lf 7305604284502109274124) (lf 16712016101) (lf 16712016101)) (node (lf 3359091) (lf 7453367412465659838520) (lf 3359091) (lf 3359091))) (node (node (lf 1368103) (lf 8633850931400998748188) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1117004865827717196) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007269) (lf 882786895388737556) (lf 2007269) (lf 2007269)) (lf 85769423388683)))) (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 548899) (lf 548899)) (node (lf 15637733513) (lf 954848888547180572) (lf 15637733513) (lf 15637733513)) (node (lf 56630151028807) (lf 126451354222678) (lf 56630151028807) (lf 56630151028807)) (node (lf 1121531563521933496) (lf 7231952420594004721684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 80999653353768227677749252) (lf 9060433984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 94565516886060) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 693629111821877256) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 84664811520026) (lf 3211559) (lf 3211559))) (node (node (lf 29138736029715) (lf 126453166243942) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 1053942375476887606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1099008067021611204) (lf 8560145008904202862600) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211601) (lf 107757508788260) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305635348) (lf 125351036977176) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244511) (lf 125351037157440) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906726093) (lf 7010528436916257636364) (lf 15906726093) (lf 15906726093)) (node (lf 85770966892568) (lf 1044942872669454404) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 8486457122796149047324) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874309) (lf 134699301863432) (lf 57729796874309) (lf 57729796874309)) (node (lf 3252619) (lf 1071938082557263892) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 112155286896651) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 7822257255745224917044) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916693) (lf 909801896485847048) (lf 14295916693) (lf 14295916693)) (node (lf 3244337) (lf 7453277323980437848090) (lf 3244337) (lf 3244337))) (node (node (lf 810733704834072708) (lf 85766739034136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 9150639002936354357302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526599) (lf 6124985642184786214924) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 7453340380972290916390) (lf 3473755) (lf 3473755))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 128650377510976) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584211049) (lf 8560172032700990390284) (lf 7584211049) (lf 7584211049)) (lf 116557292929048))) (node (node (node (lf 13221601413) (lf 100061598367755) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 810742498443296812) (lf 1417261) (lf 1417261)) (node (lf 128656552321162) (lf 7453115184498247565320) (lf 128656552321162) (lf 128656552321162)) (node (lf 3260685) (lf 828744798566645782) (lf 3260685) (lf 3260685))) (node (node (lf 2214731789) (lf 954875276826345483) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 1116991671688036404) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 6789149491433807593480) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 891809487940616224) (lf 3359035) (lf 3359035))) (node (node (lf 12215050374) (lf 1035922479140667416) (lf 12215050374) (lf 12215050374)) (node (lf 136901614297269) (lf 8412634134196832010298) (lf 136901614297269) (lf 136901614297269)) (node (lf 66528037642343) (lf 6789077436038792790028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 828759093828583472) (lf 3441003) (lf 3441003))) (node (node (lf 11476983971) (lf 125351842578456) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 125351842578504) (lf 15235326147) (lf 15235326147)) (node (lf 1666396739890462770) (lf 6789095454835348815892) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774704907143184412))) (node (node (node (lf 9731907717) (lf 102260621656075) (lf 9731907717) (lf 9731907717)) (node (lf 846773498580123788) (lf 94565516705836) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129756131049668) (lf 8781316786604770230280) (lf 129756131049668) (lf 129756131049668)) (node (lf 3522841) (lf 7305739397988488773654) (lf 3522841) (lf 3522841))) (node (node (lf 3422724115) (lf 9060614230) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520925874) (lf 8486529193584326639668) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8634112179769926238370) (lf 8781415865796572561416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211591) (lf 1044943972181000224) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 100059853537304) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 136347495497792) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630363545429098570) (lf 747674506507845644) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506547) (lf 891813886658396216) (lf 3506547) (lf 3506547))) (node (node (lf 10847144912192639614982) (lf 810733699129049116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311491) (lf 9150639015030982262860) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121147479) (lf 1044916484389994516) (lf 8121147479) (lf 8121147479)) (lf 94567060209708)))) (node (node (node (node (lf 1204357) (lf 98965375156276) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 85769423683612) (lf 15637880969) (lf 15637880969)) (node (lf 98531217785703672605851654) (lf 1117018059967332442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16376496316) (lf 8560117993903508357140) (lf 16376496316) (lf 16376496316))) (node (node (lf 112709673787525) (lf 125351036977163) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 8634103141776224976940) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 6789095448238279049224) (lf 5839151171) (lf 5839151171)) (node (lf 3326247) (lf 828746997589868570) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 128650377510923) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731273252903) (lf 8560172030501967134728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 127550328799268) (lf 3391829) (lf 3391829))) (node (node (lf 86322065875085) (lf 112155286896664) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 136347495612480) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906480301) (lf 8560054939110678544396) (lf 15906480301) (lf 15906480301)) (node (lf 94560952975371) (lf 1044943972181082182) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 2483101701) (lf 1116991672695062580) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1026906483659030556) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077023300) (lf 134702523088952) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3482023) (lf 7010456384819777716246) (lf 3482023) (lf 3482023))) (node (node (lf 385055) (lf 9060401224) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 954862082686713908) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 765686706262540296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391797) (lf 8560172040397571784730) (lf 3391797) (lf 3391797))) (node (node (lf 7822230220957683957892) (lf 1026906483658555416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 102260621705274) (lf 66524279136309) (lf 66524279136309)) (node (lf 135805726941351) (lf 7010429357724455305228) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 8781532975879558823974) (lf 3375461) (lf 3375461))) (node (node (lf 35736342732825) (lf 1117009263874179096) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543137) (lf 112157702848584) (lf 4362543137) (lf 4362543137)) (node (lf 7584210993) (lf 5682272796012252938260) (lf 7584210993) (lf 7584210993)) (lf 5771558923))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8486322023603420708908) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 5682263782215928414216) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211535) (lf 7010510428015306260502) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 112157702848523) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 954862082821095476) (lf 12550824083) (lf 12550824083)) (node (lf 6778806307) (lf 7453232278088559411208) (lf 6778806307) (lf 6778806307)) (node (lf 3506491) (lf 1071953475719790624) (lf 3506491) (lf 3506491))) (node (node (lf 18143619768329) (lf 819754091852234776) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 1026922977138868282) (lf 1531963) (lf 1531963)) (node (lf 62129454227529) (lf 8559964867118130970636) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162479) (lf 882802289357127728) (lf 3162479) (lf 3162479))) (node (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 128650377510984) (lf 14161633475) (lf 14161633475)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651)) (lf 85766202163211))) (node (node (node (lf 221195) (lf 1116994971229945914) (lf 221195) (lf 221195)) (node (lf 1062952877763674252) (lf 94565516771372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129756131000460) (lf 6124994647185017716744) (lf 129756131000460) (lf 129756131000460)) (node (lf 3375389) (lf 7305766419586253045782) (lf 3375389) (lf 3375389))) (node (node (lf 5570224147) (lf 125351037190155) (lf 5570224147) (lf 5570224147)) (node (lf 1098981675520925844) (lf 9150620987438333214772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 57731139018789) (lf 7453277314084833198088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408201) (lf 1071984262045827104) (lf 3408201) (lf 3408201))) (node (node (lf 85232590957989897410068490) (lf 1035927976698888216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 1026932871938015296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407546245291) (lf 855760899175350284) (lf 131407546245291) (lf 131407546245291)) (node (lf 3408249) (lf 1044936275599687736) (lf 3408249) (lf 3408249))) (node (node (lf 12282290339) (lf 8412526031313100505116) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311429) (lf 116555749474388) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986667575) (lf 1044916484390027284) (lf 7986667575) (lf 7986667575)) (lf 918828887084204043))))) (node (node (node (node (node (lf 286725) (lf 1026915279751708683) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 7527091322972686172188) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276495052932) (lf 9150621005030519259220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023607) (lf 6494019607249497178132) (lf 2023607) (lf 2023607))) (node (node (lf 1400971) (lf 112159246352448) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 7231799291609604079624) (lf 7449731147) (lf 7449731147)) (node (lf 3244321) (lf 8560172038198548529174) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 1035953267949748324) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 100060390490166) (lf 34638307680295) (lf 34638307680295)) (node (lf 1603338648727093284) (lf 7305739390291907379208) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375437) (lf 828759092217905188) (lf 3375437) (lf 3375437))) (node (node (lf 102264984453258) (lf 102262098051096) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107357) (lf 116554273030208) (lf 12685107357) (lf 12685107357)) (node (lf 129207851638955) (lf 1044912086343483404) (lf 129207851638955) (lf 129207851638955)) (node (lf 3219847) (lf 891817185193279550) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 954862082686615563) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 7822338307344378200092) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 126457193447558) (lf 9150621013826612281444) (lf 126457193447558) (lf 126457193447558)) (node (lf 991345) (lf 882786896194338836) (lf 991345) (lf 991345))) (node (node (lf 112710479093893) (lf 9060614208) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 9150638997438796218412) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 693629114774667272) (lf 1744981) (lf 1744981)) (node (lf 3375405) (lf 765696601867190298) (lf 3375405) (lf 3375405))) (node (node (lf 99516339626131) (lf 136348502524016) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 1035927976699150390) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808136231) (lf 909801896888844296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7231952430489609371686) (lf 3359063) (lf 3359063))) (node (node (lf 103364630364308) (lf 954875276826345496) (lf 103364630364308) (lf 103364630364308)) (node (lf 12819325111) (lf 136347495645248) (lf 12819325111) (lf 12819325111)) (node (lf 110620845065368920025317422) (lf 7453313345080875483148) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 102263909990424))) (node (node (node (lf 2483200005) (lf 100064618414134) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 9150611967044938924060) (lf 102816082649251) (lf 102816082649251)) (node (lf 50033081294923) (lf 630578717038575624) (lf 50033081294923) (lf 50033081294923)) (node (lf 3227913) (lf 882787994900365334) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 128649974579211) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1053941275965259828) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949585793046) (lf 891787497707962376) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3359031) (lf 828753594659684384) (lf 3359031) (lf 3359031))) (node (node (lf 47832447000599) (lf 810742494416699416) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524816023605) (lf 954865381221662778) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539301) (lf 6789194546121779052586) (lf 3539301) (lf 3539301))) (node (node (lf 10625612834976674545680) (lf 136347495612440) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 5570601027) (lf 6040502344) (lf 5570601027) (lf 5570601027)) (node (lf 13577312605488242360368) (lf 7305586274501646270484) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 126452897726488))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 94562832351276) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495239061920104460) (lf 6789068426640514777096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195157) (lf 6789167513528898502678) (lf 3195157) (lf 3195157))) (node (node (lf 9731940489) (lf 116554273030155) (lf 9731940489) (lf 9731940489)) (node (lf 11363446580124630417428) (lf 9150539922645040398388) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15369789635) (lf 6789167505832317108232) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 1044936275599491104) (lf 3309887) (lf 3309887))) (node (node (lf 31337759285257) (lf 954862082686615576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371814629402) (lf 116553870278720) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904835916005) (lf 6789095450437302304780) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408241) (lf 7231979461982978293816) (lf 3408241) (lf 3408241))) (node (node (lf 55528894341157) (lf 7527046286976412385308) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 112157702930508) (lf 55530505183301) (lf 55530505183301)) (node (lf 1728691) (lf 792714901499150356) (lf 1728691) (lf 1728691)) (lf 85770967367708)))) (node (node (node (node (lf 548875) (lf 94567329038380) (lf 548875) (lf 548875)) (node (lf 15637815463) (lf 9150404801462079504412) (lf 15637815463) (lf 15637815463)) (node (lf 47833655337027) (lf 7516930134) (lf 47833655337027) (lf 47833655337027)) (node (lf 1693419988264484920) (lf 7305703368091958116372) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 42333143932933) (lf 116553870213131) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 8559964864919107715080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227941) (lf 909809593470238742) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 1117018059967332363) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 100061598449718) (lf 65424633159703) (lf 65424633159703)) (node (lf 1099008067021611234) (lf 7305766411889671651336) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3490125) (lf 891813885987192868) (lf 3490125) (lf 3490125))) (node (node (lf 15944730714125) (lf 116553870213144) (lf 15944730714125) (lf 15944730714125)) (node (lf 851282596235411612) (lf 116555749425216) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1062978719843958954) (lf 6789149493632830849036) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 9060401163) (lf 891820483728162884) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1597579) (lf 98965106933812) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 954848888681562140) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874311) (lf 1117021358502314090) (lf 57729796874311) (lf 57729796874311)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))) (node (node (lf 7527046280383705464964) (lf 136348502523968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 819754093999734836) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531270608053633044) (lf 828737101985218568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522861) (lf 7305658335394219212826) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670533) (lf 810733698323546136) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1026920778115612726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 8560118003799113007142) (lf 3490135) (lf 3490135))) (node (node (lf 2214846491) (lf 1117004865827602456) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 1053968763756265536) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040943791) (lf 7453340366678639755276) (lf 16040943791) (lf 16040943791)) (lf 9060286488))) (node (node (node (lf 10000343173) (lf 954863182198259723) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 7527082324569524437036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 7010393326728413020168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3178765) (lf 1044917583901622294) (lf 3178765) (lf 3178765))) (node (node (lf 95667176423558) (lf 136348502523976) (lf 95667176423558) (lf 95667176423558)) (node (lf 12550840499) (lf 1026919677798449204) (lf 12550840499) (lf 12550840499)) (node (lf 190221619183690) (lf 1071931485487136776) (lf 190221619183690) (lf 190221619183690)) (node (lf 3522871) (lf 792726996127137824) (lf 3522871) (lf 3522871))) (node (node (lf 84023517546408279781031942) (lf 94563771711512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11511308769138242404404) (lf 1035930175722291258) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 62129454243941) (lf 6124994649384040972300) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 8560172049193664806954) (lf 3228009) (lf 3228009))) (node (node (lf 2886000675) (lf 136347495645208) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 7516930120) (lf 13356277955) (lf 13356277955)) (node (lf 811091) (lf 693635708891643924) (lf 811091) (lf 811091)) (lf 7516389387))) (node (node (node (lf 79791760533807327459983364) (lf 954865381221548043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 94564040310828) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227927) (lf 8560081966206000955414) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1117009263874179083) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1035926877187555380) (lf 101716973740181) (lf 101716973740181)) (node (lf 15504007331) (lf 7453250292487068925960) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 107757508788256) (lf 3227973) (lf 3227973))) (node (node (lf 50029859676187) (lf 1053941275965161496) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 126450682888256) (lf 103916399583387) (lf 103916399583387)) (node (lf 136355080093924) (lf 693631313797922828) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391859) (lf 882806687403638840) (lf 3391859) (lf 3391859))) (node (node (lf 30239724199971) (lf 774704905331245084) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 1026932872743518284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253)) (lf 1116978478555529244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754097288069172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 85767947288604) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 1117021358502264918) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007277) (lf 7305739396888977145876) (lf 2007277) (lf 2007277))) (node (node (lf 81000833945388945089052676) (lf 6040322059) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 94565516918828) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 6125012661583527231496) (lf 5839167571) (lf 5839167571)) (node (lf 3227943) (lf 747682203089240090) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 1117019160485757030) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 100063074844726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 1044942872669356068) (lf 3244369) (lf 3244369))) (node (node (lf 1279039888305635340) (lf 126450682822680) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 126450683002944) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906726061) (lf 7231889365801174908940) (lf 15906726061) (lf 15906726061)) (node (lf 85763786211339) (lf 1071964470836330564) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 7158066364012550996100) (lf 1035926879402246196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 8634031075386093895708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1103509461182251016) (lf 44535120437257) (lf 44535120437257)) (node (lf 3293443) (lf 8781695095570539806740) (lf 3293443) (lf 3293443))) (node (node (lf 253963) (lf 112159514787912) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 9150422829054728552500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 74772159660040) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260721) (lf 7305739400187512029210) (lf 3260721) (lf 3260721))) (node (node (lf 954848892909928580) (lf 918820090991050776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 1116992771199991862) (lf 1515577) (lf 1515577)) (node (lf 131407143526567) (lf 6272559594774731063308) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 7305793449980110340134) (lf 3490139) (lf 3490139))) (node (node (lf 4228112411) (lf 1035944469373550616) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 1117021358502264896) (lf 4362592305) (lf 4362592305)) (node (lf 62129856913489) (lf 891789697402585100) (lf 62129856913489) (lf 62129856913489)) (lf 116553869885451))) (node (node (node (lf 13221666949) (lf 1026920779659116598) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 9150395803058917769260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 630578719991365640) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3293453) (lf 82468741087254) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 112159246434380) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 7010510420318724866056) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 909823886718533664) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768341) (lf 1053936877918584856) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 9150503897146556252218) (lf 16711622839) (lf 16711622839)) (node (lf 62129454243913) (lf 7231799293808627335180) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457387) (lf 7231979457584931782704) (lf 3457387) (lf 3457387))) (node (node (lf 12013854883) (lf 1117018059967332376) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1117018059967332424) (lf 13624729795) (lf 13624729795)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267)) (lf 810733698323546123))) (node (node (node (lf 79174032212100) (lf 1026922978950807610) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062952877965025450) (lf 1116987273641459756) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 112713499443340) (lf 5682272789415183171592) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195163) (lf 7453313350578433622038) (lf 3195163) (lf 3195163))) (node (node (lf 5570207763) (lf 136348502523990) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 1026919678603984948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 7010555456314998652936) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1044946171204288544) (lf 3227975) (lf 3227975))) (node (node (lf 50031738707987) (lf 954863182198259736) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 954875276826345536) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630363545429098538) (lf 765688905285763084) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539315) (lf 8560181064089500958776) (lf 3539315) (lf 3539315))) (node (node (lf 10847144912193109417990) (lf 810733699665920028) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182403) (lf 1117004865827897420) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121147447) (lf 765693303332306964) (lf 8121147447) (lf 8121147447)) (lf 94562295316491)))) (node (node (node (node (lf 1335429) (lf 98965106786356) (lf 1335429) (lf 1335429)) (node (lf 101166882275464) (lf 1116978477548437532) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768159698950) (lf 1117019159478976602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023663) (lf 8781478922788425629716) (lf 2023663) (lf 2023663))) (node (node (lf 95118293082253) (lf 125353654517824) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1026915280557473836) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 7010456377123196321800) (lf 5839151123) (lf 5839151123)) (node (lf 3162411) (lf 855768595756744730) (lf 3162411) (lf 3162411))) (node (node (lf 29139004465157) (lf 1117021359509012586) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 918834387058524214) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029808365639) (lf 7453376393276635529224) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 6789167522324991524902) (lf 3424597) (lf 3424597))) (node (node (lf 103914386186389) (lf 116553870278680) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935570974) (lf 125351037190208) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1067481769849749676) (lf 6789194529629104635916) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 94567328481304) (lf 1071965570347958342) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 4630585349) (lf 1116991672963498036) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 85769423863836) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101424440460528091144) (lf 5460866824533992112136) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 125351037042699) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 98961818386484) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 792708304429416456) (lf 65426780905495) (lf 65426780905495)) (node (lf 3424565) (lf 7453376403172240179226) (lf 3424565) (lf 3424565))) (node (node (lf 954862087519248516) (lf 1035913683047514136) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558553) (lf 1035930175722225722) (lf 35737953558553) (lf 35737953558553)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 891803991053746214) (lf 3391845) (lf 3391845))) (node (node (lf 87045020344130017658339344) (lf 6040502296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362477601) (lf 1117004865827602504) (lf 4362477601) (lf 4362477601)) (node (lf 62129856716849) (lf 675621310113693716) (lf 62129856716849) (lf 62129856716849)) (lf 9060433944))) (node (node (node (lf 319495) (lf 100064618741814) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 819749697698054188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 666607513789169672) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 5435957257) (lf 1117004866834595916) (lf 5435957257) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 8412670159695316156468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7181492323) (lf 747672310303211528) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 855785088431357984) (lf 3522875) (lf 3522875))) (node (node (lf 31338296188951) (lf 837768490630152216) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638576115739) (lf 9150611983537613340730) (lf 34638576115739) (lf 34638576115739)) (node (lf 66527500738633) (lf 693631310845132812) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244399) (lf 8560172052492199690288) (lf 3244399) (lf 3244399))) (node (node (lf 1017911383730471075) (lf 128650377510936) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 15235375299) (lf 136347495825480) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 693635711844433940) (lf 2023635) (lf 2023635)) (lf 85771235622940))) (node (node (node (lf 352267) (lf 1116994971498381370) (lf 352267) (lf 352267)) (node (lf 1062952877965025420) (lf 7822338316140471222316) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465227) (lf 6272568599774962565128) (lf 5436465227) (lf 5436465227)) (node (lf 3440925) (lf 8560145016600784257046) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 9060614234) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1053941276368257076) (lf 1499191) (lf 1499191)) (node (lf 1603338648727339076) (lf 792708306576998408) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457353) (lf 828753594659684388) (lf 3457353) (lf 3457353))) (node (node (lf 102814874558611) (lf 100063074762776) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1035940071326974016) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 130307900137643) (lf 882782497342226444) (lf 130307900137643) (lf 130307900137643)) (node (lf 3449251) (lf 8781695115361749106744) (lf 3449251) (lf 3449251))) (node (node (lf 15503515811) (lf 8486313007608072929308) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 1117009263874228308) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040055) (lf 6789149498030877360148) (lf 2040055) (lf 2040055)) (lf 954857684640038923))))) (node (node (node (node (node (lf 548869) (lf 1053936877918584843) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 7822239228152575868956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1053958868554301524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781943) (lf 765693305882492948) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 112155286831115) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7305586267904576503816) (lf 7449731143) (lf 7449731143)) (node (lf 3277089) (lf 7453376400973216923670) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 1053967664244621323) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 918834384642506806) (lf 30239992635415) (lf 30239992635415)) (node (lf 128108474425541) (lf 828737103596027912) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391821) (lf 855780690384781348) (lf 3391821) (lf 3391821))) (node (node (lf 1286173) (lf 1116994970222805016) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1026937269984591936) (lf 12685058221) (lf 12685058221)) (node (lf 1071986469458690250) (lf 828739301008506892) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3416479) (lf 8560181067388035842110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 954862086377865268) (lf 1597575) (lf 1597575)) (node (lf 127555698294920) (lf 8412634117704157593628) (lf 127555698294920) (lf 127555698294920)) (node (lf 44535120453701) (lf 9150639028225121796196) (lf 44535120453701) (lf 44535120453701)) (node (lf 991297) (lf 8560172037099036901396) (lf 991297) (lf 991297))) (node (node (lf 112711552966797) (lf 7516717067) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1116987273641852972) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 74769206870024) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440941) (lf 792718200034066458) (lf 3440941) (lf 3440941))) (node (node (lf 117108525670547) (lf 136347495825419) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 100063075024950) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427854647335) (lf 8560199052099731406856) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 7305739406784581795878) (lf 3408215) (lf 3408215))) (node (node (lf 103364630364300) (lf 1026932871938015256) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325103) (lf 1035953265466703936) (lf 12819325103) (lf 12819325103)) (node (lf 13503521126143398363182) (lf 828739302619283468) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9060220952))) (node (node (node (lf 4630683653) (lf 100064886849590) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1035913683719208988) (lf 129205167022243) (lf 129205167022243)) (node (lf 50032947060803) (lf 6124949611188743929864) (lf 50032947060803) (lf 50032947060803)) (node (lf 3260681) (lf 891795194289324054) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 9060614216) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 98963563216948) (lf 3557187619) (lf 3557187619)) (node (lf 2040021) (lf 909801896485879816) (lf 2040021) (lf 2040021)) (node (lf 3408183) (lf 891803990382395424) (lf 3408183) (lf 3408183))) (node (node (lf 47832447049751) (lf 94562295316504) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279119897) (lf 102260353335354) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359079) (lf 7305703380186586021930) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 125351037190168) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 7516897352) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 675621313334919188) (lf 974947) (lf 974947)) (lf 126453166161944))) (node (node (node (lf 1630343) (lf 102263910039610) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 918828887084367916) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 7010429355525432049672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227925) (lf 8560054944608236683286) (lf 3227925) (lf 3227925))) (node (node (lf 11879456909) (lf 1026937269984591883) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1026919677798563892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789603) (lf 7010528434717234380808) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 882809985133166624) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 98961818288152) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414162721943142426) (lf 5771952192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15638257893) (lf 7010456379322219577356) (lf 15638257893) (lf 15638257893)) (node (lf 3457393) (lf 855785089639366712) (lf 3457393) (lf 3457393))) (node (node (lf 10773132750418740527108) (lf 7822194192156302082076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336097181701) (lf 1117004865827684428) (lf 42336097181701) (lf 42336097181701)) (node (lf 1108019663920054450) (lf 828743699054985236) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85767946993675)))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 7527109337371195686940) (lf 12416508041) (lf 12416508041)) (node (lf 56629748359235) (lf 136347495645270) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712130745) (lf 8560081965106489327636) (lf 16712130745) (lf 16712130745))) (node (node (lf 42334217674757) (lf 116557561364544) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228243495) (lf 94564040491052) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 8781325793804024987656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3309861) (lf 8560199059796312801302) (lf 3309861) (lf 3309861))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1026920777310011446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1099005867797004484) (lf 7453340364479616499720) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539277) (lf 101160438923300) (lf 3539277) (lf 3539277))) (node (node (lf 18143888187405) (lf 5771886616) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1117009263874179136) (lf 1564735) (lf 1564735)) (node (lf 1071985919098699946) (lf 7010510422517748121612) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 136348770959367) (lf 8560181070686570725444) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1335443) (lf 98962086723595) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 954848888949997596) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 1103478674856214536) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195139) (lf 909808493958610964) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980976582794) (lf 136347495432203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 819754095744565300) (lf 35737416605713) (lf 35737416605713)) (node (lf 186922681532436) (lf 882780298318970888) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 7231916395095520575514) (lf 3178801) (lf 3178801))) (node (node (lf 117110136348821) (lf 819740897712504856) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135805324288199) (lf 666609712812425228) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 8781478932684030279718) (lf 3359067) (lf 3359067))) (node (node (lf 2214846487) (lf 116554004594712) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 126451354222656) (lf 35738356228129) (lf 35738356228129)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023)) (lf 9328721944))) (node (node (node (lf 13221568645) (lf 100064618528822) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 7822230229749414133804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 7231754255613330292744) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195149) (lf 765694402843934742) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 136347495497739) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 190221619183642) (lf 6272640657369000624136) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178809) (lf 891806189405683744) (lf 3178809) (lf 3178809))) (node (node (lf 100065692762246) (lf 94564040146968) (lf 100065692762246) (lf 100065692762246)) (node (lf 11511308769138242387992) (lf 102262098165818) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 66527500755045) (lf 6272568601973985820684) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 891806190077001770) (lf 3359083) (lf 3359083))) (node (node (lf 3422871587) (lf 1035953265466703896) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 136347495645256) (lf 13624713411) (lf 13624713411)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059)) (lf 136348502523928))) (node (node (node (lf 9740205138888510980100) (lf 102263641784378) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 1035922479140831276) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 666607517010395144) (lf 130305886871693) (lf 130305886871693)) (node (lf 3277079) (lf 7010591492808599076886) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 98963563429940) (lf 103915996995733) (lf 103915996995733)) (node (lf 15772442819) (lf 765686708812726280) (lf 15772442819) (lf 15772442819)) (node (lf 3342661) (lf 1044942872669356064) (lf 3342661) (lf 3342661))) (node (node (lf 50029725442067) (lf 98963563118616) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276715) (lf 128649974579264) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925227) (lf 8559982881516640485388) (lf 1925227) (lf 1925227)) (node (lf 3424627) (lf 8560172056890246201400) (lf 3424627) (lf 3424627))) (node (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 9150611993433217990732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007221) (lf 909808493555613716) (lf 2007221) (lf 2007221)) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 98965106720820) (lf 1106053) (lf 1106053)) (node (lf 15637881009) (lf 1026906483658850332) (lf 15637881009) (lf 15637881009)) (node (lf 56630687883331) (lf 136347495825494) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007229) (lf 7453313349478921994260) (lf 2007229) (lf 2007229))) (node (node (lf 81000834017446539126980612) (lf 9328869440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1116987273641672748) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 6272586614173472079880) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 765696601867157530) (lf 3260711) (lf 3260711))) (node (node (lf 46731190542357) (lf 1117019160754192486) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1116992771199598646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 108857020432420) (lf 3342673) (lf 3342673))) (node (node (lf 1279038238836817932) (lf 7516717080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 128649974693952) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941)) (node (lf 85771235328024) (lf 8781695121958818873412) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 872488965) (lf 98963563118603) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 954848890426392604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (node (lf 3318163) (lf 693636808134836246) (lf 3318163) (lf 3318163))) (node (node (lf 385035) (lf 116557292929096) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 98960878862388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 1044909887320227848) (lf 14295802005) (lf 14295802005)) (node (lf 3309873) (lf 828746999200677914) (lf 3309873) (lf 3309873))) (node (node (lf 954862087519248530) (lf 954848888546885656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558581) (lf 102259413745722) (lf 35737953558581) (lf 35737953558581)) (node (lf 127008828350631) (lf 6493920523659648335884) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 882796791798988838) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1053958868151468056) (lf 4228112407) (lf 4228112407)) (node (lf 4362592289) (lf 136347495825472) (lf 4362592289) (lf 4362592289)) (node (lf 62129856913457) (lf 8560181039900245147660) (lf 62129856913457) (lf 62129856913457)) (lf 116557561364504))) (node (node (node (lf 1105927) (lf 1026920779927552054) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 7527091331768779194412) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656485138570) (lf 8559919828922833928200) (lf 128656485138570) (lf 128656485138570)) (node (lf 3326221) (lf 1044917583901655062) (lf 3326221) (lf 3326221))) (node (node (lf 5435957261) (lf 1026932871938015243) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412634130898297126964) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 7231871349203642138632) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 96762392346656) (lf 3440955) (lf 3440955))) (node (node (lf 13745439023113) (lf 94565516541976) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 954865383100809274) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 7305766433879904206896) (lf 3506539) (lf 3506539))) (node (node (lf 15235080355) (lf 1053968763756265496) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 126451354222664) (lf 14161600707) (lf 14161600707)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251)) (lf 810733704162213916))) (node (node (node (lf 1138699) (lf 1053944576715079738) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 918828887084433452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129756131049612) (lf 675614713043927048) (lf 129756131049612) (lf 129756131049612)) (node (lf 3277083) (lf 828744800177422358) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 136348770959446) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 9150611980239078457396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57731139264581) (lf 7231916385199915925512) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 127550328799264) (lf 3293511) (lf 3293511))) (node (node (lf 85231410240267290920763402) (lf 100061329932312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 112155958018112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1630363545428901930) (lf 792710503452639244) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3252619) (lf 8781541992974418231352) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952352403462) (lf 7527082315773431414812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 116555749441620) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798679) (lf 792714901499183124) (lf 7986798679) (lf 7986798679)) (lf 94567328645164)))) (node (node (node (node (lf 1597573) (lf 98965375221812) (lf 1597573) (lf 1597573)) (node (lf 127555698294950) (lf 954848888547246108) (lf 127555698294950) (lf 127555698294950)) (node (lf 13356253318) (lf 128650377511002) (lf 13356253318) (lf 13356253318)) (node (lf 2023615) (lf 855765298430066708) (lf 2023615) (lf 2023615))) (node (node (lf 112710479126669) (lf 126450682822667) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 8634112148975479734316) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 7231817306008113594376) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 882790193923620890) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 1117021358502264843) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808365607) (lf 891787498379329544) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 7010528451209908797478) (lf 3473749) (lf 3473749))) (node (node (lf 103914386186381) (lf 125351037042712) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893935505438) (lf 126450683035712) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999)) (node (lf 98965375057944) (lf 8781695123058330501190) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1409392645) (lf 837769595577647158) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1116978477548617756) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532526851584983048) (lf 5534653800828964536328) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3547567) (lf 765694402843901974) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 125353654517832) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 98962086821940) (lf 97318457409680) (lf 97318457409680)) (node (lf 1540295949585891398) (lf 828737101985251336) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3473717) (lf 891797393983979546) (lf 3473717) (lf 3473717))) (node (node (lf 30238247673875) (lf 1053928081825431576) (lf 30238247673875) (lf 30238247673875)) (node (lf 66524816023607) (lf 102262098100282) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266394310) (lf 7305577262904345001996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 8560181054193896308774) (lf 3424613) (lf 3424613))) (node (node (lf 10625473221738958618640) (lf 125351037157400) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 116554273030216) (lf 1597507) (lf 1597507)) (node (lf 7584161873) (lf 6272568606372032331796) (lf 7584161873) (lf 7584161873)) (lf 125353386082328))) (node (node (node (lf 581639) (lf 100063074762763) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 9150404810258172526636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 666607514057605128) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260687) (lf 747680006884605974) (lf 3260687) (lf 3260687))) (node (node (lf 3288604689) (lf 1117004865827602443) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 7181459523) (lf 8560036922513145774088) (lf 7181459523) (lf 7181459523)) (node (lf 3162431) (lf 882806686598234144) (lf 3162431) (lf 3162431))) (node (node (lf 31337759301641) (lf 98960341893144) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638576050203) (lf 9150620990736868098106) (lf 34638576050203) (lf 34638576050203)) (node (lf 66528037642313) (lf 6125012663782550487052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 891809488611885104) (lf 3285391) (lf 3285391))) (node (node (lf 29140078338083) (lf 1117021358502264856) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 954875276960628812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023603) (lf 81366276636692) (lf 2023603) (lf 2023603)) (lf 918820094950866972))) (node (node (node (lf 614411) (lf 9060286528) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 918828887755554860) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 6493929528659879837704) (lf 5436465223) (lf 5436465223)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 7516930059) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 9150639001836842729524) (lf 34638441930791) (lf 34638441930791)) (node (lf 1603338648727339044) (lf 8560081958509419560968) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490121) (lf 855775192826560548) (lf 3490121) (lf 3490121))) (node (node (lf 85772310036618) (lf 1116992771199516696) (lf 85772310036618) (lf 85772310036618)) (node (lf 855786745484361882) (lf 112157702848576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407411962059) (lf 891789696731185164) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473785) (lf 7305793463174249873470) (lf 3473785) (lf 3473785))) (node (node (lf 12282355879) (lf 8633886960198017777692) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964839618) (lf 1026937270790029396) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712130791) (lf 7305658332095684329492) (lf 16712130791) (lf 16712130791)) (lf 94567060389932))))))
set_option maxRecDepth 524288 in
private def p27598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da43a5470b8ed21c2a37ec7690df91d063b487408c731e2431c474f8f121d3a3a3c7890e8d1b9e37387628e2f1b9c38b46ef8dce1bba39bc7370ec11a3e39b868e8da31d7c36846878ebe1a1a317c7850c5d1bae3c286ea8d171e1434545d38eea174a3b8c7730ba51dae3b885d28c731dac2e940158c72005231ac635002918c631880148c5f18bc00a462b8c560052827c0d900b2413a844c35f036a0a2c1cd506b80ba41aa810c0f700b64082841c1ad21053f760428fdc9faf02147eb4fd9810a3f62058c081016102b604080ac8a1b17ac28642f78bde0bda17cc5ef05f13ec60328fb088ab021c22a420780ca081a128c08504a10926042824884970214125424d810a09327dbc0851f6d093e042824e8157020405540a9810202a2057c081015d142e2f5850a8a2717ac289450f8bd6143a288c5eb0a2112e62f684b885eb17bc17a42fb8bde0bea179c5ef05e5184e2f486129f5f020c7d7417f810605fa0c1c0830305108e03384229f8f17bc7e3508787aa107a7d4c0651f51413e827806aa10b31b40c68c52a02f018c80b508380f603c40c48176a10313bc01a414f80c6053a83fc5930c3541f635f86a98ed21aa281fc0db207d054e0318152a0f7138c2c64def8b2e186a6c0cd81031606246a04d819b0206346f7502d850a037c1d982b48d3f40b434f504b8b3611ca03ac04b00c2039403a442580ce1092801c38306f51b9639b86e48ce30c0c33847038dce1c0a32ac28301aa400c12b86548d3300548258698a08703bc0aa81489f73410c11c4767810a3ee2060c0c10b7a1d9a0f8c05d03e1197e32f80c0a0f31a4404b507780b2408a83ac5bd091905460338150a0e71bc432050718a521db43a44a35946a070a814d029018141ae1449002a057021414a80cc88a7021c229465980b2030432c87830c8201bc00290068deb0304815814a8cbb030432c865d0f061ddc32086f520d61062837c065052e0332836c435091541960da807b20c941ae003806ea0d30ecc5085067861219c2832c0f706120532350c6450d41418623e8059078e4182831c05920c310bc20d46638cc6030282fc0c10cb21e0c320806ea0bb01640ad814aa0b7191438a5059886218ce02c8632a0af196406047678ece0ae2803d00703e11db63c3876d0ba5195604986550d3140c602c9030a0ab0364038c05900e140c601d806aa02b0ecc15c467180b219c439b869903de003c00290148ce301643248671206140a681481f48dc71d7c371501b802a030480d862e8d471cdc351505381fa414603181508ddb1ddc37646f98dce1be2348c6910181196e32d80c0a03b0d7c060901d02ed413e82081bca09b1914328423586be08d2570c07d04691b563c386d4946b19b434249ff8e2e1b9c32b49b78d46195639b865492db26dc4b68ae1022e27fa4dbc9b7022a046c51a49b7936e047c49f504b8e6e18d2330c66101811c6e3c3871aa0930b141715047858a0d92822c2c505c1199633287850c8518de0728636a087030480d869e8d3b1e0c34e46958eee1a52820c6850c8b1ddc322503f80ba40fa0a6c05b018240ac0a646d38f121b4a81fc03900d5193e3c2864e9ff73fec15b503d89fe402e2e9900b0e7540ee3c2869ea05340a434a503380ba40ca813c0c1012a1a4632c87830c9918de040804b015118b634886990c5a18dc32086f7204d40e632e80c08c67030432c865d0c5a18cc32086f5204f409c03750378eee1bd281ac6990e6e1bda819c1cd03e140c60358003029140be04982b50c9e40b63c286b08cdf19bc060466d8eee19b2815c66d20531ddc32e466f8cbe19bc0a446b78c6e1ada813c007083519ae3c1866aa04b016c01d80d902b6408e03586cd81821b3432046778ebe19da808d0110d2140860d98148a03f1e0c34846758f0a19d2378c7830de1407633a901b8f0a196a80cc681037d06060418180a02f03f40a75015829201ac809c66b20231e0c320500f8d0640363c28664a0171e243b55005810a401222bc08708ad402631b86988ea31e1c3a850078d32030431b8660a00b0a7c1265003839a07ba7fdc0c10ecf1abc366c7830cb118ee31d8766830b020c0c2463f8c7e1b320ebcffb0da507560ea81d70bcd400604f847a9fff05c40c946bb8f0e1aea7fec5f7082a12fa362c7890d893fee3c486b89ff3125c2554ff7828a0c4a3b7c76f0ba53fd633e871d8efa1c72397c72f0f1219ea39ac5fd0c4505a60a281688db71cd439c86da9fe71c647f8c7890e5d3fbe0b883669fdb133c2e987310efa1dba7f5c4bf1fd31c64392c7890e493f9e1bc837b05b2092a31ec2e30d8218f439084aa9fcb19f435ec77d0d793f8e24c84ce9fc300bc01884f29fbf027c0d34fdd83b60a841254fdb8bf605142604fd9853e09227ebc29d04953f562cb83f708e53f4e24a84a89fa3006c01884009f9f0f542284fcd810e0f5422b4fcb856e1a443c186ae9f930e0c1be46df8f061b7a337c75f0cdd3f1e1c082cd05e5107e033841e9f8b040c2514fc380c201d27e0c59b0c353efe2fe86030ad9114604384509f7b17bc289442180ce0f342104fbb8716186a7dcc2a104993ede0e982489f6b11242bb473d8f0e1cf27d9c44909a53ec629e8fa89f5f04340bf4fad893e128401a4fab85920e441b14fa983a60a741034fa7893213327d2c4150875) (q (ReplayFast.packedGroup 6 0x51471c508f810e02040168019211e11d28d0c117223d467e27485ab0b1d46761c786229ab346746ac845b1aa9467622e845f1d05466e2ff8612a3330f1c80d519782be34628c6c087010a41ec040802d0032164c8c651958ee2464e39084a8a3231c843b84dd39bce374c0c58d38a31f1aec824518d880a11e28c5c7410d7d4626161811505c5461e16182e2a30b12142d387370cc1460e6ef818b1a61460622284472035359e6a48d5f0612359a6cfc25904aa367a783cd8904ae3c1a752c4d909fd37461178d75810a37446ba818b031a378a6bacdd10102021469a81891ae9358e0408085010605c40488ea51ac609546b0517f889215ca8bec4d9045e15d2413c44909991ede8be88270f3e047c3db4827822e0454413517d8f2e1f5c08d87e29fef17ec7fb517b8bf6051408b84c11fd212aa8bcc4d9045e11242bc5177823618f28bac2e322df1b0c3914ea78102020c0d34ea5810202140418d5d1d4a095c7534e978e8213f26e8c081010a020c6b08e97031e374286cc48321b145b604080831af745bc8b68de9031a35ea8b9c6d50d8d45be8b78e9c9adb063c0c48d6ca2e3189443c516f9baa063c6b3516d8312062c69d516b80a602b22e3c5c70b9a12fa8b4c1d903b6179a8b3c07d050219828b2c05d039218aa8b1c0d501be310a8b0c3730305457e235861a882f03dc0d9805b0cb640e40a6862f0d2a105c0fb515d9b5200fc70d515b8aba15645eb51598aa6155c2a78bd2a2af13642815155a2860334041837ca2a7117422d8d3ca2a345445da862517654546313914f8c5230b28a6c629184119963148b12862f0484332806c861f0c3c2e58316a29700dc22e8094936f095c04989b715c145260d980f702ed451e12d8cbaa28b095c12c8cbca087410c3285143810a0a7c0664fcd9f9a3f3c8a0c5930b1144fe07780f71a5944f60858184a27718bc32146f580b61bd2350c6a115c144e612b9137839a2b8289ac1cb04b22b8234fc281056a1a7c57042378502072c12a8236a267121c28b841aa26316f415c512f820a053a896c2cb07120bd2895c373053e0eaa894c3731fb1449e13880e70159449605381aaa24713743b6512189ae13fa88fc495095540f63a3873a827b135c81e4137827a006c09b511d87aa1092204c4fd0e7e1d4a1ffc3ff003e102288dc5db0a19446636182e0a22f0b341be51158e361cf427e85cd0951444e16582f6a2230fdc288510f83ae4122886c2431f91442e38e86d6a213138c2c3510789ce00d2882c07b00fe439c24b91038e621c742555101825a12e287fc4e709ca00d287ec3830c3543ee09782f8a1f30ac412f50f7823e065a488c6ad04c1227e4888629113d43d6369867aa1e7090c2c450f184860dda877c70b0e6543b61628366a1d701fc03e90e989b215e2873c49709a5439602e86f7206e4024871d039001607c2870c61908e5437e02980aaa1bb0d7c1d150db88a6115c1e7847aa1b30f1c21890d7883641cc03750d589d2161a869c28507661984372839aa1a300f4215841b20e601b2867c04b0155433604180cd004605fa865c3010291432608582cd0305413e1d981b1209d42060db8309029141ee2c8907a8d331a640f8453989e24202299c5330a72179a863c49920c6130a137c2bf04de186a862c3d907ae179a80ec07d05164072861c38905e53ee603e828b06be3ee2860d01103e11b7636e8362a17f409420050bd8eb61cc426650bb892e133285cc3af209d42de0e49031202207ba85ac2cb05e542ce014814ea09b00dc21a846100da413404a50b185360afa857c5930b1942b6271850aa15700647e150a981a200dc03550a781d23f0a20cc3c10831429682890a38062107a850c1bf012a193c341509fa04a101284ec01b1f85426e82081bea1330f3420f5065a0ca41aa84bc6d10d2d42561628362a127118404a509185fa0eaa847c4050b2e11da846c5e90c353f2e14185190b6e3f2c0f850198e72406236ec6dd0ba5422e31c86b8a0f30a9c066506d8782106a832c6970da20d2a13bc34512dd09ce13b861904e5418e3968770a0bb19ac81050578c8a01c2821c64500d518fe31f85d2a05f0f342025029856e18a415a502587a60f442f3501380d6404c810501588e2186a3c3c0d50082096c3c35007892e0f8c25447899fe21332198c69503dd0ca619485df066107d60fa903508351e1e03c902e8cab01e432a478580f241e23c1c05d200d1df602e90288eef01347e1462d80be18b23bac1af204908d603e82348ee70374836476f850a40523b4c28f20c91d8e0d790428ec306bc82e475f88fe418a037c05900dd01ae02c806a80db0164036417780f605da0f7c05d03dd025e03c8096846f01f411b417980f605e20bdc07b02f5106e02f841a812701e4049444d80fe113220cc05f0831107602f841c83e701740f941f780ba07da0fac05d03e9052e02d814a8293016c0a4444b80fe112a04ac0790129026603c8098847301f411c475b8efa1dba394c77d0e511b263be86c88e7f1df439f47078f0e1c1a318c7770c611d363bb874c8d1b1ddc34646678eee199a39cc78320ad18ae3c1862a8e031e0c3ad46e98f061c0236ec6e90db91b0e37486c28d5b1ba435646738dd219ca396c7390e591c8639c87208e1b1ce438646ff8e721bfa33fc7390cfd1d563b487548e97) (ReplayFast.packedGroup 6 0x2454186859f0902188c0e7838f039a0d8a186c06700c2348c31085ab1a1a24741af857483ef17cc306877b0ef21aec39284bf09321ef4416814520922144438860523c505360308067244603840318c87035e019466c80cb018a015c09790cd198a328402481c900f603dc0a685f30c1a1dfc3bc874b0e4a12fc24d84990c6218d43de90392012051424081f7060f171c294414d8f9e1fb40dd88ac827f0f2c03080671a0a348430888f5079601840338cb101c2019466c8063190e015c0a6830d060e0c243068d0d0ef61dfc37e843f0f1a1ee491186210c3e348c24085010eda0f146628049039204fa280c06700ca135428f854911dd05360308067196203840318c87035e1404686806100ce018c64380232446188430f878d109e348c8f18481030a053407b8ca08a0301840338cb101c2019466c8063190e032c0118025071e213c0bb860523c621bc0c28ca10ed20d7c23e8ceb1a3a160c12843cb81f2019c03183cb086a10dc2158501098e3a24778815b0f9e1ee42f9860d0ef21c9425f84990f791406215843500ce018c01180171d1204d4778818701b2056c0d785011e2d0f2e07c8c5f0796318c639c4c718db1f3c633c6270f4d318e06c806700c6008c00b8dc1027204d42f781870c363184633842f1cfe318c7884c6781b2018c7418f1318c706bc2804c61804e005c20285970801317e0338027002e149c3964c599dc610bc770472d9dd610bc7764527896e101420085972461140684d90308797009c0118017079612dc2028401027204d42f585970e590f2e0338063079610bc9138e7e87973a0c0ad8eec87930bc430d40f981f2019c0308c6b1c5610e421a80dd2406018c6e28ded02b60744030806718d6018c6e28ded02b638b470a861100ca37fc3e784c90f16015c1fb87b90f7e17cc306877b0ef21cf439285c7097e140424d849d0076072489d903083a31ec424487ca81f303e421784311c6203e4218842f00c638643088df101b247940328e0100c6371c3dc878b0f9e105425d84bd082218343bc80fb039e0a441478e330c42387a07cc06100ca31840318c5918ca31740d78c6f2406483c23f842d01c2184407c841503a20f240e7807900fe30f48e38c6c879301840328c610506085c63141d180c2019463081c918bd073e0d7878281f707440e7863881f301840328c6100c6316402b878d11ea0f241e5828f061240e40a69037002203e407d841d0a4e148491b43cb80c2319c63943c98a4a0a4481c9037083a00441e583c9029a0c3418392378c1a18e43bc4c678c42319a91ac4291a3148ce270850ca463008c00b8139026a48be2f7872ca45b0a0c02b865b0cc2474c31790090a4e148407c80fb03de18e409f87790c1a1f3a2a3c28f20cd150e2a385db0a853b7e738815b1dbd48ae7b98ea188563db26b5cd6b1d4206346bf4d6b831e06246b552298cd60522913c15b1dd5489603380631c8e055c6f6522380ca019c0308cd905220a3c69186211a1948862cd80a708f5487e2b682170a2a33dc661921d8392474a90dc02302fe470c0c2521985e20d62648cc4118ba30f40c58c5a98833104621818d192131060c781891881485e0f28504802b005437c841ca42b3da46825213892a135c8ec520f80ce0184907521186aa47b2907cc71085a31aa86bc013000a435a906c06700c60184646842d190d482e0338061196e10b4658520989ae13f2903c4951ff93da621784351ed1480e0339203240b10bc710c4351c41480e0338061240331ac2138c689c83018c0308e40827f050409f901aa3ff1c5c24551fd8bfa184a8fdc5990c3547e639091f5823612ba8efc60106a6477a868c3c121a1446688c91209c8336f472091f523ef31940ae8c58a3eb018c030816323e705546404e4180c636f40308c7718ba05646564dc18046005c09a8389027136f66de816702b605846e04dbd9c82379c0af8dbc9c83055c0b28e40a3e3322c0aa8c6ea3df164422a51ed8c02184a8f5c38b224947a635d82e2a3cf371428d8dc8a3cb056c0b08dc6a3bb4774202472d8712186a365c72d0d95478e0328063074a0b4c19951e18f8a1eb420a87b8a3bf019403182cb065d4776033806523b713842a251d98bee418c7fe4fe9892a475c7f48fdaa3af046c88f51d58a6a179a8e9c2830f0519c60af86708c5b18b40f851d18bc217940ee51cf84a2092c16991cd87060de28e5c1c923930a440f8492d928624c41a2892ca38f11b433cc3cf08a105de3028622801f0d7c12b867902ee000c00789b68cf319e433b86a30ca608d40028092a38b02a48e1c3850c3526de14089b6a3830f742f351bf87fa14428dec38b2377069c0d580ff030946e65d785ab17653ed67da91b78eaa1cca518c5f30c4a189c5cc44f78d721b0c31c878109ee18324fdc9fb236e24ec08d8a30a36f045408f89b293f725a44fd811715b946ae0319051005203327f6c2c902e23fb2397c4cf0e5e0652281c09123550b961f484af0e3e1c8c3a086c30a06173c17251b587d2172e26c84fc8b9317242e5863ca3670f942ae84fca3630fa488a440989b210242b951af85a204a417c51ad8b4213742b942798716166c0538278a35706647fa84aca353014c05851a789b213fc88cd1190e8946962248f6aa3470204042859904f545c68b8887ca18343040374e39845e))) (q (q (ReplayFast.packedGroup 6 0xa3c1448187031234044358ce484df1a8406d81c5085e3d4c03381c5085e48ac35080d11b4e03e40318e7701de01947958c3b0072032c0628f0f039219a4238826e8cd303140138017080602b434584f504a619a434781e88d4303e401c806b01f2018c3c586410cd6190c0e2842f0072019402b8ee31cee3cac3b181af01de052c20684110c5e07b439c468b818a009c00b80ab0802061c366441784b6024a133c267086a10dc7cd42679f1a10e47c741c5882e019c0e28ee104ce3b4c033868b042e3bca133c0f900ce018c0e28e4701de01947638111082e4894011903f0506190434e866b21023ba413381870d4235fc6b5916103063b3c1ad91388d4303e420b81c500ce099c0c38111244a0194763903f0c921adc14180db018a005c054825320511a2e21c8ef084cf019c0318e4701de044491280651d8e40fc320866b21023ba4321868b201a193c01c8123094a3bc403280671d8e036c06580c5004e005c01284350e5a10042028ec308b213d40e4809503d235fc129825501523b3c1249129070a06920e2c0f9082e019c032806301b2058413386a10fda06bc72e8e69207e191c34383bd03891fb620b80f902c2036401c87ec8d9b129409146a184ce105c06c80f90072019c03186a110f639ca350c6a1082e10e413380f901b200e443d806700c6085c74546a184ce105c07c806300ce3a240d780d900722082133c41701f2058406c80c500ce01940318023002e061c0c781890d9a3cf47448db51d7e06bc054818304a60d6c47c82671e2e3d3c81881c905121a8247cc02303060d6c03180671d12019479e8f5f11f240fc83386411f0a1a748b091371e9d1b36011818701f2105c21a843902fe1b3247cc06700460a0c14782891eae45847a346cd8312061c0b080d900ce0314032806300ae005c6b58ead1d6a38f475c8ec1015606bc2368ebd042e01fc23e8eb1207e0a0c366487b835e20821b5c0cb06d60eaa209c0c50046005c0cf8413015119d60c786748d0701f40e6862e8ceb034c04a441780c2019c07c8063190e105c0aa8cb0882f01840338d1f1a0a03e465880e1082e31cc030806718621324308887b18c2186a20bc06100ce018c64381af01de019466c80cb00ae105c0df86850d0619b433a876321020bf468683ab06b60dac8418ca0882f019c030818f18a2031403380610046005c0c38189082e02a247ac18f214123be2f084b891bb019c03088d5995e32d42138cb090f7019c03088711a2a347c2198d2090e320b468d84271a5121be10b8caa90d7458464d485180c601846428849884e322a416c42d246920860ad87eda13601aa04bc25b012d1f7e270850a8f7b1dfc31a4799842e3d6a3c8c2fd0ef91e360e481ee8ed308bc7d546b18e461b0c174465598ca38542178e188c6b28c43064527839a1e0a28fc28922691406144903282871e143cc81430ffd105e65084138706060a1f3c68b0d610f2e14181c904b61e1404b84130ca21a540f843c987563432186c6b7056907de032806105060a04667419d84ae451a0a6c5ab0c4504fe01380170bda17ac20240f981f20f2c09f814d03ee109c0308027002e0c340ce85271a050c360328061004e005c2938cd6833b11fc0ce8001000a0c341e484b724610f261f3806300c2015c68d8c85195e186c30881af01c20f24144921920720bf4198430d800211fc062806300c2005c1868d1b190a32bc30881af01c2487c2cb8599015a330c0208c4e833b018c030819d061a346c6428caf035e0384308847f00c2015c20b8ce900fa0a2439c864d0a02487c0628061004e005c2cb8599015a11546618c4f1a2e096422e80968a03164490f4417819601840128417049616442be921f00fe345a20bc59904da487c03c8c4e861b12dc630419d87ce0c3430d8611033a0f221f3c023002e17bc28043c9819601840118017004a0bc46e08133096e0e2c1c2824919d10c360308c35061a346a0cec19d042e0f9a0cec47f01c606742f783c8833b0734144807d00c601840118017027204cc2f684b70c3632140ce9219193e0bf420b45018bda04e21f3c06119ee30bc186c4b71b82186a0fbc0f9079604fc0a680cb00ca018402b8023002e00946198cdd1a0e34a430881f7096e3464186861b05e204cc0c3838b070a48640d0824905fa31546778043042e195467e430d827e0f2c03080f91a0e053469481f7096e34641e08063191632d40d7861100ca33740658025061a166c2c9824b042e33bc67e8cc900fa073412a80df009248b420887fe878b349422f8c54861b0f2c03080f9027e341c0a68d2903ee12dc68c8611196a018c645802708a23494186812f07ce1ec446a83c5028a181442443e780c2009c2288d2500fe018c64581af00ca33740628057002e0f941f3845f18aa066c89380ad194a33f42cc80f70506037c66488f9039246021e2c7b111ba235441081450be6212430691e30ef6463c435430d819603140308017219a02ac6528c550316117c3ef41f78c2213220a6c061004e005c21684290a4e346209fc3cb01f2019c0308027002e347c09f84330a4e345209fc13f079601840338d051a42184465880e101f2019466c8063190e008c26484b7244634540a681f70f221f3c480883b028a1264431860523c6061443d8ca120920b1435f86b90eaa1b4c39285c71ffa) (ReplayFast.packedGroup 6 0x16643c585650a7e426428747118d4a01fc03c87570e1a119424486250d461c44467807f00f21d5c38684650912119c3a7c4c7117a0fac45c47118b321fe2351c07f00f201f438885770eb21d5c356870d0d46097a388c07900fa1c442dd825e8e2301fc03c86ab0e1a16e423246a58d4a165c46d8629110d1a96388807900fa235c2cd8593100a242448386a504be0ac444d46a580f601fc03e86a51fe21d3c2bc85cd09a623ea388c07900fa1c443c988db0b26246c40590eb03ca24443ac47938b36236a388c7110f321e4c2cd88b28f331c4403c807d03ca0984352874f21d622cc2c988c48f271c443fc478b8c4a20423b1c2d306551c4638887630b2a164c3fd47638e22156c31287630b36236446f90eb0ea61cfc8da84c711a51d8e403881121d61d4c39f91b5098e1ff2388c55b00f201f40f282610d4e1a9439f874f0a0a43ac1f486250e22164c48f84c711d11c4646984c711bd1b362b491fc8d47170c23246a1906e18a440c469987020dda347c37906fe0e0c7ee468d8bc61512345c4e30b221432316c2cd07020de230bc2a10b0616c2307d0d70c5914861a4834512b912f64e989ab07d626e225dc55b0aaa157c612448f885e099a235c46b156e0d1c4c4446b868a0d244b044178a9a156c2ac8bd888272f548ac8bd0881f04340c2440d80c2039483c436b83920a3c0f7433181ca433a137c4ed006909ae0e98fd68093012421984fb07dd07de2c984ef089e161a0f6c1b1217107461218274838b014c054414380f603dc0d9901a827f013c7e140fb8a4a472207cc18f082d015e031806101f607b40e280f900ca015c0138017028607446458c7b085a4834308821718fe04fc23585091912100c03f84710b3630fc63c803f04b607240fb413f80c603ec03081d1191607b40e28143027e483430880f9042e31fc071806518f60a0c23f80230c3609ac137838b07060e1c0c1835918ee31d417e8189035a1df420a87e484df03ec0e881c5028604fc0318061191610b40f6920d0c2203e410b8c7f00ca31ec63c81c90c3609ac02280e3050611fc02b826f187e096c0fbc80f03ee1ffa0f4c6510d1a07a2137c26b018a018c0308057002e104c0568c7508da03c46448c77078e06b480d426b8196018c030802500fa01e403d8c7d187e31d4135836d049107de1418415081a17cc0f8860d0d261de4317872501ea13020e8c1c501f6018c0f680f9022210bc2188e910c22392c8f280d901f607142188063085e3a440f687cf03a2085c73541d18f1603ec03181c5085e019472f843101f200e402b8283207e190480f8e55039242dc0f885f5081e1484306862b0ef603d4079876c8287018c428842b085e3a0a07dc1c500ce03ec0a1842b0e5a07b40e28143085610bc21880fb1f26019479b80f902ae015c3458798828703e407d814302aa23720a1c0fb03da07140308c670f9e184443840fb83da03e41f080fb0286152c30881d102aa1f3c0fb84410dfa1ef20fbc1d101b203e401c81ed028618440aa87cf0f16152c1f080ef038a015c3dc91e1081a12f4306877b0e7a01ac2b386410f7e18ac26d84fc83a307b40a1861101f603e40e88c6c839f125c254414381f603e40a181cf03a3055c0308cb4839f31b426381ed18da183c0e28027002e073a0a1c0f902aa07b40e28027002e050c30784c7039f47748f0414381f2055463640fb81f2050c0aa81d101f2050c0aa80e1035e0714216842f00c211640e780fb18ae11b469381f7008a332a0fbc1c5078e0184217842d00ca337c07c815501c21e2c23f80ef0f4e332c8b287110c52123a0e7c03f11e9052e1fb84c881f703e40a1815503da18443e7878b01c206bc0e2842d08fe10bc07787b9082a103425e84bb0c1a1de407d80450296073c8b286810c4e070a0e7c06500c20daa0a5c1af02aa04fc065806500c2009490e8c4708e2052c30d81f70c2e09ac12440fb80ca018465c821701f632f414181ce8287050c0e281ed01f210bc09f80c500c2009c00b920b188609bc20180ad015614247dd426f885e01841378045194d09be030842f188611b465983c724161844077826f1faa1322137c07f00c20194654821719560a0c03080651952015c2b685150d1e329a0cec69303e1050e0e2847f085e03e40f680cb00c20094044803f01ae09bc9058cb308ba067423b859b0b26092c10b81431955067603080651952015c3d88ca7066221ba0a1c06100ae07dc0ce814288d7009c00b846b23de100a137c1c5085e482c07c81c503da009c228842f00c2019465480d7007e022409f805708b211ac10b8cab194e0cc490d826e866307241418097079619440a0833086d7085c668414b835e04fc07780c500ca018402b8017029619bc0e181bf05fa0ecc0c3818919aa02ac64a836b20291a3e0e486988c2f185c30c80c5002e0e0c8e2441195c21a8c8b3414b8d0a1a0433687390822052a345c1af01b203bc81f82830c821914335901f0ec2105420890e28cd3128c2f3426f8222018462081a30f2507b60f680f9022239020f6c26f00c2341c0e2847f01f2018c64080ef0196031402b8cad0f1606bc07086690cda1d8c0a5840d03da197c34381bf030e06248668c9a83db1e2c0308063190203bc0328cd300ae07b43188045197d19a60308063190206bc0328cd300ae008c3429039037e)) (q (ReplayFast.packedGroup 6 0x174c3b586c30e820b8464d8ea491b7236c8ab50efa1de118a8c9c59d0c35463e1ab8c80a2f71c947ed4e3385c638cc2605175a32212b2172c11b05c9459e24b91649aff0b4c6bf8762a2cb156c6534ee9870a00bc774508b83ca0b0c24c85fb211630d28b1c6390e763a928b0c5fb22b70b0c845515987d246528a3c2c30672046c1715139893244de16185fb0eb544d6897814f005e0b6c692513187c2110c23a511582220be2884c3571f8d441e26c8574a0fb0794130907d05d1246e48d83f11dc144060f291a6a1d7439c874d1b70ae5438e03380cca1bb00cc25150d786ae0bd2867c54b09fd1a661d3873505421a62866c339219707946214c678e861bfc22048b388920fac0e788b30e3e05ac3aa8c6706f942de692837d005e42da394c7291fc542e68628424a16f00cc2519168a143073c46d85048c7b0b0c24b863ca1271224231508382363092840c6030c45419e2cf838f0e69413602b88c6a07f110c1f08472a0673fc4267501d8bbe184a80ac26b06320dda61dc11b187538061d28e00a01f0f8c7e9500d8aae2eba7f9c4e10a1d3f763bd860c9faf0074019840095a7139c28849a3858617d4188446b88d62b4c4d1834316e525c64bf895b12be0cfc4b847ad80ae1eb240ec05710393f5677083769f73107c2a14ec7810600ac692497f9d8625fc7634fb789ba16842ba4aad8bea17cc5564f57859a43ea7a7c37906f602147704f47810602141bd4f07870a3b8401a8ee982fa349275cc3851c8e05f41c290511d713b8616c82db00693b4e041808103513b3e2fa85f3161525fe1a28337068625fa763cb1706722662761c33b068e0d144b94ebf8542188a75ec3df00693ae616983a50c0a35fc1994eb186ee17342f34ead824639ae80781be9cd3181c10184e10ace1502122c4b9048a3eb2102c2051cbf107c2a24e5d8bd6165c8e14e018c020b4c1c2837706f209ac0be8e009cab022412f4e538ad2184a723c2d3074a0de271ec2d3074a0dda719c6bb0e4d1ca639887291fb5387e1e784549c3b01440544e01a0a20cca6ffca97174a30cc5954dc583360dea6e0c4ed0bcd367e02880e7015135fe13583769a4f02941fc847a9a4b0df41bc829f049534060a281e51ca533a602a840299cb139c2864cdf81be4872668c499150d32fe24c923699730b4c1bf4cab994a172a653c3e9236a32968c98742993f125c24a8c0e99370cd4640c54b23f931e61a1895898e70fac45946f78e6e1bda636c3eb2229301e1018c0698cf08a48744c63a43a34ca5e8cbd10e853186161908b1041317e1c7831298af0b0c2fc863898ab144c28683fb220d22de02b88b698870b0c1704c418c0e0cba5ecc60717b130fe08d8932987745d48eb4c3585860cdc1704c3385860cdc0f282e0985f0f6c8e04c2585c62f443604c078c0e1d8a402c34510092f66101854497a31c8425749b787d63f4a4aec5ff0a9124c67e18220923f15642ae8ad0923b05fc018845692370fe488043cb81aa0f2a431c8cd10c60cdc02b49158db60d9a488c4dd10a1243657f89078c4e2b12480c031003e04e247fc75521d123ee8b784a891f300bc0c248f582220b8a476c627176523a61ee845691bf180c270854891bb12b446dc7210e85235e15088d691b3180c2a448d784a200cc22b48d3865a233e082817e91931dec35d871b05c6174425548c58ad6144a3efc5650fbd22f670e85bd1c3122e67e285e69167125c8738ff30951221e08f811b1261075e87681d7208921ee6038629171521c655d886f8c522b8a435c4150a5121463ad87530af120de1f48fd2905b107c2a446dd858a17dc26b86dc90430cdc8c348119496047c605480f958a18a457e48078daa3eaa402c33b1625200e2ad91b48fff074c14e82508ff737941d68de8827703fc09d47f98a9a4462007c285001d1fb60da901c8fcb06d47dc41ed82ce07b207cc0df01f11f3e06a89b68f93367c78347c181c644c23dec28b21b91a3e2f1868e881b020420641d18b2a074204bc041012d1a0e02e86828f6310c441647998a9e456a3c9c0d721251e2e24a917a8edf06dc865475981ae413211ac28b04691d5e06f876e8ceb00fc33a474f81b6458a387c54d22411a6616686988d57164488446a5870e468a2e6c5811fb915de14e8fb688cf119c2bb859112121a84352807900fe01f42ca880b03ca09842e686aa8e1b1494307470980f601f487644678aee246c350857708cd1a8e15080cc88cf1a94351845900f601fc2ce84670e66134447f446780fe01e403e870b0eaa119c2bc83e109aa13742878567113d1a8e03f80790b32242487587570b9b1c3423383e5119115de350857700f601fc35184d10e661c2c2e646a38b221654350807900fa173438786ad11f61c4440145cd8d421a942c8807900fe119c23284890b9a1a8c3a7862511d915de2bb86a50b9a1c2447446a387d61a8a388c1e504c11c26462807f00f212241f184650e121c74257811b0f911a8e03f8079117a12241f184650e121c74257811b0f8117362bb86a500fe01e426385cd0b221a8c2ca87590f1612241f284650e121cfc388478b8c4a233a3acc55b0ab2233a388c50503ca1e2a351c62512191736312891e8aef1a94351807b00fe01e403e871121d615dc8d685790b3e227c26a85cd0eb216e4232870511f63fc426947598c06) (ReplayFast.packedGroup 6 0xd6441d8385226a17b430d859d014a0b042ef8245022212dc48d86230b3e2a8c5468aa5951e441c22182291b8a11d2551caa515fe2ccc60a8d0113bd23ee4bf88fa951f13642b94a8d8ea61af4171876a92370e141d383711fbe3a9c06642458bca0e14769891a814b00942f683850c36167426384fb1d720d6441d8ec714b20ddc53881ab014a027c2388245019929c61c2837704d60de42f6861b0b3a12cc25b819b21ae11d47df84570066092c14a821e94b30e142f6861b0b3a29641c285ed0c3616741d384b3096e187c46d4a59874e0e140d5809f22a923ee4b88ac9067a2ac246dc3851d8e179c47491b690f71544615480580ae189c43f44fb804a0e147ab44f780ae2332012c02510f60b3416984fb0c4e13dc5c544fb90f60b4c1668025100a189c3128b15158e13ec24b8ba2900b200c01244f7958a2e845388b1303ca201416184970bea0b8436084f7234d13ee26c84fa90f721ec01288fb0c4e2b1c5c68ba3176629cc0f288db11fb0fa45b848fb8c4a009243dc87b00492246313862514e521ee312862714623ae4401838517462c5424b887b11164454306488b8682265a43dc55d16e1218e24b84951721200e31286998c4e2e32012c02510060b4c16682c110c61dac43d84d90d32486c4bf888b05c20b8c0f2811b12b1222e4bf86b90c721724445811b13311a6660784950d3121ee5fc8a8d18122c8c5c78bfd09322242438c01902723b4a401c80305a60b3443d880f183e21c4551862914e121c60f2887117b62cc45d983e9186921c63148b6f07d2156c850480390e2136416982cd0582200c24b88fb15fa18a45498a7b11fa297247dc8fb03ca236c1f48a590c52268453ccbc7068630ea52ccb6719362c1247dc49709b223ec5748ad1155e23f62fd915891f718a48b28ab69007136447d8a8f14b22a5453c84950bf6402c40148fb91f6079447e48fb957e18a4577487185a60b34438486b8b4221aa438d22724461364438922517062d945c68b090932156c47d4bb9970218a45fa4b2b954e079458048db91b6073a57eca6d14e6459c5324863a29e2ed241dc86310752496456862912492466161917691f717ec45948f3828a0cf41ab8e7091d71d2c39548b389b20794161916291271254915402591260092445c2df0c52222a450d00b0e1d224e2fe84c8804b0e1401288930fe6486c45088eb1d7222cc5528bb517e62ccc1f588fb186522ce26c88b317022a145f3885d163d23ae5fc8a8d18122e3c26c885d1d722c8a450c02511261fcc1c28809114217bc8c948a195b222cc4864893870a1674846484187d62ee2394ce710c223a12012c0250fe6486c39485ef0ed621043148eb91115224626c885c911730b45538c1723de2cd426c916090bb17ec8ad8c3290831fcc90d87290bde1dac5c78bb51736136475c8b170bf60b0c8ca83e916e51dae564862916011ca63f9921b1dd20e14763920b21ae179c1d283a709aa1ca416f876b0c522a9c59a8c1722c247ba3b5c4d5070a3b1c53a8bb7162e22b45cd81e50bf60b0c90c876b1e0e1d043878bb08e5320241c28ec71dd242dc90590d7074a05ac3f9921b108218a439448418bce13541c290d7074e05ac7638bb7115a2ed456492191e0e2ec42a685a105f232ac875819b226120265c7862918151fce8a68ba48d332cac8b08dfe804b3ba41c28ec70bd2380485b920b21ae179c1d388931116009434c87f30c5220244798919234621723f9c7f3114221048d188908d3317a41c28ec724323c1c279801d080a483a012c4970bd2179c4758629004a1a649168afc804b009401384f31ca60cd4826522d870a17a486b83a70bce3b1c34c92191e0e2be4568922b87d2154465548eb8bd2179c9158699158e23ac562522b804a009c2798e53243f21fc19a805691d7125c2f485e709aa0e1486b83a702d63b1c34c92191e0e487c561488b91260e147638ee90bd2482c70088eb1116489e545862914d1222e1c28ec71dd2482c2f384d503ca222c912c6291642422c5fb488b870a3b1c774920b0bce135486b83a7171a222c5848b83243217ec16184991e0e1dac5c487410e1d23ae912862915c623ac34c522591161a6455d4893870a3b1c77485e9241638049118893183e23f40f28a6d0c522a5260fcba10c52307a47ec8fd0c52303464d8b2891fb2c3464d8b909127224c31488fd0d322bba449c8930d322afa911cb850c522fea5dcc3e91771218e43188ac99a3125c668521f8a9a168465590eb07c2110c8db4f07870a13b478380a511d206ac02a91b6a437125c24c8bf88e53302c59a89e1182e125c3945219a04a0f748db520d80ae21fa86bceb10c451a662f785e7070a3b1c34c920d21ad483e22b91b6a41b17bc09588e9213e46da905c3850bba128c013902507b646dc75fc3a71d7e0dda8dbc475013e03327d9d1b71f65246e48d84b8a2af455c17044d18ae646dc268426f89d609ba27dc5f509f5480e1f884b89aff0e943028d7ea3df2c046198b3488230a0420851e381c616f41438ffa89f70b0c19d8639232a13dc3bc82e109f618328f0c2290b3e15d288ac77b0e36445425551dda2de12b28e4d0330d71471e2fd82c30ee147161f583e91775470624a84d9232946b68d38742a2af462c8ab4c3583ca30d436091a78e42073a8d1c1e519370b0c26c84950bf6)))) (q (q (ReplayFast.packedGroup 6 0x13220f9c1c903e5495e2e782e0a4ab135c805d00b09f9494e5c786251719494614181f097872f043128bc2a49f135c62b50d781ba435a926c54d13a9259e4b38939023e26ba060c0e30181492e303833289a311242685249858a08bc1b352478b2a13a42c4524589d216ac2c452438ad2484430184e90b5621ac2c4862304020da41d552418bda3eea91fc31d0bcd0f6e1ed8456a47b17b457fc32f15fe41428cec59f233948e62d5853ea05301440584feb8b321432435c6030b5615021f3c55510d5079e0d981ad18ed036e06d8281039600ec12a82b507ce079a3c3c3b3050a1e1a756c619034d371607781af1d59012e0258dc49d373f4c24a8fea904f12644134d65a47235940c68e9a8d67096c06a86950d6640a291dc5970a2542d61a890b4a473063c6b24d5f831e06246af400d8a3600320fac51b051e07d281ad0350a011c36243870ca46b0a84128522d8406087a74fc3e509f935f62e884c29ad335a40c681891af935a66b4818f1d3d373e6e78d3e9af335e4699522b9bae062c6f54dcf9bda062c6ec4d799b9e062c6f04d659af206246b24fed89ae3fb2913c90f1026079441e41e98082096c0f48096a44b00ec036522383821ad634386b4a43300b4201520fa2d20922905ce31085e38b28fbd1691fb138ee0d88e3aa3e70f1c241841aa3df00dc03651a78036469a8f4c2c906c946de0b191b698b736ec0ad8c5aa36f36f48fb40c1850e030234fc1cb04aa1a7a8d9cbe7028a2c7a8d3c0310805354e019803105ba4092506ca0b0c4a283251ac1af146a05226a6c15502ba34e217fcd4d05fe354a377c6ef0cad468e1c5859521192886510855b148d43960829050a083013409c400da1ca106c00680130f0532062c890408e071384381468380b6017418a419d8d060672541c11f230d29de53b8a850c4a2a0a53bca7f19020cd453b8a4d098e29f424a83551292295c08d8145058617ec7194a778a9629dc8a78a84a0eb0d5c80e82f30c3241d28c2c38105f1460608b84ae94ef2a0c2af8a76a25b1384179911b8c32143284bc12f22590d3617f90db212e0d3283ad11b0c251c0e2b3850c8db71b6c267444b8a4a14647ba4099878e120c02f807f0366198c32d87032076193c2258ae102e2026205cc0e320e9005605f80b9016e005282fc05920bd45de29884208093116c0245167810a0a740665163849a09240ed8586a083138c2c446fb8e361bea260c4e921e51276077849d09811c3e0f2870e837b03640de904100d945862158f92a2b7055c0aa8cb6a2b3178c2ed832ea2ab0b1431c513ba27601ba8a7c35723f945362f685e709660be2878c38321e144d62cc913191de1442879c59521e503e601f80f88f830a1c3e047bd836a1ef246bc58311ad23162cc88c4a223165c88841d18706074204bc0d5012d44562cc8ce4981f0e0460743cb80be0f2a883c07f230143ae03f91848cdf016c33750d38362434a86dc2ff06d5435e21a803d00d942de02a8fd102694286275841e9feb06ec7634fdf870e0bca7abc6030b5e188a7a2c11f20913c1e1c3861a9663015420046658cca2cc2780c62305423afc1bd8ee9821605fa763c497022e12ac7fa8ffe9d7316242bb854888f3020404384789ce317742ef810e9bff13846ff4e018fa222c41a1883c9bff181c1018e5e9b8b03940564d9189ca0fd42854d05845e4252680c5130a1a139420048fb91f625fe4bf88da995b178c2ed832c8a7714ec2f34cab8512183a546c3fd1519326e02a8138990b08bc12e4c659b7a32b48f98c6498b31b0c3c0860c986b0fd424f84b8983f3d14780825b1b2123e647c824897fb021c5fe4c15845e0d8a3c9c0430f25303e16682f497fb0f3c01a487188aa13944384bf987b611425f9d051065d2cce67e8f5b08563d7a591cc5919592c4e3038aa50bcd2bfe1978afd8212179a562c42d08723412558c1250069067e0cf861a955b0b3c1688034951b0e241fa8a8c954b0b5416b8034951b04bc539d1af05f20b3c01a4a71825e0bea52cc4891f49040e08081030bcd25c62ca861a923f0b5c195491b8c223db2483c1cd0fc922ce066809d237921c61e78510902f16547dd4815a1b611da402c02910e113ee4cc862913c109167418c85085e39fa052c1451ce90096012881705a60b0405284fb0bda0e1430d859d102a3b0c4028245120e1dec3138a3111661832483c11123d1205616985df102a2ab446d891f123609143068623096e1dec2cf8751120e0e14552490d89b246ca40bceb9102d22ce2ae855916e1205e05288ed014a205c48686250c4e28c45cc8ba3162a29cc24c88b2921b13642ae855912e22f1c5e68b7121162c6240bceb9014a13ec304890d004a205c05284fb123e2ab446d860d0ef61cf42e583e1097217743a88815070a29641bb86230452167c8834817804a17b41c28817232525c62ae855914f5205e75c80a5102e23b631288ec91b718244b84817804a029430484fb06b212dc25985ed11b63b0c40288170c3e29c246dc0a50c1213ec46d897192e20d241a08aa891b700942f684b3096e13ec0528815102e2ab448f84d9070a18343bd875111b6066c30f837708ea08a454648db870a29641bc4817870a435c1d388da902b205440e833f102d2a8e1a18bb0951b110c2bc483b976e0d0c4f040a589f600942638eb911f6) (q (ReplayFast.packedGroup 6 0x8611a8020811b35ac6e74021819200ac01082070a960882010c021001e152c04c874f0de61a340bc808d0fed05e627080850106083c286861906fa40744584099801e13842a586030a8a026410791fd03cd0266379808d0c522032046c081010a147c8a28c4504aa312a010c00f24de021c0408077010a020c2a5823500421e3c432892111621e0c3e390b310fa1e941c88c9d19ce31346878cf5190608c4117823301aa120c1e381b301ee026432f901b089219dc04681788f8f0214041837b0c3248ca3c1c00f1162219406480850056020c2a58917040e1e0c43e837f06f6178c88d47838f4a0e4428d8cd48043003c11a8021005a00a400c802b0106152c2fe87350f8e48cc30c90751e9e0b743c147c78e6a49bc06485b08f4b02140418ceb121632823c1c5eb019200b400c802b0442081c29a92331fe6179c2cb84b108011d3e27086030a891bce040808504e5003e11a800e8d1b03241d5441d8bbe1a3211ac0c3215506e66b189028287021404183a51971003e0a1800f037249d40fac54b242106e62a59211122d050e0078235019200ac1038087010a06e40fa8ccf19b6050c6708483078e145c14685a9120a1d7481b89130ab6106a0fac0870052021428d890510b607d40a792730f8e051463e8c89191e0a2424183c70ae216a437b913283eb146c47841b98372146c46141b9819200ac10380290372053c63d41b9819200ac103808719b6120c0408c47010632540428ccf00be03dc3108cd519ba32a406b818b0fd9050e667857119c1005625b8404801f145411a854b0c060f2400a874f001e243c49089290ab607d420e8865121e0b7c4588143033a0cdc0dc441d840615142f1832a83eb0f24490890f05be180c28a80c901860cd44588143033a06e410185450bc646ac19941b990fa017c043808100ee02140418865058642cc1c88c4d1a1e32746418ce709060f1c07b823308361bcc31780430082455a0cec0850106400a0a1c8b11252032406182bf1026489c1588cbc801f152c8fe82df0a2a0324061808100520064042808306aa053c0a1837b070a0e0c09982bf03721f3c00787c922da1f4a007c1b90f9e021c041828b001e328c63a81b70339003e0dc87cf0516021c04081b5033a314c67d9085001d06760dc805f00ee120c1e39039206e20e420d414380520d540a78515010e01dc0428083083a08243d2819d192e33b46738143199e32ec0da848303920a3c3c1419d810e020404181f5189a343c64e8c8319aa33041e380f705120734020819c83eb021c041835f192a328c63a8483078e0c2442b88610ab607d23d2c87510f2156c434441d8052053c28a805f010e01dc04181b90f9e211c67a8cfb193231fc14581b506be120c1e390390f4a20fc81b81450839211e41c88cb10d2211c44185c10722344241cc02d0032131c20287b08f9f017c0438077010a020c64b8ced19ce338c24183c7036a0a1481c9037083610b4677474f8a961d3c8fe8357106620e42ad881e8e9f243c490883d1252156c28a88b10f9e0d443a747cf810618b443e805f010e020403b808510ca42cc1c88c4d1a1e32746418ce709060f1c07b823308361bcc317804119811d3e16580c90186152c1018fdf057e0892208c8b103cf18a44944141810a020c1c09116802b152c00a91fd117d005611a88bf0f9e145402f8029010a020c208801506aa0504104814f0c4230c464b8ce319e6079c143874e9863072c6498ccd197a079c146874f8b6e43aa208c141041206e604081b90e9e312a0dcc0d501ae33f20a0c6030281050e04080851892035c67740158f9e0f1c241805f010200a404280830a96005464b8c49037218842a18cf319760824020814f19c631f414381428283152c0a041b9863230c200ac7cf078e120c2a586030a2a00540a0c5450bc60324061808501060d541d58fc9057e088200ac05f01920204014808501060c641d58209029e09cc0a08c99189632f463f804104b203dc0a1879d0fe2051400a41418102050412b825518890506014814f06b61e743fb87f1082206e40a08c768f9f03240438081010a314c6768c510632331c1048041039609641d5827319f60d6c3ce87f70f9e06ec6594c518a9630c63108542917f243c494855b11a1147e6248cbb04b6338a1e4c60309d248e211ac54b117e08d40418ca1010a33ac61880c90186180c1e486211a1a147c494835f0c3221f487e88b1057e204c1588cf892170d7c686451f810632840428ceb004200b400c8d0d1e9e0d7c43e43c9810a33ac0438d1d1a4614fc2b884e9124108d62a585ff0c260214675808106aa08d4104890b19f209cc66282550f3908d628a808519d633642808693207633140428ceb039a020c650808118a2032412c851f046a0d6c1e4490b80520d540a78c87010a33ac040820919f209cc66282550fe2051440048bf9186242c45f854d1195242e2a88555121549d6487854d1251230e48288c324e7156c4894c558b2e3152938c03300620b72285c5970a1544de24c8449226e1d4c2b948ef87ee23bc8884dc18c063702937c085010e41ea8dfc599237d49b6121838303a249ae13d80e7015549a61ba85e6a4cf0e1c13a526587d6172a931c629159149863128ac6a4bf18944cb525d86922b024adc95b12ea047c497525b88ae11ca92cc5e90bda) (ReplayFast.packedGroup 6 0x14f43af8d3e8dd708346a243bf89020a4c81c4049809214542114049850607240f886930dd6108c8439099083e14ac6a08d3d077e01246a248f78432082c2a146718ce21f961068d328ce3086461e851508fe319402f85251a8e0a6c2d886210ade34ec338902b019a34d404181cd0fca34b2338c28f00c634ac0db867118c50f5620f8c751a8a086469b83d51a8201fc6a1847d1a5e037c48288f71a6131d620f83d51a820f3469e802d1a5e01846a1847510c2319423e84330846241428a8c7501d241bc48b902b1a6609fc2938d3498eb350c69b85c1177531960708d2e8833109c20c436b86d634c2631c2171a7131768b4825098b7037c69742b9850e0ae262bcd2f0772037c07b8a34989b121c24286af1a7d312e29e84229893082469c42b98b6e0ae2623d0991a7931161468d47050234dc4f3831c97d300ec698444d842608342968c3d1a6e34c401d844d1a7e10bc37386410d3a34dc15285b10ade08dc69a806501d6459a226c03b0a5a10845f48d3d0ade10d437386410d3a1ba411b8d350c2e350443083c388fa0f0c2264c31841a34da5f4c2a50b61158e10582131a6e158c6a24be1832e19ec36990ed07392f6621b8b53884a0f3469e4ad9835e06c469583211a75279e03e853d1a7e017c2968d45019e031c06189e7187a245c6a18d2f1a6e11fc2e0828104aa24147fd49e78a7a34fc2968d45019e00ec218806f0c82350c4f3847f090234fc29e8d4693cf34bc067807d15b20a2c4f34afd820e2bf256cc0590eea1ce469581ad036234b469d8321225d293e0e5828903e127f6808806e863b350c52780cf01d230f46a18d2f13fa34cc03e80c7186e2d4c69f8ad9040e1dd41458d3b063a0c8c85c4b539a5e03a461e815b035e01f402c8d43019e10bc91286410c8a1ce448589e7851a279a56cc0330849293e23e847f13ff350488e8d3e93fb01f40ad81af05121dd42a3848113cf34ec4f1c6211a8d258e0ad8945829e34aa48bc06101d203320dec2fd06b60e9469d83af073902de03d80b7000234b41cd81bd06b6061c0c1491383620a1439c490f8862106c8398070921701f41459038920b06bc0d68d2b21ca34b247bc4230a2a14c463148f18c4234ea386c2830e191f061dc81c28ebb00ec86c470d842634ca373c0dd00dd0ade12a82b68a4f01f4293469b81c60a44217870c8b4b16dc28c82830eba01f403d800b1a6a34b47e581f106e60a7c129869b049a1b9c2b785a48ebb487469846599a86145414187010cb211fc8438d3e8e03000400590c08d5f421c6a045a780fe11f432c45638d5e1f042de82870a2e11fc2b1875d0b4d158e2de8517085a1d3431385628d5f145c14385bd08fe1abc38085a691a334dc071842f0b7a11fc698803b00de192c38b8490919703ec69f48c3a05a0ecc0d89222917f0da41c58fd891530e2c04e81aa9147269c5138be917c22dec7fa8b5290d321a4451834706862e02451cab906922b6244bcd651ba52226444825904aa3542444cd4b04ae3942441c8831112279c08d89e29113045408b8a4e9107252c495811f128921e66b28de690ef0ebc1d98d651c1521d676f816702be3912434c9ad12c60d144c54867a2a63892430c8611c5e117c6a1486188c2116c6a0485b93fe123242bc3cf0809211e49e8a33023627f241fc4972206133241cc10b0305207e6de8c65236e31740ac8c76903710bc2138d1a901b13748bf47f7825e20323eec7dd0fed20361c48ed28fb3165c3ec47e9892e045c25547dd8fba228c44b888910ce08bc0438081010a020c0488d971ac211240b888768fb30fdc23c47ab8f561e7c3d5834910351eae1a283470f55003e00787d78c4e189445447d3889243a42664783887210dc712400f805a107c007474f84b2095c6fb40778b363eea007c7d30e9e01dc0a0854b001e453c43e400f80ee003c8c788b0801f1f4c064802b040e01dc0a090b3001e0eac3eb918f10ca0e443e887830a3639ec0a288f68faf01dc3e9854b229e245a3e9c0770a9610441ab919a83cf177c2f1853e80ef003c03b88b1001e01dc0f3478f812211a203bc7d703ea01dc3c783851d4d1e3e014814f0102006404181330f1e01a4406815702c238da03bc02903ea053c3eb80c900320eac3f481330fb2021c040807701061f4c6968ddb1baa37646e580d1006e0a2c0d884310906417a3f4c0290102006404187e8901b316c6e547d7810200a400c80830fae1fa60d184c702711f8e24c8c5684cf152c21882668faf1f5c3ecc4c70f6d1e3e3cb878f0f5d1f5e00c80290266021c04080830fae02346c084310f5e10c440f843111060324040802b068606ec6978de701a200dc1aa90d90a2a146c1038de08faf152c3eb87dd24221e5c1a187d905860b8c3608721098e1fa47fc87e28fa702146ba8de31b7e056c3cb47cf9aee063474c47c7a30637323d2cd711d2606346ef478f886202323c1c059010e020403b808501063c7c7558d8f1e66396c7988eff0396034401b80f708620f1c89d402189064662007c00f00421d3e2a59211122e24a42aa88d08a3f0e2c7534233810a020c1698fc8813306346b9400f8042003c2a584e117b10086007854b004202642708feb046303240bcc0c3057d026606180c901320afc0104099801e49bc06480850106152c7f585e30bb616c47e483ab0c45))) (q (q (ReplayFast.packedGroup 6 0x34fa07bc07b021234ac0d980b300b605ac07b81e70cc21b94738802f054a081c17e82d70c4234ec1968d2f074208241d98d3683cf428c1828d3e81ef05ac15382a30636042469581b300f6428c69f805b01660c2c6a381e701ee121c1088c3d0e7234e4698864102be40c2185c621054f0a9c6a2830b18b630c2185c2a71a8a30c40848d2b0a2a34ec1538d450a5a351c185805b214634fc24381b3016601ec3308737074634d4193835b09961ffa193c1091a5601ec02d832687470424695807b00b60d7c193d0d31a5d0c2e0848d2b0602084469c42a79a76428c69f82a7060b11fc6a142a78212428c0b5854b03ce0a9418d85151a5606cc03d8d3f00b602cc33086630dca1be41538d43085a106c1e38d410f7a0e8c69a835b0b061ffa153c1091a5606cc03d90a31a7e02cc1808d39041e416461e41e79ce2079c29f85e1021d08e614c829f1a6e34d462d852683330c24478417b8e021df2084c031021205ec2128d3e82f705ec1858d47054a34cc11c82a11a6a0664835423982f60c2c6a382a51a6601740828d2d054e34ec1508d3506be073414d8d3718b60c9c03d80b300621a4c34a903b207208e4241856f0d3d04260bd830b1a8e0a9469982a11a6a0a6c69b8c5b054e34ec0828d2d0212041c61b85150a660c1469f430b82f60c2c69b8295052e34d469986e30d261d7428a85008ebb1b8c349817b061634dc14b8d33052a34d40e688cb00621092371c1051a5a05ec1858d37053234ec14a8d3506be0a5c69981cd016600c481d82390ade15c434fc4571a8118ce1d98d2e86170414696817b061634cc1518d3b053a34d41af8d3b1a5e0ecc62d869f1a6114ee01e8b528617313462d8327020a34b403d80b30062107c69f852506150c9e0828d2d035a34ba0bdc03102f60ae620f8d3e82f705ec6a380290046033406782b91a66041469680b30a4a121c19344cb8ade16a2193cd2f035a01ec185c77d03330bf40a9417b91e214ec18d81051a5a0e3c15c8d330212041c0178c3702f614542998d3f060a066469a4305836a02cc01881cd06be149c28084830d26350481d84570ade08e20ccc5ab064d05ee29d831b020a34b415c8d330212041c018875d02f6350447b845682f700c429d831b020a34b405981b5057234cc02e810702121d7431986e30cee0e3c076802f186e1e441938d350c3a0d7c3f687bd0bce05ec1cf830b060a1354265875b0cfa0edc0cc479180ba30dc2b7861d0bce16043c848f780ba15bc2c18791920e34d23aecc37084a34fc3ae84831a8118ce0188107021214ec0828d2d036a01ec05982b91a66017418d865f0d2e0e3c0178c370c6634fc2418d410eba14542808d350b060c9a3aec5b10aff15fc30e85e68c6730dc29984248637008c014831a8a77008c014831b1a8e14ec3198031084a34fc0a982b91a6614940828d2d00f602cc0da87908c67121c24289fe8a7714ec30381528a7714546a381051a5a06d41c782b91a66042408380b3005e30dc2f384e9064e34d41cdcc4d0a4d0c9e12891cd04950ae6011802905720c6e06780cc85730ae469f805f020a34b40a983211a7606d418d8d39020e042461b83270bce0bf403d80b30a76351c6a1847f0cc21b941cd83af1a5d0e6e0da80b3005e42241cd8d3506b6160491a453b836a01ec05985379a86121c2b18c3d11a210bc10686330a2e351215cc153020e042461b83270bce00c429b842481ef351c243805f081601ec47b820f042634bc69b8d391a8a06b41dc80df0cc21adc15c40b384fe14ec0598d47005e241407b85ab040d0c8e107820b1a5e34dc6a18d4d0b8210b44d043199a9a083c61e40f785ae0bf40598d470a76241461b80f71a6e0a041428d351a76160419083230632179c6958d39021a34b46978d4d18ad14f65f4901281ef08241058d31187a06f46a140b381ee34fc48280bf016609fc017859f05260a1c69d8d370a7a35041e3875d06420c646958d390416083461e8d4502be145c487475d9a7e081c28a88f7041a34c461e875d1a8914f61438d3701ee14ec482827f005e14f4103820d079114f629d828d1a6a16141438d37052634ec48280b3186e0bf416b832106460c642f38d2b1a720434696820b1a6230f401d815f202503de482853d1a8e0a4c07b8d3a8a7b00c429e40f7805209fc01180cd120a00bc14682871a6a34dc4f382070a62082415e8d3901ee09224f3c905186e0b5c1918203217114f629e84248a77241413f8023005214ec6a3828d050e34d469b826b057a033229dc90504fe008c014802f019a14ec1288d350b62279c698453b805209fc01189050062006c61b8ee118ee16c429ac5350a7531de01880290046006c7708905021a188463ad1cd04d60dfa631d0991a7d2416699828b851e34ec14889e2837b0a9401d8d3918ca08346a2800f087201bc8378641057a1b7c378866b1a5e059c1458d2b035e2f840088905063a34d42bb81bd1f510a2e69c8d2f186e188469d81b1075e187463182fd037a0e842bb828b1a69318e152814f005e041c08491d5040d2f866978d39035e1dbc0a48d3b05fa0eac07bcc0f23fa23ea001c1b70c8a016c632890b1a6a190437880090022000c07b8739051e0a146998d37041630f44828fa9041234e417e8d2f03db191c36886410dbe06dc0ad83af03da2f841a549058a2a) (ReplayFast.packedGroup 6 0x14543228b5301f700f421a86e681ef001469f90991a7a350c0068c3d017a001469f801300de34cc23e84351a820dac88e405d83a600166a1801300de34cc141800d187a316c34d842f08fe351c307851500ba34d404282a1019a018c69581e70632016439c903920be19743208695000a01c40a281ee80bb01bc699800d187a004c34d8d4711e201bc69981cd00fa11fc0068c3d00260a0c62d8059000e03dc81c869503de0c2402e40f7800e06dc02e406f80260aa40068c3d01ee0a946a38d4300de234469f406f9a8603dc1518d3b053a34d413f8013001a30f403791771a7a00f421a810c80df03dc1528d470026350c1518d3b053a34d413f8c5b001a30f46a284391a6201f402c803b04aa072c03786410c921a7435b823715c203ec15a83930b461ce2086cc5b001a30f4108806f1a7234c432483ad04aa0c3207bcd4300ca03dc6a2800f019903de07b8d3f00260aa40068c3d11a211346a340fb85020ada07bc5310845004e6a18d3701f6019c07b80131a8a085c1068d391a6234cc0868641203e293c8158d34821b003461e8c65000e40c40af810c81f734fc0068c3d1a863194217817b1a6a021483780fb1a6505ee0bd8d411a7e350c0098d450fca03dc0068c3d206a41820bdcd3f1a8611fc0068c3d085e319407b808720de34cc07d8cab1a6903ee07b80131a8a003461e902b00c6085c6958d391a620c0c0bd40f78026351407b8d3f0ce2350a07bcd43001a30f40098d451a6200ec07b8d33042e34e428a84211a7a10d43738641203e436c69d829901f504360a88d2a8213258c69740fb80ce0334016842481ef1bac009c00d187a003c009851501f6004c00785190a36351c69f829b21c5004e0068c3d0212018c03280671a5603dc6998d3f086204340f98859061234ec698803b00de190400989e283e704240068c3d00ce34fc21880651a6603dc17e8d3102f707cc01d89fc821b0424086806700ca3142086c00d187a019469980671a7e03dc69d828f060a0a9a084c2951a8e003c2a5800d187a0c2c18e8d330a860a440668109053234ec190810d1a5606dc1848c4d02f50c860068c3d086e311a18ec00f20dd0c2e007800d187a0c2c07dc0fb1a650c2e14a8d47001a30f4148902b1a6a0424280901f0c820c2c69f8487054d0c2e0068c3d17b2003461e853b00dd0a9e218860e852b003c14d80cc83db0a1c81c400d854e003202ed0511a5500360068d3703da35140078917001a34dc1058d3303da3514697827f05360a6414a8d471a7634d428c81b1073501261848944801b350c1ea8d3f001a34cc0cc8d2b03da0c8c6a2400d86160a0c62d81ed1a8a34bc0d780491a7e11fc216800c809334bc0d7828300ba07b46a285c118b60c7419086610d6e1d5c69d85a51a8e0124698432188fa1aba18ec07f0d5d07b669781991a5606bc10c8213043634dc6998d311a72353438683030f1a1a5c3438c5b0f81074e0868d3e837b11fc213906c81f741bc05bcd2f016e059c62440b79a62001c05b8fa91a6a0c744a240b78dd6350c69782091a722b6417e8d3100b2033c003843900e2190432286df01f634ac1908d3b075e02dc1df81bd1a8d03ee0678d43087234c403886410cd634bc1048d3905fa00ec18e90211a6a34b40f681d31a760af48944013a03e1bc407d801322650dae1418c5b0a2a169c32c8d40864f138c28843198c2e01fc6a0430b9a5606660039050821b001c0a84109987a03de06c8d2e8167151c6994007986e00c48518d3f01ee34b4085810d000e121c2418d471a8215fc22b4007854e04246958239000e34cc18582fd033234ec8518d3f0632001c69980f71a5a02cc293912b1a690c6629289e28617066469d830b13c506660848d2b000e34cc02d80b306120c2c6a3819920721a541b5430b800e34cc8518d3f016614943be90a31a7e001c69985250b3e00c403e807f113e34d46a084570b0a2362003c007053a34d403e80b3052e34dc62d81091a56016c1518d3b036e1ce434086610dca40e433680ed1a5e0ecc18586f50ec20c62185c1b7038605141d041e7836e23c2003cd43021234ac003830b1a8e079c18dcc3d02b634ba185c10901ee34b4086810b004600a40178c370a6a081c06686210c0a0cb4104820f01d5001e6a1831b01ee34b4086810b021234ac05980ed005e30dc0038c3d1a5e06bc0f38d470a6a066410382fd0cdd079e85185631a7d001e8518d3f021234ac6a1831b016603b401781e7000e08e60d78d2e83cf428c69f842f006201fc0008d4100da1144325845923fd001e02d866f0cc641dc17e86f9000e081c28a875e833300c403e807f1a6a35042c1845681ef079c11c8d4701ee34cc0848d2b036601ec8518d3f016603b4014829b0636245c61e8d2f1a86056c23f81990cdd079e0848d2b01ee34cc0f383090615079e69b81e7061734ec11c89e283cf316c0848d2b036601ec02d80b303ce19843728633074108e607b8d33021234ac0d990a31a7e02cc2928487064e0e8c69b8c5b06160c2411c8d3a87470c9c07b8d33021234ac14c8d3b06120a9c18543278636042469580f71a66428c69f8487036602cc03d805b0cc2402429291cb1a610c2e8518d3f090e042469581b3016601ec07b8d330a4a1df207bc0f7054f31946a140f781ee351c03d81091a5606cc05990a30a6e)) (q (ReplayFast.packedGroup 6 0x18a452547e587523d5a3e0c30d0a911ef605082728f5705c482486b90d821b4c33f9047076e3ffa3ccc61910291e4662c90488f1b16ac86a4787803248623bac0d70ee91e1650d8ac7022a265a3bec33104e51d7e01481328db706ec51b45218a421d7c1a18986832705c47a28fe503251ad60b884970db647a215ac0df056a1ad40e1477588ba11f43c2476f948a156c52547618c522d823afc52115691d769308ac882cb05944f04757872247a239bcdf322b639322dbc7371dae16dc77c47378b8216d476d470d925a1c34501834913e51c36496834706862872380ce111dba055473746f9a34e12e237ac345068e264a2ecc5df0bb2179462e46ef820e053a375c5e30bbe17948b487ff246a1502373cf471fcd14b6274852c8dc710b440d46df8c32490a35bc567225902e624080b8804b13d401243c388b60f0a20cc47f083102ce1c380b28d5f13a443540d181a247ba34fc59121591a762b590748d370e9c78046978902478a34ac5ff105919c63d58e008cdf3b0c46d433b8676268a336c3cd07ae12e2335d08708ed11b602983cf08da100a331c373018e061447c80ff1151198690a8f728a8f135c2a785468c670cf41c886328cbb166c8e146599d3e0f9463345478a8e3f4a324cef70c223b8a319c2c91fed185e2a388368c1f135427e45d383fe080c2d845a78c0a391c16983a511a51696843904a8b47166c87e4585a01e0f8c38f86fd1f4915fe7158e2118d5158e1d481768a8f3a5c38f453d89ae1544294450387d6125408b85028a770a8c7d483768327047c0c9453787fe101402984768a6314c45638b01067e2aba298c531162a0d1459a4531866e0cec5db452d8b5643542c785950aed149e3028bf2863b12dc18e401580aa005218dc31b1112353a280c24703b9132e02a84b71fa204e225dc2c505cd11367628e5902b6334a151c2a3040d10de0b881bb07223ffc87a91e8882711247d9857287db164c8e143278b220c9a021c04307da1bbc04a43f983ca1cf435d925709fd0f568e28bc107ca2f8a1dfc12d096e3af21d1c1150236284a1d0c569054e0c142a1439b89ae17dc2e9436b8a9e4462183c5f70e4a1d1c18343239a32117468b43219ab23a0218ec0551202101218dc0891112393c12d8e628633022412b8c1e861b431420f430b803a00bc09a430585460eaa15cc02f00663f5c62a8404856f015484f42a78ad2484214ec847053a045c08f896a853b26d408a8ade804301fc0104295845e3eda148c3571fbd0a2e1c38a72851303fc0bf42399b0a117c77740ab80a202aa005c00b097608e42ae8557184508e625d8c2909ea12ec43d42378066092412782a103ed07ce87f850e83df143c28985e30c320be20f6c3eb09f9079e1fc84b883a70e1c85a41cd8b3609cc13e838311ae11da0e5c3cf08ad0666018801f026505ee0bd8117023628020bdca37022a2b8a006c00d1b42362c12a8d9a82cb292c08a8b00829305246e38e7702ca322a0a4c14918de057c70c414982b2055c683410d8bd647ea084c4e909c615b207dc44921de209a07bc2890a4d02fe16281e5249208bc388818d05cd02f62f78f068177166428840b7871243ea05ac59504861632059c13105f101c60dd82b11daa3b6c2b88ecc80df0e1402ec5ed0c3501262cc87028077037c0f64013831e1e1a006c00d1e920964784400d84b6095c781400b88261e6420b8bdc800f014c5fe40058b264352001c46d22d500060cc8d2b0002002c6998003000a34ec1428301189234da002c00b1a660664695800d187a34bc0ad8001000a033c063800700ba34c401d8c4500d634d4320866b00260824106913f17c1000e0058d33000206646958005000634d46228d308007000c69d81991a56003461e8d2f02b600140678007002614f46964003800a350c0cc8d2b001a30f4697815b000202fc05d80cf05262fa46a3806b0c82000c914401386e60612005c28b0003000405e81991a560014067800d187a31346a18d2f1a8e002c0ad8d330c42151c69d400b860a34fc2408c4b1a8d002616691848003004c0cc8d2b0472002c0008049000900060cc8d2b000a033c063800d187a01f403d80b50002002469a8d2d00d60dcc320866b21220522024cd43019e003461e80590e72408c320803d00e234f42178c62801706646958005019e003461e8d3b036e34bc0ad80b3033234ac0068c3d000a002c69b8d2f02b634ec0678d3100761dd403580090c8219ac3b78c488017003461e8be9001606646958d3b036e003461e8059000a033c02480070212408a024cd311a7634bc0068c3d00f634b400081991a5606dc00280cf000e056c1d9904f2062061c32081830dbe0d6c1cf400b8092002c699405d800a0034075400b801a0014075800b000901260cc8d2b1a7606dc00280cf001a30f42a38013833234ac006831a8017003461e8203016d00160028d3f002601bc699800b00ba34ac0db8d3b036634b4041806720f2351c6a185bd228634d41418c5b0092192435b82b71a6101266a180051a7e003461e80fb188d002e6a180f7000a34fc033801300de34cc141800d187a316c003810d1a6a05ec69e803d086a03ec82f86410016407c0f782fd2286012469d417b800a34fc1e68005057104366a180f7000a34fc009806f1a660a0c0068c3d18b6016403e85272072) (ReplayFast.packedGroup 6 0xa322a3c24104ca13a47e785ab11b2080c30183050c4513c65a691ad0d5909965e184f117ba2f5c5e983d50a8e2f1a120c24104ca21648cf858117922efc5e68bcb10821ab43a187211fa62f122c0d19f109e20dc291c3eb051a2d3c5eb84d7092e073c5e3871f0e3217dc3a0863924120b241aec54b24222c62146c497108a0d74314828d16d90d768c7862916da46b4904428d8a9a1bdc31482c5156d09961208831233e0ffc414800b0ada17545e1856f092e0fac7a68ebb1f221114132835f06c23e0c310858f1f2e1354277828d201610947c785230b5247ca132c3eb16a22d342a38b46848308a4120814d06ba17a42fe873522d216b42bd85810492186c2f380bd04ca0e2c160885907fe215442788230dba20dc24b83eb10fe2d3c5b88171076a3aba43fc87f0a9a1bda43fc62916d91bde26b900b0c5217dc5b3435d90620904414835d029b180c0a6435d87fe002c2b685d51786125c1f58f831d7613c41ae45a98dee16a21aecb4f17ba2f5c1ae85f124a913c6312862916e50906114838f048213c42f485fd23ee165405e878d0dba21665dd862916c51b7636e8855979a18a45b446dd909e1b7441bcbc10c522d9236ec4970dba18a45a78bd715a22f1c2fb84d7058a20da36ecb37156e2db436e8b66909f2f4c41ac62916d513c6120884f053e092427886210b0e185441a484f906216543c6882907fe2f0c2b6800b0baa0fac75d817110972d3c422c629166d090614f82410c2a165441ac61f241d20c65de8625177520a65e68625179d17565ea862517a5090614f82410c42458a120c2410baa17a430d88bf104728443148a228bab208c2ea86210b0d208e120861b117e1fb43138a10903b46a419347f9978e29ec5e98bbb163230cc8b789b68f9707943fc413385b60b340994539802e14e2260c5ab09811f161d387bf8b5a188a0f9c01703e51ee62cb847a86e70dcc0c047b3802e04ac55847ad95fa41423d3c4e90b2a163c2bb895c86470c8c627461788563cda1f3c4dd07cd059e64681671c9913de0af815d196d100e03082f8816f04bc03080b684c710ac77840c5892a4592033c3e909ae185a031c09104c5015e0a282c31c65009e2f580238b22186a00bc0c5004e0cd402b801706ae008a030c5e50971005e0308027066a015c46080c5002e008e31388cc802f009c19a881d0f5a015c0628023002e184490884c7108a22dc09c82c30806046c35c86c500c6051445d40638bf2019c03191e706290186013833500ae01843d387ad09ee48441ab8845103a0b0c26388b7187622ea3d3c56911991e8638f854d09ae3a5a201c11b1041009e0628627004e2492032c12f071212e42f282f480c3189c0624027818a009c8ef860100c601948f6832f0582018431488c680c3152c02b84c70ad615a403087c5068620d2030c05708060d0c3df87b900c21eca201c8291062208c030c4950bee135c1f4900a804f47f42b5856908061e9c42288590f42131c4278415108a2154033806300c2009c00b840510960fa468a815f1cfd1e9e20180c5067a1f2c31480c488070314314904c818b229457080c5243e008c00b84c70f4e04e472040cb82ba32ba062d21f019603140328061043a0afc43d8af7115a1a7406280cb057e1e9c201859b16a5100e44c887f241a2294033806300c2009c00b888508060f94244919704892d4e06280cb057e0e1c02e923095ef189445241ed89ae07b2570c62511592b6627485ab11b11ab626b854d09f902fe39d87450da61ab436180be956b179c1ba920e891f123c69491611f351b8e2c3858d0542483a2ecc29f0bb1123e24786e31a411f1e0d5861908f51e963d287c6949f293c0c6818b1be1293e00081891b0528d65b0855b16a11e963d2818f03123572060c4810181280e048800090f309546c348778b2e48ca3e7cd7b0f9e21dc43c49ff93fe2dc43128b7293ff189c4fec62917b927ce6da8f9908be3e324f3cbab0c5230a24f1c3b902ba28d24d1c44918e508e611c8ef492d33eb425c49639c9a39f41d98e6c928b12645c2492d806205fa487cb35176e0e445b049078c4e18945bf43219ab20c846ab84611d19241624085bd092123de77d8ef30a4a3b2a478c4b51f89236e26e85a10fa5234e2b5921091a318641d28e3d23c2188a3fdc4e3017505260a48bab13aa0d0c57b41b78ff606cc0d781b71d391fee3fd81ad036a390a3fdce3b1c6d1f3e43b838f075a1f3c3fd46a38aee40141954085810a1a8a2b8cf971e9a15c47c8489f8dea227a225cf7d08963cb2465c17b1282047c4b7489f9c0a38242de8e068e9f02446ad46f58e9e00020a4c6f524ba25a206dd11302a6386473b80ef05be3b8c0aa81af01b6227c6d340db85f60e1c7718889181e0b7c31b8d071e1e0bdc88982cf0292031c073824907563d4c7a58f670766036a0a4c2fb070e0bdc16885e30bca3b8c44486371a0e036430c8e191cee055405480af03ce014c7b68511029206240bf8eb682933864683803911120b7c49d814907d224da44fc03f031e034c735812091130e2417d4317807203640b0806a8293341c70c8e77029203bc18b487b870e0bea140c07d050240e2435c5e5016d07b61f58bd103d9211e23b81c508e520de08f849507d645d2416c49902e2104a40dcfd30df610ea3ffc55109ae3a7a3f6c38b143a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cde2f58dee962718244ff4afd9aa61002570c55d0abe233a4b0c3e317d908164b08aad040a2b8257bc38b02192b8630486270c4a40344ff4ab18c4e2cfa556c609099124563128914954b2d9c2af8b98951b114483d4a7b820604d253cc4e123b60f3472f4a738c0a0ccc0ff887e8a170fdc2854829801e152c28781ef09cf13942738762840b1384303800f0a963fcc1fe83f5040a20a2145c76305152996218842d18dd288e25885e694233f84081434586920d144b549b7a2c6162a4d1c2410bcd20a62f68241105123fe1d480cc8ec704c447f46c185a61d8c3608c748a87150c85085409337439434749698c4e2eba4b0c8d10aba05a24aec0ff030524963138ac684ef09dc4cb8347158d09de1a48276922b189c50d4885910a412247fc129006923ce16983a506664394828837f005e473a468c625119f189c5d448cd85a60e1472383a5118f439419948c18b5e033245fc0ff026922ee0aa8dc4916f1b1419d45a98b524352450c2c9045e2282459d169049d22b646783328df33ebc0bf82890df122960b8849911312286224849902e2245426948999f6645e225dc1e5097522160b891c890ff16c431148598b2601720fbc5ab03ed213e08781e70069212e15d82bd019907de0fb841f07910216042862280af17ec19c805686470c84191815f078b212c1e2845d08b6368a1e2cf6b08c23692191c323078a116c2308c529097369c7bc845f1ed905a64ff84c702d1087e11190a7043d2116111821f009e429a420c5451cbe20de938830c8f8317842f287c084e301d41388220906b1bdc61f483181ce02ba00bc01712d1021600b8084877f005c1df428b802e0a2a15cc017057109be00b826e800f005c0034829802e2c4a411c01721fd1fe600b8fd48f4f005c5fe4789802e2ab23b8c01715191d5e00b8a728e47005c55246b1802e22ca339c0171dc1173e00b8f4e85cf005c8a14291802e41e2066c017019900d600b80348483005c7d641938ea21d220b4c83702d22dc45b589ff03260a4455b86b105222adc508811f16d617a40c989890482168c5b38a6523ae079438f87230e821b0c17482e7066a173c86791fc84830a4409b8989156e284408f8b6b03260ffc5b183eb04821c7c3a086ad16da19cc5b784c10b56299471485b3242d1ac64c48b67070a42348eb87230d861ac48d1877114ca433458246b18bd20fb45b18b6f0ce70a345b44291a212064a120d181142105a612089ff0bd2064c3148bd3144605a4568811f0522168c53d8bc703ca26848eb83430d610a461208629032627fc0b48bd307fe0f545118ad1023e268409b81bb1bd505a65118bd30bfa17a41c089a10376045c148861b0b262f1c5ed911f09b21c7c39187550ce6234458c833d02d10a464d08a2317a62eec5e381bb059a140c1488a7a8def047c08b89608483064c1c289ff0bd2423412083ed07fe18a41ea875715a21bdc8d187710ff11bde2f483ed0dee2eea3abc5e907da2f1c1c2908d13421d5c2ce87711632054c47947578bd20fb43ab8bba8ee30e9471e857b0e691d6e1f5899a8eaf468c37bcbdb051a2f3236ece470d83439419646b59d1e184473a46958b3602f22ebc53921e50fb62d183ed0049175638c82c90c7116a684385488b03136439082c90bf61dc2296c4d70bee2282291cc6d1fb913c61a08fdc86cb094491a829f0c450d8e2748eb886a70e3c0a641f582e21fa488591e8832720dc4ff81f510960d4c0c9836316e22b444d082c514f10d8e41a862914ca2adc0f28989058a046c17386c10e42475c5b3419390aa17a403b835306c62dc45688a23032626821b1c353092e0d8c0b88629156e26245b3852323ad0d8e2f480770c5228420c9c3430376064a1a9c4f110aa125c427836316e229ec1a98b1907220d945ed8593245e1ad45114365859213641178fab0dae1d6c2fd8bc686a726841a98ff514450d8e24b852d0c5229941b18a1102e216045b78365071e1cd42d58b6716da17ec7f6436582e20b241b286d70e3a1fa44c445818592136411783670dae1d6c2fd8b6686c70b24917859316ce2dbc2fd84d9045e1d6c36b875306c6419c2ba452d892e18a4582898906a628440b887e90a4740cc38c435386a60b2c86144f18bd2124e1c38fc088131744254436189b2112424b83eb134626dc8ca871f06c223fa1aec449081107d642c8855109e07d441b828d88920fac24b81cf0f121c620fac1f517b618a45b7426582e605d480d41f590b207d45b2858103eb07d41328493109e0fac1468bcd17961ab43a18721136e2f12146c84f07d613c40fa8265092605ac1468bd716e2073c38f87190e821b4c904875706b90a3642783eb03ea0994249828c89e307d4132849309e22d0a249c5fd0bd213a4207913d0bcd09960fa82650b5613a4301840f030a44f401885e708a218542c341f583ea175c2ee85e10bca27fc5fc84930b561e3429687a7218a1a52249c859106e27fc0fa8493109e0fac2d485231796329435645a9909e27fc2918bcc8b1f00bc86e44f1969613c45a2454787921abc7e7852c89e30fac5a484f1169d09063148bd283eb09047e785470bd217f422883dd0bce0b042c781f510b1163e2d583a10e6907d60fa88368b0318a45e041f590aa125c42783eb0b022f5c26b9195039e17e438f8b190e8207d4904458187d6) (q (ReplayFast.packedGroup 6 0x34342138d10958b2d4466946d1860609161228ac50da10d2e58d834a909327842ad89d481972354065815d0da32124643406b8c2e2c6c035434fa10e099a035c34f0da2191c1a5806b21522d325b5cb6b0a32146c7bb4b6b9e4e145c7974b699d223a142308d5a96a70c9c3d3907a96a33c9c2178f2a969f421c29586aa969b00f41818d54968b0a841244a7b80aa29ea367c055080913de18186ce869741941a586d10c8e42a46ca84351b31059e27b81668c2f185c5a24b4b8062007c09a452f8a5e0c32367c34b20ca1b3c63e905d192d2d261338168968f3314664842719852d1666e8cd7084e336230bc617086a10bc79a46178c2e3cf2247ccf7084e33e2133c267091d2c6e0af8ac50489032e065824480d70d3c368864700d642a406e8db5085636c2562c43508563a224c0cac5130119863308b1b1d42341a17ac4b707e20bd2359c1c90d6649424fac59700b926066848f7b085e3dd21efc5e307bd19660a28b2e852b122432c419393ea25444e7898103260a525a1c3e917a246d258dcf69084e340a37dc4890df5005602a8015006204d2589c42307bd16162448584954b15340f646fb87c6045c22086fb095d2a3e2ff83571ca5284639e87510b9640fc54749f593a60f9c4e749a5854a188a4d1c3f91fb925165c68b7116fe401c5d143978bbe48d42ec8622862718648984147872e051c189469390c61a4a492c4d9201508fe16c823f06fb0a241be46eb8b3202f217ac6eb05e9244e22b8474920b18945cc48f1932618a44e948cf8c4e497a291cb8d0a462dfa443c3f50f110e8e44383a31319232e096812710451f664779111025a049c3ec8822906b189c3128b148ef3284409a46f796ea11245c246a5919605ec4dc451394d22e345c482951671131659c822f14d10cfe37b883513e90a5e14b8206808b189419f86250c4e2c5400780450be218343bc87250c4a189c30489ff175e265c5cc8145082a1312273d1110fb2139c477428b8d4a16646c891150a260ff414546eb8bca251211dc0290475038e0718904857300ac15c40b78dd602da377c33923110f461e888f08bb30dbc2ec431f863e1bba461c49f24050efe25983be8d670a0c359402180be00821e5c04107950c662b2923285530aa418c42b9803a0ae206fc0df1225222e06f88c28d07165493643e78bee0f9a022c6270c4a2c540bc866f001e189c767860d0ef61aec3bc86250a2a2b1c1618c4305c623b44538b99008a265a0f8c6270c4a2ea41fc8890808b011436282c30d0607c243bc62512491f067b78f75084e3dea3b8c5671fe51bae3fb87708c17159c43b45dd8bba1f021a0c3df0bba1512137c3e907ca09bc58d417982f20d02137c9a5028a2f7a0bcc1790dd600240a081310bde0b341c391af04de182c30185e6900317941768aa4868305e402483408dd705e402481d30c4a0cfc58946b7a04a101e02a840689e30fa41f289a48683074c0b4800f0c4a13c2126c603134505e61a085672466186485a84e10a1e17bc304824d0d6e3f1c17d82cf05a21bac02a8845040205e4264462f8c4a0cfa0bcd2330b2e186400783f50c5e05e401a424d8c060d042b392330b2e138428785ef049a0b3400487f18bce409425a8b30849b180c1a085672466186485a859709c2143c0078609049a29e40fe8209099218be8d783f507fa053c01a80810d1a1fdc00687dd0fe21e7431788008be7179417b434186820b2c30383510693080c197905101fa444a19fc349067e222a1a0c62516860d042f98025119d17ce3128b430c4e1a6458a899717321e2c50d43418be6003c46786990c4e2c545d9899717322cfc1a084d9092a0b2491b4b438c4a2d0c3138b15132e0d047e38b12968718943018335162605041c082cd001246bc0988b2584de4532589c5f3001e189c5d48b1517662cfc5cc8ba309b20b2465f49a384de268a278ca310d32189c5d48b15132e46c42784a71871229c21a4cb15069225f2570c5e5154b480c4a249638fee21041f88064928b0b3c3b181e70f110936135824f049a13b42d747f9828a35f47fb4693928a2e0a317c14512c5137e51b911f1479126e0fe87f883e3044c0f84315870a06aa147c3a71ead07c636281451fee0c540e4828f03e21a4c31784df093618e22d7c6030b5d1db636384990ed925a65d4854f175d1fe611f81dc8c17182c12045af8b5e15022f9c5f30bea2c9a305c23f12d108ee1c1803100361fe411d80cc813335e46af80991d2917c62f8860a92d307f48e848418712430c17d812b0f11182e2f985f51649155e0488b428a63047c612400f9626155c2af89691626003c0248ae0801f003c2af8aad040a18242a58ae109c2142c42085310c4e182c5d98b7f132e2e643018aa5028a114c5d183590892054c73a4aa5870a0b348a648418a962ab4570850b001e1384102855f0c1214c4313860b17662dfc4cb8b990c0605145d18453089221041668381229921061ac87851cea405c70b45318c4e2c52007caad0abe15742f682050c12152c46784e1001e14c41ac862711222c545d98b3f132e180c1178841154a09ac0a281531cc9003e270800f0a9620a491983fd07ea18643ab87890ec607f40ee87671f712a963138aa48a17138428547b187ea0b3c3b1426784ce1ec468a84331a3d2b165628d0708623dca5a1c1170001) (ReplayFast.packedGroup 6 0x2e940488afe898316ac923823d09820eac84045478a8e13a430185ab042216a24a2c6270a7d1f763128a1b22161df20bcc17903a6011405ec59501791f5e2f7861a8efb189c4a244b591d211ca0bcc1790c1212d4273c4e7099112d60bc877d06a212d485a91130c322b4c2888aad09ca1f5c3b144b58efa0b2c0bc85ef0c0a40941a8911300aa2c4c7e390c3080217bc02a8129096a179c3ee8822962705e43be835122260b2c86185ef064e138c58984e70c0a29ea589c5ef05960d44889832709c618143f84aff82e2359a51dc68b0a962c4a3bec1790efa139c556477d82f201142c885ef0efa0e0430d47a787ea1d8a3bec179008a0c9c3be80b71fae3f4446c812b0f4d23661c48a3b05f11df60bc80450d16236410883350a960c9c93786090992221c1fe8aff0efa08a4589c6350ef61b5450dc6250c4e20d42a98ba314360b247f74aff82f201149378609064e164427184c907ea221c2f784a111fa179a558c145173125a637a8df48cd3409433448d982f20114193926f11b2221c25b82f691fb1874228858691b305e402283271fae3f4446c82f700aa1e9e5a987a7049216b435548d9808a05e419384e30b2217bc45cc5e50bbe19e437147dd8c4e1f723cbcbbd0f2d1fa630285271fc22bfa34cc4f3117115061f183e9144d0cae30283a903fe0caa0fec539006a30bc2c3858d0b5a09220bcc541059607f40bc83498c0e0d22113cbe117be089a0bcc1fd1f8e05e21f8d113026242d430282cb0bde0fc43b181fb0ada087a1f8c3f1185e43820bcc5410c0a07f40bc9097040a0b2c30485ef0c4a189c2a9890516e22e8c5d78a1b082a06042b690b902e23b02317c6050a72179c91e81fb048105e62a082cb03fa430c2a082cb03fa17bc302862f040631040bc84e90f5918be2a082050c4a189c46886991746265c50d8baf0fd21c7c3a088fd2411144e2898b8a8a8315040fe8fc68be312dc58945418c5e15022a9c625156114fe4b485590aa62e9a24fd1f70c4507f61a8853f008a23640fe85f111a107f61668381028217bc30184e903fa127c2f345f18be20cd4313862516fe2ebc4b48b698c6a1dec39e87ff02d123661a883350a83234402285410a93180c2d584e921020eac182829f0a923f348cf45f186a217c402285ef0da30e0483f45f186a2011419a800511a2150631385410c4a2cfa2a0c5f10c4a2c545d18baf12d22e64164849909ae48da002c5930c0616ac002908706c514fe1a880450a7e234419a8541008a189451886270a46152c2a389688a830cd431280450ade1a6431386d10a96153c4b491b90c061502368c6350ef646c40b4453f801223445eb85ef070241fc19a8b69028204ac0928539059a17bc30185ab0da2431446c82110a7d2f5e00488d10bde2d2c19a82cd17ae17bc1c0907f16d3189c5b44bd78c0613a445c4b698c4a28c44b4852291ab482c63841db86fa076c396c2891a49098e46a872d086a098a3d9cfb718111df627181dd16a515de10a877c8a8313a48a085770a811b460a087b303fb13a40fe450196d21b445a841fd83fa14020facb6114962cd44f08c0b03ea30825eac9d51802306c5ae8a451fea2eaa5a8cbd513c110ae7408e870856322239bc73716a231c251dc38917ad27460a087630011267e51d84151481215e42b84768eb726743ad899e8e031c044e8816302ba370a4e8cde902b2390a00ac4c70029064e0c989d097d7172c90489d697d3291c5218a37242628f2443c3fd110d018603082f697c7159c3454be18c6e11ea5efcd9f08f508e611c83209317264c4c6899713162a944ca4bdd962e266453a831b17352f5e1688b1b830a0692424c297043e2a2458d477587aa1dd227fc629131913ae26b8529207a13fa1efc5e507bd113e22788491efe10cc7c2444f9f0e2f5c7c4423789de08dc227434189d60d02368c4891f25185e33086d10c2d2f6e6898f89085e3e1a13ad26b04e90a5e113829704452f662c9847a897b12f425789b897af109c7c14849885a10a47c0455f8abe21225eacb35028a305a11cc15d0471064e4df819313a5157e2af855d13a52d565aa8a2a97a7114c5894b5596aa2c7c5f5843717012f3e31489989513031c10349878bde2c6c03a80e9018e2a224a1c2cd0f1208dc5e748a593be250c4e289cd130e27544d688a512b12f4604881711a91140e553850313c12f3e2f1844f0f112f3660589e1149630847638b608a072fd46058a4b1852140c60b444f889e42ba5e5c3eb18152d3660e8ff91809059e0b38d091dca056c73c4b1b9f86013417d4a8984e609f42ca8c5c95033b2c0aa8e0292c3109c7cb48b59d0a109c74547af810e02043d78323116901ae3308617169a01ac1a68b468eeb25845ff41ed953e2a240f68a8089ef0f941f48a7c86073cdc74183031235032e3308b1b0195010602087748697185c330824506060d2c27b4bc993a60fa44dc4bc59dee10bc77947378e6e05840ad8dc8969b2f145a6842b086a3e125e2cf811a1610bc7bf4bbd811a32442158d6900022ef40c58dd697874814712842b1c552efe21a842f1eb1219e9008c6e90c321844338e22977b37ac2158dec9777332c67f825519e12ece239911d04cd2dce018840485eb3bbc68d815b1d0901963fb82f500c92d468ad8c8c8637051418d449f8bca127c3b182f8969b))) (q (q (ReplayFast.packedGroup 6 0x1dd405e42118a96084414582bf043e0f9424484d7017a0c0c50442118e021f3c108848901b60eb417a83af1bc90bd60b181591c9508465028391141d077626381dc8417207c5de8617125d07760ee817900d60b2c0888865059e1e9c1778131015e07ce16582cf0ada21220eec06b0bc6177c2f280af10f617bc17d86190dc619e4030406b815e17bc108811104162d2c7e28bb9080e01ac30285e709aa07cc8fe84230a9605a4829832f04260774065898a843f087c5be8b7700ce2dd210fc29507ca21d20f9c0af1fbe05e40f9406b8bde082c1088b4b1f8a05e40578fdf022240a41858bb9202e2a5c2fe85e709aa081c3df816923fa152c211840705be0bcc30c84510b16188410f806b131601a410c82bf06420bd45588b1485eb0a5414542bf94ce2ddc18d8b0685172e1c45186fb142d087e2a581dd8c5207741ea84fd0e8619fc39084af09be12f45ab8bfb03763ffa0eec1dd1485082e10880af02f217bc0948131041618bc26384108417131c0bc8211022221940578fdf0fae0a2c81480af05e604a40988539015e15b415f8297043e002c1058fa900190afe30c803309de3ea410f428b842212dc1934211815e0bda0eecb5b17fe30647fa89d282b708440ee899880e3030c06482bf00e102f66b4922b000102be05780bd025e056a13ac12f099109a61178449122108fe5cd911f171d04268f291f0817b002446c80af86ae132413a8351017a155c80b82ed015e0e1c084835702f217bc05981290c360bd40a0823f06fa14ec4e8824104d20884005816902fe01a41bc862108a6108c2f884d5051627844d6829513a90a2e25b800b04da0a2c1878b8114562fc40dd88f6861f0f942be832085170a2c8d98e8485eb0d442ab817906ae044414f8bcf06a209d40b480af06ae002c084855702f204442f783870c36405c5aa843707ca0a2c2bb84b705e90a2e13684b70a0109d61a88179015e0d5c05e8557202e0bb4088838702120cd42cc91151fd60a2c7de88710bb60f8402a8503117e09d41bc8229071e13ec1878bf5176e2d445258c21185a06ec2248e48861f196436387270d1a18a458b8bb1173617e43fc81450a360c3a346c629162e2e045cd8ba5176a05142248e8e8cb31c6c3a88b4d095e1eca2abc0af00120d441c382f902120b3c2ef80bd0a070d942bb820704420a8e15d8312840f081c15189a4817b02f405742b194ea287458b8b8117362d045d288a1176907ce27d81f312062eda057c0af02b5084631481f483e718a452581bb0a0507be524854d1489077653a8a1d1702155c5c740af8bde07741788211232607740988129021202bc0a081f2815f05e41ab821103ba0d4480b8109015e07bc41485091c3e2f3c31482b083df07bc5fa8b51154e1d3c52541ef92ba07ba0f9c4b703e515f632c8c10842317bc1a881dd05e2186c084868b026204a417680af06ae05e4108814106fa14e4123857d0ec609042f842118222257414f81ef042210dc2a68629176110de5228bab165e306c21b8b5c8a1330b45fa8b35182e2a9c5258c2111422d82215c5a11059084692689da83bb07741ab800b02f20d5c27d8351021202bc1ab817904222fd45db8aa7149606ec0488d8484230d4408480af04221424166842a8a1305e41ab82f9107207ba057c8310c6e02bc0588221018e0074103442b85f208460bc835702120e040c081ef8c5229d450e8b81174a2d040b880911add077608483510d1607bc00482110bbe07744434211821207bc1fe83f500121a2c1a882f90c32339428685e10bb6054c0c0810f006a0776064868d10fd042608483570dd615b20c1c8070d8d0426084815b86ae1322084c1dd02120bc42f7919302f20d5c0ee84fb05e217bc30d850906a204240ee82f1025e0bb42f7817906ae085c108821b0222405c094902902b61cb4019842508aa0ac44fe862903050ac653a8a1d162e2ed45c08b9b174a02440a284491aad060e6168bf518422d44224842a82b7060c8c9829f179e186c284842313fe1f5c14f8aa5200a286c158824504c62ccc0ad848e88071d9c802862283bb07741c382f9059e0024084821706ae0e5c93385990ad907761ab81dd16e21322189c3ab10fd01c606487ef0fa222c44098921125216c403841dd83ba04241ab84c90bde186c2ce850908050776004810906a20d5c0bc82eb042213242b683130a0e30d41fe81dd0302054c250810e83bb46a40a7818317ae077401a868d15a52f5e0c1814f235240145694bd182222a5e54b829e821317bc084838712e11e9e19387a7216d2ee659883268f7f09247ec87be96e302dc2b6429f94962d844f0829f176d07d648781f4893f15ec24f4affa3ee235c3114aa58c522f7254bc62912072eac5d88b81154a2e3a432c7ef0fa221f443288b1086e240a084c357021216442b647d794ea298c4ac8a5f13de10dc54b429f966a10dc61041098fae0a7c1c083570c32007c00e8aff0212188c2288fd90b1504260848b1295ff007c57f4b13803e00742d6824909df11442c6429f96260e0430c835116e2188c1d5829f0b12162c277845096e30d440a983510b5a0e041c48181016208441ab817907562b4a589c2f10c320d5c7df84c9186a2bfe2ed88fc9437286c5c04ad395a62a9c3148a7495a72ee450d8629149630845a88bd116c1286e50e8b171682) (ReplayFast.packedGroup 6 0x287458b8b9b176a17ec05991a080d71a542f782eb20fe0bb40bc88010fde204c43e8dd112410196264835100a20b3c0bc801500ca0184035839705a2053c17685e5097205a41f08787109609cc86f80c7075642042cf8099015e156c3b7855f176e243c06d40af815e18a4525890f13c2036e5a881bb1c8502be5c08ba506ba2ed204ccbef185230446138c1b091203ea035c5950a8d019600a835102f201245f1809880a305e4032801506a21a54002805100d620240fa8bd5193e18a458b8b9b168202bc5da8581047d02ce26c919080d700541a8860302f201ac08882f1025204c44328b2480d7019403580150d2a001417c88c30137115c870406b86a2005430181810d2a00140a985ef204a12dc0e584b105f2370430c884f010211da032c4c9002a0d440bc8061070e180c8d780b308222c92030c5490131014600a86030bde1c0c27087710c32179c1e882f8802b01841ab8fc700d600541c4806106ae108c032922f00a204940c2908f034e2104238846f07be430a028c061002a0e241ab82fa802b01841ab8015098e026c06d9112802b018404d80ed0bfa1a7403585ef025600543bc8b4b00a2244a095c09b01da01841ab806b0d2a17f434e82f705f60b3c0958799040e007c03a80a9025f039c10e412b8c32115c29b90e081db131c030409b80c21a740b4842306ae04ac165832b0c02074c17e806b0b2617bc263918d019a033c88982b70616414c5f08bdf08f60914330812f0136098c0fe80ed13c504be5998bbf091d04ae035869500d617bc83f806b00c20d5c34e8169084617f42c985ef025617942f182ef0dc6021c57f8ae1128620e48a085ad0c42054c8fe854b019a026c039881f025e264c4c6899500ce263a097c12f1af618a44a0412f87620edc591412b80c217f4035859306ae1a742f784c702560adc18581b908f504ae030835705ed018603585ef03b601dc03081db025605e4097802513cd076e03081db0bde0e047e0806a83b71324097806100120b341c081db03ce187c8a641e7851218b2097c5ef00d61b44030c4c900d601841c4812f0fee21ac46181e70ead077621b89d480c301ac2f7849300c1064e3b08b4082cf1054760406182ce0184165806b02f217bc88990b50c3204ac0f68b4b0c0a3f142f384d503262edc52589e103762f320c9cbd5022207740c984fd07c211cc2218629171e20fc5d241ed82f201840b3806b08220fc20c9c7430e4218a40c941dd97aa07bc2a68b5f1762301460e8ff513b5064e057823e80c305e40958061032506e631b8d9f00a2087454480a880c304ac0b38061026206e40f982f2837315b40358619096e089a0c9c1f517aa18a458b8bb116822e3c43180af047e17e426b85d482cf05e41a8812b02d2059c5d58999162e2ec45cd8b41174a17e426b8145082a0b2486341678c5230ac60b8b6113c230a459a8c2109ae18cc2fd82c90ed904ae273806a815f28744cc8117171d01ae0578fc7032601ac1c480af0256074c7ef85e50bbe0b3c4c3820705460872095c06b071242d4057806b071217bc17d82f3025604942ef82cf040e06140b3861a832701ac1c490b500d602bc2f783890c361654444812502560bcc2ef82cf030a081c0b3c1a70096449c10e406b815e3f1c0354135882a13aa06dc6010d3a0b2c2f7830b03b901c65e58bf480d701ac05785ef00e2059c09a85fd01b60b2c3f481fb03ba0bda06dc1350bfa0604057807102d2059c1ff806b084617bc16f815301b60c2c3bc820706ca014402686610196098c1dd834a81b702bc09a91fd0a9621ec038816900d6036c0c9816709e22fac3a186ff0bfa054c0c083ff08460bdc16082cf040e06e40348075088202f410f8489126906e610e88310415036e03581350bfa02bc43d840302a60604038816902ce0ffc8fe854b0846114c0658dbd00ea084c10c82f70582087c10886210372036c3148489057d06e6430889f114607b45a18a7c81b70bd406d413582ce01c403580af0bde04d416586050fd207ec0dc81dd96961a620dcc135015e444a09ac17902ce01c45e8817902ce01ac057887b026a07d20b3c0af098e01c40b383871fbe21ec09881f282cf01ac03880af098e05e42f7859d114a06e430d8129026240a4177841103ba18143f486a303f6414c85c8035185e40940b4800b0ada059c7e180e90f82003411c8a8483bb131c04c41b9815e444c0bc806b013104d631482b080c30bdc03085df059e081c2b6884480e301c434e84c881330ac4314850880e31bac0578071216a0b2c88986050c3204a4293813102521a740bc85ef096612dc2f38fbd104608343f7887d102606e447040718d3a01ac057817900e20444094813110ca208c04c85e50f622f4c3c4409982f21a740888865026204a441182f30c3212dc28840718d3a02bc0bc85ef05ee30d403085e50bbe115444388b300e101ae0358099015e0b2c16782d103ba04d402682970a962d2c5dc85ef0bc6177c53d814f084605a41038617019625d44bb897b00ce25e20adca8d079e41ea04cc06b059e0b2c2ef8207015e21ec3df883903ba0b440a785e3058217940bc85ef05be0bec30c86e3117216240438fcf064e16b458980b102b647f42a581690c42082c48b8069043e084414588970f4a02643e7834d1af50a2e49d893d126a135c14a421f97d2)) (q (ReplayFast.packedGroup 6 0x7ce101860501662b642d58595210e17740f942a387d208da150ca7518f229520d0c5211681005e0d08016853f2bac4e2834317350a5e4ed8bb106862bea131c28904c6153455189da852b2bc44e6834317490a2e40789df06862ed20f5c9bb171e0d0c57240fd85ae03f40f5428990762c0205fc1e5017d09d63148c2a84cb064c31482c514ea2ec45cd81e50a59098e580854d15f5093e1628924846f10542fb8e9a82570b4c0fd83831d7e04aa105cf111e2610bc5a341fb85a60e9487841eb840631020dcc605074a1b0206dc60505a60e141d286dc81a70fa41f28b74814f0064016840508f100be01782d503f62fca037c00f00de01142c99241001e01bc00480a7071647ac0d380ff19364882037c045001e164c556806f001e011430484f502d2157400284f5099215b400483591dca12942c9818700de08dc21280db1b52034c0dc81a31c36457489788bb1cf106e618e87c081b708dc004835900ea15b42128980801f00243378009008a13d406d85590a9e189c43b8baf0982003c0f2889081b720d443b82c300ca01142c9856f04162454312862701b617b442c90fd112207941b58baf237249141b4908081b7189c31281b9171902fe05f8ea4801f003c2a58b150a7e310c357814d0d7207ac1c788b680cb008c03288d0816f026447f817680cb07b403240b587d612b2059c6050b56080c05940658012036c12780b500ca18141d2817705a6008c37c8cb918ea0a8447940b58c4a189c0328205016a224456383f9016d093e03286250c4e0814518852281b70194102820a80cb0024304897f01b600240228627106a189456385f5029a0e3c5cc8ba3093201942a586af079207ac205833b0d9612fa032c6250c4e002456388350bea01944d1889080cb011405a806481b7241c0118945049e189c06d424f80462da2126c4f10eb5077627a81dc847b13b411e424980f6099211fc5ed049908f616c849a8473181446640678ab6019a111c66306e507f6104833283e71e348cf8615093d02d6341801b003e02d42f1817f221902d622880b483bb0f940b440eda4e230ba011c02301da181c2b3820314f21dc20eac3851afd05061c28e3c821f159c0ea82031cd2088c07490b081db07b401181dd021e2ab40048af70bd607f430281410c6a1dec36a81f301da21fc1c7862511da189c2a988911a0a2b1a076c5eb0192031c0ed80ed08a6108c2f282d505ae0efc25c41f3828218d43bf86fd0ef6043c2f5802303fa00241f0862511da189c5188553120a2e8c0f98baf058a1264891422785a6231c1bc410f83ba008c2f5859124de0c9c27186050c360e141c581f5021d07ce55e81f3156d077600481e703b9087e1a28ac3068e2652108c6050bd60c9c27183fd07ea1c8c31784a10bcd07760ee8023001205042f581fd041718943138a310aa62b1c3c2879083fb181416983a502ee29cc4cd87ac83bb008c30281dd0bd649bc19384e303eb0ff41fa8723144507ce5638ab914b22b0a0f7c415143107b600481e683bb00240a081dd03cf189413b41dd8c4a24543138b8d03722b1a0edc5e1119612e20eac5672459052e48f90510651008e01185eb02960e2c8fd414b808a008c2f58591064e138c30d815b070a043c1fa86790d5616b40a541d3801221da05dc0bb119644d20dcc11f0b9223243064179823e4774541414b896223f490740238046011419386090295014614283b30569008e0118045064e056c1218045064e056c02882290fb90146004860912fe008c02284e3237e1a0c19383f5151a08a451d40238046002402283270b2249bc2f5805107e60fec339838d0c350146004860912fe01440a086350ef61c6c312877c80a317ac022802309c60c9c1fe926f07ea19cc88880508263300c5fb84151781008e0118aac821f164419384e31fae3f4409885ad162609245a940238bd601142c8861b09c6008c193911107fa0fd493784b1096e054c546824706da043c01a4023801217ac1c680230089053e45691cc8283152c345800e826319e4355412b874a21fa094c58f03a904963df824e805700ac01684f281db18143d680cd075229ca06dc625175d02de3bd8634816713a42d440af97022ed42248ba4813316b40664071888641ea030c061145a1264517406581320112030c497092a28e2028c5e30b2222e4193401589ba10aa004c015151e13242f7801500a205041668009026204a412684b31b8100260048051802a2a3c0308015059601441a4406180a20184032896309910196264801500c21a5400286030302100c0a98015000a01440bc8193082201c4088829f0fae18a450e8999162e01945cd4071802a17bc46185f315c237044274065974a2ed40b88e3880c30054028817900c2012404c807114e2019204cc5ab248e420411e83aa80e305e402880611fbe0054024887b02220b041c385ef0c36077414f859502d2156c03883e50c522c5c5cd8ba5176a17ec24c892480e32d544d64061802a17bc2a480610712186c2ce80b7099101860bc8061002901ae31f863280cb279c032862916c22cd460b8c2d181601c416485fb2381019658b8b8117362d045d28bb5171e17ec1b0405180a20e2403282d105da2c6a032c051071209d417c405180a20bac1608351002a05e42f780650c1641fc27d806b101207d45ea8c9f0c52) (ReplayFast.packedGroup 6 0x2c1419c8988859b18a455b42cb93fe0b2c2638bc1059a2c644d0811b056e125402b42cd91a605a2165c00915a10ade15b8b66857f0d5460342b78c522f1a15ac7e501990ac65e28cb683fb176c2f181fd19590a8617f83010612363214fc1ab034e03fc8204159878a21840ac8320853325d419b8964852f005447d4295a10e1084239428b906e107a144c0c7075509f623a90e12096069405442778a56108a131c47d08b61dca127c3712279091601e806d21ae036476441e783ce255a120c629151508de5358629152508ce1828734843f10e42168d0c8423253c4a4844912a9082e00d8b7283eb30bc22841eb85321cd20f3c629128d06862fe831282af37c465a81571c95023664880bb085e023205fc0bf0849066645e8e0a82bf0fdc91d402b9c32384c2138e14802b002400a802b11a619c2015c01500561f0c44e8343001220ca00ac009002905262db8ef71df616f476c4127871609f206dc0bd011a109c05dca4f1d46293c6b68ddc815f0ff4120409b8c0a17ac28381f4805f17a403b4015802a00bc04d802311a6012423580db021e21a414f84890aaa105405787fb04220f8440d81ea815f043c14585a109ba0f9c3a487510ae618a4057409b805e234c00a809b09920fdc05d409b805e234c264801501fa0fdc3fd809b166d043e13b828881b7087c14b402f80560cd40cc820b029218042638613054e08dc2a5802f01b6049c2c2816881b700ac0a485e9002a01dc015814904160cd426382a70c02184c0af8198805f2e9c4e7834315e500560f38014802f1c2c31d846904b6171200ac23311a61324263876b066a08cc08784c7051218a419a84c7051208cc14f8605005e0a8400a80db03420b1400b8245098e0a5c2fb8bb5015e0a5426e822f09322142122c23304230cd410840178b2e0fdc59b847b1a4e005a00ac233066a131c14b829f0e1a0914434829504220cd40dc8bb5002a0682122cb37071a08440dc42338466091401589e6848b00ac1538199041608dc0b4802b048a18a456042458c5200ac4c98ba70236447c38c8725240d057e4fd813702d2108c0af4237846e26ca0afc6291582264c5c38ba723ae12542fb84150e3238ac39285c3098638340af821918d508de5c3834315b908ce01584c713cd08c62b38dfe83e702cc30a81f284172b9c5c98343137d066657a89d306862ea2093c9a715ae0d0c5bd40eb8b560d8a065c0a101d5032609381aa8187000437a825b1c0902fe0cc866c8057002405f8671017e03240618081005a00a400c8083001213d419a82a7084a3f0c8d584c702721014015823302d246f40658796805713d405f82a700120cd401680290032109430084c7041600ac0618fc30bd20324118821d10fe128c91f420b89ea00640168405005204e406180c9066a46ac7e1918d046e1ebc12287b702b2468c3ce879f049a07941054237818600647e1918d02ba1eba0b1c9ef022a25620aecbc310cd04d63d68fe120a103f60cc88c2818b079407e40bf82ba02fc00484f5066a47f42a5856902d2131c0628163026a18a411b8b83157a046c5a141358012057405f833523fa152c2b484f502d2131c06281b902c604d41668629046e034c2d083e70e9228442cd82ce826b0ac4314813482c70adc15a82a304c5031619a84c709ea47f40b485690a9606e4004824f018a0afc165898c818b058c4eb80c513810b3e39e8751236a144a15fc009037247f42a5856909ea05a42638629049f13d44b789c3137227744ec8985179217dc24a824e8563203c1a18bac826b058c09a8b9515860fa408d91b5092a237211bcb8b175a2e5c5b7880f07d2046c158415d89ea02fc0b48009057e131c0ae82d109ea002405f833523fa08dc0ae80b7098e0afc2b4842302d2152c1a182cf07c20fa40698b830b26105423d900101ca04dc1d1857e85a318a455d806715790b3e1a19209059a1d0c8fc8b8282cf0fa456a415d817e0cd426382bf046e13d48fe81690ad2152c30085e90012058c1f48167039e18a438f8ac30e82046c27e921709aa29bc3d681fb23462cf409b8a1903023b1c0b8815d1b750b3690487430dfe1cec3a385f7082a3e942dc853c857f08dc27a80bf066a47f40b485690012098c15b84c705460ad215bcae906862e6211bc335017e13d48fe81690ad20adc11b82bf0c520b2e033898e857f18a44ca423787d2276411b89c2856f02fc15b84c709fd0ade05f84c713710ad65c6834315c50ac624a826591ba1ab2131cbaf06862be20b3c9c9173e0d0c5764163936a2e241a18ade826b2b3c1a18b6c817f13242f68335017e0b4c30283a5037243c40bb832d21ca1eb42e6837e81fb154409a40bf83da02fc004829f052e17dc26b81a10512098c14a849901fa0a2c2d0846b082a41c4162926281fb07b4004829f017e0a5424c828904c60a5c0d080b701fa002427a870d030205c4235856d0846059a07ec0c70d6218a41328ac8817f07b4004829f0bda0cd4303802f0fca07cc128828903da002414587e5019a068419a816308d6156c07e870d0c522b2405f82a110961ef207ec7e501fa03320b1c009052a126414584d9034221a4229844902c61c340c08171105a22642dd82a110963aca0b1c2950892068435882a1045e45e476887530c521af44cc8ac902c612ea07ec09f0f3206ac0d380fd0309)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc1e6902f1662165c335403d9e56025c003877719a6025423e803c8113001c04480ab1c3a025c05c84b70b4902e600380890156387434a8136812f001c3bb8cd31e4e3cac562847f01ba025479284b7012e116424580b90e29025e04a8f2501ba0224026800721be2cc46c683cf01a23ca4325845d23fd0256044804d012e435c82d8772811301340038187012a36340cd8ec51d5206b40718f251e5603840df86850c8a435c04440e3800e038c09f8cd281c702546c68ec503363aa40d6804d030e3cac07081bf0d0a191407192251df9038e03480e4812b061c04a8f2501c6334c7628f2b006e039684c8ac481c7025479280df800e04fa04ac0070eee061c0268cd30eb23caa01bc0e1009a00dc06886430c9e02548a58459063902e6669804d20ad025e003845908c202ac6c6409388ea412c31b40898eee334a026c04d1d89016606b885b01290136003804d19a6016472c81550eee37f2021c461008501660268cd3000e4274828404d80d2054201ed0871e51001e04480f9019e3b1401d80071e4a01346698313048a191c34381bf000e3c9407c804d0626334c122864b0e2e191c34380891d8a00ec79580cf007a36340738f2101c6070c79783b3061d00f601e8ec50112062c7748ea8809b00f4762808901ca3634049818b031e3aa46fe8839009a04ca01ec0071e4a3b1407c8f2b030e00f402c80e901ca3c846c68ead08c21e4c80086570e2e02e479786211e460ecc5b14059830e001c79280891d8a00ec07c80cf19a60c4c84d8244807b061c0038f2501123b1401d85e30bbe179407c8f2b019e031c61c809719a60c4c02c82450eb219146c680e7007a027404f8f21156a3f3c78e8f2908fa0a0204bc1870127001c79280891d8a00ec07c8f2b019e03a40728f211b1a11843c986530cae1a1c38b80b91e5e188479183b30381001e0448ec5007603e479580cf000e334c07480e5009e3c846c6807921323c9c02f847f01be040404b8dfd034600fc18580930c9a0b5439c82251e450406762800719a6013c0728d8d01be03a404480f9020e0c7c72c81011265041e7908ec520d23c8a06fc089030e062c0c78ea91bfa432425b813a807706c40d78f23063e3962003cec5020e39640d78069062601640448f2b019e4264793847f04ee039c79082870c8a0a0478e81d9007601fc03d8f291d52042c003403b80d23b1484c8f2704ee039c7908059020e39640d78f2b08fe0c4c1438645007601a476290991e4e09dc0738f211e5611fc189805901be190417c431b9e5201fc06f41078112041c82843138112178c2ef8c390f5a1132185c0890bc6177c2f280c71872094c12b8ab51e390be6669828781f24152112c287044904060448ec502aa37f404bc00902020bca044c0891e4e0be46c6830b012e3c9479580e91e4203e41898f2f0b7a0b2a189c05f1e5611fc230830f1d8a03a4790807901be193418d409785f236347958321061603a479082f91b1a3cac0448f2701f23bf404b86570e2e02e41898f2e86170be40448f271d8a09de6c68cd31e5611fc07c80cf04ee1c541858f2509160c8622c845d063b19e4794430b88fe118424542f981f203946698ec502a2415432082f901f20b2a17cc0891d8a039c7908f2b1e4e11fc02f80f90b7a3cbc18782d58766220406f403d9d8a039c79080e519a63cac793847f00be03e406780c7007a434403685150c82192c32286e90e2e0b542de8f2f0c4216c4791856f0362242c1e18f1d0b063ca216acf2b08fe03e40678490807700ec79182258c423cba0a8cec50616334a044cc39063a02246c680e501ce0892044cc39063a3cb484c8f2501f23cac067846106423c840748cd302a20b5479780890c3a42e216ac48105a902267928f2b08c2022407c80cf187214cc1948f2908fa122a0a8cec50e2a1c4c322864f02a20be2194cbf917b20f6a190cf2b18720c7479680f90b820b2a18ec52f084509de03480f90c8a0c2c068415180d203e40689053089903e679580f902a23cb421990991e49054607c82771e5e3cac24080f9019e42648438f251e52107c21a807f08b600c466980e901ca05447628f211b1a396418d828700b606bc34840f99e56033c5628f2701d2039402f847f084e3c846c68ec51e4a01e407c864f06263cbc14383090cb50c4e0748f2100be3cac23f8ec501ca363403c80f90626193207cc04f0636116422e8f29079e03e420084b71bf90c6e04b8efc81f303e477e431381be0c3e3108f22861711340b090531bf90c260d681af06033aa48728e5885f319d46fe42bba242462c82241f983f2081a0d0c33f133a287c08a8aca82bf012417c91150d163fac91d85db07f604341c1815f11a6068410380c7057624c20afc15f09910be617c850709ca138c2cc925a85ff18a460b408585ce021217dc81116010be6888856b099109d613a8bb080e308a403884d285ef036480c42f592de0cdc4cb42f3896e326a178c28304b601e402f847f1ff612241e542ef85de0bc445a8e9085e310a42168e8285df3a2c74484331cfd0bb617e81450846054c3088e8a85d70bac567854d15990bae2ad855515e5030e061896885630ac41758431085a32d2175cef1087232c216ccf9f12c23e8a16bc019005a100216ac5b509190b462c98846859f0cd48fe42cd8596002416680150c52) (ReplayFast.packedGroup 6 0x2e7c35687430e4247d44c8415180122afa0a7c6271745047e1c2908c81ff307c15482591e0901fe1d98eec80fb233c27d407b8c3211c475681ab01fe0bca03cc0790c4e01e431288a680f3053c3d4800900ce01fc3fa881900fa01e408f811520fa226c0c4807b0cfa1af437788d3108501ee0a787a90012206403c811f022a01ec0cb414f829e01fc314880a829f053c31487cc829f053c004811f031201ec03c807d0376019c08a862920fa064433e86bd0dde217c4698908829f002408f818902ae131c412411f82a2062c3ed407f8312131c03d807f029e19f433d86bd1fe21b4c08f90e709a61264471411f831200240a887e7112a20bc4728709023e21cc410838310a60d542d3414f8012054403d807902aa053c3f3882f21ee23920aac15100f601e43ed881921ee22320a7c00902a201ec03c814f032a05540dd87b4829f00243ea87e1029e1e520c5c6290fd505460a88189915e18a44934163a21a0b6c05c415182a20e2c004816282a300242638163070a05440c4882482a31a840c58067023644140a88872831701e403e87a90f361e8c38486d90d5243e43e6418980f601f444687b511c61ff443683430e12075c36b81e50d92239c31988d31099058e233908c82af055433e86bd0e3a055c08f84ab0ba2125417180670f75055e01b91a11055055603d807921ee065c08b803682a3443c384414f823644120a3c00915bd01b600c875e80cf0134036833900960cf42b582cd028e2b1c5608abd098e019c55d4147809a01b419c804b0ad20cf4561406d828e012c0368343009a00542b48b10828f012c0368343009a00542b58b0f009a0d0c2b582cd028e005458584c700ce2c220a3c015165a2c9c26382a3164101b600a8aa90c5201b2084c10902ad035606a8622827b058c52a413b8bd217f485c405192b60144503811b13e104ce14d81ea82573f4c0e789bc81e318a44b94059940a0564497403d80120d6201ac1e701e217a42d182df0bfa00f43108034807b17a42d18123005e13d42638059007a18a409d898e81e3079c2cd84f5025617f4263873523fa029c2b4884b039a01d4050821d013203342e981f8807b0b7c4c1803d136a03c449e412b83ce048c09585e90b460d5416f84f50bfa1cd41458611026504ee151898c826717f42f485a30b36131c05382671096354c29b846d11ae09ca095c075042a073439a4123859618a44c4412189c20392085c9fb07ca0fa41268a25022a2b52083c2c30f95040639091c681f3154c0c940f590ee2c02079c5fb028d03c608f8497110903be2b28ff281d317f409540e58bfe159453c850e81ab0e941698eb11f5e391a023c1e509b20b14117904503ae455c35f86b9008e1aa43aa86d30e2232142ba8579212a03540c6845f052612140da902681c73ed441340df9f5e49a206ed17d233a305206cce31086a389a06bc00d018627ec2ad86a481a31a9401b8629074503060608a21148103062a88555148502e604c85d6815b44440114037806e257a055c1a1053a10544b340a982aa321a04bc6930c71025620a82ec81130b4c0a7408796d6112a036c009155d00f601e896a80b326f44e489b11396019c4e34055886631a2028c117022a2aaa01ec01500790136167804b80120a5a021c075053d00fe5ed821f1f0a10c4688403d92f60cdc4ca403b85ea25f201cc92d08a100de314896e806b1cd4153828b0741004e31991730ed100467a08fa30a4a3e6a003cf430a363e72001cec500263ca403f803f1e4e017c24180071e5600445628427085a36341848f251e5a08647908efd00063c8c2068f2f077a0302001c0e10005001e026803d1bfa010c669803901b201b4320803f1e4e00446c680071cb206bc0254007806e00446c6805301020adc01f8f2700263ca424183c7009a00f46fe804319a600e406c806d0c821bc420d85f700be01fc0038c39009606b401d81b11d523c8c082912f05220c9479790250a3a00d40e3862b01e603d4831849c809702040098f290906017c03f800700961ce2021c007027e00de79280131e5200fc7938483007a37f40268f2b01c2116c02a848b19a61c4c3278675006d00fe01e9099083e0f5c25c80888027004c6c68ec5002300f46fe818f0021004e009803d1bfa3b1401f8ea9031206b403d8f2b010e01340038043009709fc066404388fe017c0709018807f00fc2378c39033e001c04380cd02fe060400d80a9074e08ea01fc013187200fc669833100960e2c4b88452807f0134795847f00be3b14043803d1bfa001c066827f007e3aa422884530062007c1ee8099030a43cc056403f80f606b40c482f6806f01d46c64013a10e3c9a008cf2b01ae00f46fe803f009a004c66980111e52410c8a540118026334c8438ac51d8a3cac01b80108027037c008cf2b007a37f401f804d1e4a1e4c32886670022109c79380430246129404440119e563c943c986510cce013401e8dfd007e004425284a70086048400980891e4d004e3c986510dda40dc326846100f2017c00983c1083206f41f7862b0bee07842a682c70279010e01e8dfd01de03c418040118f26194433380d7007e010c0088122802711fc230842700b1000e01e8dfd009a001c00983b300a236340e1825300060c6c340408989921b342114055a1ae416c131403d812e022401e8f2500aa)) (q (ReplayFast.packedGroup 6 0x17f4110921102422304119428b82c200bc2ad86da85130e0c34d427f9272126413f4095947a282c04a8a46806b09cc01b82890186254401a8956851327ec3528051053a041c44142878b962a7454c83e715210a060d18185098e082a0ebc1d719d109fe4978939127624f416185fb24a9099639a859119020b9c14483692119066602b8199131d015e0048abd131e0994017811b00ad09962638264824b17f42c891a3023e04940ad4265973218945cd4057894a1a4c0a38aad1736048c31e8b0b054e234c02b8b9317320fa413240d3a4b2034a090d2590241035692c80d481db4964076427ba4b2205a0c6d259031907d692c81f481bf496406f4277a4b20a2a09ad2590269098e92c897084a34964334424da4b21ada122d2590fe1090e92c907e848349643d6423ba4b2168a113d2590cb9089692c830c843f496429a421ba4b2354a103d25923ed080692c920e83f3496484f41f1a4b2470a0f5d259217d040e92c810283c3496485c41d9a4b2457a0ebd2592049073692c85e68387496430d41998012019a0abd25921f905565408e6082a3007400f84f2829f189c0049259024623440078045102e15747678609009618340de877a80ef496403b414782ae053c0aa8ba3024606642448b790b2e051c18c8b9e828f055c0a78123028e2c344c88b91028a17ec2638693005e105426187270d76451c0a841998246055c0a78155174606645cf8555028e2c342fc8991098e2e443498145082a130c39586fd0e963e941f383e1064e2e820ccc14f02ae26440aa8147161a1594004804d098e2afc0178693123105560ab81551739051e0a78157028d05560aa814e8203125408091d683171554091417d8846155420a809503ad055e0ab814e82d307cc2a441678912048a0a7c14f0fe5051e469818a826308040664123801227fc0b482cb0c520b3455b88d302462c1426382c3056e30ec01740d5874a181406a409791aa299404b40e9a3fa00240e1816902c205542f4817d02622b6c01b85690846051c20a81d7155603a40e68077234606642298166839b002455989f9030205c475a4131a3fa15a40b081550012070c0be81cd02d2108c314813117ee300c24c81d709ae2c840748b57058a47620e6c6291371070e00a8067053105f68fe81610ad205f40e181cd03ca09020ebc2fd028a054c73941cd801221ba0e1d1fd0ad2108c786417d8c5204c20b3c80f15aa059c8d24163826e3c2c0858df882c305845ff40b984361432051c243070a165413d8081013a028c0b1817d017106661c5820b07fe326c892414f8c4a053a0c7c369029905e62cd82b5014220520b0c629005d04a63d08fd2824304a41034109831e099a07fca57149a29f40bc89e48023307c07f88791b39001e003801081db002457e40ad8b2e02b41fb84b481a700240768456818b00dc4fb811715a9025e7158c6b087238b2003c0070a32145c79e4057972a18a4609402f80ae2e2401782a724a5015e02b8b87005e2e3431288d3171d015e9298009157600bc5c68015111e015c2cf85a10e6a2e2c1d28b39058a1f2c5348355001200548d1884b026e0e8c0cc405780122aec5c6854d09ae14540178b6517061a4c20a80c50bee41c453482c501d22ce2017c02f1426015c5c480d3170e135c58485f900122aec161898d0dde025c35c402f9612034c5c38803171e17a408483ed16720b2402b8b8902422e34004802f15761f2c534410980ae2e240698b8709ae2d945848b750ffe1cec0048abb17061f8c5c240d390062e3c5c68b6500ae2e242aa8b090ad647f44c680951705015e92980570bfe2e342b480d30c25015e0248009157626345848b8d170604241d1869300ad048600480671319042617e8153131a2e0c0a28009157629a4349806716ca015c8bd86b90e0a432c5c3856b0d162e2c0848e5d16ea114c37b86b5212615541f080ef171104262b5868b23fa2d942fe8109080638fc73381610aaa31f45c4820f0241034e0e18b87001226340338b8306aa2c240a9814516ca156c5b2800915762e1c3088e5703ca29a401783ff01a61ca20e1c009170e2aec09b83a316ca156c0e18355170626345848153028a37220e1cb870012263455d818b14260d542b48b0917121bbc26b86b90fc62e0a084c4c5171502a60848737056210e421680a918d5070610190e5249506f60f888768377405411341ad840a005431a407994c61894530404780f2011a0d5c07919bd068603c8696833f01e48e9419b80f2197a0cbc0792071065603c8630832701e47fd4191903e13ea038c6d31fe205c403890ec82cf0f940b340c58bee03120c7c6110cc1063662e858f04a1062e0aa8b9c82af18a40ab41898c223d82001c0030c223cfa0abc1571652272c0048aef098e30347f48bfa82af05544698c1882ab05540ab800915de062c42a84c717f60fa40c689cb05ca420c0f282c5152a06245ac418d82ae05540048aef031621542638bfb07d22ca416190831395062e00a83371651055e3148155898e055c5d188550ab600245c28abf14da0fa40f292170e861d1439086c303162c34621833502a9062e0048abf170a005420482e082af2e8c263815102ae0b141618b3b161a062607483a5057d055e42a8b8507d2156c0aa83351322046c2988a151686468c5d0415590aa2e141f491fd0ad2) (ReplayFast.packedGroup 6 0xb4430c85970d36082c0c09051011a007439a82a50442184440f807f1255007610585fd00120ea4310821b080a007416e825107420542020c01f006e00d400385fd0012072c0ec87c50719007e01b80350266131c0918007003e11ec239863700d1007e09980c7024617f430c85930d360604020908708ae034c00f80151f860422020c009026e048c049827d003e107c1194037806a04cc2638123001200dc0208619008608cc211828f03fd01a68438232808300dc01a81330246131c2fe847308f6421c03a821c806f17f401a80c7098e423c004807b023e00dc0298041080a086c47f8563054a0d540a54041806a031c263813f0266234c2fe8319024215ac1104037801201ec08f8035018e131c84785fd08ee20541e785ad016e01041328280806b131c84785fd0012033401a809f006e01ec08f8477102a0f3c02081a3050244f420784e30399010636782f309c6040a01bc09f08ea1f1c80089010b26115a01ac4c7211e03340918007028e17f400480bd006a152c30880590ad200dc0348075043201cc068859301d221fc24b80410126110c41f89fb194e25b2020c497026e048c1f081f9039e176438f87190e821bf43a58725087e0104061801100ce02aa020c237050e3ff454f4037801204dc09181470bfa01041f0820b20a205fc40f803700a2195400a812104fe04bc0464051806e048c4fd8883053a1a9405592170e761d0c37f8721087604ac2dc8307135d010600481370bfa04240ae801502a601440908616806b47f40268009098e02f409b908f019a048c00385fd2422054c06c8593018201d410a820f00e601041f09099057207e412582c1083a035c01a85b11106017c0008149012a0a2c61282ea812b055471a805b0a4a38b2020d1fd001217f400384c7017a01349088153211e033406c85930182083c10a80750c3204dc0918093210e115c069891d11d200cc37380db0a8a092c3108041006a003416c809513d616844f440c1826e048c060826700aa08944fd86a5110625b4160855b22021cdc01b40d982460344060834f08e5030609b90990181034603a807310ae11ea05ec123098e165c05e90990ad648440a980cb00ea1a2c40a40cb801204dc060c0970152034205ec5970246001c3dc87df0c6e15ac5d940a78c5201fc1f489928143042430b806701e200ea03fd1fd0a96002401b814701d2073c38f8741242e23c2030c1e505d1017e5458a9314a63fa452e405b9bf6380c3598e0e80b315a4211402f9e22096c6d74029830a0c540bf401993d627944f688db13d1001e00382bd000e131c02c805b005a131c00c8401083e0024014813920a208d409188c5169205742b487b704f600ba02dc59b02be029a02cc133019901060608122805f00bc10a821923f900be26383ff024600240848b49066a0054033820d0c2e03a4332897912f6224c4bb40078bfa028413980850142032c09880070b3611ea003c009098e02840658131118a01cc034827304a617f402086190b2a010c229805923fa48441078153000e0584017805b0c5228da02dc009026e031c0c6812300b6018405e822300bd018609b843304de042c6e4405f82460dd411282ef089e09bc1da828c80b7048c05d837504460894177844f04de01fc7ad4007818e17f40c68009026e048c1148147092e001c02f805b0176293c11180df099e1cd426a87310e66167c38e87550aea25b47fc405f826e1a944308b1d13561e2c5f2405b8912016c4d49165134d016e08b85c30b7e383a003c147092e031c2fe818d06b6048c067800901b21504254871f0e321bf47f884cf217605ac003887f0b9e0d04205843d087e016c2ad8489144d016e5008a3d1fd2282a003c1230bfa18842ec854302760bbc02d81b3229219dc02f8f8d1eb63bb47898f951e6e001c24381aa80bf11f4146819b03420a0c79d4059818e17f4263818d0012010c09b84530246051c30885690426169c07484230b6221fc09a822301b6036402c854100ce05641818f711ea216f45144041918a01a42638123018e094c0a385fd0012070c0ab8127030207fc0c681370dbe036c030817d0a96184410980e90a8212a438f87190e821bf47f88441087e133c85d805f133e110c28281b5008207bc0cc40418082064a0dac6210c1e161a0c9cf651eaa0ee47734041888617f41c781b50296054c02c82a1072a0102074c4c701d200ba0bec0610302033c063804d2422054c1d582ef036e113c02d8193146628dc49b8a0702fa28b20c9c1470a8212a438c8ff12176074423e828d11160a1477785c103250a367ae842d1eb107467ad888b1dd904c603984c702620ffc2b585991a0104c62cd815f10ad032e26380a104e60744138813101960ffa138c5fd084607fc1128569054e0dbc1108fb10e6904c626382330245036649f893b126e0a3449a40a18de6131c03a8123014207441ff80d9046602741c58423038615a4098827081b30284263807501b207462fe856b11a60124090822081b3002409b812300ea0ffc1198423210e07fc2b481d102ae08841368c4b0476015606c878300aa31ba06cc0d918e108ee4fd86a5021625b42ad8570846717f410ec10904ce0cd400a8569024208720ffc5fd0012108c153827681431bcc11d80a100ea131c2fe82330c2215a410e812103fe0332119c4c700ea))) (q (q (ReplayFast.packedGroup 6 0x1d4c069816b028e034406b84130c52126402f40d780aa44e402940d380ea003c04084d9010608a42cf85750ea61af400480c3070a0de416081c304da06a402588f481a3010c02891370331020e03a800f010213641c2837b06ee05ac0a385df010609e4051c6230b3e13440564083833a212a040c0a322a101d61c2810c80db051c24c82c3230e17ec35c86c5249e18e47fb809709b20342033c07d00ce020c040807500da225a068c35322a1028625b80a081971054091402383f6008a062c60301d5030e07a807b8c521d7201dc00922a2003c01d917100f603060f290450d7e1ae43aa86d3058a037205ec2c5058600da05dc11500f901ae2fd806a805b00c40168a0d2116011204fc5b3013d02e62cd81c2815b013c3148050801f003c4f340ab801e2022054c00f0279029e00782fe8143003c0c8409f801e0bea04bc00f04e902560078b2a8127003c408408d801e28d2044c00f0fd90216007816480ff003c90d407b801e20f203ac00f0fdd01ce007892880df003c4914069801e22aa032c00f1161017e0078c1680b7003c5a04059801e2eda02ac00f163d014e0078be680a3003c5c0404f801e2fd2026c00f1495011600789ee8087003c58b4041801e2a9a01fc00f14e900ee0078812806f003c5814035801e297a019c00f166900c60078a1c805f003c52a402d801e28fa012c00f004a39744f34023874a05dc1698605239a0a240448faf043e21fa00fce550345003e00f800f155a0fdc19380ac801f003c01188d080570b4c0e64029870a00a200fc8d1001f007c0158015001e0112015c02f0056019400f838b035a1dec39e8263005a23b44868122805f13d40a7402d8c4a189c0158b7e801f09ec007402b803e166c0ab860901f201bc0d6877b0d76074c824802b122a0454467402b80ee007e0f6862703a6224400f81e50c4a2cfc162904506d61b0c5d78781035a05a4022400d801a0ad200fc02b070a13d40e1801f029d00ae304804b09ea003c10281ad0ef600240de40298386007e71e83a5047209ac00ec57b02ed006616f8296802300f430282d3074a06ea006c09f0f3246ea003c59d0385000e5568c0a800317f42638123001a0004001821d001a108c0778059000e131c00e800d0002000c211841f001224040ff812300aa421c11082711896467c2ce811f0475000e000800d024600440848003005a107a008c001001a048c0048335002a01340a9820d00b20282001c133019a039c000800d0246131c00385fd00120424211841f214a00c41ec89010052068c00191fd04121abc07280c080070034000812300b20422000c235000204cc48b40018002016400186110ad600440048067002a048c07480a70075004600085690ad6016400186110a9601d4006801d0246131c00385fd0012004404280c7003200ac00f816313f6042c028817b03ca246c24480c4803f01d402181a3070a23e200cc13712023f1402183850401000e000861100ea003400e8123098e001c2fe80090ad615a410980030032019c015905312024104228810301d20f1426a915914fe29340808a56803325444a5894d12ae254c27b8128800701d4006801d098e001c2fe80090222220c02181a3070a03a40f3913d0236019c0fa83c51499000600191fd00ea003400e8123098e001c0048423210e107c28a80ef041e00cc01883d912021abc01485af0346092c06b888310c2000453b805a800747f403a800d003a048c2638007003e000c00c84f7005e3d8c78d8db9006a07a410781c91e8100d6006801d0246131c1f1845f02c23e8434f8452805f00742638007024613dc0068a77085227cc1f18453064e058200cc0030246003403a91fd003e013400e84c7000e051c0048f931e263e3453b8019005e25345288a9315222a1c908811b0aaa03bc31e8a5a805f105407d802f079203bc54d402f95321a7c54f40198012156c27c895715162a4c529921102022972001c4c7000e051c091800d00ea47f400f8cd1009a006400e8003051a00bc53b85c1085a36bc22e8f8b099a114c398832707921cfc54e87ff154100be03a81231b663c547c780e123fa484410781531e720bbc0d782f0800710cc27b84271b6e3c640c4846103d207241078002803f007c0178433084e36dc78c825b031100be146802f085a36cc12d8f14803f007c01a84291eb63c4c12d8db0806b3d8c78d825b1b71007e6da8f5f04b63c5a00cc0191de219242148eec80330064777842d1dd5006621984271de5003600c8075000e00742638fd707fe0034092801922d6031c12580cf0bfa014c0f580e7030e3f4482884f50012132c33c909902461824469856b01da025c15880a906b60e140d28221049e048401f8515036206fc34286890c8a1d343728317003e2eec2b0803507660ab41cf403599fa10b467c401f9116084467d4019801a007400484cb098e3f4401481a2801b131c00e8fd120a242640038037003e0f4c0638fd102fe46a416b83ff0012132c7eb83e10246051c2fe8035122e234c2b5804d23fa02e4107859114f2092c0068cd10032079c07f805f091202ea006c0c3001a0a742aa86a4803f0ffc0918401009e007a01bc01d098e3f4484c813f20a20ffc01ac123003f15ac065401d8246131c00385fd001200d40638133006e04dc00f83e12132071409f804108ee) (ReplayFast.packedGroup 6 0x13c08790490d723fc4010882722a10086010801500be006c003835b0d16008c04b8009002a03d4003810f20921ae40a384990bee45540658015000e002407a810f20921ae439285c6804716445a780c48043005402f801b0082051c24c8007001203d4162804f001e006403086bf0d861d541cd8083012d006e00a8147000e002407a804f021e007413d91510036412435c8ff1104d006e00a801d04f6454457b800f09b201640a38499000e002407a82c5009e01cc08888a900fa01ac01982b5012e002c2fb801a803b0054004810f00b2051c00380f5009a005e04287aa802b005c00a86290332454400e800f015a051c26c84990fa6051c8a885b903ba03ea00ec0ad15ee45440248007028e13742d08629006220b40404017802a01548a88007002e051c0568449009608bc16280810932027404b86030182003c04380e2802f002403d401580120a5c00a800706b6005c0f984c0802f00240618097002a051c00382c504c6022400b800f082e18a426b814700a206642fb84990037077480540178c52066424c80710d7202ec8244015801201ec00a868b0a96001c00b90450d7e18ec314803f00d200540568087028e0b140b385c505660ab400d83e1064d006e35c86d30d7e1c2c2c884e306b611a42318257011e110c222844706ce1aac2c68249038e2d1200bc00706b618a401f8069002a02b4043859124de051c16281e303be0c9c34583e10a96059c00b86d90126010c00d85c50eca1c1c234846301160964222844706ce42541cc82488037005c39986d903be078c0a38007058a0acc156825506ce05cc0ba91071f4e020200ac007058a0d6c0078169012e1f2c02a40118c0a0b4c1d2802b02ee1a3c2e988c6800f051c01180f9002a006c0268007070a004400d80f9002a0134003802303aa00cc056915108920204004810f00fa054c0a284531ce9006e07c8015004618a401880510332001c8a88449003607540218453009601f40a980a48037001c1c28010802b008c07c818700ba005430282d3074a0074020804f00be0164048849900ea05dc30c859f003600e40b5816d02de0dfc11485cd01c600ac8a88bf901660784011804100b20aac157804f0122002407a8187076a015c83e800f103a008202bc009030e0212010cdad1b1236ac0f181df004100e61de872e803703e402e83a5003a008c02f84990082013c04880590c0a061c01c8cb902d605fc7d7872f0036041401583b7016207f43e48d92807303e402e83a5003a05dc2cf802300be002407a804f0082050c1698605002a061c11485cd01c602d4015915103ca091c0078327103a09140578056803b008c02a80f9030e017403a8619074a05dc0a1802901321cc4399873f0d521c2c3aa80ad0122007406380390b8611943c7844907c245440598097064e1c3c0074039812203e40c380750c320e94302806304be0794114800f19721c0c01c907b10fd026605680f900ba0e940c380750c3218140bb814305a6005417e8023012218a40cc80691fc63e9c413816b02da05bc222844722a20dfc04c80b30452033c04b81e1013e02d413082ad0d4e065c35e82e905c204741638194816b024412f86a70d7a02ec174409f83c607940ef8195001e1b8440e839d019636aa02ec00901860174064407fa20e134a02ec07d00a71bbc35c80810e4a12647ed4023819a03e4029915100fe027c011800901860e0c0568081028e017424c84490b32003c26c80ab0c52010c16185fb217902ae01980590bf6318204fc00900a6027c3148084813f00240618053017600c203fc14700a645440ab8599001e02b422484d90012034403f87310fa61cfc38e80ab24ca027c05a40498092025a068c07f099903362ca815701f1032601980a78c52010a051c0c122a102762fb89108137051c12982c508b20d6c30c8703012e17dc049826922a1024e05b84e30d160c9c0638679136e16345a2809b1fad021e2cf835b010e45442d08097210239a43018009060a09dc46f408788b2167c1ad86ab0b223f3c06280970c5211642cf835b0b4245443558c810126059c04340938c0a05dc5fc8206810f06647e7804b019600f47b9408386b6051c0b4917922a1001e003859103e101d601180d480af013c026809314060102014c009018500762cf88c10132025c4069150800f00240f8802500ea003c0298385028e001c00e80290066013c07a810f00e6016404a8c4305861afc35c86c30d523fc4362805f01e612642fd885d0736136c04b8603029a1f141c780cd099a0c440678445033e03dc12e402980a60e140f88025000e00a4007401d82820e9400e402980ea014c025807d005201ec31481e500ae010c2fd814518860b0c08386b9012e1b1462f814c8103029c0cc402580a6164c012407580a6010402ac629007d014e1138053070a391c0a3816b0c0a0e9403a800f01021364051405380ee020c30f83a700ea02042b78009070a114c0298805019a027445481a7202e0dc4126807d007a0a7c19180ac80a7020c03a83a7007a054c03e80090186006430f83850a3e033404e88a90192069c096837103ae014c11e823e80a7003c005856d1cf23dbc0ee8055028a014a041c22701060024061807501a2420400c80971f52188c7df8423007a021a068c083045201d4007808109b20024061859f0aea)) (q (ReplayFast.packedGroup 5 0x76c888400b800e003c028800d0992001c0cc81470932003c0288059001600143ae915111de27d41c684b30036025c2fb80cb0b42137483882c30022010a007c4590005001e0038146801b001426483f7064d001e00180070c5203d4264805f0932004c00283f7010a444419385e109aa0044055400b899200142a5818b0a16025a003c0050992000c2cb81c30fb20e32002c005012e001c0658080800f000c0038077001a0024001800701860054002856d0016012c2cd8295001e18a40268009002e051a007c031028e05c40c08ec0801b005407c4007802a03e401480050016025c004800f000e025408782ba800f00a40028097001e0154162804b0f9500160408007000a01dc0014005801e0054001800522a2136401480070c06051c00c849900fa00ec00680bd003a03040469100803b00fc03c806b0069001e3018009002a000c007807d009600740fb80070186007c00181470172022408a87ab00da45c40bc8036803f002400180c300ca007c0bc803c800f012c004838d004600a4004838d0096051c010800701f10086025802f00f2011405487aa803b002400a800f003a00841c691510096180c01180f90c52030c0608040804700243ae803f000e016a010c01d0012000c061801f007a085c3798178803f0074025807d0012000c0a380b901120454029806702f200dc3d58042803b000c0f984c10009005600180150b260074922818f0485007600480030026132400780970ada002c05f84d70102012c06585f71eea00f40a383a502ee12642cf852911d612fa00ac04b0006004c2648009002a025c2b6800b017e02040658f75007a181416983a5026a29ca00ac081002a06e4007915109b201f400480030026051c24c801b0172030c016811500a6029c055401b899200540dc8153070618640048003002603f422b847708e618dc05040158c0600f41698203074a492c0e081770d1e0902003c0030386090c2cb8006802700940f840078146003a001c01d002a017c00d8041028e002407a804f000e00840888059021e01f40898119000645440098229003e00cc31986c70d76432c007815b064d007e003801500360104116822b00b2051c24c804f001203d40378073016e033c01186b91fe21b4c00f904702e6441c266401f87260d7c03f4013802a016400d8041001203d400380130066008c35f86b90d521b4c876909502d60ed400f4023802a0024087801b0082051c24c80f5009e01cc0039045012a003c04d80268027060c31940038236000c02c811100be1264162806f089208bc0238013013a003c0198097186a08c2010c01500be051c003800901ea) (ReplayFast.packedGroup 0 0x8005000e057c00140078012001c03280050992003c02883f70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27598 : (runProg 6 (evenMask 217) (s27598,get4 s27598 0) p27598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h82 h84 h96 h100 h108 h111 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u111 (R u108 Z2481 108) 111) 112)
  have u104 := (R u112 (R u111 (R u108 Z2485 108) 111) 112)
  have u128 := (R u112 (R u111 (R u108 Z2486 108) 111) 112)
  have u80 := (R u112 (R u111 (R u108 Z2487 108) 111) 112)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4220 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R Z4949 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1760 u100 100),Z5777,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z3048 121),(R Z7102 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4423 u96 96) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5264,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3469,Z7266,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),(R Z4642 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R Z5415 u120 120),Z1347,Z1347⟩,⟨(R Z2584 u58 58),Z6839,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3661,(R Z7502 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4820 u76 76),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u126 Z1533 126),(R Z5606 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2758,(R Z6940 u80 80),Z2758,Z2758⟩,⟨Z3864,(R Z7771 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R Z4997 u100 100),(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5835 u109 109) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7145,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z289,(R Z4454 u96 96),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5304 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,(R Z7300 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z461,Z4716,Z461,Z461⟩,⟨Z1384,(R Z5470 u120 120),Z1384,Z1384⟩,⟨Z2629,Z6867,Z2629,Z2629⟩,⟨Z3713,Z7578,Z3713,Z3713⟩⟩,⟨⟨Z695,(R (R (R Z4846 u76 76) u100 100) u120 120),Z695,Z695⟩,⟨(R Z1578 u63 63),(R (R Z5628 u96 96) u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2826,Z6990,Z2826,Z2826⟩,⟨(R Z3990 u76 76),(R Z7835 u104 104),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4318 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,Z5042,Z1056,Z1056⟩,⟨(R Z1844 u44 44),Z6715,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3351,(R Z7192 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5346 u96 96),Z1235,Z1235⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6797 u82 82),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3569,Z7381,Z3569,Z3569⟩⟩,⟨⟨Z499,(R (R Z4748 u76 76) u120 120),Z499,Z499⟩,⟨Z1404,(R Z5519 u96 96),Z1404,Z1404⟩,⟨Z2661,Z6895,Z2661,Z2661⟩,⟨Z3780,(R Z7625 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4871 u76 76) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1663 1),(R (R Z5669 u100 100) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2897,Z7043,Z2897,Z2897⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4360 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5232 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨Z3388,Z7225,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5378,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z6817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7446 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z557,(R (R Z4787 u76 76) u100 100),Z557,Z557⟩,⟨Z1464,(R Z5584 u120 120),Z1464,Z1464⟩,⟨(R Z2688 u20 20),Z6920,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3824,Z7716,Z3824,Z3824⟩⟩,⟨⟨Z873,(R (R Z4901 u76 76) u120 120),Z873,Z873⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R u121 Z2961 121),(R Z7069 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4242 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1001 84),Z4961,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1764 u100 100),Z5784,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z3071,Z7117,Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4428 u96 96),Z247,Z247⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z6758,Z2042,Z2042⟩,⟨Z3473,(R Z7273 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z428 65),(R Z4683 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5433 u96 96),Z1358,Z1358⟩,⟨Z2598,Z6846,Z2598,Z2598⟩,⟨Z3674,(R Z7520 u82 82),Z3674,Z3674⟩⟩,⟨⟨Z653,(R (R (R Z4826 u76 76) u96 96) u100 100),Z653,Z653⟩,⟨(R u126 Z1545 126),(R Z5612 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2767 u125 125),(R Z6950 u82 82),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3881,(R Z7789 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5009 u120 120),Z1023,Z1023⟩,⟨Z1821,(R Z5860 u120 120),Z1821,Z1821⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7151,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z294,(R (R Z4460 u96 96) u120 120),Z294,Z294⟩,⟨Z1182,(R Z5314 u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6780 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3531,Z7322,Z3531,Z3531⟩⟩,⟨⟨Z476,(R Z4724 u120 120),Z476,Z476⟩,⟨Z1388,(R (R Z5485 u109 109) u120 120),Z1388,Z1388⟩,⟨Z2634,(R Z6876 u104 104),Z2634,Z2634⟩,⟨Z3719,Z7591,Z3719,Z3719⟩⟩,⟨⟨(R Z703 u110 110),(R Z4855 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1597 127),(R (R Z5640 u96 96) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2851 u63 63),Z6999,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,Z5049,Z1070,Z1070⟩,⟨Z1879,Z6719,Z1879,Z1879⟩,⟨Z3357,(R Z7196 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4503 u100 100) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5350 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R (R Z6801 u82 82) u104 104),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3575,(R (R Z7418 u80 80) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z514,(R Z4773 u76 76),Z514,Z514⟩,⟨Z1413,(R (R Z5524 u100 100) u109 109),Z1413,Z1413⟩,⟨Z2665,Z6901,Z2665,Z2665⟩,⟨Z3786,Z7641,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4878 u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R (R Z5681 u100 100) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2940 57),Z7051,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4376 u100 100),Z141,Z141⟩,⟨Z1106,(R Z5237 u96 96),Z1106,Z1106⟩,⟨(R (R Z1950 u46 46) u54 54),Z6740,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3418,Z7241,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z366 71),Z4575,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5387 u107 107) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2544 121),Z6821,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,(R Z7454 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z569 u44 44),(R Z4793 u76 76),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1475,(R (R (R Z5590 u96 96) u100 100) u109 109),Z1475,Z1475⟩,⟨(R u84 Z2701 84),Z6924,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3830,Z7741,Z3830,Z3830⟩⟩,⟨⟨(R Z887 u20 20),Z4932,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,(R Z5726 u109 109),Z1726,Z1726⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1005 84),(R (R Z4979 u96 96) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1770,(R Z5805 u107 107),Z1770,Z1770⟩,⟨(R u108 Z3117 108),Z7128,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z267,(R (R Z4434 u96 96) u107 107),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5279 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u48 48),(R Z6764 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3498,(R Z7285 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z440,(R Z4699 u120 120),Z440,Z440⟩,⟨Z1363,(R Z5438 u96 96),Z1363,Z1363⟩,⟨(R Z2611 u82 82),(R Z6851 u104 104),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3689,(R Z7539 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4830 u76 76) u96 96) u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1554,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1554,Z1554⟩,⟨(R u126 Z2803 126),Z6972,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3967,Z7806,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,⟨Z3321,(R Z7165 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z298,(R Z4464 u96 96),Z298,Z298⟩,⟨Z1197,Z5325,Z1197,Z1197⟩,⟨(R u108 Z2164 108),(R Z6786 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3546,Z7346,Z3546,Z3546⟩⟩,⟨⟨Z486,(R (R Z4738 u76 76) u96 96),Z486,Z486⟩,⟨Z1392,(R Z5503 u120 120),Z1392,Z1392⟩,⟨Z2649,(R Z6887 u82 82),Z2649,Z2649⟩,⟨Z3737,Z7598,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4860 u76 76) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1613 64),(R Z5645 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2874 u103 103) u120 120),(R Z7011 u104 104),(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4338 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5199 u107 107),Z1075,Z1075⟩,⟨(R (R Z1919 u103 103) u109 109),Z6724,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z3375,(R Z7204 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R Z4508 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R (R Z5360 u100 100) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6807,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3585,(R Z7428 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4778 u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u84 Z1422 84),(R Z5530 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2669,Z6906,Z2669,Z2669⟩,⟨Z3803,Z7689,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z827 1),(R Z4890 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5693 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4390 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1118,(R Z5243 u96 96),Z1118,Z1118⟩,⟨Z1969,Z6746,Z1969,Z1969⟩,⟨Z3428,Z7249,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R Z4604 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z5395 u109 109),Z1326,Z1326⟩,⟨(R u121 Z2551 121),Z6827,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,(R (R Z7469 u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z609,(R Z4797 u76 76),Z609,Z609⟩,⟨Z1485,(R (R (R Z5595 u96 96) u100 100) u120 120),Z1485,Z1485⟩,⟨Z2735,(R (R Z6932 u80 80) u82 82),Z2735,Z2735⟩,⟨Z3839,Z7747,Z3839,Z3839⟩⟩,⟨⟨(R Z940 u20 20),Z4937,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨(R u57 Z3020 57),(R (R Z7077 u80 80) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4263 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1015 84),(R Z4986 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1787,(R (R Z5825 u109 109) u120 120),Z1787,Z1787⟩,⟨(R u126 Z3208 126),(R Z7132 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z271,(R Z4446 u96 96),Z271,Z271⟩,⟨(R u71 Z1163 71),Z5298,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6768,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,(R Z7296 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z454,(R Z4710 u120 120),Z454,Z454⟩,⟨Z1372,(R (R Z5451 u100 100) u120 120),Z1372,Z1372⟩,⟨Z2620,(R Z6858 u104 104),Z2620,Z2620⟩,⟨Z3707,(R Z7550 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4836 u76 76) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1564,Z1564⟩,⟨(R u126 Z2816 126),(R Z6977 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3982 u76 76),(R Z7818 u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4304 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5021 u107 107) u109 109),Z1049,Z1049⟩,⟨Z1837,Z6410,Z1837,Z1837⟩,⟨Z3327,Z7176,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z312 7),(R Z4475 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u20 20),(R Z5341 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2187 u110 110),(R Z6793 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3563,Z7370,Z3563,Z3563⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4742 u76 76) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1397,(R Z5511 u96 96),Z1397,Z1397⟩,⟨Z2656,Z6891,Z2656,Z2656⟩,⟨Z3763,Z7610,Z3763,Z3763⟩⟩,⟨⟨Z764,(R (R Z4865 u76 76) u120 120),Z764,Z764⟩,⟨Z1623,(R (R Z5655 u100 100) u109 109),Z1623,Z1623⟩,⟨(R u64 Z2886 64),(R Z7029 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5214 u109 109),Z1082,Z1082⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,⟨Z3382,Z7217,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z339 7),Z4539,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5371,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7442 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z549,(R Z4782 u76 76),Z549,Z549⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5563 u109 109) u120 120),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2677,(R Z6912 u104 104),Z2677,Z2677⟩,⟨Z3809,Z7705,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4895 u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5700 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2953 121),Z7061,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z5250 u100 100) u109 109),Z1126,Z1126⟩,⟨(R Z1975 u110 110),(R Z6750 u82 82),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3447,Z7255,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z401 1),(R Z4626 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1339 u82 82),(R Z5409 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2564,Z6832,Z2564,Z2564⟩,⟨Z3651,(R (R Z7482 u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z621,(R Z4807 u76 76),Z621,Z621⟩,⟨(R Z1496 u125 125),(R (R Z5600 u96 96) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6936 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3858,(R Z7754 u104 104),Z3858,Z3858⟩⟩,⟨⟨(R u84 Z944 84),Z4942,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1756,(R Z5759 u107 107),Z1756,Z1756⟩,⟨(R u57 Z3033 57),(R Z7085 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4207 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4223 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),Z4950,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1761 u100 100),(R Z5780 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7105,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4424 u96 96) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5265 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3470,(R Z7267 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),(R Z4644 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨(R (R Z2585 u54 54) u58 58),Z6840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,(R Z7510 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R Z650 u109 109),(R Z4821 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1535 126),(R (R Z5608 u96 96) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2761,(R (R Z6941 u80 80) u104 104),Z2761,Z2761⟩,⟨Z3866,Z7774,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4999 u100 100) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5854 u120 120),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7146,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z290,(R Z4456 u96 96),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5307 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6773,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3524,(R (R Z7302 u80 80) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z462,(R Z4721 u120 120),Z462,Z462⟩,⟨Z1385,Z5471,Z1385,Z1385⟩,⟨Z2630,Z6868,Z2630,Z2630⟩,⟨Z3715,Z7588,Z3715,Z3715⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4847 u76 76) u100 100),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1579 u63 63),(R (R (R Z5629 u96 96) u109 109) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2828,Z6993,Z2828,Z2828⟩,⟨(R Z3995 u76 76),(R Z7848 u104 104),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4319 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5044 u120 120),Z1058,Z1058⟩,⟨Z1871,(R Z6716 u80 80),Z1871,Z1871⟩,⟨Z3352,(R Z7193 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),(R Z4496 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z5347 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2213 u44 44),(R Z6798 u82 82),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3570,(R (R Z7404 u80 80) u82 82),Z3570,Z3570⟩⟩,⟨⟨Z500,(R Z4749 u76 76),Z500,Z500⟩,⟨Z1406,(R Z5521 u100 100),Z1406,Z1406⟩,⟨Z2662,(R Z6896 u104 104),Z2662,Z2662⟩,⟨Z3782,(R Z7626 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z4873 u76 76) u107 107) u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2898 64),Z7044,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5233,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6737,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),(R Z4555 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5379 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2538 121),Z6818,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,(R (R Z7448 u80 80) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z558,(R Z4788 u76 76),Z558,Z558⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5587 u96 96) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2691 u20 20),Z6921,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3825,(R Z7725 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z881,Z4921,Z881,Z881⟩,⟨Z1723,(R Z5714 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2962 121),(R Z7070 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4243 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),(R Z4963 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,(R Z5786 u120 120),Z1765,Z1765⟩,⟨(R u64 Z3089 64),Z7118,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z263,(R Z4430 u96 96),Z263,Z263⟩,⟨(R u7 Z1143 7),(R Z5274 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),(R Z6759 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3489,Z7276,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R Z4684 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R (R Z5434 u96 96) u107 107),Z1359,Z1359⟩,⟨Z2607,Z6848,Z2607,Z2607⟩,⟨Z3675,(R Z7523 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z654,(R (R Z4827 u76 76) u96 96),Z654,Z654⟩,⟨(R u126 Z1546 126),(R Z5613 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2769 u125 125),(R Z6957 u82 82),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨(R Z3895 u76 76),Z7797,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4279 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨Z1822,(R Z5866 u120 120),Z1822,Z1822⟩,⟨Z3317,(R Z7153 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z295,(R Z4461 u96 96),Z295,Z295⟩,⟨Z1184,Z5317,Z1184,Z1184⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6782 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3533,Z7323,Z3533,Z3533⟩⟩,⟨⟨Z483,(R Z4734 u76 76),Z483,Z483⟩,⟨Z1389,(R Z5486 u109 109),Z1389,Z1389⟩,⟨Z2645,Z6884,Z2645,Z2645⟩,⟨Z3721,(R Z7592 u104 104),Z3721,Z3721⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4856 u76 76) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5641 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u127 Z2862 127),Z7002,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z5054 u120 120),Z1072,Z1072⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨Z3359,(R (R Z7197 u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4504 u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5353 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,(R Z6804 u82 82),Z2313,Z2313⟩,⟨Z3578,(R Z7421 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z515,(R Z4774 u76 76),Z515,Z515⟩,⟨(R Z1415 u20 20),(R Z5526 u100 100),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2666,(R Z6903 u82 82),Z2666,Z2666⟩,⟨Z3789,(R Z7647 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),(R (R Z5682 u100 100) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2941 57),(R Z7053 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4378,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1110,(R (R Z5238 u96 96) u107 107),Z1110,Z1110⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨Z3422,(R Z7243 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4578 u120 120),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1315,(R Z5388 u107 107),Z1315,Z1315⟩,⟨(R u121 Z2547 121),Z6822,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7461 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z599,(R Z4794 u76 76),Z599,Z599⟩,⟨Z1476,(R (R Z5592 u96 96) u100 100),Z1476,Z1476⟩,⟨(R u84 Z2707 84),Z6925,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3833,Z7742,Z3833,Z3833⟩⟩,⟨⟨Z917,Z4933,Z917,Z917⟩,⟨Z1729,(R Z5730 u109 109),Z1729,Z1729⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1006 84),(R Z4981 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1771,(R (R Z5808 u107 107) u120 120),Z1771,Z1771⟩,⟨(R Z3119 u128 128),Z7129,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z268,(R (R Z4438 u96 96) u109 109),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5282 u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z6765 u82 82),Z2083,Z2083⟩,⟨Z3500,(R (R Z7293 u80 80) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z443,(R Z4700 u120 120),Z443,Z443⟩,⟨Z1364,(R Z5439 u96 96),Z1364,Z1364⟩,⟨(R Z2612 u82 82),Z6854,(R Z2612 u82 82),(R Z2612 u82 82)⟩,⟨Z3690,(R (R Z7541 u82 82) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4832 u76 76) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1556,(R (R Z5619 u96 96) u107 107),Z1556,Z1556⟩,⟨(R u126 Z2806 126),Z6973,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z3974 u76 76),(R Z7810 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z5016,Z1041,Z1041⟩,⟨Z1830,(R Z6010 u104 104),Z1830,Z1830⟩,⟨Z3322,(R Z7166 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),(R Z4471 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,Z5330,Z1198,Z1198⟩,⟨(R u108 Z2166 108),(R Z6787 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3547,Z7347,Z3547,Z3547⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4739 u76 76) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1393,Z5504,Z1393,Z1393⟩,⟨Z2651,Z6888,Z2651,Z2651⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5647 u96 96) u120 120),Z1614,Z1614⟩,⟨(R u64 Z2883 64),Z7014,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4339 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5205 u120 120),Z1076,Z1076⟩,⟨(R (R Z1921 u103 103) u109 109),Z6725,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3376,(R Z7205 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z336 7),Z4515,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5361 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7437 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4779 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1424,Z5536,Z1424,Z1424⟩,⟨Z2671,Z6907,Z2671,Z2671⟩,⟨Z3805,(R Z7692 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4891 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R Z5695 u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7058,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4056⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4391 u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1123 u82 82),(R (R Z5244 u96 96) u120 120),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6747,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3439,Z7250,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4610 u107 107) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1336 u82 82),Z5403,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2556,Z6828,Z2556,Z2556⟩,⟨Z3644,(R Z7472 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z615,(R (R Z4800 u76 76) u96 96),Z615,Z615⟩,⟨Z1487,(R (R Z5596 u96 96) u100 100),Z1487,Z1487⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6933 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3840,(R Z7749 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R Z941 u20 20),(R Z4939 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1744,Z5748,Z1744,Z1744⟩,⟨(R u57 Z3021 57),(R Z7080 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4264 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1016 84),(R (R Z4988 u96 96) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1788,(R Z5826 u109 109),Z1788,Z1788⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7135,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z286,(R Z4447 u96 96),Z286,Z286⟩,⟨(R u71 Z1165 71),Z5299,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6769,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3506,(R Z7297 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z456,(R Z4711 u120 120),Z456,Z456⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨Z2623,Z6861,Z2623,Z2623⟩,⟨Z3708,(R (R Z7559 u82 82) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z683,(R (R Z4838 u76 76) u100 100),Z683,Z683⟩,⟨Z1574,(R (R Z5623 u96 96) u107 107),Z1574,Z1574⟩,⟨(R u126 Z2818 126),Z6980,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3983 u76 76),(R Z7825 u104 104),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5023 u107 107),Z1051,Z1051⟩,⟨(R Z1839 u44 44),(R Z6550 u104 104),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3335,Z7179,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4478 u100 100) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),(R Z5342 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2204,(R Z6794 u82 82),Z2204,Z2204⟩,⟨Z3564,Z7375,Z3564,Z3564⟩⟩,⟨⟨Z491,(R Z4745 u76 76),Z491,Z491⟩,⟨Z1398,(R (R Z5513 u96 96) u109 109),Z1398,Z1398⟩,⟨Z2657,Z6892,Z2657,Z2657⟩,⟨Z3775,Z7611,Z3775,Z3775⟩⟩,⟨⟨Z770,(R Z4866 u76 76),Z770,Z770⟩,⟨(R u64 Z1625 64),(R (R Z5660 u100 100) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u64 Z2887 64),Z7037,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5217,Z1088,Z1088⟩,⟨Z1925,Z6732,Z1925,Z1925⟩,⟨Z3384,Z7218,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),(R Z4543 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5373 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2516 57),Z6812,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3595,(R Z7443 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z551,(R Z4784 u76 76),Z551,Z551⟩,⟨Z1447,(R Z5574 u120 120),Z1447,Z1447⟩,⟨Z2678,Z6915,Z2678,Z2678⟩,⟨Z3818,(R Z7707 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R (R Z5702 u100 100) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4414,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u82 82),(R (R Z5255 u100 100) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6751,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3451,Z7258,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z402 1),(R Z4627 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1340 u82 82),Z5410,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2576,Z6833,Z2576,Z2576⟩,⟨Z3653,(R Z7488 u80 80),Z3653,Z3653⟩⟩,⟨⟨Z625,(R Z4808 u76 76),Z625,Z625⟩,⟨(R Z1497 u125 125),(R Z5602 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2749,(R Z6937 u80 80),Z2749,Z2749⟩,⟨Z3859,(R Z7761 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z945 84),Z4946,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1757,(R (R Z5765 u109 109) u120 120),Z1757,Z1757⟩,⟨(R u57 Z3034 57),(R Z7093 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z4955,Z958,Z958⟩,⟨(R Z1762 u100 100),Z5781,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7107,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4426 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6756,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3471,Z7270,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,(R (R Z5431 u96 96) u100 100),Z1352,Z1352⟩,⟨(R (R Z2586 u54 54) u58 58),Z6841,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3671,(R Z7512 u82 82),Z3671,Z3671⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4823 u76 76) u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u126 Z1536 126),(R (R Z5609 u96 96) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2764,(R Z6944 u80 80),Z2764,Z2764⟩,⟨Z3868,(R Z7777 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4275,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1021 84),Z5002,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5855,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7147 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z291,(R (R Z4458 u96 96) u120 120),Z291,Z291⟩,⟨(R u71 Z1174 71),Z5308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6774 u104 104),Z2136,Z2136⟩,⟨Z3527,(R Z7308 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z472,(R Z4722 u120 120),Z472,Z472⟩,⟨Z1386,(R Z5476 u107 107),Z1386,Z1386⟩,⟨Z2632,(R Z6869 u104 104),Z2632,Z2632⟩,⟨Z3716,Z7589,Z3716,Z3716⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4849 u76 76),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u127 Z1592 127),(R (R Z5630 u96 96) u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2848,Z6995,Z2848,Z2848⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,Z5045,Z1060,Z1060⟩,⟨Z1873,(R Z6717 u82 82),Z1873,Z1873⟩,⟨Z3353,(R Z7194 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R Z4499 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z5348 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6799 u82 82),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3572,(R Z7413 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z503,(R Z4768 u76 76),Z503,Z503⟩,⟨Z1407,(R Z5522 u100 100),Z1407,Z1407⟩,⟨Z2663,Z6899,Z2663,Z2663⟩,⟨Z3783,Z7633,Z3783,Z3783⟩⟩,⟨⟨(R Z784 u48 48),(R (R Z4874 u76 76) u107 107),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u1 Z1668 1),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2901 u54 54),Z7046,(R Z2901 u54 54),(R Z2901 u54 54)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R (R Z5235 u96 96) u100 100),Z1104,Z1104⟩,⟨(R (R Z1948 u46 46) u54 54),Z6738,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3413,Z7228,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z361 71),(R Z4559 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u58 58),Z5380,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2541 121),Z6819,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7451 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z560,(R Z4789 u76 76),Z560,Z560⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5588 u96 96) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2694,Z6922,Z2694,Z2694⟩,⟨Z3827,Z7733,Z3827,Z3827⟩⟩,⟨⟨Z882,Z4926,Z882,Z882⟩,⟨Z1724,(R (R Z5722 u107 107) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2963 121),(R Z7071 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4244 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1003 84),Z4964,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1767,(R (R (R Z5793 u107 107) u109 109) u120 120),Z1767,Z1767⟩,⟨(R (R Z3095 u44 44) u58 58),Z7121,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z265,(R Z4431 u96 96),Z265,Z265⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z6762,Z2053,Z2053⟩,⟨Z3491,(R Z7278 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),Z4687,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R Z5435 u96 96) u109 109),Z1361,Z1361⟩,⟨(R Z2608 u82 82),Z6849,(R Z2608 u82 82),(R Z2608 u82 82)⟩,⟨Z3677,(R Z7524 u82 82),Z3677,Z3677⟩⟩,⟨⟨Z657,(R (R Z4828 u76 76) u96 96),Z657,Z657⟩,⟨(R Z1547 u96 96),(R (R Z5614 u96 96) u120 120),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2770 u125 125),Z6961,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z3939 u107 107),(R Z7798 u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4282 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R Z5012 u107 107),Z1028,Z1028⟩,⟨Z1824,(R Z5869 u120 120),Z1824,Z1824⟩,⟨Z3318,Z7156,Z3318,Z3318⟩⟩,⟨⟨Z296,(R Z4462 u96 96),Z296,Z296⟩,⟨Z1186,(R Z5318 u107 107),Z1186,Z1186⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6783 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3534,Z7325,Z3534,Z3534⟩⟩,⟨⟨Z484,(R Z4735 u76 76),Z484,Z484⟩,⟨Z1390,(R Z5496 u120 120),Z1390,Z1390⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3722,Z7595,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z707 7),(R Z4857 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,(R Z5643 u96 96),Z1611,Z1611⟩,⟨(R u127 Z2866 127),Z7003,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4331,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,Z5197,Z1073,Z1073⟩,⟨Z1894,Z6722,Z1894,Z1894⟩,⟨Z3372,(R Z7200 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4506 u100 100),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5357 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6805 u82 82),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3579,(R Z7423 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z519,(R (R Z4775 u76 76) u107 107),Z519,Z519⟩,⟨(R Z1416 u20 20),(R Z5527 u100 100),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2667,Z6904,Z2667,Z2667⟩,⟨Z3795,Z7665,Z3795,Z3795⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4881 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5684 u100 100) u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2945 57),(R Z7054 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨Z163,Z4383,Z163,Z163⟩,⟨Z1112,(R (R Z5239 u96 96) u109 109),Z1112,Z1112⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨Z3425,Z7246,Z3425,Z3425⟩⟩,⟨⟨Z387,Z4583,Z387,Z387⟩,⟨Z1317,(R Z5392 u109 109),Z1317,Z1317⟩,⟨(R u121 Z2548 121),Z6823,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z7463 u80 80) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z603,(R Z4795 u76 76),Z603,Z603⟩,⟨Z1481,(R (R Z5593 u96 96) u100 100),Z1481,Z1481⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6927 u104 104),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3835,(R Z7743 u104 104),Z3835,Z3835⟩⟩,⟨⟨Z928,(R Z4934 u120 120),Z928,Z928⟩,⟨Z1734,(R Z5740 u120 120),Z1734,Z1734⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),(R (R Z4983 u96 96) u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,(R Z5812 u107 107),Z1773,Z1773⟩,⟨(R u126 Z3204 126),Z7130,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z269,(R (R Z4439 u96 96) u109 109),Z269,Z269⟩,⟨(R u71 Z1158 71),(R (R Z5289 u109 109) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3501,(R Z7294 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z452,Z4702,Z452,Z452⟩,⟨Z1365,(R (R Z5440 u96 96) u120 120),Z1365,Z1365⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z3691,(R Z7544 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4833 u76 76) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5620 u96 96) u107 107),Z1558,Z1558⟩,⟨(R u126 Z2807 126),Z6974,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z3975 u76 76),(R Z7811 u104 104),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5017,Z1044,Z1044⟩,⟨Z1831,Z6022,Z1831,Z1831⟩,⟨Z3325,Z7172,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z308 7),(R Z4472 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),Z5338,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R (R Z6788 u80 80) u104 104),Z2171,Z2171⟩,⟨Z3548,Z7355,Z3548,Z3548⟩⟩,⟨⟨(R Z488 u76 76),(R Z4740 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1394,(R Z5506 u120 120),Z1394,Z1394⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,⟨Z3739,Z7605,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z719 7),(R Z4863 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1615 64),(R Z5648 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2884,(R Z7017 u104 104),Z2884,Z2884⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5206,Z1077,Z1077⟩,⟨(R Z1922 u109 109),(R Z6726 u104 104),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3378,(R (R Z7210 u82 82) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z337 7),(R Z4518 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,Z6809,Z2507,Z2507⟩,⟨Z3591,(R Z7438 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z547,(R Z4780 u76 76),Z547,Z547⟩,⟨(R u84 Z1429 84),Z5540,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2672,Z6909,Z2672,Z2672⟩,⟨Z3806,Z7697,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z851 65),(R Z4892 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5696 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4059⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4400,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u82 82),(R Z5245 u96 96),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6748,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3443,Z7251,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,(R Z5405 u120 120),Z1337,Z1337⟩,⟨Z2560,Z6830,Z2560,Z2560⟩,⟨Z3645,(R Z7477 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z618,(R Z4803 u76 76),Z618,Z618⟩,⟨Z1490,(R Z5598 u96 96),Z1490,Z1490⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6934 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3841,Z7752,Z3841,Z3841⟩⟩,⟨⟨(R Z942 u20 20),(R Z4940 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1746,(R Z5750 u120 120),Z1746,Z1746⟩,⟨(R u57 Z3022 57),(R Z7083 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R Z4989 u96 96),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1791,(R Z5830 u109 109),Z1791,Z1791⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7136,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z287,(R Z4448 u96 96),Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5300 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z6770,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3517,(R Z7298 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z457,Z4714,Z457,Z457⟩,⟨Z1378,(R Z5461 u120 120),Z1378,Z1378⟩,⟨Z2625,Z6863,Z2625,Z2625⟩,⟨Z3710,Z7568,Z3710,Z3710⟩⟩,⟨⟨Z684,(R (R Z4839 u76 76) u100 100),Z684,Z684⟩,⟨(R Z1576 u63 63),(R (R Z5626 u96 96) u109 109),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2821 u120 120),Z6982,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R Z3984 u76 76),(R Z7826 u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z5026 u107 107) u120 120),Z1053,Z1053⟩,⟨(R Z1840 u44 44),Z6713,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R Z4491 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),(R (R Z5343 u96 96) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,(R Z6795 u82 82),Z2209,Z2209⟩,⟨Z3566,Z7377,Z3566,Z3566⟩⟩,⟨⟨(R Z492 u76 76),(R Z4746 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1400,(R Z5516 u96 96),Z1400,Z1400⟩,⟨Z2658,Z6893,Z2658,Z2658⟩,⟨Z3776,(R Z7613 u104 104),Z3776,Z3776⟩⟩,⟨⟨Z779,(R (R (R Z4868 u76 76) u107 107) u109 109),Z779,Z779⟩,⟨(R u64 Z1626 64),(R Z5661 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2888,(R Z7038 u80 80),Z2888,Z2888⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4358 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5219 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,(R Z6733 u80 80),Z1928,Z1928⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z341 7),Z4546,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1282,Z5376,Z1282,Z1282⟩,⟨(R u57 Z2518 57),(R Z6813 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7444 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z552,(R Z4785 u76 76),Z552,Z552⟩,⟨Z1459,Z5575,Z1459,Z1459⟩,⟨Z2680,(R Z6918 u82 82),Z2680,Z2680⟩,⟨Z3821,Z7710,Z3821,Z3821⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4898 u76 76) u120 120),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u65 Z1704 65),(R (R Z5705 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),(R Z7063 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4416,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u82 82),Z5258,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u7 Z1981 7),Z6752,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3454,Z7263,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4638 u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5412 u120 120),Z1341,Z1341⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6834 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3656,(R Z7491 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z631,(R (R Z4810 u76 76) u120 120),Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5603 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2755,(R Z6938 u80 80),Z2755,Z2755⟩,⟨Z3861,Z7768,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z947 84),Z4947,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,(R Z5766 u109 109),Z1758,Z1758⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7097,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4239,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z4956,Z969,Z969⟩,⟨Z1763,(R Z5783 u120 120),Z1763,Z1763⟩,⟨(R u121 Z3059 121),(R Z7113 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4427 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3472,Z7272,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4679,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5432 u96 96),Z1355,Z1355⟩,⟨Z2589,(R Z6843 u104 104),Z2589,Z2589⟩,⟨Z3672,(R Z7513 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z652,(R Z4824 u76 76),Z652,Z652⟩,⟨(R u126 Z1544 126),(R Z5611 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2766 u125 125),(R Z6949 u82 82),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3875,Z7780,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4276,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1022 u82 82) 84),Z5006,(R u84 (R Z1022 u82 82) 84),(R u84 (R Z1022 u82 82) 84)⟩,⟨Z1819,Z5858,Z1819,Z1819⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7150,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z293,(R (R Z4459 u96 96) u120 120),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5310 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R (R Z6779 u80 80) u82 82),Z2145,Z2145⟩,⟨Z3530,(R Z7309 u82 82),Z3530,Z3530⟩⟩,⟨⟨Z473,(R Z4723 u120 120),Z473,Z473⟩,⟨Z1387,(R (R Z5478 u107 107) u120 120),Z1387,Z1387⟩,⟨Z2633,Z6872,Z2633,Z2633⟩,⟨Z3718,Z7590,Z3718,Z3718⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4853 u76 76),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u127 Z1594 127),(R Z5638 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2850 u63 63),(R Z6996 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4324 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5048 u120 120),Z1067,Z1067⟩,⟨Z1876,Z6718,Z1876,Z1876⟩,⟨Z3355,(R Z7195 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4502 u100 100) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R (R Z5349 u96 96) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6800 u82 82),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3574,(R Z7416 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z512,(R (R Z4771 u76 76) u96 96),Z512,Z512⟩,⟨Z1410,(R (R Z5523 u100 100) u107 107),Z1410,Z1410⟩,⟨Z2664,Z6900,Z2664,Z2664⟩,⟨Z3784,Z7636,Z3784,Z3784⟩⟩,⟨⟨Z811,(R (R Z4877 u76 76) u109 109),Z811,Z811⟩,⟨(R u1 Z1672 1),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),(R Z7048 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5236 u96 96),Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),Z6739,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3415,Z7236,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z363 71),Z4567,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5384 u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z6820,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7453 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z563,(R (R Z4790 u76 76) u107 107),Z563,Z563⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5589 u96 96) u100 100) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u84 Z2696 84),Z6923,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3829,(R Z7736 u104 104),Z3829,Z3829⟩⟩,⟨⟨(R Z885 u20 20),Z4927,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1725,(R Z5723 u107 107),Z1725,Z1725⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7072 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),Z4968,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1768,(R (R Z5794 u107 107) u109 109),Z1768,Z1768⟩,⟨(R u108 Z3107 108),Z7126,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z266,(R Z4432 u96 96),Z266,Z266⟩,⟨(R u7 Z1146 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u48 48),Z6763,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3495,Z7281,Z3495,Z3495⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨Z1362,(R Z5437 u96 96),Z1362,Z1362⟩,⟨(R Z2610 u82 82),Z6850,(R Z2610 u82 82),(R Z2610 u82 82)⟩,⟨Z3679,(R (R Z7526 u82 82) u104 104),Z3679,Z3679⟩⟩,⟨⟨Z663,(R (R (R Z4829 u76 76) u96 96) u107 107),Z663,Z663⟩,⟨Z1553,(R Z5615 u96 96),Z1553,Z1553⟩,⟨(R Z2771 u125 125),Z6962,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3966,Z7801,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5013 u109 109),Z1032,Z1032⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨Z3319,(R Z7158 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z297,(R Z4463 u96 96),Z297,Z297⟩,⟨Z1196,(R Z5324 u120 120),Z1196,Z1196⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6785 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3545,Z7345,Z3545,Z3545⟩⟩,⟨⟨Z485,(R Z4736 u76 76),Z485,Z485⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨Z2647,(R Z6886 u80 80),Z2647,Z2647⟩,⟨Z3733,Z7596,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4859 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,(R (R Z5644 u96 96) u120 120),Z1612,Z1612⟩,⟨(R u127 Z2869 127),Z7009,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4334 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5198,Z1074,Z1074⟩,⟨Z1903,Z6723,Z1903,Z1903⟩,⟨Z3373,(R Z7203 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z334,(R Z4507 u100 100),Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6806,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3581,(R Z7427 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4776 u76 76) u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1420 u20 20),(R (R Z5529 u100 100) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2668,Z6905,Z2668,Z2668⟩,⟨Z3801,(R Z7668 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z825 1),(R Z4889 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R (R Z5685 u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2946 57),Z7055,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4386 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1116,(R Z5242 u96 96),Z1116,Z1116⟩,⟨Z1960,(R Z6743 u104 104),Z1960,Z1960⟩,⟨Z3427,Z7248,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R (R Z5394 u109 109) u120 120),Z1320,Z1320⟩,⟨(R u121 Z2550 121),(R Z6824 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3641,(R Z7466 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z606,(R (R Z4796 u76 76) u120 120),Z606,Z606⟩,⟨Z1484,(R (R Z5594 u96 96) u100 100),Z1484,Z1484⟩,⟨Z2719,Z6930,Z2719,Z2719⟩,⟨Z3837,Z7746,Z3837,Z3837⟩⟩,⟨⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7076 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1014 84),(R Z4985 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1779,(R (R Z5814 u107 107) u120 120),Z1779,Z1779⟩,⟨(R u126 Z3206 126),Z7131,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z270,(R (R Z4440 u96 96) u109 109),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5290 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6767,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,(R Z7295 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z453,Z4704,Z453,Z453⟩,⟨Z1366,(R Z5441 u96 96),Z1366,Z1366⟩,⟨Z2619,Z6857,Z2619,Z2619⟩,⟨Z3696,(R (R Z7547 u82 82) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4835 u76 76) u96 96) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,(R (R Z5621 u96 96) u107 107),Z1559,Z1559⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3976 u76 76),Z7817,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4303 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5018 u120 120),Z1046,Z1046⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z3326,(R Z7173 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z309 7),(R Z4474 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R (R Z5340 u96 96) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2177 108),(R Z6791 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3550,(R Z7357 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z489 u76 76),(R Z4741 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1395,(R (R Z5509 u96 96) u100 100),Z1395,Z1395⟩,⟨Z2655,Z6890,Z2655,Z2655⟩,⟨Z3756,(R Z7607 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),(R Z4864 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1616 64),(R (R Z5650 u96 96) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2885,Z7020,Z2885,Z2885⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨Z1079,Z5211,Z1079,Z1079⟩,⟨(R (R Z1923 u103 103) u109 109),Z6729,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z3380,(R Z7213 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z338 7),Z4531,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),Z6810,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z7439 u80 80) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z548,(R (R Z4781 u76 76) u120 120),Z548,Z548⟩,⟨(R u84 Z1435 84),(R Z5548 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2674,Z6911,Z2674,Z2674⟩,⟨Z3808,Z7698,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z853 65),(R Z4894 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R (R Z5699 u100 100) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2952 121),Z7060,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4060⟩⟩,⟨⟨⟨Z194,Z4408,Z194,Z194⟩,⟨(R Z1125 u82 82),(R Z5247 u100 100),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6749 u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3446,(R Z7252 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R Z4616 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u82 82),Z5406,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2563,Z6831,Z2563,Z2563⟩,⟨Z3649,(R (R Z7481 u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z620,(R (R Z4804 u76 76) u107 107),Z620,Z620⟩,⟨(R Z1495 u125 125),(R (R Z5599 u96 96) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6935 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3854,Z7753,Z3854,Z3854⟩⟩,⟨⟨Z943,Z4941,Z943,Z943⟩,⟨Z1755,(R (R Z5758 u107 107) u120 120),Z1755,Z1755⟩,⟨(R u57 Z3032 57),(R Z7084 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4268 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1018 u82 82) 84),(R Z4992 u100 100),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5832 u109 109) u120 120),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7140 u104 104),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z288,(R Z4451 u96 96),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5303,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,(R Z7299 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z459,Z4715,Z459,Z459⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨Z2626,(R Z6864 u104 104),Z2626,Z2626⟩,⟨Z3712,Z7569,Z3712,Z3712⟩⟩,⟨⟨Z686,(R (R Z4843 u76 76) u100 100),Z686,Z686⟩,⟨(R Z1577 u63 63),(R (R Z5627 u96 96) u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2825,Z6983,Z2825,Z2825⟩,⟨(R Z3988 u76 76),Z7832,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R Z5027 u107 107),Z1054,Z1054⟩,⟨(R Z1842 u44 44),Z6714,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3339,(R Z7190 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),(R Z4492 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5344 u96 96) u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6796 u82 82),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3568,(R Z7378 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z496,(R Z4747 u76 76),Z496,Z496⟩,⟨Z1401,(R (R Z5518 u96 96) u120 120),Z1401,Z1401⟩,⟨Z2660,Z6894,Z2660,Z2660⟩,⟨Z3778,Z7616,Z3778,Z3778⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4870 u76 76) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1659,(R (R Z5664 u100 100) u109 109),Z1659,Z1659⟩,⟨(R u64 Z2895 64),Z7041,(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4359 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5220,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,(R Z6734 u82 82),Z1931,Z1931⟩,⟨Z3386,(R Z7222 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z342 7),Z4547,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨(R u57 Z2524 57),Z6816,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3606,(R Z7445 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z554,(R (R Z4786 u76 76) u96 96),Z554,Z554⟩,⟨Z1461,Z5579,Z1461,Z1461⟩,⟨Z2683,Z6919,Z2683,Z2683⟩,⟨Z3823,(R Z7713 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z869,(R Z4899 u76 76),Z869,Z869⟩,⟨Z1706,(R Z5708 u107 107),Z1706,Z1706⟩,⟨(R u121 Z2957 121),(R (R Z7068 u80 80) u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4078⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4422 u96 96) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5259 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3456,Z7265,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4639 u109 109) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5413,Z1346,Z1346⟩,⟨(R (R Z2582 u54 54) u58 58),Z6837,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3658,(R Z7492 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4811 u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1499 u125 125),(R (R Z5605 u96 96) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2757,(R Z6939 u80 80),Z2757,Z2757⟩,⟨Z3862,Z7769,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z948 84),Z4948,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1759 u100 100),(R Z5776 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z3046 121),Z7100,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4218 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27598 ok27598)
