import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39484 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 15944730714125) (lf 819740902544556060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819243169) (lf 100064014762038) (lf 12819243169) (lf 12819243169)) (node (lf 15772442819) (lf 7969903248337021779988) (lf 15772442819) (lf 15772442819))) (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8338730055520019054755) (lf 117653515960360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 126457528238156) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 891813892429758502) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187981) (lf 14228217940) (lf 1187981) (lf 1187981)) (node (lf 1417261) (lf 900814488306352172) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 125352379547748) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 8560289168072744091736) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7896026202252887867526) (lf 7896107267041817853976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 102262634922036) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 6272559594774731063308) (lf 48933972287513) (lf 48933972287513)) (lf 3293463))) (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 900805695837372444) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 12483280954) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1044917583901917206) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 125353654517800) (lf 1155085) (lf 1155085)) (node (lf 56627600613411) (lf 102262098051112) (lf 56627600613411) (lf 56627600613411)) (node (lf 99740291233317385855918090) (lf 14227996756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164155175485482) (lf 999900283755282474) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013723795) (lf 917515) (lf 12013723795) (lf 12013723795)) (node (lf 95119165653132) (lf 7896044227642150830124) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522516036) (lf 6124985639985762959368) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1693419988264484952)) (node (node (lf 88520954929301) (lf 981868289167409176) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322647) (lf 116555749425204) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6125039685380314759180) (lf 1794139) (lf 1794139)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 954873079682203720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 828753601639006240) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 102263909990452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 22542605918217) (lf 112158239719464) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 14362280022) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1044939579503476798) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 86321931657363) (lf 6346382606463792283672) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 954857687056285740) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 828752500516749320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211)) (node (node (lf 119307817394313) (lf 85769960357916) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276699) (lf 1032244) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 8560262104693537964044) (lf 120410617757850) (lf 120410617757850)) (lf 3391797))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 725166411895472272) (lf 85770363600924) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486466157489772093574) (lf 8634112164368642523208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 7969741127546529169444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 100064014286859) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 917544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 128658162139236) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713640) (lf 1071978769453793374) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 47832446984211) (lf 774702702281457688) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686289) (lf 1035922480751755308) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 999900281473581064) (lf 135804653068439) (lf 135804653068439)) (lf 3293453)) (node (node (lf 120407194837147) (lf 819740897712701468) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 918834387998048310) (lf 69823216705567) (lf 69823216705567)) (node (lf 1004422578034032798) (lf 7969714097152671875092) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 88521223397517) (lf 8486340029205837201436) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515697) (lf 8633995063081749282874) (lf 1515697) (lf 1515697)) (node (lf 55531981545509) (lf 8560289130689348747284) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528894308389) (lf 128649974415400) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 13691240524) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 1044936279760633894) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879587985) (lf 117656200593419) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 11543150636) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 128650914431082) (lf 14698586323) (lf 14698586323)) (lf 8121147479)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957927) (lf 981894675969933364) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048106303450790821912) (lf 666609715228344332) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195163))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 4228112407) (lf 918820093407363100) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 102262635364410) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780423) (lf 8781650060673777647638) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136398098442) (lf 9329049640) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120682653817520134) (lf 963880277192015912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 1035944470044786772) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 101166881472560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 1106046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8633913990591875072044) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 5903633718300100444168) (lf 119311307530389) (lf 119311307530389)) (lf 69826438225983)) (node (node (lf 88520954929289) (lf 10201464856) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1035945568885194804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 7305631306099873546252) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3391851) (lf 2483200005) (lf 2483200005)) (node (lf 10625473221738958618640) (lf 10469965852) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821735768159698950) (lf 963880279876485192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 972878685319921696) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 126453166161972) (lf 647199) (lf 647199)) (node (lf 57727112241161) (lf 116556286296104) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758972044) (lf 1035945570495938646) (lf 13758972044) (lf 13758972044)) (node (lf 110621361578709332567638062) (lf 127555697705028) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117108525703317) (lf 8633778871607937433624) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 119858310889516) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 828753600028393480) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 7969714099905612644488) (lf 6862963500321660567580) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466155454618) (lf 125352782102580) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451415) (lf 7969669061156398088212) (lf 69825364451415) (lf 69825364451415)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 3422855203) (lf 900814488306286632) (lf 3422855203) (lf 3422855203)) (node (lf 57729259987013) (lf 1053952272424058952) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 8560081973902582349860) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695919) (lf 12482723851) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 125351842578472) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 128658296356966) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7969885257028256448574) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 837753097467363352) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 837769590141796404) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 7305766411889671651336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303)) (node (node (lf 102815008776339) (lf 963856087936040988) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251522628260181950494) (lf 963870383869182006) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806339) (lf 8560027921910960783380) (lf 6778806339) (lf 6778806339)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 87971467575444) (lf 837755301054070812) (lf 87971467575444) (lf 87971467575444)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 8560027923010472411158) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 83571339624459) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 12214255656) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 117661971955796) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638233288) (lf 8560262118987189125158) (lf 15638233288) (lf 15638233288))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 11068262641749675245580) (lf 94565516607532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134467) (lf 5682227753418909384712) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 48930482233367) (lf 954846691403137048) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 109958679560244) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764505) (lf 8191020978444014092300) (lf 119311441764505) (lf 119311441764505)) (lf 3326235))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 954848890426392604) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 8633995070778330677320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118569510) (lf 720660607338283034) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112710479126669) (lf 837764098019508268) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298467) (lf 109958679560232) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 116556286525524) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207784521898) (lf 7969849220534656024624) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 29139004497941) (lf 125353654616164) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 7896107278036934131756) (lf 4228243499) (lf 4228243499)) (node (lf 14295908500) (lf 8559964864919107715080) (lf 14295908500) (lf 14295908500)) (lf 3162371)) (node (node (lf 119307280507017) (lf 774704900767809564) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 1035947767908483124) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287405265141786) (lf 828755799320117260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 1297054836503805968) (lf 1026906485403975708) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 118211393167559) (lf 126457259802696) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 972865486348386336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 9060728884) (lf 1187975) (lf 1187975)) (node (lf 57727649128457) (lf 1026938369496236072) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 128657491050586) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1044943977549987910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822122132367603810436) (lf 837753097467265048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 128654404042796) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 828755799051681800) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 7969822190145161560200) (lf 8043555121041219354652) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483381) (lf 8456634420) (lf 483381) (lf 483381)) (node (lf 105785658223678075989245982) (lf 828747003763834900) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391803))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (node (lf 11476967587) (lf 1053936877918584872) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 116561923440716) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 8560262117887677497380) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 102263910498362) (lf 2214731789) (lf 2214731789)) (node (lf 129204361715875) (lf 126452293746728) (lf 129204361715875) (lf 129204361715875)) (node (lf 13826097352) (lf 15704391786) (lf 13826097352) (lf 13826097352)) (node (lf 679987) (lf 1044953867785797700) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 83570400329752) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 100063074762804) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8781623031379431981064) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 12214730806) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 828755799856988180) (lf 7181459491) (lf 7181459491)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 8486403079600620503068) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 126456320278586) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603428) (lf 972878684648833046) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1155211) (lf 9328558120) (lf 1155211) (lf 1155211)) (node (lf 1026915284114751620) (lf 963872580610506792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 981901274516242516) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098570) (lf 7305703380186586021930) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 5534689829625983565832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781975)) (node (node (lf 48929945329673) (lf 8412679151501408124952) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 112158239719476) (lf 105015642841239) (lf 105015642841239)) (node (lf 977398781112287384) (lf 6125012663782550487052) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 8634040082585348653084) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 891813891624452122) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552835717) (lf 94566456066059) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981061849222) (lf 981896874993221672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 125358687682646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 8781623053369664536624) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 126453166309478) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 7969714090555602108424) (lf 52232775720983) (lf 52232775720983)) (lf 3252619)) (node (node (lf 101715094446217) (lf 10469310492) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 15435874356) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 972878683977744396) (lf 120410684874907) (lf 120410684874907)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 88521223381137) (lf 1053928082228723740) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023109831) (lf 13422805064) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 8560289137286418513952) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 1035927979182309430) (lf 1302667) (lf 1302667)) (node (lf 1400875) (lf 1035947767908483112) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1035947768579670106) (lf 1695947) (lf 1695947)) (node (lf 131407344681134) (lf 999917876880851032) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 954848893111279748) (lf 10200875032) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11215841098488869093392) (lf 8486529189186280128556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 855785093397463048) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 8633850931400998748188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434205) (lf 8633977046484216512566) (lf 434205) (lf 434205)) (node (lf 1004422578034032798) (lf 6493974571253223391252) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277119))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 100059182432296) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 117661435084876) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 7969786164642314584102) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288604689) (lf 13422878792) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 8456634408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13826064528) (lf 1032304) (lf 13826064528) (lf 13826064528)) (node (lf 2023603) (lf 8781623065464292442182) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 1026922976333217844) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882121) (lf 5682263784414951669772) (lf 66526426882121) (lf 66526426882121)) (lf 3162391)) (node (node (lf 1286173) (lf 85770363109404) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 1035927978309894198) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 1044936278552674324) (lf 15369789603) (lf 15369789603)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 18143888187405) (lf 7822257242551085383708) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564849) (lf 100064014827574) (lf 1564849) (lf 1564849)) (node (lf 15772442787) (lf 8191327227616722354196) (lf 15772442787) (lf 15772442787))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351717) (lf 426024) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 128656551526476) (lf 13490512009) (lf 13490512009)) (node (lf 108807456308923179341512744) (lf 909828290939273254) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715081) (lf 116556688949259) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 954857684640104492) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1053968764695822438) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8781650096957661364312) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578662) (lf 102263037575220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 6493920523659648335884) (lf 66526426865689) (lf 66526426865689)) (lf 3326231))) (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 1017928978064261315) (lf 1026922978078392378) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029942616135) (lf 8560262110191096102934) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 126453166161960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540153895) (lf 102263037575208) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 14228062292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 1044936280029069354) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 1106040) (lf 14161207443) (lf 14161207443)) (node (lf 96768634421388) (lf 8043618180232095678508) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531272257522515988) (lf 6493920521460625080328) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 206716307161192)) (node (node (lf 84122774184073) (lf 125354526933016) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 116556286296116) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 6493974566855176880140) (lf 52232909905995) (lf 52232909905995)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 126454307012636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 954873080219074632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 855785095008075808) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 1105972) (lf 253969) (lf 253969)) (node (lf 57727112241189) (lf 112158642372648) (lf 57727112241189) (lf 57727112241189)) (node (lf 182524098199620) (lf 14362329174) (lf 182524098199620) (lf 182524098199620)) (node (lf 61030076833839) (lf 108863999754308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108257235091) (lf 702645108243398680) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 954857687458938924) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 119309428072601) (lf 85770363011100) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911211163) (lf 1035953265466703924) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 5903633724897170210836) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473717))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 85770363666460) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1035937872975020104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 8560036937906308562980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 963872580610506763) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 983080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 15301738596) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138928) (lf 1071984267011932264) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 47832447049751) (lf 7822194189957278826520) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318457409680) (lf 1053936878321745964) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116066455) (lf 1044936277747367944) (lf 135804116066455) (lf 135804116066455)) (lf 3326221)) (node (node (lf 102814874558611) (lf 837755296490618908) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 116560447045686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 8560009907512451268628) (lf 1859683) (lf 1859683)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3391829) (lf 548871) (lf 548871)) (node (lf 86322065875085) (lf 8633913981795782049820) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 116560715481146) (lf 1515681) (lf 1515681)) (node (lf 57731139018789) (lf 828750302432985110) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 900803497552822404) (lf 85771235328007) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528894341157) (lf 7516618792) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1053954470507790412) (lf 15638143177) (lf 15638143177)) (node (lf 15638249700) (lf 1071957877524906022) (lf 15638249700) (lf 15638249700))) (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 1026915279751774252) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 128651317149802) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 13745439023113) (lf 8412670144302153367576) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 13422362676) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 7305577262904345001996) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244315))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 102263038083130) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136196747268) (lf 9329115176) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811120685952419553286) (lf 13422362664) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 1035944470984310868) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 891813893100847152) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 837764096207568940) (lf 4228259887) (lf 4228259887)) (node (lf 14497259730) (lf 828744803935240200) (lf 14497259730) (lf 14497259730)) (lf 1720444884563640414)) (node (node (lf 101715631349911) (lf 10201530392) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 117655261069364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 7969714092754625363980) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (node (lf 1297054836638056472) (lf 10470015004) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 113812943986883) (lf 119860189937736) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 999900283084193824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 9329049652) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 116556688949288) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 117655798153302) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 130854232637508) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108257235077) (lf 702645112269930520) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 981879284820557868) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 7969741112153366380552) (lf 122610110881991) (lf 122610110881991)) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 7379472334386467536924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466155389082) (lf 126451354222644) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418639) (lf 8559964871516177481748) (lf 69825364418639) (lf 69825364418639)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 11543085096) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 109959216758856) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243881) (lf 972878685588357156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842271574581133446) (lf 12483387450) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204227498147) (lf 125352379449384) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 15435956326) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 8560262132181328658494) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 10200973336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 954863182198259764) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 7969849198544423469064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260687)) (node (node (lf 120409073901723) (lf 981870486713958428) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 125356540198966) (lf 12819325111) (lf 12819325111)) (node (lf 6778806307) (lf 6494001592850987663380) (lf 6778806307) (lf 6778806307)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 87971467575436) (lf 7822320292945868685340) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 828753600967917590) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 221195) (lf 10470121500) (lf 221195) (lf 221195)) (node (lf 125905692565637) (lf 100063611633704) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 963886876543598676) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 8781623047872106397734) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 94566053478444) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 5903588682303826657288) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 48929945346057) (lf 954846691940007960) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 109959619084340) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 8559955859918876213260) (lf 119311441666201) (lf 119311441666201)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 954848890963263516) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 918844282663174216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777123) (lf 7305631313796454940698) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 11543830572) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875364007) (lf 109959216431144) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 116556689178708) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 8781541988576371720240) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46731190542357) (lf 125352782102539) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 8043681230626878980140) (lf 7449468971) (lf 7449468971)) (node (lf 14497259668) (lf 5903651732698609958920) (lf 14497259668) (lf 14497259668)) (lf 3187075)) (node (node (lf 119309428007063) (lf 85765396955164) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416630936) (lf 119854284357684) (lf 12416630936) (lf 12416630936)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631641) (lf 8634112140179386712092) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486189767) (lf 128656283091016) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 7969885240535582031904) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 8456142859) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331929636) (lf 117655797940264) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 14630649946) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877774) (lf 1071965575314260038) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954848893111279762) (lf 954846689523728408) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695688745) (lf 11543642156) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 828759097586614280) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 102266795671606) (lf 483373) (lf 483373)) (node (lf 122610245099727) (lf 693635711039127572) (lf 122610245099727) (lf 122610245099727)) (lf 3162431))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 12013838499) (lf 94565516541992) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 8486457149184428113996) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227497) (lf 8560289139485441769508) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 102263642112058) (lf 3288473613) (lf 3288473613)) (node (lf 129205167055019) (lf 128650377510952) (lf 129205167055019) (lf 129205167055019)) (node (lf 113263389507728) (lf 15704457322) (lf 113263389507728) (lf 113263389507728)) (node (lf 1666396739890462770) (lf 1071975465952673860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615985504407) (lf 83570937200664) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 100063611633716) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 8560289124092278980616) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)) (node (node (lf 8043618172539944263818) (lf 1053928081825628188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 12214796342) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 8633977032190565351452) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 128655343566906) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 999900282413105174) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1269899) (lf 100059182333963) (lf 1269899) (lf 1269899)) (node (lf 125355399856260) (lf 12482723880) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 125358553464916) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 101166478819370) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 15704580202) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 100067101294636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 5682263782215928414216) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 48930482233353) (lf 8486466127796380549144) (lf 48930482233353) (lf 48930482233353)) (node (lf 100617327796375) (lf 14227767348) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 828747003226963980) (lf 119311374647448) (lf 119311374647448)) (lf 3293473))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 963856089681149980) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 8412670170690432434248) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 999900282681540634) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 100059182432267) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035927981531652230) (lf 13690830888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 126458199326806) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929871) (lf 8560289146082511536176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801122309) (lf 128652189499498) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 918828890037256236) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8560009900915381501960) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 119307280490633) (lf 1026906483658653724) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 15704342580) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 999900281742016524) (lf 122060489244874) (lf 122060489244874)) (lf 3211569))) (node (node (node (lf 738671712145571973) (lf 3408241) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813401) (lf 1053928082765594652) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 1026930673720262728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 8781650066171335786528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 1053942377691824182) (lf 1433739) (lf 1433739)) (node (lf 58826892337187) (lf 15301640232) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695943) (lf 1053962167089184858) (lf 1695943) (lf 1695943)) (node (lf 131407076245678) (lf 1044953873154637912) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 1026904284635398168) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 1026915280557473836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 101164197117960) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 85232590957989897477251082) (lf 774704905331245084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 368669) (lf 900819988549009462) (lf 368669) (lf 368669)) (node (lf 122610177982622) (lf 828750302298767380) (lf 122610177982622) (lf 122610177982622)) (lf 3309887))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 102258474123304) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098123534404) (lf 8634040108973627719756) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642313) (lf 8560081975002093977638) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731940489) (lf 109960491827272) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 8456699944) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13691846800) (lf 1032312) (lf 13691846800) (lf 13691846800)) (node (lf 1859795) (lf 8560289158177139441734) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 8486340027006813945880) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 1035930175722176564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 5903624713299868942348) (lf 48934106505241) (lf 48934106505241)) (lf 3211543)) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 1053942376416755766) (lf 12819308721) (lf 12819308721)) (node (lf 15772475619) (lf 1071957876316946452) (lf 15772475619) (lf 15772475619)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 1946329101) (lf 102265050841116) (lf 1946329101) (lf 1946329101)) (node (lf 1564833) (lf 109963645616186) (lf 1564833) (lf 1564833)) (node (lf 8634112179769926238370) (lf 8560262109091584475156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 13691125836) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751456828358694338600) (lf 972878685722574886) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456905) (lf 14362402902) (lf 11879456905) (lf 11879456905)) (node (lf 3288703019) (lf 963864884029063212) (lf 3288703019) (lf 3288703019)) (node (lf 6107586627) (lf 126451891175526) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 8781695132953935151192) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 112160387203096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 918844280247222324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 828743704692031500) (lf 66526426767385) (lf 66526426767385)) (lf 3490073))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 4228112411) (lf 8486421093999130017820) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1035930177333149754) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 8781623039076013375510) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 128652189450280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 14228111444) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 1071957877793341482) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 983051) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 7969660047360073564168) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 206716307161176)) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 116556688949300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 828750301761896460) (lf 52232909840411) (lf 52232909840411)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 128653330300956) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 954873080621727816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 101165807730720) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 1138740) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524098150412) (lf 1026938370838528086) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826438291535) (lf 118759604551748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 117659287601196) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 8560027915313891016712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023)) (node (node (lf 119309428007049) (lf 774704901304713244) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816351084699) (lf 125351842578484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 828744804740546580) (lf 1826911) (lf 1826911)) (lf 3506485))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 94561490010152) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1035937873914544200) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 828759099465662500) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 1032232) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 15301804132) (lf 16040714443) (lf 16040714443)) (node (lf 202317723664432) (lf 891817184522174526) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 1053936878858616876) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1071957875511640072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383)) (node (node (lf 120407060603027) (lf 900805692213329948) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070832476190) (lf 8634031089679745056822) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913040483) (lf 6125057704176870785044) (lf 6913040483) (lf 6913040483)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 88521223348365) (lf 837755300114546716) (lf 88521223348365) (lf 88521223348365)) (node (lf 1450145) (lf 8634031091878768312378) (lf 1450145) (lf 1450145)) (node (lf 1603338648727339076) (lf 7969714098252183502870) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 900803498022609030) (lf 83571943735320) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88253503491431971867082756) (lf 8053489704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270217) (lf 1053954471447314508) (lf 14564270217) (lf 14564270217)) (node (lf 128108541542600) (lf 8191246172719034187814) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1450129) (lf 119855223881739) (lf 1450129) (lf 1450129)) (node (lf 26941055082509) (lf 1035922479140732972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 8456700016) (lf 14295916691) (lf 14295916691)) (lf 8523800679)) (node (node (lf 48929945346069) (lf 8486457120597125791768) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 1026930672914726964) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601361141784) (lf 7453151215494289850380) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3277083))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 112163608428616) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 6493974574551758274586) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 86321394720901) (lf 8456044555) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120685952352403462) (lf 1026930672914726952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 1053958868554301524) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 972878686393663536) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29138736029715) (lf 1035953267949748324) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 837764096744439852) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 7305586267904576503816) (lf 118761551708308) (lf 118761551708308)) (lf 1720444884563640382)) (node (node (lf 119307817394327) (lf 10201579544) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 117656200593460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 828753600296828940) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 1297054836638056464) (lf 1026906484464451612) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 118210990497987) (lf 981894678385999944) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941351) (lf 1044936279357980704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 9060679732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727649128485) (lf 981902372551442472) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 125358956118106) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 972886383511928902) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108525670533) (lf 702645112806801432) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 8560036922513145774088) (lf 135804653084887) (lf 135804653084887)) (lf 3178761)) (node (node (lf 7969822186296669536392) (lf 7822194192156302082076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816283967642) (lf 126452293746740) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913148743045081579550) (lf 6125012668180596998164) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 3422904355) (lf 1026915279751708712) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745223) (lf 109959619412040) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 1044936279626416164) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 126451354222632) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214409) (lf 15436021862) (lf 13893214409) (lf 13893214409)) (node (lf 811091) (lf 8781623061066245931070) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1035911484024455192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 12214255668) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 8191327221019652587528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293455)) (node (node (lf 120409073868947) (lf 10469408796) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 126456051843126) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 828753600833699860) (lf 7181492323) (lf 7181492323)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 86321998758028) (lf 8043681221830785957916) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 981886980865081402) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 855785094336987158) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 352267) (lf 85770362912779) (lf 352267) (lf 352267)) (node (lf 94569074278532) (lf 100064014286888) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 8560289140584953397286) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 94566456131628) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 18143619751945) (lf 954846692342661144) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 13690830900) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307448473) (lf 8781316788803793485836) (lf 119311307448473) (lf 119311307448473)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 954848891365916700) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115941660810297348) (lf 918844283602698312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643271) (lf 828753601236353050) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293049477) (lf 11543085067) (lf 95118293049477) (lf 95118293049477)) (node (lf 819750800901554310) (lf 109959619084328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 116556689244244) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8191327243009885143088) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029701) (lf 1053968765970890854) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 828747002958528520) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 88520954912905) (lf 837755296490520604) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 119854821228596) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 101164465553420) (lf 122610245066907) (lf 122610245066907)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 10805829789) (lf 1035913683719208988) (lf 10805829789) (lf 10805829789)) (node (lf 127008023060679) (lf 13422690376) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 8560262115688654241824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (node (lf 10920940888539839889416) (lf 117656200593448) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 14630715482) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 999910180299456586) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954846693886673028) (lf 963853888912687128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62125695672361) (lf 11543707692) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 7969786148149640167432) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 50031738740763) (lf 8412490002516081475612) (lf 50031738740763) (lf 50031738740763)) (node (lf 483357) (lf 109963377180726) (lf 483357) (lf 483357)) (node (lf 122610245099679) (lf 7305604288900155785236) (lf 122610245099679) (lf 122610245099679)) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 15235063971) (lf 94566053412904) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 954875278705459276) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 828755801064947750) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731785) (lf 102263037575179) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 128650914381864) (lf 129205167022243) (lf 129205167022243)) (node (lf 113263389507728) (lf 15704506474) (lf 113263389507728) (lf 113263389507728)) (node (lf 2023651) (lf 8191327255104513048646) (lf 2023651) (lf 2023651))) (node (node (lf 118208171548823) (lf 83571339853848) (lf 118208171548823) (lf 118208171548823)) (node (lf 837769598262853778) (lf 100064014286900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 8781650052977196253192) (lf 66526426882133) (lf 66526426882133)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 85769423585308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 12214845494) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 7969786154746709934100) (lf 15772459235) (lf 15772459235)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 900805694897848348) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 12483166266) (lf 15235342531) (lf 15235342531)) (node (lf 15369781412) (lf 1044936278686892054) (lf 15369781412) (lf 15369781412))) (node (node (lf 1400971) (lf 109960491499560) (lf 1400971) (lf 1400971)) (node (lf 125355869642884) (lf 1035930175722176552) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 126458065109076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 891813892698193962) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 15704342539) (lf 14161191059) (lf 14161191059)) (node (lf 96768634470564) (lf 819749698637578284) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972369477) (lf 5903624711100845686792) (lf 48933972369477) (lf 48933972369477)) (lf 16577650871)) (node (node (lf 10330573015638421454868) (lf 963853891194765336) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642742935) (lf 1035944469373550644) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374549144) (lf 693631312992616460) (lf 119311374549144) (lf 119311374549144)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 963856090620674076) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 8486457146985404858440) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 1044936278955327514) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6346382602072256233604) (lf 100064886702132) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 1053954470104891432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 128657222615126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574823) (lf 8781650074967428808752) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 128652189565034) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 6125057697579801018376) (lf 52232641470487) (lf 52232641470487)) (lf 3285391)) (node (node (lf 119309428007061) (lf 1053928081825529884) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834533905444192282) (lf 917556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060489244826) (lf 1044936278015803404) (lf 122060489244826) (lf 122060489244826)) (lf 3244337))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 10805813393) (lf 1053928083168247836) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 1026930674257133640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 6494001601647080685604) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 100064887177270) (lf 1695883) (lf 1695883)) (node (lf 58827831877675) (lf 15435874344) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 119855224062042) (lf 1827023) (lf 1827023)) (node (lf 1076488969238724782) (lf 1071975470918910040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238650343447) (lf 83570400231448) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914795094032) (lf 1026915281094344748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 891813890416492552) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 774704905868115996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 900819989488533558) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 720657308803399700) (lf 122610177917086) (lf 122610177917086)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 112155286732840) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098123534344) (lf 8634058123372137234508) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642281) (lf 855785095410728998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 13690830855) (lf 10805715085) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 819749693805723692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 1035953266137808996) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 8633913979596758794264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1053944574500094004) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 6051198665889813790732) (lf 66526426882073) (lf 66526426882073)) (lf 3227927)) (node (node (lf 18143888236557) (lf 8486322014807327686684) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 1053942376819408950) (lf 12819308705) (lf 12819308705)) (node (lf 15504007363) (lf 7969849205141493235732) (lf 15504007363) (lf 15504007363)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 88521223397525) (lf 8412553052910864777244) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416589985) (lf 112162668904506) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 8781623037976501747732) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 13691191372) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608659657) (lf 999900283486847014) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187977) (lf 14362435670) (lf 1187977) (lf 1187977)) (node (lf 26941055131661) (lf 981879282806980652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 126452293894246) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 8781695136252470034526) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 918817895323631640) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 954873077803057204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691760790363645214744) (lf 7010429357724455305228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 6375596059) (lf 8633995046589074866204) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1053944575440011322) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 8560289131788860375062) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 7516520459) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 8634112170965712289876) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 8781541985277836836906) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 1138808) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 8486340038001930223660) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 8559955857719852957704) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 206716307046488)) (node (node (lf 119307280507029) (lf 128653061865496) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 14362001460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 720652910756888588) (lf 50033349713947) (lf 50033349713947)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3359083) (lf 4630618117) (lf 4630618117)) (node (lf 10625473221738958618640) (lf 10469900316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821735768226848774) (lf 117661166649416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 891813892027105312) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 125351036878859) (lf 647185) (lf 647185)) (node (lf 57727649128487) (lf 1053958868151468072) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980237) (lf 1026938371241181270) (lf 13758980237) (lf 13758980237)) (node (lf 110620845065368920025317422) (lf 122058139484228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 8486204919017992585240) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 963864886713696300) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 6494001586253917896712) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 6715389547731715719196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104466155454634) (lf 125352379449396) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909938767) (lf 7305586274501646270484) (lf 52232909938767) (lf 52232909938767)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1053952271484534856) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 7969786163542802956324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 1035953265466703912) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 15301853284) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 972881979022803006) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 774702707247513624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 94566053969964) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 855758700554993672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211535)) (node (node (lf 120409073885339) (lf 954848888547082268) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719070564040734) (lf 117659958689846) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 6493992585651732906004) (lf 7181475939) (lf 7181475939)) (lf 3342661)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 720662262378037388) (lf 837755300651417628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104465954111648) (lf 8043744288718243676218) (lf 104465954111648) (lf 104465954111648)) (node (lf 1603338648727339044) (lf 8560009908611962896406) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1138699) (lf 10201686040) (lf 1138699) (lf 1138699)) (node (lf 88255274378863047984037892) (lf 8456142888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 112158642733132) (lf 15638012041) (lf 15638012041)) (node (lf 15638249672) (lf 8191327237512327004198) (lf 15638249672) (lf 15638249672))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 3288702989) (lf 1053936877918650412) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 18143619768329) (lf 8634031073187070640152) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 1035937872303685684) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 7969660049559096819724) (lf 119311441764553) (lf 119311441764553)) (lf 3293467))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 10805829787) (lf 8634031075386093895708) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943860034904130) (lf 8486421118188385828936) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214782563847118798886) (lf 828750302701420570) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293082253) (lf 94567328546860) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617059360931) (lf 1053952271081603112) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416439491) (lf 1053958869493825620) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857655943338) (lf 1044936280431722544) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801122323) (lf 1053967664244621323) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 837764097147093036) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708308) (lf 7969669054559328321544) (lf 118761551708308) (lf 118761551708308)) (lf 1720444884563509310)) (node (node (lf 101715094462601) (lf 83570937692184) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 14630469684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 7969741114352389636108) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 1297054836638023696) (lf 1026906485001322524) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 127007083520195) (lf 125357748158536) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 1071957877122252832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 9329115188) (lf 1187979) (lf 1187979)) (node (lf 57727112224777) (lf 14362001448) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 126458467762266) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 999907981276201030) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 702645114753925252) (lf 702645113209454616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8781505959783715651750) (lf 126455380754476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 8781397851398063046664) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 7969822190145161576584) (lf 7895981168451274506268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855786745484361882) (lf 8053981236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357382577569822) (lf 6493947549655459119124) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522871))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 22541129293829) (lf 22541129293829)) (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 109959619477576) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 8560145024297365651492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 102263642062906) (lf 1140957193) (lf 1140957193)) (node (lf 102816082649251) (lf 126451891093544) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758963857) (lf 15436071014) (lf 13758963857) (lf 13758963857)) (node (lf 811059) (lf 999917870841004100) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 1053925882802372632) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 1035927976698888244) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 8560262102494514708488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 1026906483658752028) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 128655075131446) (lf 12819325087) (lf 12819325087)) (node (lf 7181459523) (lf 7969741118750436147220) (lf 7181459523) (lf 7181459523)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 87971467526284) (lf 109961632350236) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 125356808634426) (lf 5033746499) (lf 5033746499)) (node (lf 15571132642) (lf 101165136642070) (lf 15571132642) (lf 15571132642))) (node (node (lf 614411) (lf 3489988619) (lf 614411) (lf 614411)) (node (lf 125355869642914) (lf 954865381221548072) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 8486484175180238897236) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 8781650069469870669862) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 6863008545114027376684) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7969624018563054534664) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 48930482233365) (lf 117657945423896) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841255) (lf 112157702848564) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311374647496) (lf 7969669056758351577100) (lf 119311374647496) (lf 119311374647496)) (lf 3244321))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 117658213859356) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 8043735289215570313288) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643239) (lf 101165405077530) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479093893) (lf 1053936877918584843) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035923583015338118) (lf 954875276826345512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 119861129461846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 8560262124484747264048) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801155093) (lf 126453166243942) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 900814491930394668) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 828750301493461000) (lf 52232775721031) (lf 52232775721031)) (lf 3219847)) (node (node (lf 119307817394325) (lf 954848888546983964) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341787) (lf 15301640244) (lf 4228341787) (lf 4228341787)) (node (lf 122610245001371) (lf 891813890684928012) (lf 122610245001371) (lf 122610245001371)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 10805829785) (lf 1035913684658733084) (lf 10805829785) (lf 10805829785)) (node (lf 127008023044291) (lf 13422755912) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 8781623044573571514400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 1026920779927552054) (lf 1695889) (lf 1695889)) (node (lf 10920940892388331913224) (lf 14630469672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449862223) (lf 14630764634) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 1044946176573243466) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 981868287690604568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62125695639569) (lf 11543756844) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631495) (lf 8560081958509419560968) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 8486276978811053899804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434221) (lf 8486403093894271664182) (lf 434221) (lf 434221)) (node (lf 122610177982670) (lf 6125039689778361270292) (lf 122610177982670) (lf 122610177982670)) (lf 3244351))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476983971) (lf 94566456066088) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 954875279644983372) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 828759099599880230) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473609) (lf 954873077803057159) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 8053981224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13826097296) (lf 983152) (lf 13826097296) (lf 13826097296)) (node (lf 2023635) (lf 8560262136579375169606) (lf 2023635) (lf 2023635))) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187605) (lf 12482723892) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603545) (lf 5534689831825006821388) (lf 48934106603545) (lf 48934106603545)) (lf 3326229)) (node (node (lf 8043618172539877081226) (lf 85769960456220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1026920778115612726) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 972878684514615316) (lf 15369789635) (lf 15369789635)) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 900805695434719260) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 12483231802) (lf 14161633475) (lf 14161633475)) (node (lf 15571132580) (lf 1071957876451164182) (lf 15571132580) (lf 15571132580))) (node (node (lf 1663115) (lf 1105960) (lf 1663115) (lf 1663115)) (node (lf 1368103) (lf 1053944574500093992) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 128657088397396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 972878685991010346) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 1106032) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 7379535393577343860780) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (lf 135805122822326)) (node (node (lf 10330573011789929414664) (lf 119856968712216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 1053958868151468084) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311240331416) (lf 7305604284502109274124) (lf 119311240331416) (lf 119311240331416)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 119857237147676) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 8634031099575349706824) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 8560027928508030550048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7526974222789667537028) (lf 102258474123275) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663461) (lf 112157702848552) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 14362214486) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 999903583229689918) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 128651317035019) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 8486457131592242069548) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 101715631349897) (lf 85769423487004) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 983092) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 7969849200743446724620) (lf 122060489179290) (lf 122060489179290)) (lf 3309873))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 10805780625) (lf 85769960947740) (lf 10805780625) (lf 10805780625)) (node (lf 8486466154191170060422) (lf 1026930674659786824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 828753601907441700) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 100064887242806) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 15704342568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 126459138850916) (lf 1958095) (lf 1958095)) (node (lf 62129856913457) (lf 1044957171689521246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447000599) (lf 83570937102360) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 1026915281496997932) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 972878683709308936) (lf 122609976533143) (lf 122609976533143)) (lf 3260685)) (node (node (lf 102815008792731) (lf 774704906270769180) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 918834387595395126) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609909481630) (lf 7305631310497920057364) (lf 122609909481630) (lf 122609909481630)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235113123) (lf 116553870114856) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 125358016593996) (lf 14564270279) (lf 14564270279)) (node (lf 62129453998121) (lf 101166210383910) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 837764092583641132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 1035953266674679908) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8191327257303536304202) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 7822320290746845429784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307680279) (lf 102262098051124) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 2214830107) (lf 819740901605031964) (lf 2214830107) (lf 2214830107)) (node (lf 1564857) (lf 100063612108854) (lf 1564857) (lf 1564857)) (node (lf 15504007331) (lf 7969885233938512265236) (lf 15504007331) (lf 15504007331)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p39484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a839c697094541c61be82b4a0df0b44238873980ba1ce2836c73f088d40560c79014a0d71d9406650699f8e0a9a82ed05d0199219643e88650de5419e02e82c1007e01e2832c3bb07c5418e0c780f5058a0ca47ea506180ba010423b807aa0bf086482f4fd580ba401441587a7054a004c0028fd4a00b01743aa878120093fd67fa82aaa0bf1ca41f3505d8ed61f6642987d89fb303347ec824ea0b73fe43c547378032033439b87348f6720ac3d94fdd813a3f7282cc067047e153c0bf47e590d21f9282bc29b20ab09c418f47f38fba1fca829c82b0f1d1e7e3cf80cca0a3015c18b904f84e20a52826c76701991cf61dd80cd0e7a075a825d01d048d3f9e1378fe6a093017407780a300f6411e3a8875ca08b04540b242df87760b7a7dbc0691f6d410e2808520a083025416f503fa06a40f616987ab10e540ee1e88b288fa321f43e8501580ba03d410e824702ca3fe43cb47618f6620ac3b04a0b87a2282a5cfc09901fe0c6480a496f929225bc5cf813313e525264a48131026e28ba4a4c98f0272252281cc33d05691eae43087aaa003034c06f9000a06f0f5c5944fab8a02160c7d547478e8e203a7dbc33d1f6d40d63828722a067220c40ec87d10393dae35a865490df21c4437476d8eda0332405c87d10152a2654f83d115111eb63d68f6b06b140c611c83f8a05f198c795487f910221fc7d147738ee621ec3a7502d820606a4042502b89be03aa814c4eb0bb91d0e07d874293930f444e44fbd81a603647de502780ce08f41c7817c8d8b01843b587a5019a1b14156502590f21eb2811c3d116293dde0298f76a04309ac31582aca03f21a43d1501d8f2e1d464348750a037063c123501980be03347fb816ca02f039c1fc475b90f61d6a7e0cfc106b5405602b80bc8f5f21ec3d74ff59fea1e8a804c06120113fc610d81fd019a02943cfc76510f21d623a1c099009e02f239fc7f3019a1d0c3b747338f3e1e9c399873f0e9a1fc47f850138ed2033239cc0cd0eca1da439987390e9a1fb47f8cff100f9404606684430ed2403e43487eca01b1e9c41587f0a017138c2f0500984d60a9a803c4170a7e1122802c07900060592801c0531e851eee05183590eb621ec3dd500180a202127ffc09f1ffb13640754ffb9fee03327f9cff301993fe6434877c9fef1df47fac8690ed13fce3b58f6302c91efe39f87be9fe3001c2214fef80ae0a523bcc8790ef13fb60c380849fd7017c01f80f5031e3fa603c8fbf819a3efc3a64fe7869201a41c682b48f1b214c3c64fe5851232e27e8cfd10f3d3f8e11181649fc321e43cf4fdf80ca02123c4c87b0f113f7613882fe8fd321e43f44fdb819a1cf63c4873790f61d9a005c1d90f121e3439b873d0ece1ffc066800b09393f667df879283e7026c0f94fd7822e05f23bfc77f10a61e927eac16500f23f4e3bc8fd190f21d327e7c247027a1e547e6c87b0ee50a7604e829c9eb3027c7ac4fcb8e7e1e9a7e4c883109321f44244fc78f4e033439f876c853b0d1417d4297852e008414e41f7813607da7e2c26b054907de08f81f69f870d647e0c0cd0f723efe43c87649f7b015405e4fbb81a603541fc4fb980d20d247dbc26f0569022e032808a90bf01a41a4826f056d1d163a2885e9f6b1c143968f1d9e3a1c827d9c023006a0a527d8c09b03ed3c863828f209f5f15c439247cf8e3a0ec40bb836d07511d263a487ce9f5b09e413d87009f57148c7d4c80f0e4a1d1e3a388749f4f3e6c3a5c74b10fd3e960bb83aa9f471c143974fa190da1f0643e87c08e971d2c43587249f3f1c143924f9d84ea00da7cdc7110e5d1f2644087c89f33141c2c88f97829214b27cac5010a453e4e0af838490cf219c379480d90e220323c2c7470f0915ee03b857b1a5d2026404881b9102206a408c88110213e461e483cb06e20be27c7c031006618127c6c25d0162084a7c5c15f0a853e261a282f69f0f0d0c17c4859886200643f088790e6113ee43f888110b113c627880d709f53e162b98f8389fe14827c0c27304e20f327bfc3c9079a3df604e8271068a0be27bdc55f0aae04a27bcc065020a02127bbc0650922022a7bac11b029d3cee20c8f3a9ee7027c270841909793dc608b814e9edf053c018829a9edb0d6c3cf8f6b90f21ee23e9c8790fa53da606b80e704c13d9e035845d0e32116a7b2c7ef1ec7214c3bf4f6188ba3d7e31a863f0e013d7606e80e3006d09d613982750e01159e38c856700d6138422e4f5b80d6138422d4f5989c612f27abc1c30b3d3d56032810b038212340434f5389d603aa7a8c11d0a313d3e26e8f4d846a17627a5c103046206a41304f49820601940df80849e8f06dc2cf482590f220927a2c1a1022e05427a1c065091e02227a0c4dd09f13cfe032810501113cf61a086da9e77027c27084b68adb15b437b85668bb708d413045d78bb6039c2eb4f3989b63cc279bc23509ba177279ac06509b6120c22e4f3389b6120c22d4f31890613e2797c27705ed3cb624d869c9e571c8c3078f2990da20c643e88309e4f1bfc37b823704720ea2792c49b0b5d3c8e3278f0c9e431c8c78fc72d1e3b21ac78dc88110fd3c66384857d0e493c5e09381f09e2b1bec37b86590ca60d2c15a4f13994215d465f4f118e161c92787c50b0a1a00da786c27706860af2785cbe70af22f52784c2a305a5) (ReplayFast.packedGroup 6 0x404a891c5a103b944861b583cca23f0fbc075511d867e090484b511b84823d4a88cc6db0db2445e2fd86b0a22b163c889c5070a5544462098440a21f14d40bf50c3847a019c861510d82fe00cc22d510b849202943ad8794a21313ac87751078652189436f86c69ea70d347a951058bea1ac2806d00d088d440e3ba875ca20317ec32c50ff8c2a1c0287ec1071e8543ee26d845a8e77059c7b1873aa1f3136c27950f781fa13e287ac5c10bc13db619486250dbe3db415350f3854e1e843d4879d0fe6210c21a84450aea1a12878c53f02d943be1a686daa1db147c09f50eb9f020a52874c1b91fbd439e29a85d8a1cb153c0c150e39fa2422a870c0531fbd437e31390dd8826110a86dc4db08c5436611e90d7822e05f286ac5e51e55434e1a684e901d54346241876aa19f1abc61f50cd8ef23f8a865c75f0f32091a859c0a30ec20b823d6c0950606099c3d650af80f23f4c7f150a7820606d484dc0511fbd1eee0798045061a1eea84cc10b09e542361d6817ea103140483ec4250a4141de0c78fe2875b1c741d343a5874a1be41d65073855641be8068442a0d71ec43ec83e28ed301a43b4400b812e002a3d6c3270f591eee04887baa05b0244816506980c241a27fac0611fe91b1619b86c49fe303c47f84f6180d63d82831c09720dd1cce03187329fd708747f545678ace15a2824c06121650b7e04a82dea0430cac1ae5007812e41ca7b7c0972119174626b85d091030cd4840487d80c6408243dc4cf200d21e6048904890e301647b74869843a42ba433c06b2135218e035909890c3087483b4857843a418a42ac09120f9214e02c829480fb017403e407980ba01e203fc05d00fd01ee02e807a8103017404041d78126075a152c0610549029e04880a68157024405542e1812a0b820ecc09303b1077604981dc888b018c222444380c6110a051c0910145127e04b849e8883018c220444980c61122223c063088d076e04981da8553018415442ad80c20ab2153c061054d0aae03082aa82db017c0b6416780be059a0b4c05f02d105ae02f816a82cb017c0b2449d812e1272250c0970941029604880a48153024405442e3812a0b8a251c097094502160338084909f06ac853484d90e2219a41fc871107d1f3643887cc906721c4419480590fa20123dbc87d0f6d1dd64348774905b21e4835473190f21cc23fcc879109d1f7e43c87f88f8f1f7c3e34823905a208a409c82d1025203e416880e8fef20b43fb484790c22132420c8611081201e43088068feb21843fa483590c220d2379c8810de5211644088469077220441d47dd8fba215a421c7dd108920663ee88188fcf1f743f3482b90562152414c82b1085205e42988288fc7214c40b479990a61e6239ac87b0e691e7643d87e28e8321ec3ce46f390c61bca00cc74100311cee39d80188e6b1cd400c47318e620062825c0f500ba412a864c3bb044a0cc41f1508b80c2422a7f1c11500be3f8a85dc21b2175431e07d804f1fbd423e26d908ea07301a481c4f87813a3e1a7c4c09d1f113dd602c8f749e6701ac7994f39820e3ce2862c10b1e8112de04f84b6818302640604f2380d23c8a15ac069056912e604f84b88977027c25d42bd80d20af215cc06905710ade03482b6857701a415d42ff813a0bfa17bc09d05ed0be604e82f885f7027417d4f2f813a3cba17ec09d05f91176035845c82fb019c0be418380ce060a0c2c0670309021e0328086811b019404640bf813202fa05ec09901790606033818082ff019c0bf408980ca022278bc09b1e2d07c604d81f083df026c0f741f5813607d222fc06b08bd1186035846088b701ac22d4f5b88323d6a79fc0531e7d400e08390029e1b01a478650c3869a40aa3d6c7ad05c143060cd8248a17f019c11881ab02f942f62fb8422a097412c03c4fd78462019c0d08fd6a177024c08981fb03ad42e63008036a16f0cac07c83588efb019c11881a90ef93fb602780fb00ca3fb2822c22500c20e04822505d8f26093a2e3c5c90b8e41741f4446380d6118a85acff90fad41962ee85df20a7143c2e04fc5a00a1f6e41587da8f470cd4030822520ca1e8c7e247a7a0a61e9a859c335044a0eec7e283e90f471e8c43487d690031f744004f7980a63de2042c05101091e1e43c8786a1630244079830d008a028a857c11103120592856c09b0476425a855c2891e5542a62438652a14f01a4118839102f9429611880eaa14705d42b550a188aa15aa84fc3470db91dae0328053011103363b580cca13b014c7a4509b8912022284cc10d09b603aa84bc10d20e31374075502d8f3e029a3bec17d003e40b2042c1a301091da602e80cd00ba1da4434877d20e2059284ac0952031424e3f4874ca1231e243f5508f80d2120432184608ecf03343fd8766a11b105c8394ff59fea0332845c32f1f8942260868ff6a10f1fac3fdc87b0ff53fde04e833b01d51d9602e80cd0eca21e43a6807d000a41a22e8c7290ba12be60668ff702cd1fb606687650ed221e4434874d0fda01ec0038440897b027c25e4af395da2bcc3608af8a10b01a419e80eaa10740741275081844a024c8404fd587023f52840c1150702406283fc607053141f601d80a6a0df03dc266906ea0f703343b4875100f93fbe13783191fdd1dbe3b780cca0f31ca41f4507780ba063c0b35075822e)) (q (ReplayFast.packedGroup 6 0x24f415186b71d15226646c872310e61eac1e888bd11923c2444c48d79196036c01682b52532235c46e88a9256224da46bc8cb115e4a6404f8099013a4acc46b88db220a1ac4450831f06421abc2f1835105061ad4371885d0c1d236e45180dd01b6229436b86b71dc5235e46c88cb115e4a6406e80db013e027446b8ea31dae1c8c436883111b61b5c49a86971dc5236e04f8099013a4414358892d0642178c141860e91af232c06d802d056a22bc94c80dd2562236c46b86d691b7036c01682b52562236c77148d791b6027c04c809d220a235c18f832106a20a0c37191dd10bb20cc42e48db813e027435a86b70d5e236a959c8cb01b600b415a92991272237c45592b185463a22467c67d0cce228a465c8eb119623ac467867d07a222628a4c12b06f523062f18f2a9163452403e48af915e230445852af9d4636f41838eaea55b20442a152ab8d0e185a954c2870c254a9e04f809b0b7d22be1e988aea54b0264015801d0136055410a52a38d6a1cb26e8cddb1ba207f46c25299a53223ac94f88af87a222ba950c099003a0274016829b06414a7e204929c91970f44465529d8132027418f529b8132026c10a529987a623061eb88c0a52f1c64850529587be3c8246cc70b0e0e2362949c5e70c1d4a4633e8722a51f126c34c528d8ce6183a7c9c09f01364a2a38bc7171f2523c627f85770a45233e46788f0a51714242e05289813202741905287805a0a52942c03b00f118ce3198700a30b13348c25283803a00b414d52818cee19bc454527d8e1649f293fc749070949f61c2927b8e4a1d263a48876a4f3027c04d9052a4ef00ec03d904710a9233e1e888cea4eb0264939c09b042549c63a38522a4df026404d825b041d49b64268884a4d7036c0678362a4d31cfc2205267868609dc15b5265a0c2498e7e98164a4c30cf492d525f84fa09fc380525d812a0c9c3b6525b84de0ada92cc5df01a613da92bc4cd082e112484384a2a4ab043427b473180c2099439852538c56111a928c11515f1493e8ed84bca49b025c267882ca4970b447445249866a08b4809524780aa490a922c19302d5490e07f83150181490611c923f878607ba91ec70d0e5948ee0849239846603aa91bc109246b08d4075523389d21182918c33b246141fe180907ea4630c4c13882f6a1c3040c870487f90fe21aa917c5e71e5548b6337861324573ca439146118bce1842914d1990d35489e37192258e8a21ca911d16b088148866c781931aed40ce81985aaa43f169424e521b860e486a90ec05902a9486e05187612081486632782bca42f1a5c24f5215844604540eb5213a08e028a876c04b21d9484604e834501d5483e1a482b4a41b147c2c3477388ea147c3b9807aa417044408a8d788ee71dcc09f52098e6a1d3a57cc05f15f1481e08181c1010d48162fe92038e361c02900c0d701aa1b628ffc36101660c7a8fec32704ce0c0c17051fb89aa188c22151f981d2035c15b8021011147de11b811f030947d62a591f389ce11828e8c4e123a13fee10e8ffb02d547c61e18f88a3df0cf41b151ed8d360f7416c83c6a3d7208c4448821108e1ae434c86e70e5547a607f80c0a3cf0fac1b583c69f4f0f7c7d351e58176085a8f1d1e323ca2a343398bc6a3cb19f43378a84a3c72f3c5458677178947865c183d7165d477e1eb8b24a3bb179430751db8a1e16f20acc11903dd054e0ac801f02a5476635c872ca3af211c34e51d58a1214aa8e9c10109ed474620c845ca39f20cc42551cd820203028e5c5090a59472640588310c1a1bb429051c789fe202c29051c58a1214c28e1c0bb2383079c10a51bb8e0a17d425685bb23761aaa8dfc71d0add46f638e83a8a3771ad42e2872aa373141c29651b78e3a05dc1d451b585da0f3234ec6b90d3946ce2fa86aaa36312b42dd51af83ce16f28d6c8750e4946ae4368724a353053429851a78bf217dc01b51a58a1216ea8d1c2ed0d5946860de8210a33f0bb41e34807900e20828cec27105f1466e04b809523294666437884aa32f21bc39251958bce1a7a8c9c36907be0ef28c8c5010b5d40c61a283c32061463e03087f1201e3f2c809800f054d463604b84d11059462e00f829487d30eec1f4518980b20a6a8c3c75b0fd5461620b84712307110c849807ca30308d40859070a2ff017c29f887b1eca05b28bec7790eb145ee10180a2a2f30cac1f15177808203dc168847700f945d62fd86aaa2e70cac8b8c76d0fb60f8a8b7c0f30982011c053502d81e61304023902ca2db0104235844322d7424c03d5169809e02fa8b3c34109be1b5a8b2c5d322c7143c2dd5161846e047c0f7515f8b6a3c5a8aec0d701aa43bc2fd86d8a2b7432c0515159843e412a8abc229070205928aac119045e081c0f750b3865e09ac859515383de07cc09385baa2a3014c2488088a29f1234046514d8a7205b285cc6032171192e322864b0e01452e20e841b0e011cf604a83310e7945267e882a6a28f0e04822877f0549451626d845ca287137424684f8a28308445cf513f8a0216a289ec3d9051940360d9905885534034154513b89ce118a89cc1fd048d44de033823d01d544d603d9133a08e0292898c059022e06940a7512f847e05f2874c10521d144b62fa8616a1d30144874512b835e3de2894c34106c5449e24881caa14b019c85251258666) (q (ReplayFast.packedGroup 6 0x4532929c4d524a548ee19f923aa78308d42ef53bf821a0d8a8bdc04322f50b7e19882dea04303e4810500789a2401a7b7c4cd1edd174611685d090fb0ccc43e487b80c621ea43cc03b10f14e8e13c93a2a62b08ec98a53bd84764d4a9a3c043268d4b2e11892caa5d7047c97551ef820a47ba9ddc66123b948661a5921890d3017c4344867820a219a42ac0ef10a916d611d85b4a6bf18dc9af52c1809e4b028afc23b22bd3cbe1a18f2ea77318ac39953b783ce16fa9dac1e70b7a4ece37f83cc91e313ac1a380ea8e8f23c43a38f18a763199c39153af83ce4dc29d6c26f05694eae1b583a691e304dc478528d85124a329d4c5930ad94e9e332828723b94e9619e82baa44700c400f829a8fdb1fb4000801124454e8e1c482b8a74309bc15c539f896e44129cec6fd0cb14e6e0c7865aa7331b949128726a72f03dc39953958dfe0eaa9c9cfd300f54e462098444a71f0c0c85b538d89ca0d1c35386d68e674c44399538b89d64e2612085dca59309ac964538780b2055a9c2ced71dc61a5c7515383885618422a2c57509fe15129c0c3d907b62c4a6e2cdc51abd1c4e38987090e1e341a9bfcdc51a5637140c88d368cff19c433f4c618d7a1ae4630537d8e3617cc3294c5d8cfe317433e8aac8cff19fc33d8aea954b10ac2148aa4a42700ec90945b5824e16d27a9c06501f63d4a9bdc77f02d54de6027848f25814dde0d8848d25c14dd61328335054945a607d9168a6e709c414c53718a1216f29b7c23b02b14db62ff80369e3b1c1478e872aa6d70f341fc53698c764b6a9b3c6a7249d4d96083848f010d3e1e13b8f86a42703bc9098078a6c70e3c818531589c64c524ddc60109561aaa36ac6d51376271414489d493770a1414389ee8dab26c44dd828b13650e8e32b865307461c640c246d38da603a436a536185da0c729afc6f50df63eb49aec33d056d416e82d81dc8aef15dc2be8ca2a5f3041497c535b91fe15d4482531fa63e1c8a972c62b25c94d6610480bea6af04ac989474b8e961caa9a0c04326814c861329320a6ab16842ec53538b6e07c29a8c56f0b2d4d3e10e80f915f14d3614a861ca69741043d9925ca2b703c48ad4ed58dee1bfc1d74ea19dc23b5434b8ea0a66f08ac8d6c53f02cd3d5e0e193371ead204e3aa87bf06b115063848541102646b29a3c203268d4d2604a826b0e694d1e07880a4a68b1c741d753438eea1e2a9a0c20322154cfe26080a49b53010c0788da8a67b185c99dc6fb0a614ce62cf9337a626167299ac0e301c21b6a999d2250dc14cc61c08856a65f1c642b7532d861a029a995c5f30c2d3b0e43987268c5b1af431647f780d6019c37d86f50add11ee3fb847a9ab7356c6ae84751d85356e23784671ab54ca63848724a64f03dc1628329105a2be43a6800300f14c961359068a0130cbc804532390fe40d2990c2bf25e54bb60f392ec91df0f44477531f8de621aa98ec7ef201e3d8c809800d02cd4c6e2f986189aaf1bec37a856a9a9b355c6a647f78fee21d298cc6910d1e4c5e2f9861ca62b16dc2ee4ff181263fc2881c7fb0f41196e19a8fd48caf196c37a86569c6711940684da98406440a6cfcd9f1c6608046d44d9f840607ec6cf53138a0e14c2928c7050e5534ce25686aa9a37105c24e4d1384464942688cd111a3a343c0fe8d1a9a23344468982011a65344610181fb1a21440e0529103027d4c4600b800523054c3e020807b261b10cc985c79d0e9d4c262f2860ca60f461c0525305826e149a8b6c41322d9355615f82c11aa94c0e07180df00d6019c2ef85dd0a1e15aa6edcd5f032234aa6e2cddb031e06546e24ddb9bb6062c7054efd855a1dfc0b64efb831e392a746cefb1d2a3a343118e969df74c0c77d86251df94c0e313862b1e0d355e15f8d56a603079c10852ff858a0b0473252fd80d601a497dc5f30cb1034607180d109f14be6248808ca5ef3f7c97ac021056945e610f9178a5e70ca483447338e660a9a978c6fb0dfe0a02977c2ff25db0dac1e452eb846e154c0d8817ea5d3104c2338440a5cf0994972c337054d4b8e2958154a5c3013c07d8086a5bf008c014802f006a3c3c29752dd9eba117296dc4e908b94b66321925aa5af035c06a86dca5ab0cb407990128b6b16d47d8521b9f5a0ad20ebc3bb060e4b540eb80030026486a96ac78f0f1a1ecc3af82df000a028a969c5a503b941e6116833920f1486e193921aa5a3088c08a816ca59f108438052cd8042053a965c1a102fd4b2619782aca58f082c0ac52c5845205b2961c4a522c94b0607d8088a57f016430e52bd84264aee10b81191f614ae64238820a56f01a415b802d01d54ad63838720a567141c958c71d0e01436e86d8492a557014404551178dde0dea7d0c5e70c191f0e33787c3106a183c37386ef0e463e841bd47c38f8621cc1bd86eb0e453c2611992108f8b0a241bd87c30f8a20d4407860f0dda148a49ec7050e4124ee21491c89273084c1088055018124b625684c891bf17cc95548dd8e3a159246dc6b70bda1a6246cc0bb063d235e04f809d222d232e1a886e291933b2c6b2846b1da522f66a48e7f08d63a0244cc8cb01b600b415a88eb115e4a6406e809f0132027446b868b220a1b5c18f832106a20a0c44c88dd115224dc49d82a3115739d474186971d15226606d802d056a226449c88df1156) (ReplayFast.packedGroup 6 0x19ec5de5151a2a254bca9986170c3e1bf42fb9530aa674544a9795330a56122c2ce55338df61bfc285861d2a633dfc105944eaa5f14cc29893390df6122c30b51518292096c2998531042e084437d86ff0162187430b915129fe47dc0e3905107fe0f1aa7fc3b129fd54b635c8f1caa570f241e5809d2a4154a604d809d0795549ea90803703c6535aa92d5250afa16146235525930615e44cb552381ae1762a90c37106e600daa8fc0e901ae0d8aa27d44f0991547608084f8aa370cec17c4be78e121c2c5f35519884600daa8bc0e90bb1545628481e70b824ebc2718531029a3e4ca7a85df0a561534a8894d70dfa4d32a89c6b924a154461b885f90e0148f6999893ca3db17b436091ed2479543e0a4950d8b2a14caa59c1492965540ea8194a6aa170fac1b583af27560ec40bf55098bf217cc96e5503909a540ca83c3d716a9541626f86d311be13e2a81c3d716a653bc33e8a6aaa03197c99554ffa8f6479c1f5820927da0cec20754fd8b924942a7dd227206953e635e86670dc153de274845aa9eb03941208f90a9e70f5c59e54f18a0617248f585a8a9df1ae49999034a9db09d414a54eb891613e2a74c1d30b5d539e35c86990dce1cb2a43d1e707d6521aa72c1d328f52ff6382870b17f92c3e02a80bc93e705f42b749d993b22c3c4f954e385160a2453554e182921672a6fc71b0bfe1c02a6ec28b051229d2a6dc5c91981536658a83db13f1535e1e683c9068a0be2a6ac36b2565534e07381f09f5f21bc7d754d18b9232e2a67c6fd078d53369c089f6a9070f64a4154cb850e2a3aa64c7190e01531e1428adaa98b0c345af54c3825614c2a60c5950a5952fe425883f0c5d52f6284941180b214c27d1d4111f4552ee1eb8b3ea9731b04a3f8fc924794fb69f682f896330f5c58c4fa1a4563e828ccd47f0cc64662a57d47f1f9252ba4eac3d913a952de1eb8b4493b30f5c1ec89d8a96b20ac3f84b5987ae2d62a59c25b042d529637c82b50cb930c6215842918614fb62fc93ec909b0f5c5a846a18a0217b4360870d28fe1a844258883109a5294396549f908a527aa58c5e70512183aa50c3d713a11a862f68501103a2124432919129421a82a57c6c10e1a1caa8d5c36710ca46aaa56c3d7169152ae21591c8a9530a1c79554a787ae2d5aa52c3dd06ca0f1aa51c2d90641528616c94a0968f2c745a3815f12cd25d60998974a943074c1b283cca93f51fc5dc549d9b16526e29f8d9093cf2c0c1ed89e6a5ef041497b549990521fc2a4bc28914ed5256010903893c30f6c4f0549387b627c24f7c3db13dd20ee41d886aa05f1794383902ea9230d9c38a86f2a91f19dc562548d83ce16f437d86ff1efe1872a45c71b075552262dc8700a90f3e1c9d554858e3a05dc2b4548387ae2772967c41f259d52062ba8cb8a8ff17b43608698a8fb0f5c4e649d587ae2752a3dc36b07d60f22587c3db161d51e602b80bea8ef0d4418e547586a20c7aa39c4210c0951c637a8616a8df0a248ee546d88563e0aa35c7190ca551a620c84e10971519e37f83c8a8cb15d451b54638a024c7aa30c5751979517e1e3823903e1517605c831ea8b7107c0938f5d0979516626c852b0a16142425e545789b213e2a12c0d501ae5092a2ac7190cb9514e04f94519e1e14aaa27c4d90979513662785851345512e01984bca89304640a75447a632187aa22c52b0a6216540a7544384b64792a20c107011150fe019802302a950f60188fb0a87704dca1cc36706f550de27780eaa86b144401b4fab826e3eaaa19c177275150c60e99190a85f0f14380542d84a603aaa15c1df042550a621084bca7c71c642b2531f8bda1c1c98f48378bda1c349f1480f901e20daa13d2b90b5d09fe13f82710c31509617f80350979508e333940d27cb4f9444254218afe314aa0fc57f18a950761d4941b846e047c0f846f18de2148aa0cc10b09f1505e33786e2a82b139436c541390da1c9aa08c3dd03a60f22a07c1d307ba21341b283c890b7212442d86e0a81b1c3435e872aa8170f6451054098bce4a32a03d3bb0dc60afc3175405995a1af465354038d721b04675457b99862b9462c8bf5135a057c2bd54018d721b04654494f827204dc4a753ff8d721b045e553fd806e0dcc9fdc5130e0120262809191101214829fcc5c919754fde2f390ab8cee42aa9fac02305354fce60e93bb183125f609b897ca7e30d8419153e3a7c61a82655c6b719554fbe43f87248d4317b436086a0a7db09c430e4b7d94162df29f5c6b91f694fa642388870e594f9e149861ca7cb21bc81a53e3909a212a9f0c6bd24794f7e11780ea9ff7017c7fd53dd826e04e44a252b58c4e3c728ccd19925694f6e8e7860ea7b31c1479553d790da1c829ead1990d394f4624593d0a7a709dc1a182fea7a311fc32b53cf96fe0f544fa53cd8232055a9e4d3c927970f641e88a04a7932ddc9e3c3d513d9280e1e883d91405282e1ec8a0aa78b0d1c36c53c38e0a1c2c5ba4b7996f20f544f74b7d96fa0f544f941d78656075a7d3c7111f4d1cf6112873ca6cf13949b3534181e24d02316c70d0c594b5604892d4a493018492450c181ea430292cc4dd24b145fe115917e87d30cc41f45147866a451a7b6c2c71ed9151638485449ea702647a9532d808a4cb29a4c06126914bde19e92f6a5a7089c969514d8456)))) (q (q (ReplayFast.packedGroup 6 0x4ae62bc857d189e543c4d1484da5723c92177c84d05de5542aabc5710a5552a634c92b90b59529e38c870126db17f49b6484da95221342f395572952529c38290ab07ae29aaa53d4a72951559e2ba8cc2a9532eec5848bbf17821c14a548a82aacb2cf42c18964aac71404ab0c5c91f45557e2be89acaa2719bc9f29512aabb1c143928fa390da21ac40e8f1b1f4616aaa54c5e729514fbe38293ee9d873b0c30752ada55a21aaaadc58f237129de54783d714ed52a633b94a89f9312542d44f918d723e447e4869aaab31f7c3ac4ec3906a3b0a9a5c32726952b76331867715b9555e5aa83d7177d55561eb8b9aa3571c2c8d54f298e423ca4949553b8b0615d44cb4611aa761842619c42b085230ca616c42b085230b2aa9c4dd0bb155465a683d7176d2d465a8954f87ae2eeaaa6c0cd102e1732aa5cb4507ae2e9aa56d4ad175d55261eb8bc0a8071c3c28185c920661cba9edc0b7042d1f36a0187cd19f11f1633987c490bb0a1c339929310ba4f6aa65cb5f07ae2f22a4bd49707ae532aa4bd49716294f6e2f386e3060a0c2c9ed9546a7d34fa4aa3c5e70d3555162f687150d6e18be151862eaa8706940d58210a86f13b4a1b5541a32254fe95c8698a517079c945553d8936130aa9dc81b105d54e68a58462901f10ac821880f0c2554de2b4856b09ce1772a99c211042654be02a8154aa4f0d2c90d54e781ae177a78fcf1f0e49527e07384f2a91b048c0c0444d8a221134211543186aa1b8a9a2c5110e014c7e35c94faa39b12548c851a1892a50c28cbcfcd0fd545467c38faf871a0f1a7c2c1c323411f3635b8cee8d4309bc32c42ef9f0a2efc35081e722a20bbc7c28b9b0f9a160c4b5825b0422084c0a391cc8f9b1a840f387cd110a21bc7c2947b1e222db23e6c6a11f0a2ef45dd948d0f9a2f027c2cf852a0d3e4635c87110e553e16350948d0b8a0f5c5ab8b5116a61c14a89888510de465a444c283106f1a1c30d482389c612e2410c4251f091f362e295128d431f345d787cd0d422efa404c5f3106d1a8617788090f9a45445cd850117762e5424d8bc12a6e2ef435c952710424c7c41186a107ba52e44448bb9271620da350cbbb118a0f2c7c883c91f0e0d1c1b286f90caa1a845dc48898e0a2eeca5c872d177222147d7934490471c1432f8687293e21ac39148219776074c0ef81e32a66208441191eb108e22242e2947f29ce1a745dc83dd05b21c6422a83c70dfe15942b7859302f9549e5dd947b23ce074c16c953325721a727d4c7191f511f363e69506a9e751aca72c34b05691f363e694aca76709c4a8d47cd85de20243e6952ea3af0ec48db5197a52229aa41bc45528d51f36280884d07ae2ce45ab849b0e0a3eac4b291d716360d9c3508b4f0be61a1c41b881f10461f348cb88890aea2d1422a87190cb251ac14f86b5070e49440ad85c5275120de24d8f250b52074c2e285c9168a164c9a246a18a021a8416c8836a68b4c7c34384550e3219642b28f872765475ea3d91e703a60b648c8882123ae2d4a7d4c4550cb12026177934522a220245ea8b9517162db45df8b9b1f522eba9a2c2ef26893ea6212870b1f514d168a894f307ae2d5459c8b57166a2d24382857f084a3ea67d49042901345449a28bd505de549c5ca8b8b175e2eec24d842529ca2022a93d15117354d16a8382ef268a54baa8ac6b90dc14d168f38f8728f6074c1f5836b22a24d141eb8b39166a2d24a938b50a68b1464a8a9344aa5f4544a7955278936109440455158a3215fc2c18177130554462ac8700a40717cc90155059912109462c54f5a9ea26aa914c57f0fef160c4c14459a4521c8a177c2ef263e187487580b700b20852177c1e726fe116417787f70c2d53fe56e866715c14dfe01180b7289d116622c82ef0fee4dfaa7ac58118ad4fb61aa94faa6ff18748278295269b0dc41e3445985de11643fbc1e303be079c04d85f90bee3d743fb952688b30fac1f681df03ce026c177861d052a3ee40138035289e02c40759505269a1164a2a534d89da1a3a98fc6fd0bf2535a5eacbbf171615fc5cd490b97c615fc5ea42ef85de079ca46890b1b8b13742ef490b81b253d247fc4e30bbd15ee06780dd09f115cea9083c68a3315ec28c85728af732446518579187114662ba857f188d0bbe2bd934d289e026405b82ef11be23fc8a891e70e3e230c28c457398ae15cc66048ffa2a215ec46f934d289e026405b82ef23ce1c7c28c8923123e23fc485891b11aa245428083670cce4c7a28cd44f0a32026405b95112a4d2fe6382870b0e0e2fe22bdd34d29fe45442cb944f013202dc05892e10a320bbc8f38dc52a4e5484018857b078e0604971952507fe10149bf89aa9b8b038c27c457ba3ce00c41b885f903024b8c1e3861707ba0ffc202865f1b8a15ec4d489ab27d6269a177d3ed01c20bbca9345198df61bfc28c861d03c63dfaa7fd4ff269b00d401185f7269953fe8a88597289e026405b80b129fe13e407180e901ce549ca9093ed006217e41e383cd030a185c30e83ff0416400c0e655038bda1adc34d54e18a5653842985151aa2a540c8a885070a5615c42c78bbf2a5e2eec5e08bbd247b1ae491e47f78bba1fda8a8d50322a254de5d78ba7172a2eec5e08bbd29e3126ca78553592d615f45d35533975e2e547928bbaaa6308cc108552f9716) (q (ReplayFast.packedGroup 6 0x134c974563f820e01941209070ac7b02741a180eaac77133420b8440a983044c10d81d8a26b11d42609134a18308848605467823e4ef23b9c03d0ee5501e1118166a1e308ac87853c58826119c28f843090d34d1c8be8868a6b7123408395a6a66b1a9c9e252fd8bea1ab295ac0f700f949ee3a9807aa4e317ec8d152259f960ab2904cf6302cd471e0f394669df7386c77d8d609a771a9c25c492982925302479c3d111e5248e1b48382923f18ac95a491581ea091c80e807a921f16542954905a44a1c8a47cce810a7e3a1a473c59523a923560c581891a75230e37e86f50755227e904807c870f0d9c93d83868037006c44f48b3a4e21c82442c36b233d038eaa3828305b20c72070cf9f238e21b200dc0e301c2221436c88c3120a38cc47c88d5121e1a1c48f802700360a6c491867d110a1ad4494891b29f622cc1e8835126c2239a46ac91f124619f448288850d6a038c07086f90e36235436c8929252a3c8448d88e707ba467c459490f923e248c33e88c3120a01ac034865925fa178c487828926b63b0a482d335110b2414491483f8bca220c4428887106220fc3a29406920b247c4828915125258e6383929127db21cc3a294f8a6774cec30e4d4fa3460bb4a67491b8cfa4fb2482c929123e01a4035867d0e0a40d44358f1b0f92353ca2a89050cba1c6cb1c891b2c7621cc3a286e4ac77235449480e101be01ac032835511661ab417683f911ce0da41ef83830e5e0e14162853f1ad158e633e94eeac6f21cc3a295149a9f1c1471988f900d201ac32b8687121e19f403285e30bf63cac48d86b929f60b2c15f8d4ea6b71bec03580670ae2355c295935aac6b193cad243e9844a0fa2b18c1892c6158ce05d84c89ea709047a9532d81e64cb28bdc0f122f54b2e08b92caa0bf0ce482f4ff380be3fca8b9c21f22e54c7602f931ca0df18ac83792e4ac630874706562f8f4a1d4cb16c079000a0a9a689c0931a2558ae1b0835f01d558a60288086ac4f20c430956258e1215f439056238d6a1b82a10c10b205548de1a09236927b508464f487f90fe24f2b10c32306420d7c17f561f86260fec1e5561d815e4fc2b0dc0e501ce1b62b0cc6ad1e5e1972b0bd5eb06c5585604c809f0991584e0bc83aaac2356a4ad740fb8dee1be409440c181f60302b07c5f70c2d075e07981d6ac1b1bf437a83a8ac171e243a756098c9a1c02b03c5010a4958162dd85c122ca08ec07556038e361962485c90b17e55806284850d1f6157fe2fc82910c3109fe13f82feabfb08bc7d855fb842e084c08c921cabf30dbc7d855f7a9b63352ac2c03703c654aa909c511084539ae6af8e6b24260b0474253458e3a4d12389c7132b0957d67388d6f05823a42af9c50b0a614fee38c93faabe3026c04e83cc9de73bcc773543da87a0bdaaf7c2410791414e8298dc50b7d3bce77787291de557b632b95771eb5561e0f29586a563143c95855eb86760d04356549f81a6527aaf4c23702fd579e37e8616abcb08dc08f817cabc708e47d8518b8062462aaf0cc050afe302aaefc5f70c3957761eb959ea0470f4c8114d2f9a5e3784692818f1b91576e006882c9c1b04440b34d2fabb234bc0ca8e0cabb306240c58d38abaf0d1417f55d587a20f4c58455d38d2e0b82ae8c41f096d573e1d583a7047a05fa74ec6fb0c393a6e74d8d5108d63a72ab6c6ff0dfa55b2ae6cd5f1d5a0b14742552381a6548aae5c349056d572647f85c0ab8f0d3436e4ebd89ce117274bce551ade3adc71188571d2138a675e8e5b1d2e35d442b8e28ab8b14fc68955c3896a46ca846d08d07493d7628b81e51eba570641185c09ebb16ec2de84b903ca3d72adfc0eb2b7b1754addc1e10b7949fe382927f1f3d56e638d95a90e01563e01e807aa5ff563c6a092ff1cbd56de5cd95b587a2302aad9c3ab2b63048c38055af8e3a4feaad4c36d2b5156b61c58700ab5715542a48700ab3f0f44592558fab3e563a782cf051dd61ca478055a986de00daad3c4dd09e556961a582b68fef1fdc61c4f1f8e0a3c7a3a5c7050e954c9e0309326ab471ba429054f5a9ea328aad0cc890936335aacfc2cb057e3522acecd631d5e0b14744559b8e3a144c1b787008a5b3c3c01b81450a5956662e293e4ab2733ecac98ca484a7094c1214fa58e3a3e92acbc1770749484e6af92131b71565637f83a6ab2715fc62c4c959922172464a5591933e17244cb558f9cee4bfc6a947ed80c61fb28dfc17b237d50b608d811d0e011c46382871084b30964a165583ab0639dc1648d52ab1b0f44603558b95c60a8c6765589815e084aac3c5170b7956163838cc8ab070b1c1688d48ab03140c2d753e5a7ca4942014d58105da17d435886ad09ca55ec01486f9013e4f9c46c84ab2a423cf497e868709f1560617685f50d621ab427282ed2af613da88fc3ed223d55fe0ef83ca8053027c1e683c703be079c1f680eb005212dcabec40311b155ee0578361063d55e633b8a72aaef1c6432a55758ad644bc2b255738e0a1c2c600556f85b255baab8c1e70b813c9637b852a8c231844792556f892a1a7aab6c4232a4155ae2f38698aad319d433b866f15612fa62e48be8959b13fc5664be98a063e2a388c70f0e222fa2819c28b17a11cae38785c90a0640cc39552a9884e19e49544c938a02140c64952b9a57232e47cc91152899) (ReplayFast.packedGroup 6 0x4a0600a84409b4335047368e890582358a6a0cda105920b0c6a04da19cbe0b3c6a449f9879a08e41e34947928e28b409b89f092eb560cace494f929e25d44fc4d4d924e23ea6a3c6fd0d4a4daa69fc28326c134f62ee970101d5249e0e2914e91f735344938da111f635344938da11a7d30ee28f846712fd24de3058c3a924f353416682cf0586351a47dc2c71a7922a608281c50119228628394c8913b249c450889d11be22a2467c09b2c3e4a62454c927119e22a43368936913b249c94088fb0cfa2272940c9270d0219ec454493189fe15d429148a1a502228433e8930a5034a044934e5d893654fc2d44e4386623fca716c6f90dfa194a70ad1190d5d3766721818f1c29368e6ec8da3040238b26d0c2c905a20b3c72e4d9f840236826cdcd9f1b354e7637c939cae0b35f43058d88a243027404d9120ae07027c04e86b0ae03027c04d85bf013e037406c809b20c9424643d909125a55bfe35c891aadfb00d40198374ad8b17ccb62567d8b8259f42dd53f181664fc2b7dc25b02924792b7cd6f905d215cab7cc03703da54aab7bc4a909915bd660d8cd1148a02ec8e181e70426096c202840d07920c8c1b9921cade717d401982ed06e6468c88283cd09ca07b425b56f1813a027c88256ef85da4d8407fc32101fe02faa17c5f905221872a14c0bb2c66516426c96ef289e50a4af9850b2c1e0524245868f09f21674085810d0e32084ca17831eaddf58cc26c80bb275e079c10993c1222a4312823c3150e8521568238854addb129c35556eb822208ac0b34f4d8b6e3d324e1ca510512270aa71ca83176e0a1c58454c7a9c6531c5a64fe59fca2b3ab74c7e910295b9e0f3947a8b570edc2d556e5a12658eab71c4c70202136427a50d586f24352b70c2ed23cd18b6316940d087217142b256df8eb64d1ab6ec74d00f15b6e849807ea9231794a4856d984523832b6bc57f19355b562c189a4946728cc09b89f6ada7160c4d456d18bca1c1c85553c580964f12b67d591135952a638d83aea84f52a424d8f2d0dda509aa54c49b29515b36abb945508aa1a42b65c5fb0d591c5617682f5053118be38a862ead933a2470e83811d8111662f686b70cce1162b63c2d928ed038e1a880e2ad8b59c432e56c38a963d6ab60c349243516ce20f85b309795afe1e8896aa6df17049b785baad7b0ba41e64f6b853e3daab5dc3d712d558464b583d112f14edeb088036a46f13ac91b4923895a4eda3a4c3df0e1619b44918749206957be27584e322e939ee11d95ee9cc7143cae849238546248a6a6ce631a9a3512731ce63058a0b047344e639cc60b2c73d4d2d80ba017c0318d2cad73152490d56b784de4622b5ad6850596204ab59c5070e3a05dc2b540c1809e0302b58c68b0cc23aeab57c6b90d355ab6a4483ccad531c2c9484e1980b23dd40a781ed07912bbe2758e1895cf5aa45738aeead5702741a39420ad53080c5774d99840607ec6cc56a7866a0aaaacac4a908454ee637b9594a0e7189c19a9072a61b13549dc51018a7658c2732c041082a13049868e3181de01f2717c34705fd375e26d84609b4f369c7368eaf057e3a226d3cda7059a0b0c73b4da79cca0b1c72f4d9d9b3a08040fd8da69b3b36741018e309b37366c6c54d019a0235fa6eac6d922021b6a6e7c1fd1b9d373687d8da5804602226cdcddf03fa375267ec4d519f934066e681fd1bad33fe6c48d7f1b1613541328cfd8826119c8374aef9b4a07ec6cd4a1388ce147c5094ae7840238ba330cae719fe2bac57b866115dd2bb65758a8d051629d2142c285050e2f1a482c9050dc92b9e67e8aed15d2199c5734aed8cc619bc5764cfd8cda19dc33e8cfc99ff5a9c680866b19fd5a9e33286731a0919e633c8d00ad0b00fcb4256a585a2020270cc34d0db1376e6ed819b031e3862b51d18b029d5a86162962ead3f0aec15b83931f595a76018814ead3700ec0515699822a059ab4bd42d029d5a5636882f10d595a4e92f82f6a2a708e41e19152ad2308740c78914ad1f09dc31e82b6ad1b0c1c1938358ad17497c7c456898c6e1c02b43c38102d55a161658078ad07105c2668442ad0300ec03d49818a762602b3fcb1107a22caab3ec23b03dd59ee11f8182acf30e741c8840e8f5b360c6be87ad1b0159de0c48d84aceb0c9c1ae47638fce1d8a8a7c107229d59ce0298617053555b6ab683c6ace309dc1a182b4acdf4eb402980d51fbd57a608f95e89ee301447b8566d80a20552b35c4e10832118a421c62525ce1ea44218682acd3463c22196678022005c834535fa6be498430e54b5a96a1b1ab32c4d70d99598e25685c0acc3045c0c0565f86960aeab2ec23d0305596e0bb81cea1ab1c1c86a56598bfa115c32c44218df616f42e08421104549b6936872eacaf1bfc37c856897d7305c1ef8bea8b97172c066565584ae0fcc207447b88f61c829f6c4b50b7541ae3278492908f0ec412d840e87734fb481a426d877209b4835904081c7179c41a884701c6183a42dc85b0d31474e26391d281c315d407056538b4a38d2b28c62b0c4a3b429cbc329272d593e418880b0c260de4292564da302136c2b2564b85e60b941774ffd845e026c0858ffcac93082c0f8507b80ba41eab23cfad0571582e01e811303f603d40ec960b00f559169d184632a7200d41c982b8ac8708ac29c8e0cac83))) (q (ReplayFast.packedGroup 6 0x3652bd5d3491b095ea60c3818f2f4f05f46bb57a5864e0c0cb5a576d8a6a14fcbb657a388ca03b4085810708fe12046bd8d0f1b1e364c0cd96a4af43090435390f4af3f5dbc6c1579b9b0a3f9c6be571d8d260bfa837c535066e041c837979b1b16136c146979f0c42189479a971d1b250a3603287a10f4a1ebc3a08f6302d6059c1c080032416361c04d876b047248446be80eb1b020cfc1468d82af3f4b9c3b58d7caf3714d419b862b2f365e76b8b8d88af371fbc3f88f631f96059c904c013054d41be23284831b16362420984d52e2e41bc3f7801324115a1e03285351aee08747a18d8926f6123c241848d1b26362c2b682c72e2e360c3f7911d2d0d4dee6c4810701121dac9bd8d7d1b160afcb8b8d851b061fbc1fd96879ec65a1c6c3537b80a635f415f8d832e4235dc6c28105011a06fc6bd821d030e0b0c6c9826500464da46ca833707f645147998d870c4214d41c0937b05595e66244864323f211727a1c01d019e22747a18d92af2f019408280eaaf2b0df41c6839d1aee59dc7f15793876a5e460fc81eeaf1f087c195882caf0f02541989012af0b5e14bc6978703563612bc6c1b31b095e160d89784a1130ca41978d8321123602bc5c4df0bbd5e160bb81a92f0a361c1cc83a12f12362c26a963f069a3652bc4d14b1e655e1e0e8838f1b0e5e16bc2810707620742bc2c17702e6019c0c3837d018e132c6c7971b1a1e07441c88395071635fcbc28d8b2a72452c31090fb090236246c9906105921d347f096a6af0b031c06584cb08de133426a8d8d1b2a027c0758347068236046c1826b058a0a947e88080af0710647995781858236141c88d7eaeff06b482c577d80f25dee0208d88aef308a4bbbcd85072235da454c8a91b095dd611f817eaee71b6c6ca568f864a0c9c194832d1b0235fcb478d94aee30c0c6c0576f87f63612bb6c1851aed5da61378d7d2ed2008404484891b2609ec30d970515b55dae6c08d7d1b060c6c181976aaed309ec13b8d810506035c0828d8306360c0cbb484891b26186cb82976b859a29b2bb4c2771b020c0c01a845d0c86364c1668a6aaecf121cb89845b01ae0222a4dd11b293558fe269963f1b215d961c08558aec35d64bb05763876a0fe2bb0c103091e0232bafc4dd1b215d766c1975b880e3612bacc1bf1b095d5e1c88d84a933188c6c4970508d247eca4c8682a92b52540445755a75a35f2ba9c6ff0dee18843119751aa72362aba7d6712e9b0e346c25215a7a60ed41e18d7924164b4c7f192151b22061cb3b81f90bb635eaba5c4151b115d26030876f20d2200400b84a2a64b02549925747812a025c6c08d8d09b24842ba2c2ab1fea3f8400096dc9f13041c7c484650ed53e267c480f91af65d0e84e8d849f13400c6c986df066e5d04b9f8f88ae830b1c15f82c51b2635f48018d0eae7f18ac26a900f203e110c00b92e4ae7b363cb9dc1c51b095ce607c82211ed95cde12084dd00ca041c908834d2236027c88c563f899a363404f963eae6b5cd46c090090f521f7436386930d2e36342db8f72ae6b139c1208065068a48441e181030b6a35ec10e8d770abe45848fb83a1015e5a4a7e0c6df058e2274194910709ae36447e0800504d636041a2963f1a1e01f4b99c7550f7e0d727e0c6df0c4a0b1c19482a7203e3e263de835c9edb1b7c31282c706523e2404a8093001e36046bc8f6d054e0f0c1a283010f520bec3ee86930d8d3e26194806120d21db47e0826304d620ac1808d810d8e47c47c48693077e535aac1c6252e5a560ab98c4e100d6189416392111b0209ac8048f6d1fc20c0c3a68d7d1b1245dc8688d0eae5f08b41128d910b6e35e2b96c001001e22c2b95c3fd1b095ca606182291aee157caf48187035202046874fd59aee48847ea572780de3612b60c4131b114d8e1658d7ca4a708f4929818302fa153c00f8d8f08de11b468793651b25494e6c2916b835e06cc687846f1b1d351e1a68d472b8d01be0378d7b217e047c6bc82250ab30ff46c3406f8432086c110821f1af236446c391f70ab2158403796c11afd01be8fb855f26c636046c595e5035e343c0d98d8f08de14d40c385590ac2026c033806f1b2a0d3488d83f907824574380406f80de494c003916a80df1354315826b012a0cdc030906f08860b143f587f1201e360c7e5887d06fa01bc8099727035635ec10f934987f6361a037c0f500de35ec9a4810f217d5c9eaf28d7904365c962038d7aae475c8c6c982c31afa44ac6c25723891e5c86082971fae360232aced71b2b395c7601190fcab3b02347ef8489003e362cace817cae3706bc6c25719913a1b7c6c1833f10c55c5e315841309aa1122146c26706060a32a7ac1c51eed18ce31c8632815f02bc10b5229a9ea1fde3fb92290b0a26226e8c58319352b9e5738dd0ae2b0b441658e70ae2715442a387008abb155c2ae8fac9c17392469b81931c15370e0c981990336370a80dc0f520355c46ab28b54932b253c4ca570f8ac61c024b1c9632e1e273409b89c4ae1f04c40998b0292c7258c4a0813912c15c361dd82e2ae17063c0b55709882647eab83c4e92c6a193c01a8462ac3f087429d816aa083008c22e428da0820f441464e43812a390a93bc0ef24ed055e02a8156ab3b0df443e4a9d950e0f4454e5583866e0b243b2553f89ae3faa94ccaf9263a) (q (ReplayFast.packedGroup 6 0xb2c6c18d852932365419c92651b16190c15b92672c8a360429a855d012a364426b8ffaa933034c31e912924ce0c82932c219067213548c2853f1b2208ec6bc920b01263fca8c2d31d1ff60254802c0111b02112431092668f5b037c6c98d0f01ea039496c925b1b16188431e8d9509aa16ce8b68d8881bf343c07a8d870432039406f8d950b660b3c6be93ad2e620df46c594991b2208ec905953e8b671eb406f8d951a1e03d46c3821901ce039402e900506fa3edc6be803f2cbe0ad4b3880790c42193432782631b021d343a88fad1b160cc4bc39025230a134c6c68d910b6608ec349970d1af1401606f8d951a1e03d410c90051afa00fc85780791af21d3411d87791b225c2c29a853f0a72362c6c7864f08fe48ca802c0df1b2a343c07a8d872e62362c2389499010236443a6823b0ef241dc6bc47ad81be365468780f51b0e086407380e51b060b44121837d200a1f6c3df9179216e0ed41808f2f0db61b646c0864f0d260eec6c587ad1af252647e2c23b1b21090e68782d11b0e0cac07a93ad1afa00fcb5a83010606360413b8f231e1a0be46c586210d4e46146c640df9a1e03d46c3821901ca037c1218d79047636443948fc51b061b7c16897c320420df43de93ad0ea25a146be4fc59a1e03d41218d790476364426b80df0432039402e8fc5059e35f49d6837d1b12418493295db0e993f166c884d71f8a0df47db8d7d1fd65f16b3880951b013f166c38d910e5203d410c8fc4af8703d41688fc59f8a0f9ab98c0e50c9e496aa4cc0f50432034c07284710a7e134c3f6832b0662360c6c08f0986260d8a121c0df0432343c04982431b16188c26a84710e723c24167826f1af9090e122815b03a6090c04980df01ce1ad46879499006a09ec13782770aba35f423182cf0ca23fac7d684d12f863632a4cc11501ca343cb989498aecf1b7c1ae57318432039468793ad06fa54fe9328d889e130454049821901ca1da206fc0e701a6039406f8d0f018a0ccc19c832d1b02361c6c182771e1208f411c8d7b1aee35e40c790d3293335f401f82cf215e441e1be82b4a1a73edc1fb92308c3701ac44e80eb24220c941a4833f1b0235fc6c1826b21a60a9c07b87a90fba441c34b97311b19114e11982411af654fc6c8402784ee09bc13c83490bfe00d40168021037e3f7c04480271b16190cbb384531b2644dc30d970503960fecbb54027804202242328fdf04ee36046ca833305620d242ff80310c4210e426a8027088e52646bb823d091e0e8aa4cc187037e35ec0ad821d263a03e46c1848d07f6072a013c0310a6a52646bb80270a7e09046c857c38d5a16ca013cd770a7e3644016802720e1526e13b8d8104de35f401680272f86193c147949b1b155f0e29a80352eb2362c29f8d912ec30904bc5575989d2118aba7c3272caf04346c15499847a061297bd74f1b0143ce13b96712eae2b5284ec3270666360c6ca810d09be42127a4d6711b012b5619e82b71aee36146c48621037e35ec0828d9306fa249c6c7847303220ec404684831b1614ecb0f8f652721213e15a803103011df62448d92837f2b543be8d8b21e65d846c9889d00ca5d746c78d890826361484e8f492e0a008400f884f1aee14ec0df92f7056e569419e8d952932360a97bc2b3263646042b68ad0837f36147a480212ec2364c84e9705037e43ccb3892f705724c6cbb54ad59b0a5d8456a8d928efb5d846c9877d1b0a2b5684e8d7d059a53da3becad521e65d5c3be4ad59b0a5d846c990f300ca040c56a8d91046a227427380eb069636548428d830dbe58f46c0909d1afa0c6c1818a7295ab595c56a57438906369479a5657a1e65da4b1a4ad59b2a43ccba18d870e5217146bb975d1b1e14e456a84db21e65d846c9889d02060194842963d09061dacbe14ad5aeba43ccba1810301ca5da415b82b515aa1154b2b808d037e46f28a6c38121161ea43f9853b272143ce6bf97611b26040c8798d95229a360cbac8f79011a35f4161975d1b1e120c67f514daeb25d846c986df058e040c04690e108ca210e6be9705108543ce6bf97611b265d6c6c190f31b164534bac90e12f875c1430f976aa1e75d64bb08d93058e5d746c78d89082611b4313832902063f7c87080391afa5c1413290f2aebb07048a75743ae863612a4cc6df29315d0e1a4838d25ea3d228a6c4e90206019404e8f09068e361c07590a5066a08d41178d771b2235e41c0920b229a1e047e5974304ca0a9415f975ca9ef101c6c1514da5a2453429a8d8f090e481c01194f6a1a7227431386251b16434c6ca5743ae8635f2be0c6210686360419e8d830696365402f832524ba5e1c415900f2f821b2c36f8d930c86362cb60d6c108915f0607480e50e525ec277ec22900be0e0477e90132032407c00982ac9dfb00340078efca0db14d4310846508aa362c031906caf7f0254135932125e635f4162876b1a1d5ef6192833d067e35fc6c3826b07025eee156877f25a15ee66ca80d509aa135c6c58d9108aa3d02534c31b06060b2c53457b7905a1e4c3b687db06fa0e448bc90c91aee0ed46bc818f1fe6406c0879790af6b087410f97b39aee0e746c3428f851e041c687428f84ce0a0c3278d8b0c7a364c076803f08e20b3c03e874f021a1d046c183032e0a0a3abd8c5df1b215ebe1ce81852b630484ad857ada212) (ReplayFast.packedGroup 6 0xb7c6c1830106c507febab80df804e35dc13c8d9503fe343c06f87dd08a61eb20ffc46d1532362c66381fe9533364c03a82791b2a009c0729769056e2b5438d86491b061b7c6c28d95065a06fc6bd837d004e08641c683891b0e1c0481087b90fa60f9c3948d910aae5e220ffc46d00ea0df40df8d7b04f236546bb81ff15aa360c07c9265136b5d346c341ff81a600840ff446daf9201d206fc2791b2a35dc013821901ca343c3ee87ad01ea037c6c789b5248a3d8c3a9808100f211e4237803f1b26362c96c8d7c84f335dc01380e504f20ad4236963506fa362c6638d0f031e35ec6c2822f046a08cc6bc920b1b22361c54c90f0998f35dc0df8d7b032259dc4938d8e84f3034c010827903ff3f7cb9d81fe84f309e46878d77048a063c06f81c92f8509e613782771b0209e40138d7b045e08cc6bc83cf1b0e36141dd840715a336046be8d8306360c0c5334a998ef61e0c3d787f31532098c13782771afa360416f830329ed2a6615b96350c4218f46c58d9309a611c47e247ad9af608cc6c382351b2208bc6bc802701ca1eb415a846d06fa36547f187810fb6417a3d6cd7b0466361c1178d79004e09e413b8d81079e0eec12b895081bf343c01380f5031e1eb46ca846d04de09dc6be8d81007e01e43a687550ef21efc54c8d8701be4e3ca4c4a99843208e4a4d920b02cd1eb6687818f01ea009c10c973108a62a640008003007e3fcc6be832d06661eb46c190d31b012a660c7802708a603d410c8a9900f200349314a998fba0174013821901ea114c8578fe91af20ce411c8d86936b343c29a802701ca363caed85390a7636446c5823b046a5f1cb838d791af6364c6ca80f525b2114c857803f1af907fe03a81bf0762072a03ac1bf1af6009c07282b52ce209e46c08075048208ec6c38d79041e0f3c1dd81ff136901d6013967101ca0ad413c80d300423f7cbb48d8b00ea35dc0448d85038a363c29d93a9159d01d66c0823d046e08fc0ba81b11b0e35e41e78d911b1e0eec29b8a98804f034c07280271aee2b4403a8cc7056a00848f7d71b1fbd331e013977695a3009c6bb80d301ca061c5688d0f1fbe0084bab82b495a3009c6bb80e50fba36546c2975307224eb2013c0e5004e0df497b8d0f00ea1f740c780771b2a35ecba9822f046a09bc92d920b1b2258d43108d8b21e214fc26987830fe6111a013c0d301ca0ad4010826f004e061c7ef8d0f0fba5d4c6ca402781ca0ad401080d300ea022424180e5056a01d41378d7d0576009c31e8d93059a360c07282b52ce209bc19091ee804f362c07282b50042034c03a808908ca3f7c137827b0576188410c8d95004e13546c3848f1b2651ac6c281c51b1e14ec22387ef1ec6059cb82931b24162b4466352f7a5ee5e04be4c0d3091e256c04657818562056c6c98ad51b060b346be953f80a60a6c2f99672a5ef034c07282b7057600847ef895b876236124aac4d51b2901d60728d0f00ea496c15d8d7d2f024bdc6bb407592aa364c68786210c7a190c6ca8d8b09aa01d46bb82311af603d42d9407592aa364c31e8d950c86362c26a8d0f2a7e01d46c88241046a256aa9fc0e5056a09bc6be92f79a1e36141658d83080e0fec4add53f1af501d66c5853f1b2a188410c837d02d61e0c3f98fc5089201d400880151fe60ce419992f71b0d255668780e5059e0b446be8d851b064eb41c8838d1aee037cb92446d81ca0adc31e8d932c6a362c15a837d0c420864069846d12aa256c68784712f8e364426997571aee14fc7e28f6502d55f1e11f8241046a35dc06f8d7a92b7364c7ef805326365c144ad49559b26039415a81731aee255429f8d91048208d46bd973b01bd255607282b502e635dc6c9837d056e188410c816b0f063d8c3f987532e76343c238807f000e1112236c0e5056e18f46c996351b160ad41be86210432363c236895502e635dc29d97c702d52556b1a8d8b01ca0adc31e8d931b1e11b415a837d0c4225546c8823f046a35dc6bd853b2c3e5f1e3c187f32c8b4e446c44955ac6a362c07282b509a614dcb22895502f635dabe1cd0f04de2564ba9cd7d059e0b2ca4ccd932932360ab22c5390432039415b82b52c6a188431e837d1b16364c0b5846d0f061fcc7e247dd8fba576e6c79221033608c46bd47ddabb659146bd823124421f746c25645833636146c787ddae62197c0c386b501ca59146bf87dd1aee0e4415a82bb109e09ec2a9946aae63135426b84d11b1636446c6847f2d85591631282c9066e0864b228d77046235ec07a95832e2711dc6c45645866e063c6bd8235046636446c3838105561e943ec905e8fbb063c6bd8d8502b6488402f87dd01ee53da7e2c53f088d1f761198d87067208d46c884d7045e35e404982190ede1f747e295db9b263fae07380d329d53f161198d87067208d46c8872909ae3f1436586df29ed3f1607380e50c42188c15b93a32d3e362c13d97132ea52b463948fc488a71ad41be80d301ca0ad4b3882bb04de36046be809506662b4422980271a1d2b461be96711b020ccc04a80e5056a09bc6be827b00420aec35a80d31b0a3fac7ef80892ed207146c58d8f0a76123c6c4931b1b2651ac3058ad09fd7343c06f8feb1b2613543218d8aaa7f343c072953f06fa4eb46c28d7d059610246c1553f81be364c68780f51b0e039c07287ad1afa))))) (q (q (q (ReplayFast.packedGroup 6 0x36946c8822119fa5c846bb853f26f533f667e92e51b1e1ea40d887f31aee14fcb8b495b821a123c046895b292941be1a0902aa0cf104c26a84670c42110c3f987570082417c6bd90671afe5d6cba08d82a0cf010420984d508ce188422187f30eae403c031857120ce360c07b82cb00f635f49108fe70722361cb38806f2f0e3602833c46700825c9482fc0f5033601ea82ec3332ba541163158feba4ce35fa75ec9271b0936960838f408fbb1f740838da48fbb139c75e87dd1afe190c7f54fc5804e0c941968fc49fd7364c44e8065004e041c3b5963d210a4c6cb82976a9f8b5e5c6c14f359b0e0ffc6c248a985860b1c6be8f3f1b051f760df8d7b09ce116c2af8d77043a14d475e862100ca009c083864d1b2a4da4b9b8d931b0e22741c080eb02d60d1c3c08d810d8b3f2c964464d837e35ec6bb821d2d0e41ba203c1911b1d0a3603d8007088509e6310977280eb11942488d9321be3622013c0271afe034c03a8d0f037e35ec3628d93051a360c32682c31b0a35f4493876b2256363c24184071aee362c3f78f6304f1193603a8d0f037e35ec4548d8f0fba1e0c79a8d7704f2362c241884e84f306440138d7f2c3e09e43264f35851a360c03a8d0f1b0a3f143628d93004e35fc069823d225606bc6c38d7d1fbe0cd413280231e6a0a9a454c28d1b0601d4687848d11513f163d487dd8fe6213c203c6c51b2601d468780271afe119424684831b1e362c6c48627272214dc29d84071b210a363628d9300ea343c0df8d7b004e35fc10c82c7065203e41468465091a120c6c78d8b1b12189c20996690fba134c3d48d910fe608fc222853b1aed3cd631086271e6a362a146c0271afe0ca43628d93058e01d4687821901ce034c04680890ed63624b828187004635f4132861f155a11a42398d8b1b1e3ccc0d88f350a6a35dc310828d054d1b1603a8d0f0d0b123c427465b830e0232203c23f1aed0aa6269865b1b15037e0d7808c80eb009c6bf8061043201d46c982a91b0e08cc11e823904823f146bd8d771af2482c6c880f50126101c06f8d8b0cb636141fd8d831b120ca416280411fd1196e26b84cf1b2a196c6c640df8552361c11c8d79012608cc6bd80f50482364411e8d7724163f140138d7f04320394269853f266e4c9cae28f631b060cbc3a98d8120ce037c6be440788ca12046c48d8b00824e4c99b42a980ea364c0138d7f04320cd41548d77046e08fc1188d791b2235ec04980f5080e41740138d7f00c20864926882d1b1a135c2698d951b16120432dc41926d111b627c848b1b1d101e03a8d931fd6576a154c0751b26039c06982a929d6576a154c0271afe0e0410c80e701a60aa4822816b1af208ec6c885390a7e363c1f3cfe31b150aa60138d7f07020cd410c80e701ca1e047b187db1f960aa416082c51afa360c6c293bf080e0c4c6bd8d8107ce03d404a826b25921b143108f3d1b290aa60138d7f07020864072865b26ea422c07b8d7d1b02360c06fc313277d01d60138d7f05921a1407a8d7b046208bc1198d771af2361c1c082a900ea451c7b180050ea6037a154c0271afe11b434280f51af608c46bb82351b2208cc6c382a91b16039c06995db1fc711fc27c42a987020b2431384710a7e41cc00b82a88d0b11b40138d7f059208643428d8b0c4e11c4b3483351b0e3f1413c8fd301013f16119823d1af6063c6bb46858d0a213e07387ad81a613e2342c6851b1a025c0138d7f05921eb46c8846d08ca11fc6c795db01021d343a887792492361c11e82391aee35e429c920b280d1a160138d7f05921eb423682191f8a119423f95db1b120204020874d0e9e1d543c3879d10523f8c6ca884f065e0ca46c08d830d4e1a148b3484fabb6009c6bf806104323fa40498d79046e08e44274fe385920cdcac1468588aa18846c4847f1b1e1194a348f73097e237c7f182712e0a1a14a4084369fc7168410c80e505fe0ed40f58d790b7a077437f8115079208f46bb4fc58832009c6bf82c90f5a197c07380e523a23d6c7b386211b12010423b807d0e9a3f848048d8115323dcc927850f03d6331e92f82fe953317ec353865488db009c6bf82c92e262a646ca80c70f5a36442698d8b08da1d3456ad77b00f91eb60138d7f043208fc12082351aee1eb46c34a99818e032c0138d7f0432135cb988d91047e0904427cfd51b0d1f7606580271afe189c26982ab1b2208fc1208d770c9b0e046c3446d9fc21e1c3bc80cb004e35fc236862120120a9c1558d8104c6004c3268d770702361c11982411af6364443084cf0a6a14e46c68f5b08fe363a326c21901ce039411b823f1af236442678d8d08321a9c17f84bd076a448a236c779204a031c0138d7f043219346c3846d1b2208fc11a8d770f5b4e6c6bd464d846608f411c82411af635dc9058d9110c2133c29a966b1b1911b606380cb004e35fc10c80e70b8a133c6c691d1083259ac23f8fd5046e35e492793670d263604135970c88a703e407b8d7b037e343a13cc219047a08e41208d77241646b46c841ff865a5d9a06fd71300fd01d6118822f1aee3f8c6bc402781be009c687975700e9009e06f80e5004e061c3ee95db1b2a36141c882bb109e1934b5c4027aef6037c1188d7b01ea08dc6bc823d1b0e009c06980e500f21d343aa90250f7e07fc15a967104c609bc6c08d7d271e) (ReplayFast.packedGroup 6 0x3ac076828d1b0e4ad46bf811f1af2048c147810f0066118c3108ad921ea3642351c3a11b2a4ad46bf862b249d0e8603786db004e047c0908123051a361c92983a11b1a1884325924f1b150e8635186a707421c02929c06f0db1493e3d8802b004a009c03780eb01da0a346c392b51afe047c6bc828f021e133456c8d912276086c922c10b1af544ee0498ff52cd20df49294ad980c2024c1138ff5019a0df43c6924e8f630a346c392b5213a35fa1d0c3a126d501be1468d87256a35fc84e806e8b875d2c803406f8b8601bc6c084cb01ae0a346c392b51afe047c6bc828f0056136c86184dd1b1636546c8862b044e4c922e1c28d1b0e4ad46bf811f0246173c26e84d90b8642743d88d0f01ee03d46c184011af51ec66bc84d91b1a13746c885a509b636540df8d7b01f2360c3d8895b0cad1ec66bf84db1b1618ac56c406f851a361c3d88d85071e01ba3d8c4d90f614276ba0979e8f63047c6bc8093051e132c95a8d7f00c203343c6810f006236343d882ff076a4b4cbaf47b19b1a132c049828f00c21dbc40086930f621694baf47b189965d2c25147158996043c01884e909d613946c58d911b1a1694969841721390a3695a8d7f00c2047c6bc809302420a3c087803107ba089414685cf0f621e3489d84cb09d213ac272876f1b1636446c688010b4a4b4c20b83bb0e2a128a89dc7b10f1a0a342e7811f1af208941ee92b51afe024c0918121051e00ac01880272276188432586331b16364c96d939b1b024bdc92286930d4e36446c684d30b4a5d229cdc225051e043c019826b07764c9480481dd099a1e842d08d8d0f5e12f434982e2a5b7009c16382c91b065e5c6875245a5ee1a9435387010b8215842f0513b8db60a32611c5bd09792146bac92452e1d1ffe2af97588f6300cc0908123051a1d4c08f8d79044a024c14792b51afe01842e780cd0056009401384cb01d61ec46c887a507ba00c484b81071b06343c16287ff1b1613346c686db0c4240246c086a725ed1ffe32597a325b51ec62698d8b021a192c96d97a31b05173e012802b004e03b4815428d823e35e411283dd256a35fc090828f004a00ac01880271b2a0a3407680eb09b6137426c8d8b1b22363431587290b4a173c42887ff2cca3dbc38ac69325ee36022e7c4dd1b2213646c685a5018e205c2e7428d9b2a047c6bc8225256a35fc0308093051e308c9c980cd2026205c807828d0a6a1c54bce8d8a8e2b14d408f8d790066009401580270abe36442e885a10b4a36348a294371e750a3608f8d7901260a3c11292b51afe01849c9876d10563f2c019828d1b221c5431586251b1644ac6c947158e520f7495a8d7f0242047c1478031004e599434992f71b024b241be87b103050a369c980332276362c6c292b51afe18ac030811f1af2024c147822520261d4480787152cf6061c0d7916b051a343a38ad2b51afe18ac030811f1af2024c14782250eda3f2c1ee81230242007c018837d072a4b241568ff50e023604132974125de35f46c185f50e2a48c29c9c121023e135c26a84d11b22362c6c68f7b2cd5308e6ca92b51afe018408f80270c42308c38c871b03061ec49c984cb09ae5ec29c9c6930c4236546bc822501260a3c3b6882b0d9a1ca46c89367abde3d6601385de8f63047c6bc822507ba4ad46bf806102420a3c01892f71b0209ac1dd87b105be0b8c6c283010d2e06bc6c68d0f26ce4c94160918b1af9308e3108d95023e35e411283dd256a35fc030809302460484147810f0066007c01887010bf617cc97b8d81079e09ac1dd87b105be0b8c18086971b1a4d9c06693250f1a077414c85a11afa3d641438d910e52308a9b3c121023e00cc012802b004e132c26b84d5097236446c594371ef643ea3d8c093051e043c3d887af0f1a41340ee84d509a216846c58f731b194bde1e482fea56b5d5c97b46518c921944380509d89460ed4b8e5089a56a365426a86210126009c0c381830e321c0431b8d9308e25c9c39c428f864a00c4844828f056926d6085810d020e35ec6c18d0f031e11c4b52428fa6ce36544da8d8b051e4224087802b004e0df41b793930c42191c36792b52b5e048c28b8d770bc236448bf8d8d0d4e42746c05393a1120c949bdc031056d4d9e844832500620ad419c937b1b0d26d68449367136a0dbc147908900660ce41988d951b02193c35295af2eb14deeba69088a6cf422419292f780620ad2147d089064a00c414782b4a1234b4c6c6428fa1120a3c6ca833913690a3e26f9089064a00940158031004e03ac84882ff1b020cc46c382b7051e5e6a848c02b064a00948448033003e00c4a909091056e4ad63239608a12300cc1da9089064a043c01381230a2e049c2898d77097a35e46c686dd0c42193c6c590910bc23642932d7a10a2e1782844cd7f004a0cdc6ca802709be422284ed09d065e35fa927d76325a549261fd8d82a48b1394351924ea35b0ff46bd5147845a01bc1c78d86a257120487d5123821a13e286fc3812f55434e19b853f0c565eea857c4d509a2362c6c6809f10c5412e0c7821d021e000c9059791209541ce26a862b0885411616292b49e871884822486789d2009c1a09797003a22744338d9299fb33fcb9e495b891e0434046802700ca3d0c8378d951b12400c6be895b1afe099467e8f391b1533f60df8d7b030e)) (q (ReplayFast.packedGroup 6 0x48840b48f630ea65a846bf86431b2611e4b52478f837e1f740c88d7a887701bc21d8f630ea6120c68783a11b06114c3bfc47f090248846c990611b1115862b0807c8efb0b148228561800a0a9221dc06f1aee10ec115821d1b2235ec0df8d0f1eb205a60378d77021e14d42a5922102d110ee0378d77021e05942038d0f08fe4882203c1bf090e101c6bd43a180de35dc087803307420d0419e833f067636546bf8d871b0210ec23f84811b2618949648fcb09061e04687922122ad10ee22d845d0a6a188496283cf8efe4b221d0c02b004e218a1adc33d053300c4883428da03204861be82b880e71e3c3ed8381219101be147810f0066047c09081231af2024c03783a100e636541a0834d068e0d2c6c18d871b0235fc22983bb00c20a3414c8d8b0ffe36444288d8d25a6133c7ed4299803e01bc06a80731b2a0d046c1834b1afe1df422983a11b0a1e9c6878299030e45ac0d58081210635ea14cc06f00e636541a58d7f06b60d1c6c0801f01aa0d046c1877d21160df4013818300de01cc6ca834b1afe0d6c1a38d8104d60a3c00f80d50682360c3be82a70c4e364c030811f1af20d346c383bb08a604841e783a10126048c087803115a210ec0ee878f0f1a1ecc06682df09a60c046c882990ac243fa21dc01f00de03540398d95069635fc1a08d830efa0d1c6c0835b1b0a09ac14782a70f4e343c03084530742047c6bc809310561d3c826843b2ef64112415c5a100de01cc6ca8341069a048408f8347079e35e46c38d810776007c06a8d83069635fc3be8ad11b0a09ac14787a71a1e03a401980310f5e1e7416f82e306021a4c14c84bd0c0e36346c48417093611ac02084328f4f06bc7ef477d858a47bc687435b80de01cc6ca834b1afe018408f8d79069a361c1a38d81077609ac1a08d8308a60e840748093051e043c01987a1203e1ebc3c4901305c60774266869306b50a3603780731b2a0d2c6bf83471b0209ac1a08d8308a60d346c380e9023e35e40918121051e188432586331b16364c163939b0f4e0a9a039c3a100de047c6bc809302460484147828d1b060cec19e8d811afe1df43d080730c424024b918d0f1b0a0b246c9882b1ebe362a415cd7f00c21354826882981ea5c92039c77d0f4201bc1468d83067a35fc030811f1af20cfc6c3833b1b020eec1358121079e0e84049828f272641344148d8b0c564b94b918d851a1e03d40398d7b035625ea414c06f051a360c19e8d7f023e35e419f8d87067636041dd8121079e03a4019846308ba3dec2408d911b261ca43128c248efb047c6bc806f051a360c19f8d87067636041dd833d1afe09ac1d080e9051e043c01987af0f120b8c0ee86930d2e0d6e2d084bd1b190a3603780e9024604840198031051a35fc1ad8d8b0ca2118c0bc82b886b70a346bf845306b6343c26a80310242048c3be8d85023e35e403783491b0e0d0c6c083bb02420f3c1d0809302460a3c018839105721884844873922d625423bec2d11b2636141c882b90c825a221adc06f01aa007c8f7428dae82114c1d0806f01d2047c6bc8093051e00cc1468d9109ae0d6c68787b11b1620a431086250efa1172414c7b11b1606fc6bd806108a61db43df80d526424c946be8d81068a361c81086df0efa1daa3d8c4530c564c847c48d7c86b70e84030811f1af2024c1479013201e1db47e5802706b6362c31592e51fea005c002837d08923fa429a818703050d6e1d08061023e35e4049828f20261d4403780e902460484019802706b61a0c2328f61221a364c2a986a388f2363a341d77b20f50d6e019818702e20204232845a851b114c1478033003e00c414684d509a24e4c6c58d8d0c42157c87d9783225611946c48d0f1b261b7c8bb88430eaa1efc414835b20fe1a0a146c29f00c2114c1d0806f01d2047c6bc8093024604841478033003e1db43df8fcb051a361c3518d0f037e35ec81086df1b26400c24793651afa3d8467e46a38742018408f8d7901260a3c809806f01d200cc01386a31b1618acb9f8ff508de0df46c28d8f22d64392351c55f08c6116c31084650ec90a3622980e901aa009c1a28f6d1b02364c135959d25ca343c1468d8a874301bc07480d5023e35e40918121051e00cc012802b01860324113821b044a36446bd8d87223606fc91d83491b2a343c6c18d7f058a0a346c5930d08ca13e2146c0270c36157c6c98f5f08c501be012802b004e01bc075924515b2362c1d08d95005600940138033051a135c6c8855f21f650dc92c428d823e35e410d806f256a35fc56c8d8b07423654019828d0c42189422e84811b250a3695a8d7f00c2047c6bc8093051e00ac012802700de03ac076876d105603343c68ad91b161a8c6c683a11b2a1ec41468d870246048408780331fea4c941be8d8107f20ed40ee85a1097a1a4c35486c70e025c642b18d930c7e118a56cc6a31b1a0e846ca87b100560094013806f01d603b41468d87256a35fc030811f1af2024c091828f021e00cc31584d5021635ec10d80cd0eda44ec7fa918f20d21e344158d9118460df400b869308921b342e4976303b91a8e1d08d9509a200ac012802700de03ac076828d1b0e4ad46bf8061023e35e40498121051e043c3518d8b15b205e47bd83f91b220ed41138fdb25a52b663518d8b0742365426884950f6200ac012802700de) (q (ReplayFast.packedGroup 6 0xac01280eb08a6088c147809300be18d48268789021e009c96b83f90d4e0ed484846a3805600940758033003e00c496b8d4707f254849fe9265079918d60378d77019a35fc1fe83811b0e0df46c180730ad236540e981691b1600cc00f80250056009c26584cd01d6363496b86a709470fe4a90936a87fb360c03980cd1afe05a46c5806f1aee009401580270742361c1fe84cb2c7e03ac0858d0f10ae35ea1fecd8308a615a46ca806f1aee088c04981691b160a3c0878027203214d429f978b1b210e8603984530ad236540668d7f00de35dc111809302d2362c02f828f004a00ac01880270c6a413444083a107fa1e243fd85350a7e36041da8d910e2a0bfc07586930d4e363420b84a30b42548a31ac06f1aee00940158027099603ac083810b1a1e4cc46bd407388a615a46ca80cd1afe01bc6bb822302d2362c0878027069a0d1c6c38d8107020eec03983a103ba134c2d090291b2115a60668d7f00de35dc111809302d2362c147862b09aa18d43b28d8308a61ec42b48d0f07021a8c6c347658c6a03a40b48d8b019a35fc315806f1aee088c087802706760cfc6c08d8704d65ef41dd838121a614d443e8d910f421e249aa81dc8c6b05a46c580cd1afe18ac0378d770c6a114c21d90df1b0518d60b48d8b09aa03346bf862b00de35dc111809300be0a3c3b6876f1f961fcc2b486351b065d043d892e51a1e005c002844902be3fa231ac06f1aee03346bf90df0ad117861c093488ad305a46c584d500de35dc111828f0126017c3b787f30eda3f2c0668d7f0c56043c7f98ff5055a5d0400b82651b06110c6be846500ee3cfc687443b82d2362c0378d77021e0094015802701da03ac26e84d91b2245fc6c640cd8062033421d845326ba360a21dc1d3019a10ec018856906860d246c08d8702420e822b4c0cd26f510ee0b48d8b00de00940158031004e132c26a84d31b2a36441a582bd01d60dbc0948517080f144ca9140cd8062033414cc3492e9a0ad2066c06f03a603ec01880cd1b260a642298d832072256c1b783a91052343a14cc06f1aee18846c380cd1b2618f46ca8637053205a46c584d504460a3c049810f203214d429f8d91074236041fe83b526ce4f4a1fec06f1aee024c111828f00be45c21d0c06f1aee024c111828f00be1db43ed90c8853305a46c58d9509aa01bc6bb82230126017c147810f006600c4013837d06b6360c22982b52ce241343b780e91b021e243f983bb03ba168435684bd1b1a105c969844921ce3642066c1d302d2362c0378d77004a00ac013865f07420d2c2e780cd099603ac08589b5021a041c6bd874d1b06343c3bc9077031e0df412140cd80de05a40e9865f07420d2c2e786471aee088c0498d8b00be0a3c0878033003e00940158031004e03347b1829921e24b446c8853509d6178428b95b905690e8607d8e2d0ca61bec094416982d201bc6bb85691afe0e046c38d85074208748d643a180de35dc0b485691afe36141c08d87249201bc6bb81691b0a0e046c384071a1e10ec1d08621051e043c0198453058a18d427483fd1af6063cb178f6302ce14d422d84652e5a1d9231ac28f08a610ec1d08621080e343c0378d7702d20e046c386a31b2a3db46c983a10c7e18d40b4837d0066007c012802b0062009c89593fd07f11a8e19f83451b06360422982c5264915a62038d0f08760e840b4837d00de35dc02f80310c9e190c81c9671056a36546c98d831b020d2436f845305a2361c114925d0f7e59d2203c483080e01bc019801f0fba022404580d708b63d9c289973b0ad110ee21d87ff1b0d10ee21d8d0f074205a41be806f1aee00cc01883811afe193c35182b48fff10ec68784cb074200cc012802b004e041c075834d0d475ee4799440780de35dc00f8187080e022a21dc16906fa01bc6bb80310ffe1a8c910818f2e6236146bd8d95243210ea3ffc4cb074205a41be806f1aee00ac01880270ffe03544158d9305a20b246c190851afd20ae3218d7f07020b14bcf8d868fff009c15a8d7f05920b146c98d830c7642bc6ca46a38ffe031c06484cb074218840378d77051e043c019808108ca116c29a81671ec658bc6bf864f0c8636546c997310d451ffe01984cb021e03240378d770e9a1de40b3853508b6009c23f8d8f0a725ec23d9cd87242236023d3c06f1aee009401580270f650e860378d77021e00cc26d846308ba14d423f84831a1e48841d080c9018e059c7e9877e874300cc26d845d0906343c6c4804108fe01bc91084811b26119423185351aee043c012802b004e1e9c6c8822b02ce0e847b180ed01ee1d4c0758d8300fe0cf41648d7e8f4f136c0b4806f1aee009401580270f4e360c3d9d11d021a361c84283811afd1e9e01984db08ba120c68784811b2601bc6bb80250056009c22982d1074208741148d7b1b0e042c88d861b1b290e8601984db08ba1194231853500de35dc147810f0742059c57c8f63000249ea1d0c16906fa01bc6bb818f1b0a35ec1d0843baeca35fa1d0c031057105a626d801f087605a4a208d0e82d30e846c180330876116c289853508ba01bc6bb810f02d2152c6c8822b02da3d8c3d3818f1b0a102c6bd47a788a618840378d77051e5a846bf86510c9e04946ca8d7909ae344a0b4c3a11b06114c019843b08ba188422d85131ece01bc1478d8f0ad2) (ReplayFast.packedGroup 6 0x362c0378d77021e030c2298d830f4e0d0419d816d1b2a36043c0862b0d8901d603881251afe01bc6bb828f021e0d341a38d871b0208a41c0909480e304946bf80fb1b2205a46c580270a6a01c422982bd1b0603a43d38341067617646ca8d810c564b2488184a280e301bc6bb853501f63644012802b00e208746bd918101d24f02038c1251afe05a46c580711b0e01d419f8345069a360c6c08d95012a09ac315974125e501d629a839f00de35dc0928d7f1b0a01c46c381691b1614ec6c780fb1b2201d403b924926420b1416386a31af901de0928d7f00e635e40378d7700be0a3c018932520d2360413283c323e235f491883011f86360a03ac6210c565eb2038c1691b1601bc6bb853b1b1e14d40928d7f01f6364402f828f021e0e04146843b1b2a0e842759013209a3fcc8078751203e061c03b8627087a10fc6c9807126ea15842e78d7c80e3061c0928d7f02d2362c0378d7700be043c00f82a10e6a01c403a8d0e80ef01bc6bb828f021e3fcc0c3805f2026407c80781251afe05a46c5802b1fea0ab496d801704ca364c2218d7d00ee173e7bb8d0e88770a340928d7f01f636440398d7902d2362c14780250c560e7c7fa9741079f42b46c1439f81f636440398d79004a00ac01380971b1a138c2db952301d50a3607d8d9100e635e401380e9051a025c1e78d8c851b0a346c180d5024a35fc0378d7700be0a3c087801f20263fcc80f8187073e36541a38d8121160b147ef8d0e873f05a46c5828f0c565d04155428d824a35fc0b48d8b00de35dc02f828f06820cec6ca8d810c5602547e392c8824b03ec6c8806f1aee017c1478027073e03a41a18349067a0d2c6c08d871b06365404a822908a61dbc40084a321ce173c6bd81bf1a1e0a34310806f1aee017c1cf833d1b06114c14783431b0202541a48d870452404c80780731af2049c09281691b165f04223871908e210ea2e7c39f051a03ec6c883431b020d2c6ca8095051e0cf46c1845300de35dc02f83491b0e08a43b788010946404c7fc80e9021e007c01390e715f22184be081871a1e41b4045428d81f636441cf83431b020d2c6ca8095051e0cf46c1845300de35dc02f83491b0e08a43b78801094603a40878031004e439c14644a380e635e40b48d8b0b4216dc7b78d8c88771c0431b8d9287fb138c7a643cf8b6e17621cfc0fb1b220af40398d7900de35dc147810f004a00ac0188027230213746bd80eb043a041c687818f073e14d42ec85b71b1a025c3b4439f82d2362c14787ed06b711ac6c442bd804a00ac01380ed20e103ee01880fb1afe0d6c1a4910701f635fc1ad834900de35dc11581691b1614fc0398d79024e0494147810f006243c43c187f3079e406404a8097002236046c68449078618849e982bd0d520e7c38043cf80620ff21adc0fb1afe00c46c3835b079e114c6c1833d07fb10ec31082b6879f361c1e781691b16043c0378d7706b643c43c187f31ff203ec6bf822b0a7e01cc6bc812500be0a3c01890192f0e00446c08449068618841d082bd1b2a46f43948908879f05a46c5810f00de35dc1ad90f10f061fcc7fc80fb1afe08ac29f805f051e0f3c80c978720090f3e0398d79024e114c6c1833d2d3e188421d435b81f635fc1ad8d8308a60df40378d77045605a46c5853f0b8a01cc6bc812700620ae415a932f2f8103ee07d8d8302d2362c1fe8d950c56128c0b48d8b00de35dc087833b067e36046c38381079e43c2251c06f1aee128c86f843a894705a46c583fd1b2a18ac07d8d8300de35dc29f828f1dfa5eaa1fec0fb1b0601bc6bb822b02d2362c29f828f021e0d042e783a120320ff41c08d7b0802361a1d0c0731af200cc0188095012e36041d08d8c87fb03ec6c183410b9e01bc6bb822b02d2362c29f828f021e2be480c85e12ced03ee0378d77045605a46c5853f00be0a3c087801f08a603ec68781bf1af6128c6ca83fd15f21dbc0c381910fe6363c03ac07501150ff60188095012e36046c683fd0ad31a9c71744a388a601bc6bb822b02d2362c29f828f080f18acba080cc87fb01cc6bc81691b1601bc6bb810f076a0f0c6c3838121e242d48bc40fb88a601bc6bb822b02d2362c29f80731af20a3c0198031058a03343158d9501f6025404b8d811b1a0d1c1d0c4e50d4e0bfc0f684bc81f701bc6bb828f045636140b48d8b0a7e043c57c9019031e0e042ac8d7a819b463cb33844880e705a46c5806f1aee017c1478093044618d46c180fb08a618840398d910a7e134c3b787f32d8101ce1d08d87005618d46c18073004a009c1fe80eb0ad236540668d7f00de074c0b48d8b1aee00cc00f8407099a58fc6c6810b1a1e35ec42b837d266a128a203c3a11b0e00ac31a8d8300e60094013845307fa03ac0378d770446024c0e9805f051e043c019801f209a1e2438a837d07f20ed4a9081dd025216842034715812603346bf806f1aee088c31a8d8308a603ec31093211afa05a46c5828f021e40646c28ff50a760b141638d8f0d47343ca7a8d92874318d46c180cd1afe01bc6bb8381074118d62b48d95004a00ac013834107fa043407543fd8ad2137c6ca40fb8ad2365426f8d8300de35dc0668d7f07fa0e046c3837d00e6074c019801f004a00ac01384a300de35dc01381d301f615a46ca8d8300e60ff41be80cd1afe0e046c386a31b22)))) (q (q (ReplayFast.packedGroup 6 0x43f429f8021263a3624b8b84131afe112431081212309173e24781072e3d15761108d7a872708ac11697b2855336141548d83067a0cc404a83932f6a03d41be8069004e0e446bb855d1ff6390c905809b215a218ca4e455d821a0cf401384cb215e42140388d9485530cc404a83932f6a03d41be805d004e0d4427d82d11b0a364c1c897b71aee1574bbd807b055236222aec74d0aba1f4c2b0c3b522f10aa6232846b08ea0aa46c58d8f1b22190c8fa455d804a009c3a687530fa61e64864901b2f2235e227dc3932f6a0df46c18453004e5d346c384fb1b0a0e446bb977d2096498a27dc39306fa114c1da91790fae1d44bbe4393831e5dda0b5c0d524b635f43aa87bf09f6361c0b58d77072215720b5c74d09f6361c06a925b1afa1d543df877901ae08a42ae837d07260e240b585350a765d422aecf0d1b02042c9c78d7a89f7035492d8d7d01da0e3478684a3af4a360221fc2c50652114c01280270ea2407c040877d030e48841be817c874335dc1148fd4824b13546c7832d08a611bc0928d81012a0e846bf974126190e866c7846f1fce4e846c383911aee488429d8229253104961968453024a499c1d0439d8c9a35fa156c5f50c390496237930d1fd5037e0d9817f02fa15242aa95ac81a3037c0838d0f00ea360c6c984df1b0a03441568d7f058a0ca4229839d0c4218ec6c5843f1b1e0494236c35b0e65049601281251b2201bc8068d76887f364c31d8d8b0c42037c0838d0f00ea360c26f8d8501a20ab46bf82c5065235ec229819b073e0204b1793970eaa1e6406487bf09450e7606f830589be035436d42ad81aa18f436d40df89be364c013839d1b26137c2368d931b0a01d46c182ad01be343c194806101a235ec22984df004e15c40cd839f01021d543df8d8900820c1421f8d870aba03ac27d809b043635e22aec0670392223227dc4df004e03acba380711fd1128e1ac83db048d10fe0cd90b707b64562182c34d068e361c6c08305216d10ee26f84f881bf43f4493848f0046363c06f8d8926d235dc6d28d8b0ada119c29d8aa8855b137c01382ad07435d046bf40d189be009c0df810b1a1e0344162839d9afe0ab61a5863d256d03461e78d8f0216114c26f80d1074236043a69025073a35fc1a582ac879f042c26f94ea874306fc6878ad5073f11d46c4439d804a3f84845837d217e5d946bb40d1837e343c08584df004e02741a396ab214a01ac7198d771b1603446c792210a760204849839c81a3122c068439dac7636349c682bd8c425912156c02700d218f4b1e925b0dae36046be869323f90a3e012802702fe05f429a855f06fa364439490790ba241241da85a1054101de8128027069201dc6c08697051e362c32192d91afa47f46c182b7005a218a03bc7870ef2134435a8495013a59c4933837d071a0e748ba80771aee03b490a4077869201a43f48097004e188432186370c82362c0318417089220b429a97af1aee21ec10e80771b210a3e1a483dd082e018c3fc87df0fd2409426880971ede1a5c147845323fa20b46be925b1f7218841ce86cd089235dc1119402851f13443ef84170d2e3dbc2d083dd0ff21fa432f8d83051e188436684490d8e172438786e509f61cba147c69706921de48128025004e4e9415b826305c60ed47d884011af25e546bd428d882e13443f484430c5635fc310963b0a6a018c3ef9025012e0094013828d1b023dbc34b85a1051e360c19e82b704c60b8c1da83bb05433ec46bc428fa04a009c22991fd105a35f4116925b2a2e3642146c41709a21fa47a18442848711c48fd41dd804e01a43aa87bf113a03ac842834b1b06365422982d103fd05b6110924c82d3362402084811b26227423284db00d6009c0758863286e03b40858d8328d201f46bd86df0d261d343aa87f90f7e3f048108d86824b134c6c58481055103ee0378d9109a6362c2678d8d0832343c26580fb08fe0aa422e8d930c8a362430b8477155a55a455940fb9af6343c0c7815b03922562039c10d20dd01be6bd8d0f00e601bc065cd8300eb10246c2407380e2009c0398341212d01c6012802d003a00bc04f889d1b1a364c2668d8b0c76120496e406f80de009c034806b1afe362c42b9331099a0df46c38d8d262a0fe49058d79076a01c2039cd7b1a1e360c0398d7f00ea361c065837d1af6343c03780c90996009c2ef85dd01f614d438e85a10a1e482c6bc970b1f5a1dec3c087890fb6077486483b51b020bfc35292b107123612065cd0f00de063c06380cb04864eb46c98d7d0c7a5ad4786977081f7132c01380fb0bbd01d66bd8d0f00e635fc265802700de177c03a80fba62a36342668d8b0c9e157415b4075804e01bc9058d7900e20ed4ba683f880e74cc479a40718192132c2ef938b0a6a168482d886080df0d2c1a68d7f2662361a012c1691b1601cc6bc802509a613346c893151b1900960398d7900de35dc147810f004a00ac01380fb1b2201c403a81251b2a0e8427580eb021642b40838d7b1b06343c0c7934e824b03ec6c8807500e635e401283cf02d2362c0928d7f0c5603ec6c88075057a01c40378d77051e00940159741019a087403bd1811af501d603881251afe05a46c5806f1aee0a3c03b80751b2a18ac77e8d87067e0d146c18d812e8240243d487f32f3901de0748071024a35fc07d8d9102d2) (q (ReplayFast.packedGroup 6 0x1de03b83431b020d2c6ca83250196114c0908d0f01be11941618d7d037e0b446c98d850902122c6c58d8f1b12419c09241bf88ca0d0c6c080950692361c1a58d95064a114c0908d0f037e1b7c6c984811b16362426a8413008201f483d874d045a089410f87e9051a36446bc8d7b0882363429a83fc837f0c941a58d95068636041a48d87063603a4229835d037e025422981211a1e017401390250fbe1fe441686c9045a08941f08d911af2177417193150b42005c8038d8c86bb0c941a58d950242343c22984d51b1612046c98d892e6645da18dc1211a1e114c2328d89008201f43a687550fd21efc1ae84650dbe1aec35b8d93090243746c542c3807e0b2c181881300f907763a882a881bf037c6c980cb0242343c03b80e903ba0aa68bb8d8881bf01dc1a18d810696365406580df1b16190c847914523a210746c686b30d2e0aa49d0934527463612154cd8106a204846878d7d06360b2c16140df8242343c6c4846b01be01dc1a18d8101960d4415493a114d235f2154c1211a1e3624235804101be01dc1a58d9509aa0d0c6c080950692361c19280cb055235ec1c982cb1afa36147ab81248727114c0908d0f2ef241ea06fc0770696365426a83431b0202541a48d87064a032c22981211a1e188431b8d890082104c23580df23050b0e1818a7081bf188426a84530242343c02e8025004e36146c4846b20ce110c6c7900f01be404c1148d7680ef01a406584530242343c02e80271ffe363404b82c31b1601dc266841705a20b2c0688d7d1b0a365492d8fe7275a0e4419686211b0e35dc1149013201e0d6c22142c380d2009c26d80eb005e22746c986430902451203bc069004e125403b8d9109ba58f40758d81113a03446ca8697113a034435788a480ef032c0908d0f004a009c03b846508e211bc0688d8f1b2a0b0c1c98221045635ec6bb81ad02f90b0e1968417099a025c22981211a1e017401280272026403c31a887b0586112231ac32d08a6025c0908d0f00ba1dbc400918d0f721786196835d0d6e13c42e7c4bf093d01de266809700d2032c22981211a1e173c6c980d11b2a0cb403b873920f6188401f925b1af901de0908d0f004a009c1c9822d0456361c6bb807702fa1d340c380808b9f032c22981211a1e009c44e80eb09be3654311832d20c636148a3822b1aed170eb388fb7064113a6bd48d7a87c7061c0be42c79f5a0ada161d7772ed90a3e2388732837f1ee41ae4121820e0b0c6c581211b260f8c6bf8627051e365444e81bf00ca009401384e91b060b1c26f80eb1b120d1c1a684691b02361c75e90091b1e1ea48a687f3081e35dc9c881af221d13a61478d950242364c44e8065004e01ca1f1c28f1b2a04846c9889d00ca009c1a5810720550b0e08382c28747014c82742c3851e36544338d8309d204846c9889d037e35ec032802701d60c941a58347069a35fc6c08d87058e09ac1618621054e407c3de938f21a235f2147c1211b260a3c31086230586362a166c08923f24102161c1072e850a3e0908d93051e3af46c782cd1afe0e8c6be82c319fd0e8e1478d8b09aa04846c98d8908d2104c22187f11f960b346bf83370746041c7c48d83073a360480497231b0a17846bb43a3820e04846c982ab25920b1c1618d811b0635f41cec33b1e110b361d18917051e362c26a81211b263624234841308861fcc0838063037e35ec9338d8106660b34bda876f08a6360c19e9261056e0e74aff8362859b499c6c081211b264e949d08d83063635f4166830314dd0e8e1478d8b09aa04846c98d8908d2104c221900f00c61ad444e81bf1af6019401280270cae0f8c029826f006e17f432983a30e3635dc7db96711f7208746c18d811b0e114cbc343e38d6a048414786571b1613546c98d8908d2104c221900f00c606fc6bd8d7d26360e7487996711b06114c36f82cd114e5ed41969012873b04846c997051afa0a3c6c584d51b1211a420984430fd61ebc083889d004e3604bb58267210a0cf426c8d8d06c60c0482e428f89b60a3a14ccb4f07b6290a147c1211b2622740328025051e0a646c182c7059a35fc6be805304de00dc20e967285330a3c0908d93113a009c08290851afe120c454428f8242364c44e8027051e35fc14c8d83020a421214cc28f1afe5da414c8d910906369214cc1211b261b7c44e8fc5037e35ec1ce82991b0d0e7626b872920421b2c3fc87b8851f04846c9889d1f8a06fc6bd828f1b2208841ce8d870b86360c22986df07c640822e1c1051e610e7626b81211b2622740df8d7b004e5ce46c1833f2f2d0a3e0908d93113a3f140df8d7b004e0a3c064821f0436361c6bc97192e690a3e0908d93113a3f140df8d7b051e360c22986df07c640841ce8d871aee3db4b988d8f09061e3a1f1c0610242364c44e8065004a1ef43dc901f231a0a9c9738d8d04c635f420c8053006d0a3e0908d93113a3f140328027020a3fdcbcb8d81067e40246c387a50fb2205c1f183811b0a35dc0d7828e87c740243d287d90f421fec01280270f460f8c6bc83b51f6216842db85c31b1915862b081ee873b06fc6bd80252042361c6c281af204d0486090895b1b050486090865f01a236542e7848f020e196c044802321f65e641ce4121ad1e114c32f80d11b2a123c2e78d77037e35ec083865b1b4a364426b821d1b16) (ReplayFast.packedGroup 6 0x35ec6c1907722e635e4bc9901a8023001c08680710022362c2a98d8f0242343c1cf80710022362c2a981211a1e360c03b8d7f087e1e5c03880111b16157c6c885531b1e0484687800701da042c6bd819b0442093a008cd8300ee35fc19481211a1e0b14038853501961d343f48fe10022019c153801708890046065874d1b0601dc6bf832900e214d40908d0f08de363c033854f00223642065c1211a1e360c03b8d7f058a01c429a800701da032c6c8854f1b1e11bc56a40cb8652048468782c5000e134c06582212489032e00380ed00ce033203bc025004e01dcbab817c80ef01c400380d502ee01dc6c5855b0ac6486a03bc07102ee061c6c1800701da03540908d0f00ee1d34b42975480ef01c40bb81871b0614d400380ed01aa048468787e91b0a45ac0d993ad1b1e35f41659685057a05aa008c4d30fd2001c07681211a1e01742248011021615744164071800e01c46c58025004e06140bf9785030e035c06a80771afe032c31582788197001c07681210b66343a03bc025004e5d5c0c24071804a009c0bf978d004a009c0c2817f2f0a061c1be800701da035c0908d0f021604346bd81d11b060e441c78395071635fc6c39539058a0ca410f86212e89001e03880071b1601ac06580771afe0ca40908d0f08a6017401384db024a034444e80eb068e360404a80df03ba404a06fc125000e362c03584db004e034444e80eb069a361c1a38d810242343c06580771afe0b140df822d044a087c06f84651b2235e46bd908b1fa25ca2092c0071b16136c03581211a1e032c03b8d7f058a114c01381ab051e06fc9088d811b12010409287fd0ea2407c03c815d211504960d580071b16136c0ea862108ba10440928d8d1b2a009c035828f037e48446c0869700e2127c150c4bf21f109ae10e8d7a83ab04946c68d95000e362c26d802700d606ac14781bf2422360434b80771afe09ac03880cb0652048468782c5004a40243d087af0ff60b8c1da84f5097e12842d081d505410a3e0928d8d012e001c6c584db00e201ac06580771afe0ca40908d0f058a114c01382a9264a0a3c3d942a9819601dc6bf832908a604946c680970242343c02e80710ede20046ca918d0f72001c6c584db058a06ac310845d08221782147c071019601dc6bf83290242343c162845300ba009401390691fea00141be83811fd20f8c6bb41bf9b0e08b410f8d91218a35ea0d5cd95000e362c06580771afe048468782c508a61194240847f087e364c3de81fe824b365403880071b16032c03b8d7f0652048468782c508a604946c381ab2cd64744232848108fe364c1d095830abe08b46c841ab80ee009c0038d8b00d63ffc06583511b2a04941a78d8700e235fc19481211a1e0b1422980250c4206ac23293d108aa1204b9683a1030a1a0c38d972f15323dca0d5c077004e001c6c5806b1ffe032c1a88d95024a0d3c6c38419013e136c0388d7f0652048468782c508a600947ad8f670a6a3bf46bb855b0aa6157c92f8d8f1b2200dc11680390356364c23c9582835704946c380071b163d6c03880cb08a601dc6bf83290a6a3bf46bb855f1b221ca4116855b0832136c0908d0f058a01747b081ab115a3fa20d5c025004e061c0be838b1b0904960038d8b0832136c038806b0242343c06580771afe0b1422980272422186c6c08d93090244ac8e8862120125efc6c48fe100821d3482284751b1e154cb618d7704563642038c0071b1601ac06580771afe0ca40908d0f058a114c01384cb024a06ac1d092211b0e48446c08071037e36542688d891b1a01048e8807909021d346c98fe10c4a40220dfc027000e362c03580711b2a13446c68fff0996032c03b8d7f0652114c0908d0f058a04940d583a11b0e48446c086212f7240247ad8fe10e9a1dfa038c1bf1b22032c03b8d7f0652114c0908d0f058a04940d583a11b0e001c6c5806b00e2446a0dfc0cb00ee35fc19484530242343c162812503560e846c380071b1601ac01384d7099e36546c6834d1ffd06ae265800707cd04960038d8b00d6048468780cb00ee35fc1628025004e06ac0be817f06fa157c6c884d7099e36546c680d11ffe0d1c6c08125211506ae06480071b16048468780cb00ee35fc2298025004e061cbc281850aa6157c6c78d9109ae36540688479087e1e5c6c281ab049e35ea003c025004e0a3c06481bf000e14d40bf9785030905761be8025004e061c0ae97a6851f048468780cb08a601dc6bf8329058a019c236428d835a05fa033c62b0519001e0df8067051e13340038d8c851f032c03b8d7f0652048468782c508a60334203828d8c4e03446ca40078242343c0138fff06b6032c03b8d7f0652048468782c508a64c346ca80d1068e189c6c090090f523f843f9874d088a001c82241bf819601dc6bf83290242343c16284531aee36140df8621051a36540688471051e418c2698d8d1b2201bc1548559058a0e04b5387a51fc23d8c3a692c500064112154c5350a760ff46c781c3042a176a146c0cb00ee35fc6bb832908a6009c26a84070a6a14fc6e28d90837f35dc06580771afe0ca40908d0f058a114c02e81bf1b2a18ac26a8407122e41a47fa882d000a057cb6e41bf819601dc6bf83290242343c16280d10c4e418c6c6938d1b024024092cfe10e9a0aa206fc2291aee032c229837d2e4d))) (q (ReplayFast.packedGroup 6 0x510c63c842b0a4a09dc65e938306f22e9a13bc6f50df20bb404091a1079909ae40587c1025614945d3836710ca18241bd424f9016037c06586f90aea13fc7cf824f16925584592424f89fe15d44058169103a048406586f903fe059412785c919a2179c8d58bae849f15d47cf886b102213fc38186f927de150c1bf88650bce3e8c66841ff89fe304c60385c90b52077624a963281bf048438c86f90dee07740b4857509fe033460380df1836179c8d58b7683ab1c64065812102d606fc37c86f703aa077438c86f90dee03344bc874716ed07760668c1083ab1c6438181d5132e32dc7d58ba683ab032c38c953b1f3e04840ea85c92d9e1d1c5d741d589fe21ac40887030df2150c0af899f1f4625e20dfcb3d037e32540ee8c0b0df207541ee83c705da327ca898ca083bb0f7c0ead48f264506fe37c86f7019a56da0d5c3df06d2057c2be927e82d70f5c5cd816b07ae032c38c86f9174e2e542ba84ff1f3e06ac5d785c907a63e8c5bb41ab8602037c1e982ef16ed05ae405871907ae2e9c5cd81698aea51b20b2d27105da1ad41e383dd1e3d0496b65831d0d6a232a090c0cb024240d443987450e362fc409286e10d722fbc35a871b0dea468c5e983d116d905760a091e4824b1c6c58d83d716d9048638d8bf10cfa2a4206fc7190dee598c8d881e101bd03ee1e98b7681972f0437b86f90e32032c1e88c21019b46bc066957081bf57bc2ef40cd9cf623fa065c71b17ea2f041b387190dee032c43687c10dea037c67380cd0a6214ac095814906f622242ce40cd81be339c5e08cd7019621b440586f70e32330c0668703194a3eac7c18931135a04ac1eb8b5704b6479446f950481bf33e466b871919861c0c0658bc10dee0334436880b07ae19bc5ab80df194a3eac7c18931135a10ac095825b23ca322206fcbc10dee1c64661871b17ea0f5c5ab8cd70a061c0c065886b06ce1bcc2f38cf510da1f0437a8531025605140a483d106f606044d68c210c12057c8d186391c41034633a8612819b15d42bc857d194a316449489ac81971c64661871b17ea1bdc0658f110ae215d47cb8ca481973c644d640bd8482177a040c2ed0d6101e625686b080ef132403ac101017901c605b84c880df1bf437a83a6804f0d3491c402582325922008c415242d003e36986db09ca1ac2003c099000d00369148df6800f02dcac24005894e45d2000c00506fa003c6bf8001000e5d3c7a44005801e35fc0088d770242343c0068d7b031e000400380ed004a01d46c1832d064e0cac0028d951b02361c6c580d104ee11c4b5280270e9a43346bc4027a48202bc8f8400f9b0a000419a8d8706524922006c10b000d0016000832b1b0e0c9c6c0832d1b2a0ca46bf974d1e450006003800502160002002c0751b06048468782c5000a35fa000c0010242001c0068d8d1af6003c6c580111aee035468780711afe009c3a687791fc201bc0b480fb1b2901be7ad91d10a6a18849048860801b00446bb812109a2133c006402780de009a038c06f000e0354baa80111aee0484687818f00ea360c00380ed2d0a128c3aa87bf00ea360c0378001001e362c00380ed1e1a3c8c3218d9503fe364a002c0751b0600040908d0f000a4d8a037c00106fa01bc6bf80111aee001c0908d0f021604346bd88571b0501be00381211a1e01bc6be810b021a35ec6c182cb09f501be00380d5001e362c96c8d93000a09bc00881211a1e0adc03a8d830c9e365436f9731021648840e4895c801f00446bb800702421354269810b001b36540378d90800b09bc00380d50242343c15b80751b060b446c992d90c7a25546c54001801a00046bf80052e9a001c0908d0f1f7235f41659656800b00340088d770242343c00280111aee01c4135800700e200446bb82231af200340008d7f001e01dc6c180ed0242343c01280791b025e94bcd407984ba4902038c00d000235fc00780111aee001c07681211a1e01747f48003007e3fcc6be837d00e1003e0038025012a024c6c08d7904ee49048f88405015d000600681211a1e00446bb8001000b36140c791ac8003003c00680111aee001c07681211a1e032c6c180010ea61d54b9587990f7e35ec1ac821d07b6406a000c00f000e03b40908d0f00f2020400080048103001c0088d77043a4912002c0cb1b06003c0088d77000e03b406b81211a1e017441690131fd24c9c3a6901f000a14d404082a708ca10f431084611b15032ebb7800c80ef00446bb8007021235ec10e80ed0242343c02e977b1fd1003e84e800d800e595c00681211a1e003c16582c500ee35f41378d7e801f001c07681211a1e01740088d771b0e08a4007882d0e9a0034013c0271b1101c6137800701aa0ad2013c1211a1e0104013400f801a361c0088d77000e035404a8001001e36040388d7d04e201dc013874d1fc2032c9d68d7e81970e041524077800e03540908d0f058a0ad46bf4027800e03b40908d0f004a009c03c810b09d101c600680111aee361c0908d0f059601c46bf8381113501c6be2800d801a361a033c1651fa65a12006c0072cae019c0498d79001a0df40088d770452001c0908d0f004a009c0858d7b031e059480a878103f21f6c2b0406786fa00446bb8229000e03b40908d0f00ba20b480987931ff200446bb8229000e03b40908d0f00ba0094013810b021a) (q (ReplayFast.packedGroup 6 0x1ab21bfc06306fd182682b82968bc306cc2a795e88b9b3eb41ba406b869a0904109806b07f2079c9c545b58ce219bc63745b3986631042138c7480d713ac03580bc8ab30f44550406b8426085c08c83eb2bc601ac2ac85b322122bbc8ae92b1072e4e7422a892d09e116ce38e8213042e04641f595e30b6a4424577863b0c660e642b5892d0ac7122c2784561829a5462035c34d0482084c1ee84eb00d640a42ef81e707f21c7498185710cbe1ad42b08fb511de23322b0c8f311a1157627f8709116501ae035806904820d3427590290bbe079c1fc871d1ba91566939911a8a7b065c8764523832a582a27dc2bd0c0a3e3c96644f58bea01e4156892d00ae0c5c03a44e98c7a597a251cdfd1bea37246928de1266237ba008c4d1002112868a5845a88f32e345c2842b170d11b64a3846d026604e44b6446d931a04c45ce445d8d72551a1d1c3130745114e269853708825ba42c342cf859e182c03f930b0869110e26c84b6887f133c2e6443d88ea430480e905e885b044c3b9441d899e487a203c05900ae085216ec2dd2a050f9e08e943487c7427cae383c687c3185c89685f7289d0ef608c81f08743046411781f0873f03f405fc055017d0e4e2c990a08723197432c86b50cbe3c721c7c3d107ae2cbc591872b16410e2eafb8cfa870f079c980924704250e1601a82f705fa0d1c4dd437fae12135439f435d83764aaa045c05301150d6e1768320869f20c43e091170c1d0d2ea3d91e707d6047c93383ae863710ac30642e38be620da170c6e90a450b4622a92fa85873e1ca5442bd8066008c0a742a9855204cc09b89f4855328c40988ba084d715dc135858319210a9eb6a8c9c851f027c271923484ef017c0318dc684d715dc66041d583aa26aa127c23b201507fe11d8fb083b30dacafc41d5aa7626220cfcf690bbd067637b86ff07510596ad286ac82c751fc2f694be82430cb43dd40e19ada35c43948d6a81bf126c8f585ac819b376c70540cb8dee1be438c80cb01be0384090816502c60c0406694ac82c7058c2b8857d1f2e5aea0b2c1210dee1be438c80e1019a037c0658165169206742b8857d1f2e25920cec6f902c5059609086f70df2038406f80cb2aae3e7c0b580cb0dee1be438c80df01c20334aab8f9f10d63c6c436884902ca334466986f70df21c6406695f100361c0c37a91d90d720f741e382d905d2551c66693e72b0a583c34394e082d7140cab041638b92140caae41218e322e9c38c86f70df203840668cb701be032c381816310da21ac424812107ba0f1ca5b82d905da32f465f86b92a8e3cb465c942918f1058eaab8724824303840658f1b0e061cb435a871907ae2d149388cbd23b232fa070c71901c2075460840e181be048406587190e061bdc31080e102c625e40af857d1e3221b443a87c10f0a14c4a70812b08ca06740cf8b7701ea0d9c1c3837b24fe0cd413282c1007e22c20b1c0df0e321bdc49494e082c312d435540e181be048406586f707be06ac07096bf1f2e15c49f785c907a22eba070c12101960f7c06f87190dee03840b093ee81c3037c38c86f701c205862b88f9707a254d2070c0df0b8a1bdc2dd80cb024203840d583df06d21c0c7cf8f1f10d61ad43e483d107060a7c0b0892912d5058637a86912bd903861ef83690e061bdcaab8f9f24fa3c7c9f7886d0a7a1ad42e287d110ca4dc40e983d102d5037e0b086f70df21c6406f80cd01c2058a0b5c3bd05b21a5497e8bba82c707fc60b416182c2037c06587190e361be40708c9b199a52042e48f9f27de058c5f540e1a8e2058406f8121019609ac0ec816b15ae1bdc37c8719019a05ac54d83d301c229aa0b5c0cb0242058406f826b03b21c6437c86f702d6093c06682790d0e09da13ccc1707a62d3213bc6f70df21c64065812102c2037c13581d9049e03340b5865f206a57544358f1b10da202c5928c05183a302c41096ff180e46ec60d41d98e3216842eb81d884d71c6428c85750d0e326a0ecc65f206a21ac40886f90dee18cc32087190e0607649e88596849f52b40b5c0cb0cbe40d443588110df21bdc319864102c2037c09087190e361c0c07080cd24e2175c0b186870a32165c0ec8cd119a64fac35c83dd02d647dc1e441d98a0617249f7854307023a3a0b1cc9b2ac63332070c0cb0cbe40d443587c91e36058406f81210e06058c1b483df01c249fc991853f03b207fe1e88bb683b318fc38c86870b2e3ba41ff8ecc82c7032c32f903510d63c6c439874510da2074405816101be07e437b8c0b182e1a1c6028c1d104207fc60385a123765454b7a41618e322b3c38c824f1822037c65c81210e361be40b1816107ba0f241e391f72ce205ac46f8c470a32165c34081bf9d220e04711416b8e321be437b86330d0e14642cb8e93070238920b1c719049e304406f8cb9019632fc35c8cbd0052552a0b0c71901be32e40658f1f11be146206fc7190e06037c43687230cee2b3c38187250aea2b12070c3850a723e6a06fc121019607e438c87030fa2202c0b581bf01be0da41ef826b0aea13fc0d58f9f24fe4fbc78f886510d6058c0b085c90bce17ac3e48383066e0f4449880e1085a04f43b890250f0e0b840ec83bc84d7037c127c71903ab0f445d340df8e32032c090816b037e207440588310e06075406f824f168a304465b850104d6) (ReplayFast.packedGroup 6 0x38ce00d8ff69c63006c9084e2d80364602710c01b2235387e00d911c9c1f006c84b40eb803603aa01bc01b006d382e00d8f0e9bef006c78a4def909220f26d2d293050636926f5d5e9075128665c783d91431379e7ad865c9bc7006c05d91e52c663ff410a4d938cde364a6ecc6ed06353756a5593d69b9302ecb198215092a53a26e3c5fb2c31210e07280d306c6210a371c0bb0641038e3a280e30dc53696b198d191b2b0434a2b4d93a956504a6c8c2ed299e02026c7c01b03ce4a2c25a952a9b1b4afc2984d8b80aa14c26c4d1c72ae136166c283c32cc5361e27590649b0b12b403c86af0bf644226c0d1b112461bec6c04d838e3216726c0c4ad00f2454c2df4d7f803619249f680369afb35e43804d7b86e6053a6bcc01b21712ab60f18aac9aef006c9da91af05d219226acd5fd042d019e07b80668ec30f0c0f942df808a0c2413380a30ec20b7a6a5c11702fd351ead8817e9a7f104c2184d3b881223ea691c3ff075d09461d9840e849737ac69182c11bcd030e12880c30495349633293089a371a2c47d4d1981760c8a689c0c300f5343e7e987d89a171adc3704d099a661bec8d84d078596352a585c25d2b1127be17a83cc93ab27544f78b0a9a0b142478b4d03a2c2047c8fb82372a15276e4ed83d9162133fe37e86f90dfe1964a938e2c99fb1aac35883472d2523ce1a288f28d771aec3704cb78bf209bc30c4c95968a15d459e4c9180a2022263cd4c729c531ae51f8a370b92292a62ec09b27bd316e58a8bae95d3136c27c4ab39b7a080c726467f81d213e233cc6792ad2317462d868115d119e633f8c6b0cf22bda33fc67f18ba19cc5594c7599ee507c650406580a60194a204c6f98de3acc1998e9898df0c9c1968ea6907f07641e38fb08c8f392c6dd81fd1c750b36787853084d74d149db41d584d607520b7c093107d019613782cd091e191ca9f826f00a601949d082b702de0a6c06d91a72ce5191e24782cd0c8e4e8413795cb07625834b394647891e191a619c06309aa4042612cd572ce51f5628f845287d308941f483bb0faa1e240ed4c238a3e012c21a4b218e02192628b8515006d191e137953e859b014c7ef80d524b609bc166863d0c8e59ca166cb21059a1922590d66f00a63f7c06a925b04de2c8414d464980a63f7c06a925b04de1924b39482b812e20aa567c575159d25ce2fa89730d892fa69c3861c85c3202c17043038e4621b4424876506061a6a22cc70708b12e9604084e523452e3602b829a970b0d4469f49f787aa0f444fb4b2f8c060bac3564b2d85da0c7a591c7cd19e12c86343937c8913139469d42cd89125e643218035059a035415b48f1813a23c258acbc10b922e9a577d4d119cd2b662bf8b3495ab08841158e0e93930f641eb89c895a30a1c1448b14955b05041074aa99dc65944744494b8552252c09c897095430f644e746b381ba12cc2df85c122361bec3594a9981ca034c1b14a7189aa45b2534c53b2c751cce2358a688e2b1ccc38a4a69a2220104b6d4a35914a421cb1d4a3385da4bf2506c0bb289d26d62569174933f14340a749959d3a14aa2c8c5070b2214aa081c1030ed52636383866d0e4526262f6862e92f7139425b4191832234624a7c94f132a28d40988ba4825305e409449738da245d24aec0930b4a133caa6495b81de4a124aac4d1203125364a68a33026604c45d1494d9326253409c897292a3378c46a8e0e928f1bf416349318b0631c219ac335066239d2484c3d914b123fe2a7916123b523ce37c86ff198d23be9e783d107b22832468c3df1f35233659a83d7171511ee33d847a9197050c0a580368fdb086c3f643938e320e4a1a5c36f0695148e10d8522887b010421e48b38322587a458c0f32d1922a607b96a4905300c441441d7844a075a453c2c5249522962668d1a8ffb11fc3fe489b821a10ea146c2310519068e0d18f70911b17fcb4a488981de5a02440c03b1c6121f62c896b290f71c64b2c487589b2474a433c4e52669215e0c6964290a314dcb20484d83f65302034c0692c79210e1d89654873f08341cf435d891a0d721d0c207074107de11b81f6907f134cae2483786de56ca415c0f922e520a600f8f5c8e1f1c3c5f44817831a5762389c7050e25204e2fb95088fff0db4a6f45b98b72516a3fec4db213103f607e9358849f16dc12747f980b23e723f6c0f122711f768ea81528fb3088cb4c47d784ae103a3ddc3072d3502be1e180d301aa578ca1e8119015d1ece11c92108f630d1c353919c8f5311fc87c47a788d25c223d2c6f727291e8e0a6814526d91e861a482ba8f1f0d44372478786a21d923c2c3c528ba54823bfc06f0c391df62429368833f08d40cf477385620a023b7c6bd107e50321b4c3690e2d1db695687208ed3506c1e44765a44e1c8a3b1c6bd1e411d1eafd83228e7f15fc84047398bca18ba399c7331a0a1b0468447338d721af468147159a0e343435b8d0a8dd337646ac46cd9c9e387c0c78d648ad71c642b546cba11a05f2364c221043e21fa363d605096656fa362c6b10d560d1c36d46a5a3164e1a351c5f329911a662b581172ae91a5633595448d070bd414042c787520eac1a482c68ce33904709818f1a91196e73a83bb1cf9193624d884d0d3119161f5836b236d19061e88b2c8c6b011c21887630149186e2f186e72546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c5424fd1822e5dd22ecc23f0bb13f2e06082169ec3499c7b04fc7a85a05427e2c05700b2085a12cc259042d3f0e01b8f1f26893f0615386671f393ee61eb89da9f6f0dac8f649f1961a0f4c1ed8b7b05de27c27cfc3d707a20f6459382ef13ad3e76b698ca095e70f5c1e889db05de2caa378c72510da202c3e086f106f51cb68ec8af30e591f163e28f9d29fd3dc630b933d0dea1bf437d82c7022e05fc072823d1ee13e7633e866d19d53e6e82791e68ab315645454f778066008c7bb4f619ec20ada19ec33d277d3e3e06a80e909ed3e26789867d159f2b3c56247c5aa021f127c1d201087536966d2865f2c1e227430b86fb0dea2e4a7bfc1450a613dee2fa959a82cb499c0b24f77913a197c5e6cf1f0c2d2d865b083d717993dce0bc83ae9ee317e415b806e9ec30cf418e417387620fcc0b983a49d6351945154deba8f20c7a6d2c65f0c3d364eb07933d0c2e17e44654d059f1e50b2636c5070add2bbe5778ccc97874dc42718c6296b319dc3368b59178531a696583a4927309540f0893898cf143cade4c658396073c0a3808898c714249b74a6798c60f441eb8a6698c729ec1e98a6498c3034c06b85dc85870dac1f582ef0585317e06994e6858751ec8f3941b058531367bf82ef1a0931262848700988b382c7914c4183d60f220d7c3a7035e0eba61fc339065a3ac261ec05506450fd61fa83f701d530d605c944e986314ac617c50b119614ca616c4e717bb175c2ef8bd784761702510c36b1441194e18e8b8d063d155e37d85570ca52e4e3fc8530970b557c6614ab189b61282557c3d1182d07d608c81f4954f0dac1f5941d28f51f163e28aa58cee19bc5704a4d997e15f44d447698ed20eba510cdeb079128761b583c92bd20eba158c2b12c05286e52683d9178920de41b95ce94330fcc07547c599c619f456d42cd8cf20b322dac5111e690b3616688cc8b6704640a8447987ba186a166c2cd143a16d46278f6110e60b3423c80e314360f645dd4479989e0b342da8f6110e61d147b684790b66286417691ff24e2235c35a86cf0da24464a0b8ea709560d441e38785079516ce7b682ed189e0b342da8f6110e61d142d9927111ae049435a94171e424f941a883dd0b8a2cb41e383cb28f2015c1b8837301a635fc0f845b39eda16d46278f61059a286423cc8730e8a21b441886bd27762e14a0b42cd8b6a3d844368831189e3db4166847918ce369427844798e0a28846318b910bca42ac55842cd859a11e42b885b3029214ca2d9d1132a4911e61668f6d0b6a313c23c8a210b66096c0a48f992602312ca898c528b673db42da8c4f1ec221cc166847914421a441d98edb0b3a141c0718bbb155e0a24a6187c288f30b347b685b51ec221cc3a28b930d1211e417684f101765bec46c93a5081a102420182132bca5b2223ccc610da64f9477185c5275e312c7cc83b2859b16d47b0886d189e3db41668c41283e31044248831239216ccb1980bb092a11e46318a2118ce4a4c8ca8283294511e6817919905060d6c63342cd8b6a3d84439886d1062313c7b684792452096c5ea87c5059a2884071893c8f8b02ec8f2812b0f863694141835b12790b361668aa7185a30f223ccf6d0b6a313c7b0886d10e61d145c9883117ae28845ee825b154a11e46d291e517762abc09587c4954b2e1c5539409187d11e641891c9154a30c4a04847897bb1a445edc59f17b30ecc76d4a2191ae28825ebcbd906a22f5c63086e097b31c144824bd785da4d8446c8283205e30f46c98c2e97272f6c5eb86e0966f3a9c2b94a2185da49c4abd8a20956b49c4510c6cf0da23a9cabf80ea8b6b3db462f85b5172631b45ee8f6110da20c455a8c65103a1c2c1ec8a21186a31147b88c6d07ae2cdc3e19293025631a429886ff0a122f646264c35956a31947b883d7166e1f0c795922d252604ac2f1842b18d2468c61a86d11bc52ad62f2928d15692f6693882ed0bf646d436786d1223222840e984952b0231225ebc6b50d7a1ae45eb927117b13dc61448ab48acf476c287856722c5312e62585c9188d159e2cf95e50ada159c22b91d09edf02ec1094f6d980a0f445c540e38d72038a6e4c12b1b9116d662f85b518d93d8639190350e162f727afc6cf0da203aa6f3cde722e93d7618f827517193d661b5823b0791287650e83d917213d5e28194909e9b141c79a48c1850623027a4c1df1e1d35666ac82149a4b14c429985070b3931466de803b01de42ca580c2eb0d61279611c9530922b00ec48a49cb93960f641ed8b00939727941eb89ca8f8b0d9c3e24c2d8cca34948ee828908f10b365558c2d1a4a314200dc01b059923c600d88f098bb006c62e4b2180362c82324c01b0c9109ae00d826a8ff3006c3fc48cb8036232a359c01b0d651e8e00d87a28d8f006c36347b380361eca3c2c01b0f09158600d8560851f006c14743e780360f9a7a1c01b26d93cd600d94a6800f006c0034f3380363ffa039c01b00e5009e00d80269e63006cb7c4f23803656e278fc01b234d34f600d8d3c9e3b006c9fe4f198036514278ac01b2d5515ce00d85729e23006cab64f0f803658aa786c01b28413c2600d8ffc9dfb006cb264ebd803648da759c01b2b09096600d82589d4f006c88f452d803614b274ec01b2b513a6600d94369c9f006ca904e43803654aa71dc01b28a5) (ReplayFast.packedGroup 6 0x160c6ea476d8e121db215bc27b1e3e036c15b4eed8c7a41aa140c7010502382a6f3c5fb1bcd3b9e25380ea86230d5418849e380ae278a640cc9d1baa320275cc50110c93a4e2c18978928b3e7c4a248db8936236a6f7d6712d9535563438d5491b7236c6f7869490775aa441d8694959b14045664e57a38a4232712d461193d384615c8e79196d15f64b2857d168935167488e712bea0afc8748eb695bb38fc708818f1a892b3e5678ae295772b6c55d8ac515ba37526dfc0e703dd36ce65e857d134d27ce651842b190d159e38c89f308aa159a6d7ced120423b22308c42b0c2136ae8da820b06b5365eb77805506b5345e6d58db31a2e36bc6cb93311b7d35c672b8e931ae2389475c93311dd93b1676283c8870b35e41c2803682c31abc04e8d7902c200da275c4eb0d893b966058575182138be07282f913f134262e286b51a1135ae3928fc10e45349e9e98e2e92a317ec3568f2f0ca923564a888d51a4d35a605a8d589acf359c6b48d6a9acf3b946b3846f1dcd35a623a84671ad142de85b85309c8f515c2644e45a54e19242de4d379a6e391c72250bf997e3b4c35b93e119e932ae6559401280932ce3008385870a42ba657cc4f2dae3392655ccb3195632ba85cc2f3215d113e3e68cf481ff03fc18e444b8846112c22786c48caf3cbc32b4d438d62350c35550b78df65c0c7054ee982be332a723c46b1c8d35ae6b5846b1dd12d965b283db14b542d65b383db14bd3b8638a8ee0a167039c36250a18bae4282634cc69081d42be25586b0a15b160c4d650a5841a1322851d5c90b7942861c58ed8a13f12cc8b2509d881a084a7e7cd631c9a063c70e4ed394ca33ba74bcbf90e49377e6bc800e8ab7156c1d54dcb8d2219e46e54ddd895644126cdc8d71b35374e2bd8d789b97167c9148eda9b3b130451a495192a206540c78dca9b3717ec2da4d319b3634442358d9d000234c40fe8dd28b6b4fec2da80369a6337742358dde9a4317ec4504d1f9a3e0afc69048d591aa34c2569c95f15a62a4a0dfceeb037e3a5a762d5e907493afe7ad9233236539e6b3884e925f9399e74281931c25356e6ad8ec49cc3398431286271da5398674086231d15003e00786ac9aab3d6c31d91b282130424b0b4d43868e0bda357c6ad0d5e027c6bc4d079a0e35546a182c51ccd341e73c8d071cc13aae0888fce8613397c6d683091ce93aa67558ea908d6354a1c0cebf1c360e04743501f81aa039413047bd81ee0ca41ac87bd0ea2407cb16509986264eca84bc4db22453ee61a68fb89897312c62c4ecd807a00ec00046a18df61bdc3504cc98d721adc6644ad382be2b4a762cecd1d8932fe65f8cf90b92334a80bc0e9202d425612080bd01d20fe2849c3410dad42467698e8b0c4e3b8a766cd5f08d63b32847c14d2389423699d96152be6513c02b801b285e01d27a1d2051e863c8a844c7070e0a33ba843cd190dc60cee19d8cc6a10b079401b5079a0f24cea841c5971d091836418880b0c1a1bb42924dd99bb2593a840c5751ba941fe99d942f20f30a4c00d4dc99b923e5283bd2c11a9141c6a2b9632a037179c80d92928a3b147443248098d0e2022837c5ed0d8218ba836c03b22b527864f08b9aa0d30524af890651195419eb0a942f186141961b882e9077b0f344fc83bca0c70f7c9f5505b8a1257049b85057825614ca825c05926e541262f988a0a08b4fec79a4ff58d0e3fd2820c82903ce54ca815c68b1db5409e99d861d132305340a28f1e92972e6c6ea8b948f1f1e3c68c42a992960aa44c85021a55639ae2358d629bb7376c735501b8506406a77ec0e91df93d66077902083d300ac0f443f787ee3d622abc7190aad35de9538d768edf1c343b747bb81de1eea168c68705a11d8611c8760905300cc41448f3877e23ca2b0c5290ac1227e02e889e859f00fc16741638d82058a811c22521953c46a948f109dfb037477e5021808e44d2363c50f0d8d1dbe339876e887f088421f442d833210b26a6c0f92f1d0cc66a68da684db0cc4136501d858a4e5a56ccad916a93cc6a948f308ae754a42b9501b8dc655bcb195019a45e2eea56ccad9167940560118c34a023115c9094bc398c612e40738159178538be7178656a01b40d40718872a01702dc02d5009a4f2143c79a50059c660f1a579c2ef15e63f4a57fc5fd089e1454aca493981a624e2404c2d129ca20224f1c31923d1271657f89e313893ffe5848ffd87b627b24f1c3d313c53fee1ec947c803300643f3843493c315d45d349c787b227844e34ff787b227fa7fac4552bfe17cca7982d09fe74f4479286549fd701642994fd59c16243c0a7801a9c57559c6524d9f83d6367c2df86ff1cf5367e0f585c083d300cc00f85731c860b940f480ea82eb11542c98fd50dfe05d473d93a89b3311fc21149998cc62662680cd011b32367c7154fe9a902326a4bbc9770b062f8a532d3f9199d26c653289b107ae26ca532c3d907b629926e8cdd113453f9e7cc86989fb7408c8f04b17962e0f4c5b4c3d115f92c5e58b83d716d11a6638c84550b1e141c34c955a93e7319c287958713e53f5638c845521453e7e2c18a2a9bef30442be89788d431a846fb4aff87b60f5457f42d18e320b424f0c3d713c137ae6f5831c93e33e7c4f84fd396220f4c5bf4fb9ac360fe24edc9db1f720f6c4fa4a8594da)) (q (ReplayFast.packedGroup 6 0x31e48ee42bb8ab21cb43458bed05760ecc6d3827bace20ae4b2f827b0d590aee2ac868b0e5a07e40c3825b153a0aec06081bb042d0aee47d8f8f05752a7675b8e711de23954b8a830b009a1b246b7915b01823702544cedb2bea35147e5472daaa226c47ff96d10e59294652883d9179129be1eb8b4c8dab1b541ed83d91619282653783d7150d279ea5d8b9c93232f541eb8ad892c305e416342ff80aa0bfa3e7d1d5238a232c2ce472d87b2290a2acd44705c61cb42ac8c970f9d1a6e34d95348eff14248e2915521451c4e37d89910a6115662ac8403055a1f3c0b1855907d61dfa2acc55902c610245d045598e5a1f3c18e929d064602d44f382ad24ce0b644b090c702c61f1450487130b3607543908d070ab128264f3861d0e3a1bf47b990c893cf0ba4aef8eb292c32584201816312c20fac3e782ad0efd15664368a8910922a74a81855892c3058c1d8872d1742211a3e7c72d055a2fb2396c72d08061f3a4a3c6fb128d1f3e0b1872d07d60ab467c877f94120c72396ceb9288e0b8c0b1872d17423ae4204872da88e1cb417181630f9e1dfc4f347cf8e5a0ab44e28323063a187437d86f5198e035405f933a8eff0b8c1b5947b1f5e1dfc2c78aa28eff4754a0d8f25075d1da68f3947b24ce32a2396d44705c61da43bf82a7128a058c7ce872d13ce0f541ec8a9b2c722e0a396c2ad02c61cb420490891ad621b44248f9d054e0c7416c950320d51dfe0b187690efe340c4b083b12b2e1f3c9ae477f82c60ec43b48df71d6232543bf831c992b0f6c64a4769a88e0b8c75c81630ed210249e489e786d6479c93388efa7561c7476247698f8a058c1568eb920760c7493382d90e4e41ac436884910163fec2cd871d0c3a1bec2f186fd075e153c34f84950b761da44f388eea0d72eec1ec8a44a0771c9c4368849138a479c4ed89d905b2540c4f84ffb9ff60c8c18e916924ce341c8464ffb8f8a1c9c4368849055a058c4e291e705b218742f189db13b2540cb578cee9d73511c17181631a064f226fbc3b102ee583430e4d038762479c3bfd2670efd282630e85f92bad279e4f38a0899f30fac4e24cdd8762052412d94b3018207422bcc57918b1336600f814d1ab1330e81d8bba97d350b45f44cad86d60fac8f38f871d89250646a89409953506c1d24ba18c3a187c9af806e93932e848e249c5939227123b9c36d0ee515be2da80370dfe115c2b74c999a0652a25f6c2ef17952bc61f595d6954757a41d786f50c392a7e0bb81ca8af315e46614a67847e4dc252ac25b0762596a4b0ceb107aa3b92157c2af001d242e38e951123791cb61d8896082c729540b18c970e59058e0b182ad0e5a1f145f88a6712162fd4171870517da1af43b28351063a2fbc16c845894cf058c1568bf10f8a1c9c439874517de54545fa472d855a058c52a82ef162d058e0b182ad0e5a15643e2870b0e4621cc3a28a9e8e5b2a8c52a816314ce0ab43e2870b0e4621ac78d861d288e0b8c37e85f90bee57c464c835106460c7405a82d91d660f7456f872d08b22bc264cc76515be4c7c35b8af09547058c5704a9f953e0f445414a9f953e54545514a6794aa0ab4177816314cd2f2eaee8ff68d370f446fb416394aa0ab40b18bcb0d36325e944902698e73c7c30e469b87ae0bbcacf442187a230720b1cbcb06ce1c2c21082ad02c64a44436861d0bc617cc34d870b1d72337234dc2ad084241ac38581630f8a1a6c1718ffa8d371c2c948886d109232ac3b28351193e0c7441d82d918e63cb464b4163855a108434d8bcb06ce1c2c3e28c8518ea0b8c66c8cad193232a424d82a302c633e266cccf119a6518c675469ba0d618742f985e319b21f14385872110e621044368849055a434434d8cab05b251dc3b250d18f8a1c2c390886d17960d9c30e85e310ca17cc21082ad19b2140466eccd11076333a66cc2ad179610843e2870b0e4221b41b3861d0bc617cc43287c50e161c84439884119b214046504cd999ba336c8378cd8884341ac52a9289055a20a4210861d219317e478f80b52c41427e1e88ee498cf319cb0e909f0d8e3c3c173831ca0d72f2caee8a55055a0bba81dc3d720752f2e38582ad20d62eec5e590d111be4322868c7c51ff52f2e3e2870b17961c8a210c1e708421872835c2ad14aa0bbc5dd8af31fb65bfc5844ff781f62c2252ad06b1fee41ac52a90cd87b22ef25e5c8731082511c1718bca94ab1c2c83582ad0f8a29644df872310e6210498b8a5520de2982835d0cd20d60f645b650cd93f641ae846906b055a1f14385872307b221cc4209317148a1a54521506b93da0ab45dd870b211a20ec83582e3177141ae1ed908d262e1f147fd8b0c9fef3fdc5b84b07939615fc4a149eb960e0f6c4f54bd1a0d62db25e5cbcb20de2f42864cbbd10762ee24dec3d9137942365e18a82820b0414191506b87b227ea7fdc90506a20c8c18e92c12ce24c6447d4bc387b226e25d0c2bd1785282e5d08f95176528265dd845908da2e747ca8bb093cf0f441ec8a0b08b228224b0c9410b06250e7fd89e69283250c1ec83d71281250e4b083db1285410e653902193a60f5c4f64ca787b60f64584485590aa256a5f2c4ad1a66137c36241b383664d4217fc0ff017e035417f469b99561a6c5f28ca70c5e2b1a7d7d2671f5d3f06a8d83fb078d3e7e2bf90429e5f) (q (ReplayFast.packedGroup 6 0x2be05787608f0b026c3c242cf88ee0b3a41cc22f26e11bae8178ce8807f1f1401f41699d4e07ac1e5412595ca0a2467a85e725263b0c79588390ae21bac3e3905706f500fe49c803f024a05a45088a0715ca1a7e1448cf50bce4a4c795882f0e1621145fa96e723ce0b64ad0869e942304942ac8ce6807f04940b4803f12720d6c503c3d1184124e60928169120b0f64525442187b20f44508412582d215644828125155e40d4436883108420f4454d9409183504960b48905140e00fc49c8a29206a21cc3a2886d08420f44944883115360a241a793f3025604948e2853105d614346b48e0a945324140b48a0713be5632503c90502d215645574905927240d4436883102d200fc2ac835b140e28a44828a2da06a21cc3a28705145a40d4436883115be0a24309834f084e04ac2988c532ab6471437f8cbd02d63342516c5e7215654545704a29a06a21cc3a28ce1144f54546714a07807e24e41ad8169140e289681a886d1062271c482c905051228269498c82938f40d443688310c1a271a503c55918fe15641ad8ce119c6281cb63931e940f40d44358f1b10da21243828ce119c6476435c869d07ba3cb424a8d8919990d6e9b0835b2c3a026405a83971d4e2e9437e8d7903c646d24efd03510da1834ada49d198fa52c455c49c7993e52c45624939a79205a401f8939138e0f644e882ed2dde365c00f8023238a273c37e945f236924e649c816893a31cb484683d9206a21b441894091489273e0408ba5096d271e81a88730e8a21b441883d913720a24949902f0c26273c2158a29144e271c51249cf945e28c451689c785da049249cc55907b22902482d03510e61d1455f951515791cb638289bf27ee2962306c8310e591796144962687130f441ec8a0682d305a45e042d59cf6177a0b4c55923c605a45dd903510e61d144e34169972a00fc16a89390ab205a41c483510e0a24145de439785da36441e58d4f09ca3d221c4d2892c3a40d4439874526c20c7419182e705d602d43068bbd2c46382c54189cf0c4217ec622871b22ea179438084b107120e5c0758255081d273e933868b139e369c1d890c6939f499c68d460dace22ef44ef86b50d7a17965dc80cb0bf61974b66865522ea3d6c2428e3a82d324e481a886d10161c142ac87650bca273c5cd83b104b610ac6ea81690c1a15c45d3812b153d179681a886d1062179440589df0d6a2cbc504903913a1282618e967113a1277e7908b7707be2db22f2c5e506362e6a4e8cb9b177205a42fd96cd174d273e5cd8f2f12d524e681a88730e8a24e45dd89c7aa2a2ef249cd3c90ecb4d841a882ed206a21cc3a28705177a1d9409286bd17710b562ac8bb6807f00fc4e540ad87ae0f644ef405b8856568c6ea403f927200fc4e38a6d07ae2ce41eb8a6b139e1f141eb903510da20c438283d1051242ac1a786130bc61bb40958427238a14c437f850713a2282459285310a0e1bdc94d91c50f8a40d443987ab10da20741f591e728f6077c1778a1d03a60bd414f926700360b54036805b015a3d7c35584950b5e2d224e8cb31163e05ac59949cf93620a243e283d7206a21b43828f2b138a0d3c2f183d906d6535409589cf238a05ac4e84a6d938e00fc3e28705127215645848a6d14fa2e5c544c355120929b65418ffd0f8a40d443688310e0a0a1c9d392a91e56178c5368a09222a1f1481a886d10624e9c14383d315120d5481f8bb91fee0a7c38d83eb14392a265bf8bab06d65b9c0b58bb294db1f145c78b910d221c6c1aa891b1ed640fa504c59519b9271e3e289c693af2e6c2158b9492731564aa841c98d7a1b8201fc559007e07241eb91e2839307243379578839329b433e8b5a807f07244e58559007e275c50483d7172a554481a886d10620f5c435881125522db45c58ffd1fce543ca9a8ba712d606ac3878b7712722eba504cb390ab2275c5049550950b0a2458849398a1224e40f390a2941340d443687c1106231e45848b1b0c2650e4aee8427025614cc8e28531166a163c5a486ff02d62d124ebc9c7139755245ab49c78ab255444e583d7172a0f5c81a886d1062271c5cd49cb8ab240d44368831167a2ce44e3c42b18f2184a396c42b1bb10c2e39183d727850b06215861284f740d44368b07128624ec4e5403f8ab2198401f81c994d60f5c541403f8ab2072401f903510e621042ac83b32aa20c2c13d828705810c2e14482c18d1639b213dcb0d15fa1ce435e8b10807f156401f81c9a9962b448178b60807f09ec01f89c51f320524a59825b042203048fb81c90b2a5384a4f9600807f40d4436883104f6061c2ac82c1061607e47cc81492966096c98085d7042203048fb81c90ae216543468a9d1ae639cc72c8e091c4e00fc07a82890d923aaa185d03510e6210443687c10616271c1eb828907b250e486a89d6861720c41858b0d15fa1ce435e89da858315644ea8f99029252cc12d930115de175c10880c123ee07242ca868d1ae639cc16582c11d764e9474a430ba74e524a13dc55904f62d645428663141109ee5fc855904f648acaa882bb98f2184c8ee8bb919de40d443683d7069e147c59f427b8ab22fe455d85590e5a0aec5518559169a1a2c13d83b31cda3abc568830b16bd09ee13d8a891b4d2d361778fda9513096c47d81c515110aee15d8aa3aa3e495254eca6515de) (ReplayFast.packedGroup 6 0x2c4182800f155a26ec166c2f5006d0716303868b0e4e21ac071805b13a2051c5e5860f0e2e1ad4b2f82cd038a547c79e41c58c0e0a5c39c88fb038a39c474882bf1d6d1ce6303829714ee4f945628a910e72164c63c8e708e73299462d8acd29210b36303868b052e0b340448d3b10e62104436880b158a2a4433b873893a32f2c02d80e30c0e0ecc6e589c713a21a2c4efc4ef13af3d7c38b49d1852e273663c8e6c938f2a641f7840e828f051c9ed49c3a13e27824c2c6030c021bf41e380070d5213224a5c4ad2ae124ee393886d10e6202c3a2941714160f5c5a949238e2e01cc20784df1d4d2416b8883d7120325ac2c18b9a8e2f1ab4355964b1dcd1a7e2ee90292dd9183e2568d331246079c6cf8d8681f70f5c07d460d895a34cc3068f5f0d89183625681e10b7d11e643a86b11a861aac17884df1ebe1b6a092c92d1f61016e01f828300b615c4092860d08f21b9c391886d20ae0d3a306c12501c60f44306860f180e289434f8ac28c1f00fc14184790bce271c67a460d824a00fc141805b07a2181c498887f01c618344808c85180e096c3e1812b2602273c2f185fb17f23caa306c125007e0a0c1e8860710fe038c23c86e70e4621b43068c0b13ea183c6524479a7b22732092c05b0ae2038c09285330a5605242839534824b00fc14193c30e4621b441889d70c25016e303803f1262488c141887f01c61c9c436883125261c5c1a783d102563b0c2f1805b238a14c437f850708f2049464689d1181205ac63d4125824a28b460d4479939e356418b86b10d5a1394ae8405b807e0a0c303887f0e4e21b438b834f02560f44071890500b649bc23c4931806a4fd223cc72710da20c4949886b1e363224603893b19063b0c17684791385016e38b860710fe016c0714905807e0a0c393886d0e2e0d3c0718905130a04dc63849058c0e016c43f4835aaf63a9a02dc72710da202c02d8ca513be183c49d4717807e038c49887172a1e13c238bc2831d861bbc5ca80e305061c9c436883125262eec43588110f92181c41a82cd222a2f045b6896b174e06ac387871716ee2ebc1ee890492634f0c4a549019262261230dce931815183e81a886b1e3621b4418860d120253bc64f835b05da0a0cabd93bb0c1e186c64e83dd24e255fc7af49f5990a183465049c3a06a21b4418870506b60bb46a782832af60f2c9dd81df1ebe320249dcc8529563282487c28318cd1b5636a8eb2920b423c6c7417dabca05f41b983c8918305d45ba487f852e00fa422c509157246c47a0810112591d967da8d0910fd1cb62ca8c2f121d1b5617a857281c71f1407143bd85ea0ef22bdc3d9138510862108bc081c715ec07189048cdf0f64500457b81c62f021dccb4f16362d147ab8b4882eb0f5c58e40e3a06a21cc1dc857b02ea038c86641758af640d41dc887301c605d439689f48af705d45dd83d902ea29121dcd03510e61d141dc951513b50ee60ba89d8860740d443987452a2a2caa13dd03510da20c41eb8bbb0bce4a4c7e987050d720c0a0bac66f208605d41ec8705177a4f243b288c511820bb45148ad72346393c35a80b928ea53ea0bac3b920860c0413d903510e62104436881d106219bc4f693c9137227ec5238893108a0f441768abb251a0a2451591ff1486178c37687c324e2280c9ee81751ebd0ee6821827b0cde181c16686d50af624ec1ec8bbd27921d941dc82ed177228a42fd8ad70dfe1be41b98b9294471ad4938493b8c0e0b3436a8301108b40d4436881d106227b44dc8a4707a24a3414485e30dda1f0c9ab8a028dab40d443686d507b22f5449d8b9a8dab202c51f8a2b0cee285a13dc66f04f64f2414cc4ad0102364437d884484f719bcb8084ad206a21ac78d886d1062181c4ed89c51b3e09ec14c86fb0bc617ec8d8860f0b8a503436a42999a662f942778f5e84f719bc13d83b90a12288c2fd829893d727ac1ec94a113d52b5e176919f174a47fc7534ab9895a142488a91a52cc608ec6e24739999e1ce456b4a318a12288e69991b10d6a5662337c6070cdd273679589bf8e162fd233bc4291f3d19be33b866f07b2288a33bcb950cdf19bc1ec91e30cde0f6433b8bc0906b109c068883510e64f0c39146778cde00fc14186770e0a0f6480c46778e0a19bc01f828307b240d48178f2b10da20c4309842b084e2e6c1668bb915e60a5c81a886b1e36178c9e48ba723461ad49f294fd18b62ae443891c48cdf292c382803f050619bc3e28f2b0bce2912337c9cd0cde19dc4df49cd807e0a0c38290351e5621b4439886b0bc61bb437788310f821d1478d86130856109c4f683d107ae0dec09589cd238a0b34aad903510da2074501ca0513a628fc6358fc9010127361eb85e3139a280c17691a30c361ad451883dd282e0f1c1a882730ca52bce690955b04e6462255fc3710d050bfe17f96208a4b10ac2924abd8bf63c8a55dc6bd0e712ae65cd88e7175d15f62be83d72a692abe52083d9176d02b605694d887b72c141ed89e895470da45bf438987122de254ecbab16e23e2c4b847398cca1ce2341c6030d0529f67cc94e094db00a4a1447738bfe1dca517c601217128a630090ae9423142c2954a078dfe31322b0c1450ac1096694d825892bb089c4ae437f88d20dfa4b9caf313b524e69538d7e908b36146c0476181d225ca359c0d70d65)))) (q (q (ReplayFast.packedGroup 6 0x22bc07180cd0d3e21b412e825b04aa01140be93130a62471437d850d1ab211e4092417d915e016c07180cd04ba096c12a804503f205140a6820d02fa35e41c284c9125a103420584a71e663f6c27c82f1111a445435783490d361ad42948ead1d3e0e3c79081d71b7105f606680e3041a016c34f886d04b60114092911509921364a0c4125906215f45a88fdb252609ec181812520c62da2092d67f04f640ca066c0e300b601141299275019a07140929115262605146bc82cd02fa3484727829d895640420bec3050875049602d804501c60714066911504a649d498981451af2213c1b4820b02490336071805b008a094c93a80cd02fa0bbc4c286d50a1612ac22594e084a705349ed417d82fa0a7407183b90422074c02282dd0a6214cc8e286f704a616747ed838f0d6a371c2428950871f4f941c78c5a853b038c02d83b90422074c9ed804502fa1a7c435881110da207485b82dd0a6214cc8e2860301ce13f42b882530d8a12547ed829d17ce316c54e94230b622ec21dcc05b02fa01140719275029a05141df8d790d3e21cc3a283ef0dee14247ed83b9109e0fe46e3848112a10ee693a83b887df016c0be804501c649d40a68145077e35e434f88730e8a53842958ab91fb6122c23f83ef07f31ad49f286e1197d0fbe32b86ac877f016c0be8cb3008a038c93a814d028a00dc6bc8149019a181c1a485090a52175c7ed869b077e039407386db0d163c121dfc05b008a038c0be8145029a49d46bc8cb3006e0d241dcd60106d3084c7c6847886931c7c34f886b19fa497c25686af1fb61ad49f28c5b053b0f5c1dc4253aa1e213a066c04501c649d402d83dd0d06094c06682ef108a0fbc2fd89d71f1a02bc35686b51e4223045c28bc106ce49f41eb8b46819b094c1ee804501c649d402d90171f7642541b487a3019a18347ed93232bba316a066c0e3008a0da45f386830afa094c02280e324ea330c794828301961e8c0a681451f720a7484a90172cba0efc1a483f90472084c9b885cd0a1614a425e83b3218e3a8406696ce8b9b173438043bf8caa19741df92f11c150efea7084850a55094e02280e324ea016c38f825305de0fb41df93db042240c40f18dde877f05140a68d79001e0bd41df830b9c1635f2129c71f0d060f7402280e324ea181c80b825307fe43bc34f830b0d8e40c4b4582110a5240ac5c2876314991b1e35686fb0dfa46a47bf8d7c84a70f743418be70afa1c841858be70afa094c3904683808a038c93a805b0292543ca5981470422279405886c70d060bbc0f18dd313ad0b7616e82108d8f038c02d80450292084481881472a1e1a0c17781e307da374c007468381c601140a483698422279416e425390e61d146618d0b10d61f24436967f07ae094c5b88aa317550c2e43587c9061625b45b78ba906d22dea185c3d707a22c9a16ed6010a61094e42483d7177625a44b882dd12d90116071805b04a6096c022860706161a7c436840d0c0e346414192231262487450691c30d051a7e81a89bf0e451a0e418929317760d3c1e8897d18190c2e12d92a504aa0ecc6e5830b06be3a62185c8d905ce3a62129c05b008a038c05d82130d3e1a0c37a86fb01c6016c02291e50176084c08c809b0c0e1b1c207835106be0c2c1cb908703be079c38b8252872f24c43fc430b8c0e038c02d804523ca02ec363840f0426026c1cb830a8d07038c02d80450176084c341869fa06255f2341c0e300b6011405d82130136181c34f81df03ce094c15d8683081e0d441af87179d321c5a15dc3971659094e05d91e504a60aec39cd43f289d1a7e071805b008a02ec8f282130232026c18084bf03f2181c185869f030e0aec4e18683081e170c39c96cd0d1639346de8ec1043e03c486580a88e73586c039471798ea564c98f893c8d071b1c8f242bb830e479405d830103f20aec348848f08ca122c34186c78812236468c827123111a7eafd815500425882185c0e300b6011405d91e50426046404d860704a615c44e1869f0616103c1b0835f0d8e07dc7d881cf18ca08ec79c93a886170c2c8f2469f8c360f4448042538176479418081f904a6061c15d8691091e1194185848b0d07357c43c8db88617102446c8d1905d6462215dc18705763b6c7268ec11b7a06ec10f915b0076358a15dc187037206f472a8eeb1b8235bc10f906c84a7479405d821302320c040fc95fb02aa5794b3683b31b961b8cb0e9633007259c41738f330432094c2458ddb1c91094e7268fcf22b636f2022c045038b038c177817d998605f4436903506162d5a0bec607106231e4949404581c6016c3038bcb008a096c9528109080a2612084c25b0766097412a829702121c5c4eb965f0d16369c2028a9102fa5b22022cbcb0c0e0a5c02d80e3008a17ec4c283ff0d162732022d70301c6016c5e5860f13a20714022899113be181c5fc922b057507160a380e501ce0fbc0ef89c70792550c7c28e4304a61bfc4dd85d70db6115c2b5404581c6016c4e881471796183c303829703f21a7c0e289d701623e3410b8aad02560b3435a893b06a2011420783dd015e0f047908a2914ee00dc568868309d239b2022c187034a06f427786911c4639547388f011b8208ac022830d22b50b364dd82cd0d59071602d80e3179627440a387391246038c02d8bcb13a2051c0e2873981aa) (q (ReplayFast.packedGroup 6 0x299401f451d84ee0cf42fd871b23ce0bd41b595f12dc251ec1f591750e0214741d0880f0416132441595fb055a0a14a8391e290570534705480f824e1c6ca0d81f102a60ebc8008fbd0a52132477684f08a3b5b84539947b06d60cf48ba95f103be3d7c12e8101042d0cf624a82770bf61c6ca3d81d306d65b8438084fd067a29cc3e2851d10da20742d789ea8a3b40d43938b851142277a19ed47b23ce0bcc19e81df1e650a1628e8ae3050a20ac1eb8b5d16822cec4078b4a90572e645d18bb5101e2f1a142ca77050a5374589433da3ce219c13b85fb0e360bd41b595f12dc251ec1f580d301ae1c0496793152ba23c5c00386d509de097410b82532452167c7e28f51288e4c64abb8679067a3c146e08e711d6e525ca6242778bf61c6c1b5947b291209dc1f583b106d657c4a3d81eb22ea3d7c12f8073081d09de38d947b03da07ac542850f2a160dacb73915f0bf63124b7083eb076a0df40a98d471442102420591750b36075435a864f04ee25344a782a912c6246c4d842779c0638046f08dfd1bea09dc6ff84d310552a1638d836b0bf61c0228ec51d177d29de575828516b929cea4194cc94cf4bf48d98f3b2d892996156937e948717d49f382ed1bba393c56b4a2d8762198a512c283007d198e1b58faf1439072633181c8941f10147594a03ad9659c46f34a018f8a4c7a4fbcfb32316534c25b49f585260a4401b49e59d9a01ea4efc10919f50f7e1ef8bf293af018c04b84cd2025263e07c830d06b125de10b8213023259b24a4c55303010fbe89083ee928b4a0c1cb42fb85de0bea211c42308ae538243bcf031dfe3a3c77a8eb51ada1344315901c8f8f46d437e80808b5b12542d6437585220dd4465907e8d2b17d446f86c509be46ca316d12306450a9e15389008a3b0f5cb8842a78a3a25dc08487c70d2a374415383d10c350a9e2b8851d12ee1f14084903510d63c6c43988410e3a143c1b592b12406178c153862d1f391a563e2903510da20c414483d107ae4a4c1a7861b2aca5b9cb7089488a3b143c48086950a391f1e4ac858315891a5638582830d2a1f1c43b87f78f8a1c8a34ac36706f60f44095861b07b24c044a2451d86fa01146e8870b0fee1f1446f83b312023e74156861d054e0d9c2f186f50e46591c4368873108214742c18c9f0d2a2b1228ec70b12b20a8c41d8e7f0a3a263a157c63b2465059693382af02c9205e3bc87e90a7e134c9409336832334bc6e18191102e065c69441919b86064468e49d19ca2394c2358d38939b38bc0f894d6938f36dc68a846b1b69270e02e80631ab926fe26b84d51d9d267e0a6900a9323137c36d45818dee16024bec6d30bae0e2c77049719d02134c743496d8552253c35e846c8ad711540bb856a928f1bd44a3496985d21dca4b0c7130c2d0576b07815d1245254615696209297499cae583c692771bec2fb891e9273449c0e34923abfe00dc149861e923f1c7474e8961006d2456149944691831bec9f38e0a8c1b1c7430648af82a6381477b8e91129e247c236488d9b9e0002094c36f0251117e8f9966b08be106c2dd46698cd2072241cc11928f520de17780ac8ed317d400747638a121d8a375c4a90dd51d8ea5e94ec8e2f09bc0b2468d8d1a02246d046eb8a2a37142dd43f98e360fe2363c4b505ba050234fc6610d1639a234dc65f0cc20e3c33c46998142085a341cf272c01195e1f5828b8ed21c6c55341dd83ba216a143c287150a29ca143c28705162a2a32ad5cf10be496c1d480e502fd190672384f087e70fcc0bd83a48c1f521c38e8cac8c1b0dbcb094609857a57ca25dd2cf0975067e0cf88388b9b0b748d245c3abd2428a2d8c5fb08ae12ac21145818df61bfc41b457dabd2299c22645578b024c12296c4ab2c65144e508852d029a14ca275c9f717020f6450743d389d62c4c1e98b8089d70f5c32044ad84b6051a242cf5b099103fe92f80fe88f30fd40f4444d8a12428a225c7150da63c1a21dd1b1095a0b721fcd48b022e573a1f7c36b1e850efe7af86ac87734ffc5dd40278d5e1ac427280268253144c0944393820e1daa1c7c17708aa0e4ca19850f033a4e2c2ab4385816a33621c0d6cb0d621b3cae84375945212ac18b84c886d30fac9d543498a56267c29943038c12346216ec4eb0d5509ee2558036838b03bc31a41c392961bec307417d838606f48f24141ab0e24e2092c4ab0c021132084d0ad1949033632e84850ca90116552804480d3078c0a0821080b7512c7d8404581c6042412e825500b60114066869f10da2124b199615092a136479994191e1e236468c82d905ce01a44338283232a51649e886ea8213038c022805b019a5bec05d82132bca47940a2812b04a649d434f88730e8a21b4b1984d9262a042449684ab006e0bac59788d90dc61ad41a885c30806102479e889b0506505c34c834f197e0e045b84109ac66136424a91e5025602ec1099275109204240ef8f0f11b2346416c8283232a0d3c5dd4109ac6613640849115224613e446c8d1901aa3f72084d1e52c6651641ae85292df602ec10995e5028a49d40fc94e108ca122c23f81090e3e049420488d91a3209c469341259c9a358c7e78e1d1b7a087448a4109a10e09d43fc8375259d033607180cd008a016c303812505de1014a9481090df618048d486d482131014a948108824b) (ReplayFast.packedGroup 6 0x4046d6803b0122042c72080ed08ea417c3a6854d1d0e135c110882c8a9b03b408381011b5a042c7208e7f1a9200ec23a905f0ea61e640cd83ad1c6a07f410d8246875b1d3c3ad874d1cfe043473b832d020e352402e81011b5a00ec048810b1c8203b41d68d4d105a39f410e8e13023e11b42608e830b6e519c0fb81f90f7612f61e18e7488db029c052830703f2490473a43ad89a23a0c2db8c60868f02446a4805d105a1ee473b92ff131e397a1a2c54f1c250d0e7208d490ce2065486b8dec84ff32dca7241e5804600cc01a89bb2d961aac0b08a032ce23ceca2a41dd8bce07720e1c25b010d0616287856a82bb070c1774131816a0c8a084c9b714fe04c44a940af85522534236845912dd02a674e83ac80b702ec29681e502ba09fc14982912c661364054825b04ba095478780eb11b20b9402d8215015e00cc20f92e309165062057c0bb0a5a079413f829305220574b1984d90152095478788d904ba03ac172805b042a04ac1a3834504b61854141865f006e283408d811d028a561c851942d27f6102c2e2890b0e06153405781850686042476e4343ac66125467685ed10b633da084d3e50211061667993e519e902be38a872310da1f343e08bbb28722fba02dc05b2dee4212054c27f02ba58cc26c82910526079429680bb23ca3dbc08c85b913ea5bdc054921d25c629b424587ad1f6102a605d827f03ca47947b7811913ea5bdc14982910a5a0574b1985b92006136430a80a911be122c2779315015e3c3c11b8409039d02be20c91e51ede23643d9840f108e06949d4871f0e020f14b7e40a9adf6061cb1984191ede16e48f2811909b202ec0fc84bf06021a3c310834311b2219c27c884f262a03b4a1280af078a0fbc20785b5030a59c40be85191a5a345c6b88091015230fc3ac84bd1896135c6b389d1043e20b225ecef51ada29c4777434386c213e213fc1e50a5a3464813840d23ca3dbc08c827f095a31ca13fd1e51ede02ec39c942f03ce25420aec1e502ba187a0f2c09f2c650576b07892302ba479408c8f6e82bb057420688d882bb057487082550176583c49182932bfe14b416c831304fe03a41a28343081625d4b1984bd0c920794ac390a3042a17143068fd70c2e178c31e8af515f62bdc7c88a928c7b1f14b648a9084ff283c13f452d8c7a47947b78119055a5bc429689f48c7b103412e825511b20b9c799963282bb096c0ae45e1abd637aa272d19f05da353c6c88a290796139479e87848a3b0bb46a78d9109ca0c1479e8dea801f467c17686fd001d128e46b8f5e888f30dc5c48139142910ee52783d9178d0e563af83d722f50b7620a84c1083a0afeaac80a4854f0084b4e428b812a4492142cbff008a2fda126c5a10bad064603382ee801b167c0064127a222111c765862b1cfd019e09391e705ea0dac033894b2dc209342fa82850dee064421d803f052a016402994bd05160b742dd428ba8f607acb73871d23ce0bcc1b595f107d64e3425980eb05163b1412f810d081d0a2e38e83eb07621024205839503aa166c6b8896d0945064612685f50c3a0afc8f382f500ce049c12685f5050a1c742eb86f706d6252c17996e128f60fac828829500b2014c1538d8d099244b4145941b271a1a3c2458f09076206440ea96cf1c0625b478142bfa3ce0bd40338127049a17d4142871d06d6252cb70947b007e462c15381f113ee42ca153c3eb06d60cf4205825b1d890a161b5894b2be251ec1f5834b06d20ebc5168701081608dc7e192b1101e3c5a126c1270f8a479c17a836b00ce252cb70947b07d60ed41be868b052e00fc1428e6d1cde0ec4204840b0d3e38fc07c91790fb61e6c15f83af0cc60934a0d850f236221142e285e10abe0a9c457424d9cde38fc10f81f904990afe3e286f70dea1c0c38e843b0e46175c4368e7310623b4c57793bb197d0a16b708c78824f479c17a836b00ce252cb7083eb024e09dc1428a2d0dea10242058a732dce175c1c582bf0c3a0cf67e28294857f198434582972d623a5473982bf15d90a16a3d83eb23ce0bd41b5806712961c741d7833d28360d2c09382772be2102420582850d524acc1358fc50a3a21d410b451dacda0ab434588fb15c50a168f38067024e0cf4179828513221aaa142d47b07d6479c17a836b00ce252c38e83af28365b842fa89850cc20a1488a84f0867b0fac8f382f506d6019c4a5871d075e049c13b96e128f65b9c958850f0bea1aa4330868b052e16ec2f0852b0fba253463c8de884ef0fac1b588ee824f479c179836b2be25b841f583b11086049c13b8847081e0a2c12f84b301d509deb7091e705e64efa093c3eb23ce0bd41b5806712960ec403793b92dc20b7436285bb2a3e211c1454067a3ce0bccb7083eb0e3609dc03383b1154e4efc4234067adc21c6c2fd851d0f8a0cf413b91e705ea0dacaf8947b07d60df4380812712360a5c01f91750c9e175c50e95e9144218f4204840b114207c4069821909921d0c58788d52d9e39cc7138e091d7635cc0888066914345d409381df00e23d7c01b8e0b016250fc10b464f8e360a5c01f836b0e0257c4a3d83eb114216d43278071154d193e14b803f0f8a1c6c20580712836054c8af83af0c9e18f42b689271281246e38d85fb23ce0bd41b595f128f60fac8d9912d0c7a52a41b48a1d2836102c2da880f9f8a))) (q (ReplayFast.packedGroup 6 0x3a2a13ec09b258e082c01283f5258602fa092d5e90a6a3a0401d81251d060d8c73f963b09824c1a092c0912bd214d411b805d00d60d8c73f9111201e033680983251e65028e036824503363a141278e87044206546f6867101ea01740c3806b0dfe1be437e81251b5a024401d82f906fa0e641b5836d1cfa39fc1b180cd1d0225c413e80a31c6a07dc11b95e91e66458a051c03b1d0e088407a81fd05ba028c741427d81ca0c946a390130a6a403c88840a39cfa00ec743805d04fa028c0edce75066a076a051c09105ee15a41808e8b01460ce43cf40cd822e154c0bf95e901b238d40fe82dd1d061064b358f5b0ff2033472f856905be39d21b1ce7f007601b423288bd0aa63d6c87d95e91d060af471a81f905b90be60928dad00da09140cd8e85049e3a1c11081951bda19c408b80f5030e0d0c86c95e52cc225240728e350a6a3a044b881fd117a09f673f81559cfa00ec048805d00d644443f5900f0eb6404c051832b06020d8c73b41258dfa1be4036824503363a141278e87044206546f68671022e03d402e818700aa055411e82371c6a0eecb308949024a3f1c6bd858f117a3db2092c9711d0214d40498e7d01ce039402a80990dfa1bfc0fc83e904fa00dc20888bd0882403c809832b067239dc7459247062a0be435381250b3e108c36d43e99d0239d439e9787002a403c45e8440877708dc71a8093047a39f4072805501323a1c110811706fa0dac1b68e9d02f6053c20881f91c8a0eb473a83350776076c60785a51d0610647408971117a49a20edc3bb0126171c1dd809303b60fa43c685ca875b091417b8315081d055602a80990dfa1be41278671022e061c1a18d4707320dac1b680a90a6a154c73e92c7029e05542088e8112e238d42b08093117a11048079787202639d419c85691d150c3e2918e34861b101473e424f9c8213546a44127914e2202076c1b11c2501ae0768101020e36b46a4803b075a01ac03d88bd024e3a2c0868e77020e35240808dad075a01ac4ad88a7007603b403d84650c761a3a035c1271d16041c6a481011b5a035c06a874d0fbe01ac232824f1d0e22f473f84771d1218ec9b491d10dae104474186930982133c24f424f9a9222f40b68e8508ca152c73f82af08ee3a220b6c4751cfd01ae3a7875b024e3a2c0838d49020236b401d810b1c82043473b80ed02da088410f821b043a3a1c73e8e351c2601ac08f946708da3a0c2608e7e82db1d4c3cc83ad021639040808dad01da15440b68e850e9e1d6c3a687e9024e3a2c0838d49020236b401d810b1c82043473b80ed01a6093c1868e811cfe21447438489014642c43dd8301061d12260fc81fd1c6a04649a94347a4ee4cb41808307061f397c3d88e74861b049c7458107021a1064186936912ea2aaa186c4190eaa1efc0938e8b020e04046d6810d1cee12042778975091222c473a424f8e9e1d6c0838d49020236b40868e771d060c34740824f090225d473f84c122de39949968301060e181c72f904b1ce90c360b68e850e9a1fa40938e8b020e352402e81011b5a02440858e41021a39dc266963b2d06353429b86211cfa4424743424f9d061d3c3ad81011b5a043473b8aab1cfe0d1c62a416d824e3a2c0858e41020236b40868e770c7a0c3c6f6824f061a3a0c0b6856a861b043473b81011b5a042c72081071a92049c74583ad0c7a0c3c6f6824f08fe16e4709874f0e821d6c3a687790076035c06784191eb647449b48f670a6a151c325897502ce046c00987f91cbe42c4186913c82db042c72081271d1618f4076810d1cee04046d681071a920eb41878ded0ea61e643a6805d01a605b419583271cfa39d412381f903fa38d408c923e861f1d3c3ad830f22f518f6110821f043a3a1c73e8e130a9e5d82127ce810ea61e643a68779075a049c74581071a9201740858e41020236b40868e7701da034c31e84cd12e23a0c12785350a9e384c3ec864fa62a38d2127c24f227238d231ec74d0fd202446a68e7d0c7a14d4bb08e87102e384c2a6c1a71a950eb60838d49020236b401d8091021639040868e7701a6061c0cd8671032a3a146f68d4b022e14d42a9854f0a92155474089711d0e08842a683ad0e9a1fa431ed1111cfd15360838d49021639040cd8e850ce2034c0c381951bda352c2a988bc875b0174083810d01da033c03e88a725fe122c3fc8c5508220d4c9344127820e35240808dad0076042c72080ed0a9a3a140938e870c7a22f41d6807b09ab061c33881950a9e3f446f643ad8c7a3a0426a81271d0e043473b832d020e352402e81011b5a02440858e4101da1d341d6882d043638d231ec54d1d0a049c2b5ce870a96317a1a3c35522dd049e2a68e851cfe043473b832d0d6a041c6a4805d020236b4048810b1c8203b406984d704424b54416900f0ea21e4c8bb8e890916049c45e856b068e15466f68203048d0d1e0858e41044204046d68091020e352426b80ed021a39dc196854d1d0a39fc02e92d50ea245dc744848b01a61ad48078127117a15ac1a380cf00b216e4709864f0a6a151c2a8934f04ea043c01b84190c79193e8958f5b0c7b3a0c81683011f6516e606b80d30aa6069c886456b820e042c06b80d3030e19c42a9910c824f35247208889030e19c40ca8ded1a9614d42a981271d01153673f810d1cee0cb40838d4900ba) (q (ReplayFast.packedGroup 6 0x430c72093b920be1d3c3a9879d0fc610dc071858c824b35240208e850016384c3d281cf1e9e0e847438e350a721f643bd87830f3a20640928436823b3a145088e7f003216448ea80e709da11942958149097e146c0058e810826047470987a50a76175c74388170fc22054217812581c6162208ec00b08a6176474340e7a1f63a042338c470a7614dc7098e87047e554a00cc4bf003239040518e85001639fcb0a852b23aa1bdc37d86ff0a0e04742c081811c26039c0928d4900a2123c2418bcd1d123a0432c853b133626644ce412588ca3a1425f851b0082417c3a6874f0ef21e74218801510c214e42eb8e8681cf3a1400592ab15623a046ad89808147146c035835d1a9239fc07a80a301ce048657488bc81cf03d40518041001601ec3a6874f0ef21e7469f84311d02104400a84db08b614d42a988611c25028e020800b08ca11fc03d8e810e9e1e7469f4019897e146c005801908ca445473f96152596384c051848d091611fc6a48e891d02010469f87e10fce1fa440b87570f4e3a1c4548e8b1d7a39da051d115001647547a7804dad9e3a1a00cd41909b242947b4400b830e013472080191a92028c7428e67033237b49658fd70e3a002c91485071dfa5062005c06b030e0134720800b1b5a00646a480a31cce08c474281991bda039c73b92cb022e09840fc82071c6a049473e81d71cea3c5488a8e8b243a397c97f8120824b013472080191a92028c74281991bda01ac0c38e67046209841038e3503f23f5c0058dad007603bc1f88f3320a63a0c79b8e8705ba39fa073c04d1c8200646a480a31cce3a140cc8ded25963f5c38e81170462002c6d680ef030e01ac130840103f2081c73e93b91c6a3bf47198e75222a0b7c90e8e5e8147002c6d680191a9203bc02e8091009a39040c3806b014609842ed8219046608c47438e7d1c26039c232848b08fe3a2474089711cfe14fc2098441201e1fcc809875706560cd44408e77073a3502073c04d1c8201ac0c380a3109e0982051c00b1b5a00646a4803b01de01ac0fc80a309f213c407484cb09b6136426f84bf1d023a0c74580a5082e1d743ac900f0fbe090c24f8e890d2622ac17d805b0d21028e73f847f1d02104c2458e89113a11940fc804d1c82002c6d680191a9203bc048818700d6049409388811cee350420080e7073a095473e8e35066a01cc1038e8b1bda0dfc0c5822d1c26028c7434125801636b400c8d49007603bc035874d0e9e1fa43ad91fb014a3a2c25f84df09ed039e44e8e81001636b400c8d4901de02440268e410802095473e8073044a3a2c7308339186500660c3914f009a390400c90a71bd901f60a9814f023a14aa00cc187025601347208e85031a384c7a585331cfe002c6d68215023e5794af482770a6a356491485a10a1e119424188dd1d024c546ce8e82801701347208187024a08346f68019097e02dc2638e831cfe10540058d4925c23d5423284831d0a14cc74084cd278a1f843f485770881002e00c84c71d0612fc0268e41024a082471a820d1bda044c0fc8187031606647098e8501ce028c202840d1d0e39f473b84cf0b4a0cac07b800a803313c40268e41081a01347208125041a37b400c8d4903323a143fe8e811cfe104c2458e8908ca061c0c58e13014625c41048e3501ce08c401e80930226026473b897501ee227c83d9311064a3c347304019809a390409282091c6a024c1068ded0226061c03592e1009e1194246848f090639fc2998e851d123a0428f80630826006473b84f700fa137c36f8e8a824b0134720818700d609847f68d4900ba39fc0268e41043208bc11a8233046238d47438e7d1c26024c0c58ded081a0e7c73b84bf098e03dc1958e83082a133c3b3841c814708c405140e7809a39040c38231044e3a1c051d77f0a9e048c2e185d680fb3e7467b404d830e01ac03e8d490146384c0c4909b1bd900667bc92431cbe39d4026860b04ce0062051c07d1a92061c0518ded032e0336742848d00d60232051c07d1a9201ac042407d848a061c0368195033619c46f68e85022e028c03e8553129205fc1fc80e708fe118203ec0a300da09140cd8e85049e3a1c0ca8ded0ce2045c07a81871d02049471a80cd00fa054c28d93711cfe22f40208413029e0af402a8dad03fa0b7431a8e83097e110a03ec23d079207e407280d91d0e088408b80f500da39fc45e815503020df49dc95bb0b3638d44b88e87048a084c28d81f9047a39f40728e81044203d402e827d03b60eb4020823d01ea01b413882f70e9e01f497f831515310bde122879d1a7e12fc923840e84fb146c7408413008239f411080f500ba01b488883e90fd61fcc1d68c5b0f3a1d5c138843500fa0a2472f415580da22f473f8e7d1c6a25c4740811700ba14d42a4855502aa36b402a83e91afa497c97b40cd824a01b4122819b1d0a093c4b88e81014606546f68671022e03d40c3806b068605fc38e85350a9256ac0668dad0132015479a8f1f2a5e163c73f88bd008244443f9875700fa0e5c34640cd9c6a25c47408e87044203d40fe803b022e05fc29a809300ba01ac1b18e7f22220b7480780cd1d050496036824503363a14127897101463a1c11081951bda19c408b80f500ba061c035809b046e5794af486cb0a6a09f46d68091024a07e4a0d92410b4239d4aa683332186) (ReplayFast.packedGroup 6 0x153c0abd6311c2505467408063000637b4005806b1d0e25c41108085209a38341928e13046e3cca090c0031bda07ec089800b1d0a43b473f411b800637b425f84c7268e36b2076c06b1e6613640018ded0f1642ec0768e771c660cfc32d40ed8436002c05f40e780160d0405f8e76818f000c6f680c71a9203d4071c42d1cfd031e0018e131bda044c0058e7f21da1dc43bc91010fb23a0429a9782817f03e412340a390a2465c87640858a6a14fc02095e91c25011e0889336808314dc29f80ed1d090066020905e8007002c035811b08ca39fc001801903f2028c25f84c71b5a011c0538d4906ba120c0428e851d02384c29d80bf014a1d743ac8ff9102e1f643278e86817f046c0058465003207e405184bf0006131c6d68e7f008e029c6a484831d020d74742806b010a384c29d80c701e24ba472087ef040e3d8c07340a7911203bc89940a3824e000a012c9e1177d0066001806b0032131c05f4019800639fc08d846500d636b40128d4906ba123c24180851d0a3a247408e130a76426c0da8e4101e2006472f860b082636b402384d900d613dc25f84330fc21f943f4875d23f611140538e8b0c424e341844019804a352403580192136046c2418e8106ba3a140428e130a76123c74480510006027c0518acf1f12332c339866b198a237c67640a39aae185c34d8661273a1a848224025823636b400184d9004a046c232800b0006136400c806b09ee12fc93b83010d4900962328dad001622243a7875b00d6397c27b84bf24ee4cb418083091cee2a6471940039cfe046c232801900d63a0c0018117010a35240128e850916069c74480a302a2015402c81811b59028e73f806b000602146a480411d06046c232800b03f2028c6d6888901de130489940a3800600947428117034e41647438e83023611fc74084cd09163a2403580851a9239fc005820d0416390471a85bf01ea16948b689570cd62682012ce7f00d6000c0428d490082046c2328025014636b4071905f032e083472040e3814636b40358003010a352473f8e83082a1d343a987df0f32038c11f8231046e3a1c7208e35218210740fc84bf017d038e0518dad0032000c071802500d6000c04285710236124c26d80a31b5a352473f81f9041a390421e81211d0d038e08b815681470094744889d00d6006400180850ae2046c2498d491cfe3a0c20a846500163d6444480ef098207e43a69277261e1f7c18086070c16397c02c8f4526e6390473a81fd060e004471a8e771d1608dc1a08862804b01ac00180851a9239fc74184150236119400584811d0213340128dad11121304051874d0a6a14dc3ef8e87093a137411f9354804b3a0c08d84811d02133473f806b000602146a4804100ba025c2328099004a07e4106820b1c8238d407a905f087a086c3a68e87105a137411f832501d5009602a801920ea000e7418e7f02361194005806b1c26000c2458481091e3a147408d490a7601040c680a32c7636b43f787f3017e3d8c3ab84bf0fb2417c51a8e351c82168411780248007384c7418e7f0236119474480e31d0a000c02a805100b236b46a481819cbe36843058e6481c739fc08d846500160d7423f8d491d02133407180a32c761ccc6d687ef12ea36847b18189173d038e08d847f1d020d746a4805f1cfe119429a853f1d0e137407181f902ce4f04720416780825a42071c4dd023611fc74084cd1cfe0d746a480411d12105404b846500d6065c3a687e90fbe5a0c3108e612ec239f40718e411a9a39dc8b386930b9e13da071c1b70bb5000e709811b003215c400185350a7214ec7438e8109ba120c0ea93c1039d000e7098e831cfe046c232800b0302120c740963b0fd61fbc3ad8f630fb238d400181f9040e082c7208dad008e03c499f40038016046c23284831d0258ec3f78f630fb238d473f80190b6606d4720821d1166059c1be800301c612fc26091691b59038e08d84652c761fbc3f187eb0f3a39fc20a800b0866038c2c541819c263a0c73f811b08ca00640058d49008206340cb874d0ef21f640c041979a92002c03f888912ea36845cf8dac831b39fc020811b08ca002c0fc8f591b5a08341058e411c6a343c82f41898416039a00ac7e90ef2110400a81668243157c2ef411d837658a208dce7f023600642cf81bb1a9201047a38e4101ea069c70985970a6a002c090807b0e9a1de44308015023a181c98784bf09e1048603581208237046c08ec6910cf23a2208dce8500322f5400c811d1cfe3a146a484750082146429a800b07ae0f6456c8879285e36b4a23809900aa0c6482883e71cee39d407b832700f61d343aa87e90f7e0d644ba868f0c421c6408d93910ff2115c7404181a79a38d20aac0f1048d046e08d80190be64fec28c9082823b01ac6484019803213c473f81551d06105400c851b001601ac232811d1d0a06040a480bf1b5a011c26084310fc21f9c3f487571112352424181a31d0229a47094181823a475488a804c823b055429485950b1e013408e91a482ab0064093c06b024d013600585d70099049e26c84f6824b3a1c26e84f6823b2f5c6e240e78fb238d2051d6e51111006625f801901ce06dc0518e4081cf00640a484bf0a36002c0358e85142239fc2c896150a56475437b86fb0dfe039c23284ed023a120c24095391a923fcc02081250342))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc73a80e71cee07e48fe94791cbd01761228e87014e02847418009099a3a042688e8b00223a140018ded090639fc28f80130abe43ec15792df1d121f146214013800637b4742851f048a0284741800b1c26072c08892e1018236b2008ce85000601ac232816d1a9239fc2398e89055e4da42af80230396021a004ce7f00123a2c0538e85002205b46a484651d0e119c2398e811d1202fc1578dad0a6a157c09e8e128023002474580111cfa087c0538e851d0e02847418097000637b4035805d1a9200f407a8013066a23c411d8e3503f6038a02ec0091d16004473e80a71d0a3a1c0508e83000637b4035811f00be017419583351cee23c41d1823b1cbe38d408981fb0d0a3a2473f860b082a14f461187e70eed017e0538e8700c63a0402f8e130abe3a140018ded090643ec73f92df0a3e23da08fce87014e3a1412280031bda002c07880f91b5a39dc04c807326f208ec11f8e892282072c72f861f1cfe182c299851f131501760088e7d043e0284741809700163f62004c0091cfd004e02e8fbf20bd00260088e7d0672087c0538e8501423a0c04b80031bda002c28f80191a92004c00480631d0203046d680bf0a66120c47b40c1898236a2009c0a11d06025c0538e85002239f410f8339003235240018ded002602fc6d680f109825b7c82640bf88ca4b02009c0a11d06025c0538e85002239f410f8339003235240018ded0a3e004c07880f91b5a39dc9bc8e89017e1f843f487a71d02120c79f8e5f0c3e14cc49b40bf81423a0c20a80031bda147c0258c230862182c25f89e31cbd004e0508e83012e087c19c80191a9210540018ded0a3e012c0059013209a46343ba87e50f5e1e4c21884bf098236b40279169018207e418080bf21da39dc009924320ba39d200cc05d08ea03d47df80188023029c7428e87048a028474180031bda01ac12084dd1c6239d473f804b0a3e10540088d4903a2017423a80f500321d343a787510fbe1e7421884c11b5a02647108e8b0516401c10d821d0b4238d470981f7023e0fd48974011800637b40538e851cfe147c74380a11d06002c03580111d163d4c7108dad013613046d48127822638d2008c0031bda39fc0258e87048201ac26e8e311cea029c12280a11d060ccc0088e1f0136026471a820f15ce36b444584c11fe100460508e831cea1a5c73f806b1cee049c24790031cbe47f43da8801002212fc27941279cee39d419980a11d061a5c35a80031bda3a1473f851f1d1211cc36f81271d02120c29990ce824f1e9c31194b4814f3a1c053811b80d63d02063c0f101ea41dc6d640a788ca028474180a71d0213340318097000637b4005806b1cfe1374246848b1a923a2407a916d20c22274730874d0c7a20b419280eb047608fc71a8e1303f6059a053c06b09ce3f8a050c0c7014211fc08d96c31d0d02860d18dad014239040018ded040639fc02580c70016049c25f81511a9222f405340a180d602840cb8dac8143031cbae82050a6a02840488e7f018e000c6f6800b00d635240778219040238d411284e10832152c2a98c5d1d0e384c1928189022208ac7b18af90ea6135c8308e8b0efa3a22112cd490a6a39fc06380031bda002c74088bd13ca1d343f48779222203244b88e0d068908666a480ef000637b473f804b001601ac26c8219117a029c25f84f6843308140018ded1cfe012c06387fd0a9612fc74380a522fa0622102c0c72eba08142328f5b1179081600180c71bda081471a82012eba352473f804b0016029c25f8126840b024473f80c7000637b400581b51c2604441fe8e8704563c24192811b1d0225c499b853f0f062be43f980ef01e644446a48e7708d2070497c8e888237046c06341d5a66e14fc3c187f3222106d608f828c818f031c6d681a380d6065e26c84c709ed04862068e7681db147c2338452818f065c72081a31d0e193c0cb8e4103463a1c0018ded04063a14063823f01da1dd409040ed8f2e03b20cbc495036a065c7438d491d0a193c07780031bda080407141b583aa120c0da41d59cfe3a0474281d503fa384c0018ded039e431474341fd9d0a000c6f6800b00d608c40d48087003e05fc73f91b91875075674280031bda002c232848f1cfe3a2428f81d51c2606a429981db8f8a264a0eace810826000c6f6851f00c6010c048800b00d6044429d81cf1d0e08d40ea92e9272203247308e0d0e7623c43bd87831cea1e7440c8267184640bc2c441d58fd63f3410290ec839f215c7b28850834712540cb80031bda010c742800b00d603c411082032216092425f87971cfe403c4288e810906068a0dac06b09c213e20cbcd4901de065a0d1c4e109e5046e23f8f5b03121dec3ad84e108fe01ac3d4811b283239020cbc1971d0506860018ded046208dc1878e40832f3a146a4806b09b213dc26c80031bda00f4005806b097e131c6d68e7f08ea01ec053874d0e9e07e410182010fa61de43ad8e411c6a215c62e8e13064a103420291611cee39f41da8347045a0f943948e8a831b5b9403d4189800637b400585350aa65bac709418180d643e4ad388f8827b000c6f681110406010c00596310ef63d8c7e68395027905460018ded098e046c6d6875d0ebe1d6c04880f11ff21e640c08e3502a24bacbc18e130a6a58c20c0c00b0fd905460018ded02a208ec2db95530a6a) (q (ReplayFast.packedGroup 6 0x96c0c195e90b02428c02640119d02384c00980110a763a14004975d1c8100460098011000637b4709811101423a0c7408417099a018c0048e41012e0064b1d80150ef61fec3ad88a5093e168434980411d0e169471a804903f208246d68043014a03cc05587351cee0c0413182db2a3639d2024c0091c8208bc23280031bda07c400f92071d0a073c73f40419d0202847418417099a384c0088019089200543bd87fb093e1a4c02086210da5010674080a11d06105c2668e130022006422480150ef61fec24f85ed0d2622943c087db2c76119400980031bda0444031809700d63a2c45586c30c521adc360876b1cbe012439a826304d2010471a82230b4e21943e5804b07ba2bc41c18c00809739f41db83e48083018c0508e83012e000c6f68111082e012439a82630012390411a84cd0ff6127c34988a50b421194035802f1cfa08a41f283b52bfa07cc00f81c2805f0f0caeb40159c26000c6f680091c82002c00a4019800637b40048e4100161fbc7b18015adb20c32009ce131d02028474180031bda002c6a4803d002a0064009963a803300540018ded1a9200f40088e13022202847418e81082e133403180091c82025c005846508de11c47428e89079e3a2c08d8e8704564cdc39d877b0f06098c3fd87f3093e112434988ab0d862be407b80ef1cee36b418a951a802b384c74085350a7e3a1c0048e41046a3712008c0031bda384c08880a11d063a04266800b00d612fc73f84c11b5a004445e81d50249004e3f787f31ec61d5c6898e0c8023000c6f6811101423a0c26680091c82002c027916901fa3d540fc8e351d0a088c233853b21da00543b84009801208840508e83000637b40058e7f00960044009801908ca123423f8d491d0203d403d875113ad006673f80090442028474180031bda002c00c805f1b59006601780130022002411080a11d06000c6f6805d1d02031c4eb80411ff2006445e40418022000c6f68e7f0096002411080a11d06002c06389d7201e1d4403d963b0082352202ec06b15d100be017801301423a0c73f84150012000c6f6800b1c6a1694426878b0f223fe4400841d097e13042128dad0a4635249bb8e1303021f62017c0031bda39fc025800901423a0c005805d1c6a044c0fd85a5005e04fa02fc4c126810176009801101423a0c73f8415000637b40258009099e088404b806b09e213e425f84db1d02018c0639013209a3fe43f2875b08624d1c45e8dad00334ddc042815680273a1473f80a11d06000c6f6851f0012017c71a8073012e133c110801100323524009805d0b42506c2998c3908e63a241229379042d01ce0508e83012e39fc00484cf0442004400c8d49000637b428f84150016119424184531d0101760508e83012e39fc00484cf0442004474280191a92000c6f6851f001601cc40a80a308ca01742c340a39d0a01cc40a80031bda028474180091cfe017c71a8097099e088400880191a92147c20a800b00d6004c051843f0b0e209c23387fb1d020a8424e40a3846e171405085350a6e47dc74084db21f6118420d92050b760762039c0a11d06025c73f8009099e088400880191a92105403587e90fbe2094428849d087e3a0425f805d21f1017e08981fb0b4a14f4017d34310990046004806b002214d40178d4900ba01046e68e808083002429b804101990176241848d1d0214dc742402f8022031419280031bda39fc02580a11d060024267800b00ba00bc232807b0e9a028c740916d0a6e205c7428e130916029c02f8e891cee22740398e60814711940018ded00d611fc26d84811d0a3a2442b889d1c26017c075402f80da004429a8e7f014200bc23b88bd1d12136c230863b0c7e3a2c8ba84a106720ccc73e88f31ce900be03680bf002214d419280031cfe0024122806b01463a0426d90fb005e03ac02f81c72be61662051c00b018a0c940508e83099e45b431089911d161afc62a405f81423a0c11b96530341004606280031bda39fc02580a11d06002c02f8e130022352405180bf01823a0445e818c81830c9403584db0aa643ec2308c47005e11dc89b8e891cfa18ec19c8e8a817f352473f8245000637b40058e8503a2147c23a853312fd028e0018ded1cfe012c0508e830012133c005846500f61d343a987e90fc64444740847f241a3a12008c0a11d0639fc20a8009000637b4005801108ca120c2468e810faa3a12008c05f1c26029c73b83251cfe00242e280a1000637b4051810f022638d404d82370022218c0fb8e8122c6311c0bf846703623a12051c05f1c26029c73b80a31cea0ccc44d8e8a8147017c70980a71cee0c9473f800901423a0c0018ded0016027444d8e8b067239f411e88631d0202fc0518e8526ee06c46d692f909823a249a391870f4d02fe0018ded03f2080c8238dac814f01ac1958327065a39f473a8e8b013a430a02fce7f000637b4004963100ba352409e8dad2582000c6f6811101423a0c267800b08ca120c0ea8e8080bb3d8c3a980c5000637b473f804b001601ac036807b117a11945744011813601ac19280eb09be3a2c19c8333097a39f2004ce7f048a3a1c05380a11d0600242668e8109a23a2c0088e85000637b402e8d49007a417c3a987990e9e1e743a690250192132c035851f082a10c425f84c10932125c6d68523013238d411d88f101d6) (ReplayFast.packedGroup 6 0x2a6a070cc1716ee038460f8c050cea039c4bc93c901de04ac12d91e523bd03be610903510da033c1a740e7983e30142c28187182e19d45bb8c1d0e4e21b440580e715360a243e1812b1a49039e00b84290aad038e92f832081c3307c60b8c050cea301c2138b77184240d44368831019e184a06bc0d718322f4cb54886d10160f5c59288df0be6201447580e112f2038c9f3861d0522382c53e93ca81c7301400b95e107b2281412d805b180e109429384c502561a62070cbd3183e5aa443687c107ae2c9447583d9140a016c0b1828305260a44a1c812b026e006c00b40d7983a307c5e996a910e61d14a7c8c20819f0a2454d40cd8a5614cc37f850b077a232a063c0c70b2a26aa064c4bf007d031e2ca89a90b2a26b42ca80c7134e1f142b8923c818f165406389a312d60f440558978818f15c42ca858f132e4ca44398745111e1f1415685f5018225644d289ad28461af42e2959128624dc42e691c5096a259408c89f4818b14242de91c5297a5122060c687225902fe4968509238a0124b3140ab80ce0112054c1ed20b5029e37b86ff0a1a1952051c0592d45028606d80dd0db9026e7d9904f273d02667308aa8810b3a9c1e3407f8b22182203dc323063a02e4174803680eb0b9474c40738d720772035d031063d018eb30948d0a6101867af927080bf185cb0a871280bb17d4040829105265bcc25a8036809f0b941f683ca809b2eec3e28fa0809701d4a27404980aa0464105814e808714046e44041a0e618ac91287f0807b27fc35e89fc805b02d418f402b9ace0384779846b1dea1ca477c4017802e326c65180110089005e6518ac5002e19f46504017aaaa2cf4651801117c62e6c652870b0e460f444398c0b07b21d145158029193e545465040119946555459e80112dc256da008cc9f0f8a3284a778ca480175794b3d948d0b7900266a5817f024614ba000c00b05a2187c004846506fa1834001802b002e00443e28f7719da189c0218041151a00f46d88d151b6e422c0168fe1006e1d3401c805900fe556c000813715910106008800b00060b443e28ced0c4e18940048975059235746b284510081010e005860d0c3e00ac0088f7713ea1c74138912d05fa3df49d5403d8016183430f802b00120b440088f7713ea1f1453a800319da189c312803d1aba35446b28451060e354c020d12d212500f6008800b00060b443e28ced0c4a0df4232803d1d4a44b4369402d8e3a09cc2ad82748023005c005800306fa00242328d63005a00446de803d1d45005e005861f0056183402b8bcc802300b40048d6300160b4430f800306fa181c23290511b7a44b4764803b11024264732874d0e9e3abc76b8fe10f3a0ca415582a5002e10cc25f9469271a0042016c02d001600244ba802b0082008401a95ff0152547c19f810d226d0106015800b05a2187c02082931276185a020c00b05a23b24896802d000600244ba861f052a547c02c90932ab637e47718cab0a3e3b6c2a9801113e100b6005871d2bce0eaa015c00b00060df40048535013602740478099013e22746de8d631d463b5c71e80ef065e00ac0168e1d1dc6088c08a8954807b438c440402b8012002c168802b0006027444e8ea3065e358c04c8dbd01de026c71e809f1dae018429a802d0022157c4ae8ede805b037406d800b05a21b6a015c09f113a5bc406e809d114624d44ba90932709002e46f861f04de002429a846524c2499c42f93a124b6569406d80e5001600f41cd817902ee3f0c02b80590526556c01587c5151a29d4564802d12bd00f630f93a1128e185a005c6170c3e4e84004925b01b6039413795a510be499c930853508ca1bf4b06893b236e05e402b80590526556c01587c519da19ac0058bcf135e2d9c016c137000237c41838df2805736f46b18ec11d5e3a8c7718df9255e258c0fc87bb10f2075c3ac81991c7a209476d883f20b216842e88ede8013002430f4013a8be3e02004c01300ca0b44004805300ca00b4943929d2ce6233c37e8fa5003357c444c40098012014c5e6401597da2712009c00900a63f7c0678bcc802359448484009801205c401885932ce6120c6ab400980ca002489682d100a6431c7ef8f7921c2035406b918b063e0b6436b8011222a57ec03e80130e2a25346fd401180a63f7c06a80d70dae438403290c7090e163cafd81530022004e3e280af1bf100466768715212100260048593002205e41d940118012164c7bc8053218e44b4019802b00ca0ecc38e8e9d075e00c4578831f231500262418008801732c43358ac8801300c402981071fbe05c461240039cfe005423280031bda004c6a4803d00220024720800b090200643a7807f081a25d200cc0031bda0064742851f0016004c6a480a11d0610540088015007a11942408e89059e397c0048e4100d61e747e68431097e13046d6947903f2082409390ec8033005423f8010802b005403584f8802b136c00840138142004424184db0012390403590f921ee1322008c0091c82000c6f6800b1d02004400981a91cfe005474281fd0a66147c24781db1d1100560d4914e8027352445e80031bda004c0508e831d020024720800b2c761fcc3ab958f01ee0482009c0091c8200441188e810a6a004c74285371b8a3a1a009c01300123904008823100d606b413040138a6a002472080110462))) (q (ReplayFast.packedGroup 6 0x4a7415e87f9187a053a0ebc26f1719004e13982710025075629a8c6a83a314cc0288348839f3a9c1e441cdace24e9418e41b3884a155a0d1c31b0dda14920cbc4b92cf903be07787c51c4a38ac81a88730e8a545478940ef81de01140cb92b901de01145578197839a01740d180ef032e0d9c38485710f8a265414183d10e46033c43687c106f604ac8e581c305de3e5c93781b28097284472b814b23aa012a0e6c0ef008a068c2b8805d1972241c1eb83d9168a28dc0d98f9683930f6c1eb8aa083874b7c29786ff0a1a57c44fa89cd140e09c44fc4197832e3c2a0d9c50d0a1627d44ca40ef834615c41d881b303864f240778f968387479c1f581c305de52cc18a88468387472c1d886568367068c1d881492792479c0d9816d05b2276438d89f108b225ca0d9c1a3029215c450893c906d6475483441a39b6629343e294ef170906861258d1f05960b146f24041866e01020ccc3d700b9065ea878bd0831b17d43568769060a17820c4cbbb0f8a4a4a0c2c643274104ce72b899500b20d22084c109026604dc4d9418385d2479a042d5f101090606274827e82ff019c30741718be60ada0b6c067290d059e2ff82b082c7585483f4161ac2a364a0abc3b10c890016367800482a306cc2cf414188ca36ba09fd32b1ee104f62ba855c82730b143de413580ce0b0a096c3b11db5049e0148c4e824b1f1481a412381fa0172090d58b17e503f61e880ce81f70f6402e40d18bda4a3a02ecbbd006701740198bb880bb2efc02e88730e0e4ec202ecbbf004a2db40198bb900ba033c5418749178101765df80331772199c0128045176e2db4385884102422eec08a8a3300521ad454182a3131a18bc43586ef0f920e0c1ee84e50a3900ce0908bbb177e00940228bb70bea2db408a88c5150619f4b54886b1e3603441568081174a290c02e84b711be00ca068cbc1019e01145db811516da4a5446886b50b8a2cbc9e4852d019615645338293028100965df812117760454b7080cf01f62ee45e080fd176e03441ea802513d903ee3e2862101f504865df87c529de2f0207dc70701f5047e1fa88848087202c40e8042822b04545df411b8ff24c4a08ac7c517821c145848bbd15122a0a019cbbd17821c145c58a830d021c8c4358f1b10e61d145b685fd004600cc01a95150dc22eec35a8a3302c207940678baf0e322c5446840fd819e4f1c3e28bc1206a21cc3a28bbd01fa54545dd40fd80b6156414982910f8a2f0481a886b1e36231407e81410c92171455e92510d6a570a07ec7c5178240d44358f1b10da207406788c5175e03f492893230d6a0edc2d691b281fb156414982910e3617cc2e28c5b1ef6366c2b789f50dfe0e6c22b887b0ac64f8a07dc72310e61d145de8bb929f22f02012c0251612064407d40258f8a40d44358f1b10da212440e880b1062231480d8bbb015617ec0908baf004a0e1407e8ba729fa1ad44dd8b2f188903f628385b11579009600b80430ae200945ea890114aa0ec4247838e81a32efc3e28b95177a2f043829035022a21b45dd8831103a02ac08d80cf07aa047c4f68bb901a2048407e8bae82372efc5d38709022a046c5dd4115977a1f1408a86b91781046e5df87c5174e1c24391886b1e362ef45ca9081002e02ac0678bc102362ebc62d85030b561cba068cb95177e44545c58427144a034207ec80b177e1f1400b8677295610acb038b8b004a240409583b104b603f2090cbbf0f8a40d4439874510da2ef408d801702422e54a558571004a2f540c289008243588c4da411b8f8a2f0408f8bb90bf628c408d411f8f8a40d443987450391046e28486070ffe00fca5e829a822b4ccc391410f8bea01e4828892c81ef583c49140d787ea4012000cc1d0002035c5bb40f38182307a067cc1f183a00045bb80c101ae305a060c0450003307c9e4800101c2445460e80011536038407989790a361f145bb846511ca23a44758c112c4a21b441880c1025604d409680cf182e0f5ca04928d05122c9460d85e30bd617a4b1393f310b2471429884bf070a0e0401f82710035033e47595f30e2614c430e850d13ea2f2a060cc21183a304406087c5183a000407080f312f24cccb1240c196ee038435e86b91832306c06080ce81e70ec4494814901df096c3418210800330743e28b7701c2005c00080f701de04dc09c8979140a096c61080f3021e045435a86bd0d72306460d871b0bf6046c49c90a9038d046e2fd871b0d6a038412d80fd182213fc3e28c21206a21ac408815b042e15143b684390b92304c39487650cba00fc7f79678822b1f143828f2107ba1e1c423410f9db6123c0e840fd8b262a7a079c571153e3b92077c0f70f8a03846fc80f301de03f42b8861b02ee123c0e640fd81e6005c5bb88eb07b21c9c502886d1796202c1708f950de2243c60940f7802e1f145bb83b112f2186c09b8727179603dc9e54001802e30743e28b77025600041d881530c361c9c5e580f790da21cc17087450de20a0c3c7803e80031f1460e812b01e6000407740f3802e3044772855c81df1f1460d94ef184100060958c1d16ee000415680cf982e033c3e140018e3a04ac60e8b7701c223ac14180590f86305c00085f51ef61a1c38b921d270e0fcc2c981771f4a1e94a9b836d0d8e3a72070c0e116ee0f645028bcb01cf016c27840d781ae) (q (ReplayFast.packedGroup 6 0x502c701816b088d07fe46f84f083fb03bc03381f791be01740f2c3d101c1073637f8365229214c20d4c36b0762019c1f581a8838320dc7ed41a9a2a228720aac36b22423cc401a8b2081e31f14393903501e238ac3fb87c5206a1c240788727175a05545c283d92a1e28f20aac0f10f8a40d42bc872681e303c403f87c5206a272a089c7f70e0e40d467740f181e205dc1d887c50e4e15c43fb8707206a564c6778455252e50cc287819d09ba4e22078c7c50e4e40d44ef408f811e1cda076c08f15f103262ce807f0b3d029671c8e3708d634d2046cec91cd63b42044d3a1039901462558694808f0f4460a4039826e1bc200fc2a306aa40f4b54401d820e4b046de808d0112061c0288ec91bf2007476f8f391da2011c3cb801f1db606c40e08ad51c9a2acc0aa401f8826061c076401d80721dac04692c10112007c02880a5003a37e47648e6d01923b6c0e093db26b503262b8851f08ce14cc5558b870512187c62740a59bf23b246de81f9156608040e081a9046a38f476d8e1d03e24ef42d08ed709823ce476884670a7628d200ec01d00733ce4768401d811201446fc8ec90072007c00e8021011a4b046de841303ca393407880a51c7a08ec0f893bd0b423b5c26684c1057e1272052c08f258236f404680890042007476480511bf2079472680f108261dac7368039030e044c0648edb03624d6c70e84bf10d202941be875920461cc4760920f0005032628f84671b52032450f41e583823b6c6188a12808f061c8078ff910a23b6c0d880471c39076e774828483b3187434541979f66462c0cb418d94be296c35c8a6282f70bb455a41258cca51ba085d06f107a2104424888723d903067468cec812f407c716409580ae094c085848b0c8101c68828071209d024625384df0d55023e492808f0fee249438288d3124a1c1438588e107a2249438389170e0a1c2404787c50e4e025404b80c106d6055c04888911266160c82489028183249438288f4812f2494382806711e9025649288e300ce03ba048c8ad127e0a240bd408f9242023c49280451222024435a88730e8a24943e286e081270bb4521818c8123024443680970fa203040498095177622ec4698a33232622fa060c3d1123a28cc06740979092025c04a869d1255024643680911092025404b869d11720f5c46940918122553c45b4091916a0f5c492804510da231c44b85f50f6e0244141861c811f21b4424808f23360494047805d07a20304492408f90da0764047805d01fa0496033891c811f2074492808f0126025c04a8459024a245c46983d107ae23d445c836b23ce0fac17492031182240c1ec9191112a4bb448641d9918e0f444768067125e04944994091812202541884125924a025c04a93d5024905ee94991cf233505e61099371046a11320b8cba5029f0bb441a414187ae0452094c3f11431036e04e809f01b6037470a40e381c60a6a08ccf0f01d104360868b0b222a41c4278410d820a4c4c103820b222a01fc278810d11b240c4207410d821a1902035c06b081d04167cc807f076503fe7ae831c81d3415419140e3806a180c17581dc81af00dc72796bc8027004c01b4087808a0e2202cc591014201640ec92b309f64c4a03fc71d00fe141c13a80a101d101fe2c891150a0e01fc298402f8e3a05e4094802f075d01fe050805903b21c74283807f010e0084011805506425884a6a860501ae194457883ae81af021c01081d900aa5884191832105ca01fc944871d18da0fdc707408780fe4a24050805903b21c7428380872566035c0718fad006e181408c82b30c6e194433c80ff237a4bbc204831c81ff0e340a08983080a3f3a071c07f0e3a01641d792b307fe230a06bc059256601fc01a85fd01ae230c38e805901fd035e02c92b30bfa00d47b0407f81c605e40ec871d0a0e035c03f852b11fe40540a7407f80fe0bfa06bc0e302f2053c2788055064605ec944805903b2405496193f101ad038e283852b029a153c07181052c6613c2082c05903b21c7408280bb097504160bc80a103b21c74283832106460ceca6a83ef05d251ca071c14d02f605e4050805903b21c742838c491aee40242dd937128e64b1c07140a1a22a0284a2340ff9ec2348a050c0592566028408280ff2625041694f871281ff028488a80590a0e1a8c38e913107fe0ebc92d80d50cfd028688a871d00b2141c35182c702f24acc2fc85f703b21a3c48a891f02e2204c48c80a1013101fe01080fe80b34454278836f06da0dac0ec805900fd03a6a08829a80b3585402c8591262600dc0a784192c6501fe43e807f06de0db41b586fd03b2141cb0a8059262600dc0a792131ede12a4082407f83b20dac1b6807f01d2016628380b90a620164b1040e983b601fe03f8e9d081a4a7203fc07f0a0e14c4206911506d6076438e8507041a0c7c66380e9283107660f281d906de4c4c1b691150dfa13c40f986b1013a00dc2c89633057907ce04f827a83cb4c4c02c805503ca445426484a70c5907960ec81db86d64c4c02c814d03b50776356897b0d6104161b7836b03fe46fc7d84087a5c2041404341db807e13aa0ecd313256618042fa86031a421c7428381db03b2102420189451ec20e9a0ecc507253a232c6be814d03b1076e6908507256605e42fa86030e3a076c1d796b71ec1076e1ff82c683b3) (ReplayFast.packedGroup 6 0x6ec03090031bf101968018eda80c304ac79f81870396165c29a80650006041c8018edf1c3a393475784d30442044407c832901d900e601c812701463b6c6ad8d5f09b600340c3909709e213e425f80d502024b646dc95cd07ae215201cc033002e028c141801d0e4e21b40388039024e185c04685f70be6451201cc3d902560074051861500660f442cb800d030e049c0708061038e00e42a995ab01861e5427887890eb612fc85d9347014a271c1e283c100ae5b8c788406187a20384006825b04be095c5238a4b11260f5c34789d300c248f45224039838e154c69b400d8066049c006868100722f6c0518033001a049c1d980390116167c6ad9097030a573201cc12700660862006c127001a16144ac400d824e060401980a305060074093807d022a003401c8016821350e458c400d80b60ecc4ac81530212003201cc0390e0a1c2c0ba403980720f5c4b2411595c20a0c393886d0f82045408d870512b200e455b411b97c231dca1d8986822b0a0c393886d0f820f4443987451016201408a895902362a54a1d8aca82371b8435a87052a2a19a407a8a9714662b1a08ac72710e61d14436880b100a045438295150cd2005c07ac4250e7e208407a925708f50456393886d10160f5c5a181b312cd01f600e803300fa045207ac425098501f65de872710e61d14370872710e61d145479515177617d453c896b0d6a1af48d986ad14662a1cb388a7b1f4e06ac1ea85c5150226cca2a856700b63cea038c2e10de100ce0518393006501ae13881dc806713c403580710146007409386090f8a00cc72b81331eea14a41d9859d0d461a3c8a2808c806744b42fa868f006624540b1807d1b065a5a019c005225a18248c5811b006501ae03880a3003a13c4b0a81610b22185403584f506ea06943478e7901ea052429985310ae21bdc09c80ac829358541ba803110a504e604a839081eb028c038801d2c2a0dd44e2406b89e201c400e806b0097419c025406b89e21644035848509b65472035c01d09e201c472b8591109e37140d381bd0146050cb0a812702ee01ac6ae81391a5501ae093801d09e201c472b81bd0b22213c6e281771f0623244df81b71a6e069c051814302c258540c380f5029202543759371234a129446581ef10ea448c27c8271076a31bc06a806a829337140bb961508d6385c09cc53f039227d4375809480d7049c75489c71a6e1a3c9d6862100060524429830100d604e40528d611aba05bc69541499386098c1388e9b060e04e49a582211ac102561068c6a80e313c400e805b014605f410f8071072602541d996e32965025600e80a302fa5854389809100be016c093918b021e01c47d9811b1ab6213c27c941910ea03540a48095257a16747278f4c823758546aa8f670a0e046a0d2cd551d7d05f600e805b17d9028ea23801c807707044e289d923da27c2019c1270766356c0519338803b0074019804514dd007600e8045155d00760228ce709e2049c0fc8301017606e40c3825b2df6479410c801d0cf21a4401d840907fe05f40d288d92ce206fa01dcd631b7a393401d86c922b506e6022944d0cf21a445ec859f021a1672019c04500662f1200ec1b90cf21a4400e41818d0219ec57040fb830237ba079c0bd047216f204dcbdd0b75011e079809b19aa08bc07d80ab008d03ee0798cd501360114078886d10621f1407d803f05064a4c66d40fba95a03cc66a809b008a03c4436884910621f1407d901b19b508be5d980f3845e017404d83d101e508be66a809b008a03c4436884919ae019c8f382d908ba33420a0c4ed045d026e666809b169233340a0809b99aa335c04d87c5206a21cc3a28cd32a2a334204dc0fb0052048a011c5f5220a0774258802301360ab211ac6d10d5908ce12a942a845f3a9c36a422b84e2462c4e641779d8e35842358ece81f703ec51f407991be049a018c60300620bd41b8821b00f2517a021d3e50b8a3c841ee87050e4621cc3a2884110da1684489805d002e2bbc7d589a300862fac1ec8a410176338c15d951519c1010e0bb8aaf008615c465794850ada3b5421c8455053e18c466f4107820e450a114cfe919c9089e6158c290d72309a112c0bb2ded088e0958de28127036c0494127919a0174112822318ae0f4406780ab024d088e1118c52844b03ec50b422398b2315c62a87c529dd05260a48258843f1a3c02f421d8bea1a3c30b421b86e227ba10cc57f002d08461e982ef14e502c612e8f8d01624aea021cccd0086005a0cbc5091f66462c0cb8dbf20b5083e7538c4084073a344f840dd8406000a06cc0d901ba177a106c3d918b5082666b8cf519de0344644420596e60a8c546415b8cde2dd2015c15b0be60dac890802b27ce09aa101c9f105462c5a100c5ed0c9907f67c987ce83ef142c85e41a98e36019ca3d83eb23ce5b9c7c38c9882db07dc2f9871b06d61c040d4816d224207560ad88c082db07dc38d816c83531c6c0fb802b02db06a40b6402b8e3617cc9f381f722420dac0ad8b2103fa237c02e802b03fd056e14889688057165c02d8be906d603c4100802b07b228da015c5d700b62fa4015815b1db2380c1d8894e8057175c02d802b02b70f640ea402b8e120dac38084fd01e221ac4088f1b0a861504397925102b610e41ee86b5075e1874032802a8403175c2cb8c471896)))) (q (q (ReplayFast.packedGroup 6 0x1f149f2400ba2420dac0ea92028013048c0058009004213bcb0a85312be61bec28680410036009c05d814105dd009eb0a8217289e1b5417a8026808314c437f95f309de02dc9ed84ed289e085462e82f3010900860049615001605140a680210a2620ac01b804101760bbc2558d791b310106004961500160084289814d028a132424581f307c20bbc02082331d310106b25829b0dc500860a684ef2c2a00d40108141289d008605d820b04360bba004d11500120084020800b071601244d5843b00c6175c1d98e1b03b62b4c3398edf091626ac1c585d703a242840c98d6080935854005950d0e5a4194539402180160104b0a860711be00842ca80cd009500860058009222a00841d9897c8083002488a8be7008a010407787c50e4221ac78d8aaf00160124025c5950095012646f86d31cae585488a85d70012018c09982a70c12031ca2780550092393c72194d707ba0ffc20280b31fbe3bec85f86cc808300240228031155e237c1568093225a0a542458fea80435854004843b11be38441d98ced1486000ca41820480172ae401088df0016017c0208ce5270242d45b289dd031a21744e040418042237c005805f001201144ea400b80be008457f8ab923aa47144738f930012002c15384ef09da11fc24580411d4e07a470c807b06420d7c7878cff03d64bda005c00900be008446f8087222a239c8ea805f00c2002455c8509238a318c252806501e6002c063825119f6586c20490010dd21b341ef822680cb05642264061833e1dfa02fc0c102ba008446f8ab900120844022827880432ae48ea848b0042010628491c511ce131c02485c0804347540638009222a239c0058f930766008404d805f00c24e840628003012e3f3c3e2812080434754063800911ce0ecc88a800b238a11943308ec91c3a1984284871f01161b4c68296471da23b8c04c89450006104c65d8e6d04ca057c020400980da13bc88a80090a6647540108b0f14e603c4436881d008e14ac27e80950b521254264400980da13b488a847f0916002403285d7012a048c1b58067026a479c1f18f870405019603680218322048a004c077229e01b40048297222a3e4c8e2850900421ffc0528aff00c90086004866100ee02fc8e2848b018e453c0368297222a15f401082ef014e455406140a78a1205e426385c0804314248e2802100da511441c89c48043122c03b914f00da002414b8021133e038405f89c506d605fc8f38fc11f0e029a052c0a5138903860368009052e01dc8a7899f01c204d44e240e180da002414b8077229e267c24591150cc20a5c2eb809518f239ca061cc7915b9029e19889b08013026c00494bd00ae3fac24583e081372654245861e801313bc03b8fdf013613b4b0a812911be01b488a8465052a462c7d9904f04de2f346d2846323ce122c204852b23aa0d2476a85d72bd2002411880e504261da436c84c7014e26ac1c5871510ee35d40cd8e5a814f175c07880ef10e621dc3a28c5b197e3b4c1e88d0b206d026e46f8077222a04fc245852b014e2652036d615013601b429580c30176144c07484090d064272061c09b00da475488a85d70a6603b403b81d1069221c402a832308121034b0880951db235840cd8e4a8137585427684ef00ee0dac033947b08f2479c17282e91d32083c0ef8609186a3f52036c0c700ee453c2b880ed222a01b405d80c1070a026c1c58cbf0f8a4e641a88302818302ecb0a84ed222a4714112908f02f205140f08119006d026e05d85d7070a0c0c204840d213a57a477d406d891611fc0638077229e03b488a80c101ee0a9c294809b012a07d4036409b89da445455c809b10ea5882036d11500ee03b48a780c708fe122c060851b097e119402385d700da13241918495081210340708dbb0c8e35847638505038901b607b852900ee0a9c88a80ed229e031c23f848b2c2a13bc2768609018202e40368fd5022e03e4330871b157a030a07ccedf1ae6389c205818f1cb103de88a807701da15c48a780c708fe122cb0a84ed0182471429880470bae13f437d850d01ee0e2c0708495099202e47ea81670cc21b1422540f78bae1f1404a8e731c1235cc0c5805d0eda3f92060c871238a14c42eb84fd0dee1bec06087c5012a3b7c6b98e090816065472c40c18bae011c1c580e1092a132418b81d70d62196436980c081db585427784ed285e2304295848b01ee11e409140e18b52207c43780f109d5030e09483a9075e10249e9831c814b0dac0d4408b8a1259ac61691a480fb019c0914077aa1a050c2ca852b0df601dcb81814b0dee1bfc185950f09de01f458784c7160101f6a8681430b2a14ac37d80772e06052c37b86ff0616022c13781732a1a050c0458595142214ac37d80772e0602944fa814b0dee1bfc18582710d5e09bc26484ef1e66128c1a681af00f9029603b950d0286052c2ca852b0df65c0c37b86ff061609c4357826f09da13bc88a91290149022e03b950d0286165429586fb2e06052c37b86ff0616022c17882eb10863a62045c30b05021dcc0b240778b2a54340a5950f0116516403b40a5876204a4634408b8b2a2844473950d0a561bfc834812280fb284488a868b21b501b637f8d8b1d3901964cf87a318890186264848d28b100e60518039020600cc01c872710e61fd4051800d00da049c23e80650362) (q (ReplayFast.packedGroup 6 0x1f4141805d07a20f640678017007255cc5238bf10e46016c4368c850f82202ca1c812b026e01dc4d44039802e01741e880cf07b2004c036802b008a0184037807d05061f1403f805b007203bc5f387270de221b4439812b06ee04ec097880b0e8a012c29088650be217bc46f81272a0a1aec2128a012a5a4fac47e835706a608b40474039808a004c036802b00c201bc02e83d107b2005c03f80cb00b6033c03e8291050617cc9f387c51012049c00682190e4e00e4436880b00e204ac025926f0a423c74a82851108ae54b42e281510ac901fe3e289fb149658dcb54407784b64c0403b804680fb0b8c051406f80fa2eec1e8806f000101f60778ff5127901be5dd83d90f8a2ff4391886d1016201431088df024e028c14180170de204ac03e80f500dd01f652c805b009641f4645406f9906016c522406196a2004c03782ef038225ccb7f806080df3f6c4b9806d00021f1435c80132dfe00ac1e8929515f901160158013008a33c401587c50226004c0228ce910e61d14a7c8cf4808b1f14089887310820114037404b89fa140402397012602096c025406f99d62c8c4c48bf0808b044c43987450f9a1b8201dd6391076056a017c1c113e258e44ed402b80da01fc013802b002d009e1b585f302da009c9588134805701fc8f382d906d657c403e806d0026499c0228153015e09dc015861f0d1e102424781a080570b64057815301e221ac78d886d10920a0c138803b052600ac0178fc280571f1409e81530da603bc2cd80711c0e2eb401589e8808b479c93383eb00da004c1d8815700de0e9407780452132103c0d68f4b2b9901fe9e4807d80da048c078886d10920bbcb73836b23ce51ecaf8805b004e011c17481e30ab20a4c7e1805500f70dac078886b1e3621b4424816b19763edc65e407980da0bbc1b591e703060fac4a5827700b6211c189855880ef1cfc03c402b87b20ee2013c00b0055005600a806d004e002401980770e3a1d8c0124077801200cc284852b02da16743478160804f0024019942f014205b422f81fd095207da00ac06d0ab2005414894bd1f26142403b88e7222a237c83f852b011601ec41487130ac227d425781232dce46bc1d993c1017a009c207407b9f263f544e482bd015101de0368559002a0a447c98033014205b4347960f0f9d005603b806d0ab201ac00a407780da1564a5e807700663e6c0cb407780da1564a5e850911ce5a8c298407580222aba036c01119c21f14036903510e61d140088a2680db00446734025804a00fa035c1e70035013608688df29c101160ec8618804b0024a23401b880e43aa009c05d00220f4456d80cf07b20f5c5358ae1137200a457287c529de2b7a008c0130036004401285090a161bec0358045139e4f22022c0450f8a03c443688310026006c01f8283252600440128509008e141c37f84fd03122df41ec80951f46297200dc01b008a479c091401b80d60044012804500360274283850d0a12142c1388317006e20ac10a8d591f8a14cc1e181b508160672012c04501e221b441887c50022004c01f828300ee14c40c4812b069d0046022801101e221b440588310f8a01dc01281a308560c6c16086e706f20132012c013007e004c3e280f110da20c403b82831411006e01f8013802601ec03e8075024e01143e2806b0c0e51ec8f3821905ca006c03680bb010a378a00dc3eb06d6475c2cb86910259004e035807b00ea0114043807b004a0114078886d0f8a01ac0098d1911b20a0c1728223069d004e035807b008a448403e802501e221b43e2801b05060d3c09595f3238a14c4a27850d0172004a00dc06b00f6011403f836b224201d43e2860706460c7405c80b305d2382c00d852b023a023446580c8811b049c15e9205037a375c344808c810f021c18a91e6810f3654264401bac2a006a03ec0ab00f701d40f2802480eb021c0358097017201d402283b100d601ec01280f110da20c403e809928124a3409283d916fa178c52983eb0cae1c6c0aa409980f6009402280f110da20c43e2806b0c0e26f4949900d0af5025e04b80878156021a04bc06b0c0e4a8403e8075008a0ec4035807b01e221cc3a2886d10621f1427784ed0dca04a41a887d706460c7c075828305ca4a4c5be408780f64f2c012407d80f6009402280f110da20c43e28ae105124a4c484407b80ea01aca21806b004a0114078886d10e61d143e2812b069e0a0c144878f15c101d60048025008a03c443687c500d601ec05d807d06d601d4095834f050636ac68c8085081a3dba042c1e70e7101d600492a50176479410a840d03be01d446c407d81fa009203dc00900db00943e2806b00da0aa44a783d1201a25bc05580ce80db009402280f110da1f141a78289178500960228025177901ae02280f110d63c6c436884910621f141be819900da01ec2f39293292e1c1435c951308ba4764ab585c5045a09b424a86f309fa168c035407b833201dc5dd83d113b20bbc594407780fa0112036c199008a03c443688310f8a0a1c9498b6300ce59fa035c5bb008d01960788e9680c700247f58f19006a180c0354061994e274a02fc425024d015622782088097079c8d795710092013c585828f208101260f382ed079655ec3598ea6808302ec023823303ce013c5858f6f01d610142528d88804f079c1c383ca8043) (ReplayFast.packedGroup 6 0x9402f80168033016c278803d0c4200648f3947b06d644840c1834b24ce077c1b4950b0812102c1d88fc3016a1d1a00cc0290c4200c4004805b004a00460218019003e236c00840438086005a037c025005e126ca9e8803103601ac2d4406780aa009c0028047013e1bec20f806e804f0154033400d804e0034085801480df27d430e406d80020a2402e406b805a004a034c5a10bb9011e2de804680cf16fc02340658b82011a031c4b3008d0186257804680b3174c02340578baa011a02ac1e7008d014e28a804680a3145c023404b8a1e011a024c3eb14590116a9482ba808717b438680d1093614044259541281e52e201fc0811b2217ec1ee93e1006d00f646f803680771404308402387b2008a000c00119c900e60008120806f00046764033800227ca018c0010e2900be0008c92805b0004a6d402b80023302013c00117bd00960008c8680470004524402180022b8a00fc00115f500760008b548037000467b40198002343200ac001191d004e0008cfa80230004601400f800232d2006c001158100260008cf2800f00045fd8bff0d72300a002d587008d000609180010022001c156800d00525bc42fa800f008e00242b88063000a014404884ef1d4e1b542568904800b003c0008007055a0034014800500460bcc7d98443132246ca007c001000e0ab4006802900d50026002800d0002001c01496f100ca21b440580091f2a16843e08011055a0a0c00a800f00c6122c4b0400f800a004c4f3866d0212282c5b5801f1605002600480050002001c00c800e801304ac0028001000e002400cc49523661d844c84009801200640068001000e00a4b7882ad000a074c7d9840503221b545fc872510da207400b91a909fa16ba00cc00d0002001c01496f100220ab42fa8fb30032085c9ed809109de414459b4019801a16840008007055a00a401182f50679003e00287c5022621b440e919103a600260038001055a0034014801a800f00440028015001e1a2c00c801d24d6547c79e8297001a0004009803f157e00244dd8409080610340038da10daa051c4bb401d800a003400a80190d16003c008800100260a5c43f80db1b4e23ec1d983ff0816020c03486d5130a0b345178990803359c415c87a12699003e00082ed001a07e400280130cc21a2c06d8049022621cc3d5835b001e236401680e2801f0a0c17683010d260d441af831905a60b5c00783fb18a23a8a00ac06700010046000801100ce0072008c005043a0002006c07500ba00048218005012603f2002c00d002255440068011000a007400088d7024649c417686b5002a0064004829923fe08a4577817b0e96294200cc001024649c43688005007e4eb4006801311ae17ec49889cf00920bb49388ba500322cb4329916900ae09cc2b9802507fe18e44ba401986c205a478740158002048c93886b505da17ec0408ba5001a0044002801d0e32115400a80191cc633fc1b980ff0cbe0d4401f89451262278c4e791c1143653ec52840158002048c17688d7002a02ec46c84030575005600081230532011c2fd800d0022001400e911524e21ad401880151f52197c0218a50802b17ecb3882350569001600a800d000a008200cc701174a020401295d0800b000400285fb0e361c0427e80f1001a0064091802581020bb4b56401990d63c6c436881d0022011c57785a9092a45d435a925119cd00160008019004a00142fd9703004e034c08f8122804f000400c8025004e0bb409140278002009c2fd9703000a47fc07540278bf65c0c06a80e505ce0efa012c00d00430044aa840198032003443f4019800217ec9589345139e048a00ac36b024500360ff8001055a0004006816d11be3dec002912309f2040400a810f109e000403380b113890056b7885fb06460a744fa400da6560004b78800d002a07fc52193c8802b003446f80e6801b000403e801311be049c340803304321c9c436881d001a07fc0878047002a096c256904f052a4bf48828273092a18cc27e85af03a621d41094015800207fc00288df001a5bc42fd801504ae097c1df80eb05e64f2200ac00100fa237c093803303fe043c02390210d4a00148c580130d020864393886d103a03ec00a9051209e014c00c863b2366125401081d31a02344416291231b4607ec4464021a322250a00cc1271a621eb40f8401591be000403e81ff021e00148c58013024e1a0497e86b509f2034c0f889c507960f7479080ac800301b400a8001004e048a00ac12300da00ac00a800105de01e4b73810500b6011c03d80f110da212402a4015800200ac03680150246479ca3d81ed004a3e4ca5e8271006e3f54347960e802b00542108015000203c44368849005601b48f386570762009482880550c12513a00ac047000200ac091801500b201ea00ac00100da0dac8f3947b07d6195c8a8941b075e1bd4115861c800300ac03687c5002600cc0048559050600e4017911500ba1c7c08983d110da1f0400c83d90076005401080008077297452b803b14c1008663580470f8a044c435881110da1f040778033001215641418021007a50e409581c3018e1c3c51c8cc9147500660e68019285e1c4c4608700805f01b401580330012156401c93a1002600bc177950f07660372017c039005e004a01cc06d0056237c019402b80da1f14015804500c2))) (q (ReplayFast.packedGroup 4 0x36c1e586fd02e10036010801b0026000c0008673002a00340398008802b000c00981d300da017400d8001004a0054086806b0056037c3b7872b0012288c01b4015804a19cc01980170bca184c01d8883105e002440d91cd007d00460278b0b001605eca3d8065008e51a4a0a882309c600d42fe94a505a9002e025800b008d003e05d8233009e2c2c74c8640801b0bb405d88d908060112001c00300aa019c0278b0b0016036400684e300ca1bfc0298051079227d406b8403026100360338055009e2c2c00580d901d6073c75382330dfa0f2c18b861c8017015c02c8d3c8007016c01480090006126c012400380060934086802900b61714005947b03be1374034400b8012002c01b80310bda52bc0128e5d0a02003a005cff5004a005c02f913f100e54f2001c05b03fe003408680110016016c04484f12a1e0ecc01c80028017479c005926700920da2008c00d021a00a4004805b0dee1be437a95f1002200c4369871f06fa479ca3d818305b2499c0e981df0a5641e427886170c3a1244103854d21320064714802d00290066035942680231bdc026400d803200a402d86f92be2007c37a800911be185c01b80310cbe00bc38e8011001900be01b80090e3e00bca3d81d30402009200fc6f50df20024a17861d0c2e0a4c34785b500de) (q (ReplayFast.packedGroup 3 0x3f2001cbcb07ae0074000c00d00aa000405d909d253a0102000c0030002003c00485e7001a0154009804f28f62c2c0058711002a0f74002802700ca171427e86ff24da0f3416c93e900ba0d9c0034005802a0f740068055009e2c2ca3d800f0012004c24a809f28d25054a5c8ea7006e01842718011000a1bdc37d80d725ea197200ac00f0012003402a80132a520f2437f8065008e004424a85c5295e00da007c00d00aa0bb43e383cb013e018c0a7400d8036003400a80bb213a4a7400740158026000c000801500121ae4012849b29e255ac015884b021a20cc4068033002e4e0cb03837900b9005600682ed236a) (ReplayFast.packedGroup 0 0x17401180030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39484 : (runProg 6 (evenMask 217) (s39484,get4 s39484 0) p39484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h64 h84 h90 h96 h98 h104 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s39484 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z657,(R Z4965 u127 127),Z657,Z657⟩,⟨(R u96 Z1640 96),(R (R Z5507 u120 120) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2550 121),Z7159,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z166,Z3881,Z166,Z166⟩,⟨Z859,(R (R Z5079 u84 84) u90 90),Z859,Z859⟩,⟨(R u104 Z1850 104),(R (R Z5733 u48 48) u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2686,(R Z7590 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4564 u48 48) u112 112),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1076,(R Z5196 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R (R Z5860 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7849,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z543,Z4840,Z543,Z543⟩,⟨Z1358,(R (R Z5338 u90 90) u124 124),Z1358,Z1358⟩,⟨Z2257,Z6889,Z2257,Z2257⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R Z5001 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7270 u98 98),Z2613,Z2613⟩⟩,⟨⟨Z247,(R Z4168 u84 84),Z247,Z247⟩,⟨Z921,(R (R Z5112 u84 84) u120 120),Z921,Z921⟩,⟨Z1895,(R (R (R Z5771 u48 48) u112 112) u120 120),Z1895,Z1895⟩,⟨(R Z2745 u61 61),(R Z7649 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4663 u48 48) u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5226,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6735,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z573,(R Z4880 u120 120),Z573,Z573⟩,⟨Z1386,(R (R Z5379 u90 90) u120 120),Z1386,Z1386⟩,⟨Z2295,Z6933,Z2295,Z2295⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R (R Z5036 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5669 u120 120),Z1787,Z1787⟩,⟨Z2648,(R Z7413 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z296,(R Z4260 u90 90),Z296,Z296⟩,⟨Z973,(R (R Z5146 u84 84) u124 124),Z973,Z973⟩,⟨Z1931,(R (R (R Z5800 u48 48) u112 112) u124 124),Z1931,Z1931⟩,⟨Z2836,(R Z7739 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z467,Z4734,Z467,Z467⟩,⟨(R u71 Z1165 71),(R Z5275 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6796 u28 28),Z2210,Z2210⟩,Z3327⟩,⟨⟨Z590,(R (R Z4919 u84 84) u124 124),Z590,Z590⟩,⟨Z1485,(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z7032,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z806 u112 112),(R (R Z5055 u120 120) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨Z2667,Z7497,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),(R Z4367 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z5839 u48 48) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7767 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z509,(R Z4768 u90 90),Z509,Z509⟩,⟨(R u96 Z1222 96),(R Z5306 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2234,(R Z6845 u28 28),Z2234,Z2234⟩,Z3378⟩,⟨⟨Z629,(R Z4937 u90 90),Z629,Z629⟩,⟨Z1569,(R Z5463 u127 127),Z1569,Z1569⟩,⟨(R Z2453 u127 127),Z7078,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z680,Z4974,Z680,Z680⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5538,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2570,Z7170,Z2570,Z2570⟩⟩,⟨⟨(R Z190 u84 84),Z3885,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z879,(R (R Z5084 u84 84) u90 90),Z879,Z879⟩,⟨Z1854,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1854,Z1854⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7595 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4619 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z547,(R (R Z4861 u48 48) u112 112),Z547,Z547⟩,⟨Z1369,(R Z5355 u90 90),Z1369,Z1369⟩,⟨Z2266,(R Z6893 u98 98),Z2266,Z2266⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z722 7),(R Z5009 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R (R Z5584 u120 120) u124 124),Z1726,Z1726⟩,⟨Z2630,Z7291,Z2630,Z2630⟩⟩,⟨⟨Z271,(R (R Z4180 u84 84) u120 120),Z271,Z271⟩,⟨Z941,(R Z5129 u84 84),Z941,Z941⟩,⟨Z1902,(R Z5780 u120 120),Z1902,Z1902⟩,⟨Z2764,(R (R Z7689 u28 28) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z436,(R (R (R Z4670 u48 48) u112 112) u127 127),Z436,Z436⟩,⟨(R u7 Z1135 7),Z5231,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z6749,Z2166,Z2166⟩,Z3231⟩,⟨⟨Z577,(R (R (R Z4886 u48 48) u112 112) u120 120),Z577,Z577⟩,⟨Z1390,(R Z5385 u90 90),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z6939,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z780 u48 48),(R (R (R Z5040 u48 48) u112 112) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1791,(R Z5679 u127 127),Z1791,Z1791⟩,⟨Z2655,(R Z7449 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),(R Z4296 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z980,(R (R Z5155 u84 84) u124 124),Z980,Z980⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5810 u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2849,(R (R Z7746 u28 28) u98 98),Z2849,Z2849⟩⟩,⟨⟨Z479,Z4747,Z479,Z479⟩,⟨(R u71 Z1172 71),(R (R Z5285 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,(R Z6808 u28 28),Z2219,Z2219⟩,Z3339⟩,⟨⟨Z594,Z4923,Z594,Z594⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5407 u90 90) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2413,Z7049,Z2413,Z2413⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z819 1),(R Z5061 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1821,(R Z5704 u127 127),Z1821,Z1821⟩,⟨Z2672,Z7520,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4395 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,(R (R Z5180 u84 84) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R (R Z5843 u48 48) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7778,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z517,(R Z4785 u90 90),Z517,Z517⟩,⟨(R u57 Z1248 57),(R Z5313 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6849,Z2238,Z2238⟩,Z3385⟩,⟨⟨Z637,(R Z4943 u90 90),Z637,Z637⟩,⟨Z1579,(R Z5479 u124 124),Z1579,Z1579⟩,⟨(R u57 Z2515 57),Z7093,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4978 u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1659,(R (R Z5552 u48 48) u112 112),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7213,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4047 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R (R (R Z5095 u48 48) u84 84) u112 112),Z897,Z897⟩,⟨Z1864,(R (R Z5754 u48 48) u112 112),Z1864,Z1864⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7628,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4651 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1099 u54 54),(R (R Z5205 u90 90) u120 120),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2123 121),Z6715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z553,(R Z4865 u120 120),Z553,Z553⟩,⟨Z1375,(R (R Z5360 u90 90) u120 120),Z1375,Z1375⟩,⟨Z2272,Z6898,Z2272,Z2272⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),(R Z5018 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z5659,Z1734,Z1734⟩,⟨Z2638,(R Z7299 u98 98),Z2638,Z2638⟩⟩,⟨⟨Z288,Z4200,Z288,Z288⟩,⟨Z958,(R (R Z5135 u84 84) u120 120),Z958,Z958⟩,⟨Z1909,(R (R Z5786 u120 120) u124 124),Z1909,Z1909⟩,⟨(R (R Z2770 u118 118) u125 125),Z7701,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R Z4684 u120 120),Z452,Z452⟩,⟨(R u7 Z1143 7),Z5249,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6762,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3317⟩,⟨⟨Z581,(R Z4904 u84 84),Z581,Z581⟩,⟨(R u96 Z1426 96),(R Z5392 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2321 u61 61),(R Z6972 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R Z5046 u127 127),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1796,(R (R Z5688 u48 48) u112 112),Z1796,Z1796⟩,⟨Z2659,(R Z7464 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4310 u90 90) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z989,(R Z5159 u84 84),Z989,Z989⟩,⟨(R u7 Z1993 7),(R (R Z5819 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z7752 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z488,(R Z4754 u84 84),Z488,Z488⟩,⟨Z1182,(R (R Z5294 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2223,(R Z6819 u28 28),Z2223,Z2223⟩,Z3353⟩,⟨⟨Z598,Z4929,Z598,Z598⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2427,(R Z7058 u28 28),Z2427,Z2427⟩,Z3591⟩⟩,⟨⟨⟨Z155,Z3861,Z155,Z155⟩,⟨(R u65 Z843 65),(R Z5069 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R (R Z5710 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2678,Z7562,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1062,(R (R Z5186 u84 84) u127 127),Z1062,Z1062⟩,⟨(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R Z5847 u48 48) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120),(R (R (R u104 Z2077 104) u112 112) u120 120)⟩,⟨(R u57 Z2947 57),(R Z7813 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,(R (R Z4796 u90 90) u120 120),Z523,Z523⟩,⟨(R u121 Z1279 121),(R (R Z5324 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6880,Z2242,Z2242⟩,Z3412⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨(R u96 Z1584 96),(R (R (R Z5491 u48 48) u112 112) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2525 57),(R Z7108 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,Z4997,Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5567 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7253 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z913 u84 84),(R Z5106 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R Z5765 u120 120),Z1874,Z1874⟩,⟨(R (R Z2740 u54 54) u61 61),Z7636,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4656 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z2131,Z6731,Z2131,Z2131⟩,(R u121 Z3058 121)⟩,⟨⟨Z561,Z4870,Z561,Z561⟩,⟨Z1379,(R (R Z5371 u90 90) u124 124),Z1379,Z1379⟩,⟨(R Z2290 u112 112),Z6919,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R u71 Z745 71),Z5025,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5665 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2644,(R Z7355 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z292,(R Z4251 u127 127),Z292,Z292⟩,⟨(R Z967 u84 84),(R Z5140 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R (R Z5796 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2827,Z7729,Z2827,Z2827⟩⟩,⟨⟨Z459,(R Z4704 u124 124),Z459,Z459⟩,⟨(R u7 Z1149 7),(R (R Z5261 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,Z3322⟩,⟨⟨Z586,(R (R (R Z4914 u48 48) u84 84) u112 112),Z586,Z586⟩,⟨Z1458,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1458,Z1458⟩,⟨Z2339,(R Z6997 u28 28),Z2339,Z2339⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z795,(R Z5051 u120 120),Z795,Z795⟩,⟨Z1808,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1808,Z1808⟩,⟨Z2663,Z7486,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z4352,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1023,(R Z5167 u84 84),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5829 u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7763 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4761 u48 48) u84 84) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1203 u32 32),Z5298,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,(R Z6839 u28 28),Z2228,Z2228⟩,Z3372⟩,⟨⟨Z621,Z4933,Z621,Z621⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5450,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2449 u112 112),Z7071,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3610⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R u65 Z851 65),(R (R Z5073 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R (R Z5718 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2682,Z7584,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4486 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1072,Z1072⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R u121 Z2957 121),Z7829,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,(R (R Z4819 u48 48) u112 112),Z535,Z535⟩,⟨(R u30 Z1305 30),(R Z5334 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2250,Z6885,Z2250,Z2250⟩,Z3422⟩,⟨⟨Z652,(R (R Z4951 u90 90) u127 127),Z652,Z652⟩,⟨(R Z1605 u127 127),(R Z5502 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7135 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z663,Z4969,Z663,Z663⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5508 u124 124) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2551 121),Z7167,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z864,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z864,Z864⟩,⟨(R u104 Z1851 104),(R (R Z5734 u48 48) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2689,(R Z7591 u28 28),Z2689,Z2689⟩⟩,⟨⟨(R u71 Z365 71),(R Z4587 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R Z5198 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5864 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7850,Z3018,Z3018⟩⟩,⟨⟨Z544,(R (R Z4842 u48 48) u112 112),Z544,Z544⟩,⟨(R Z1363 u28 28),(R (R Z5339 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,Z6890,Z2258,Z2258⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R (R Z5005 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1706 u98 98),(R Z5576 u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2619,Z7288,Z2619,Z2619⟩⟩,⟨⟨Z268,(R Z4172 u84 84),Z268,Z268⟩,⟨Z926,(R (R Z5114 u84 84) u127 127),Z926,Z926⟩,⟨Z1897,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1897,Z1897⟩,⟨Z2757,(R Z7650 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5227,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6737,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z574,(R (R Z4883 u48 48) u112 112),Z574,Z574⟩,⟨Z1387,(R (R Z5380 u90 90) u124 124),Z1387,Z1387⟩,⟨Z2306,Z6935,Z2306,Z2306⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,(R (R Z5037 u48 48) u112 112),Z754,Z754⟩,⟨Z1788,(R Z5670 u124 124),Z1788,Z1788⟩,⟨Z2649,(R Z7444 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z974,(R (R Z5147 u84 84) u127 127),Z974,Z974⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z5801 u48 48) u112 112) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2838,(R (R Z7741 u28 28) u98 98),Z2838,Z2838⟩⟩,⟨⟨Z470,(R Z4735 u90 90),Z470,Z470⟩,⟨(R u71 Z1167 71),(R Z5276 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6802,Z2212,Z2212⟩,Z3328⟩,⟨⟨Z591,(R (R Z4920 u84 84) u127 127),Z591,Z591⟩,⟨Z1487,(R Z5403 u90 90),Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z7038,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R (R Z5056 u124 124) u127 127),Z811,Z811⟩,⟨Z1817,(R Z5699 u120 120),Z1817,Z1817⟩,⟨Z2668,Z7499,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z4387,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R (R Z5840 u48 48) u112 112) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7768 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5307 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2235,(R Z6846 u28 28),Z2235,Z2235⟩,Z3380⟩,⟨⟨Z631,(R Z4938 u90 90),Z631,Z631⟩,⟨(R Z1574 u32 32),(R (R Z5466 u48 48) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,Z7080,Z2507,Z2507⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z683,Z4975,Z683,Z683⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5544 u48 48) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2576,(R Z7192 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R Z191 u84 84),Z3898,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z882,(R (R (R Z5085 u84 84) u90 90) u120 120),Z882,Z882⟩,⟨(R u104 Z1861 104),(R Z5747 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7596 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4622 u48 48) u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u30 Z1087 30),(R Z5202 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2117 121),(R (R Z5871 u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨Z1370,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1370,Z1370⟩,⟨(R Z2267 u48 48),Z6894,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),(R (R Z5014 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R (R Z5586 u124 124) u127 127),Z1729,Z1729⟩,⟨Z2632,Z7294,Z2632,Z2632⟩⟩,⟨⟨Z272,(R (R Z4184 u84 84) u124 124),Z272,Z272⟩,⟨Z942,(R (R (R Z5131 u48 48) u84 84) u112 112),Z942,Z942⟩,⟨Z1903,(R Z5782 u127 127),Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7690 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R (R Z4671 u48 48) u112 112) u127 127),Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5232 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6754 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z578,(R (R (R Z4887 u48 48) u112 112) u124 124),Z578,Z578⟩,⟨Z1391,(R (R Z5387 u90 90) u120 120),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z6942,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R Z5041 u48 48) u112 112) u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1792,(R (R Z5680 u48 48) u112 112),Z1792,Z1792⟩,⟨Z2656,(R Z7450 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4304 u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z982,(R (R Z5156 u84 84) u127 127),Z982,Z982⟩,⟨Z1977,(R (R Z5814 u120 120) u124 124),Z1977,Z1977⟩,⟨Z2850,(R (R Z7747 u28 28) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z481,(R Z4748 u120 120),Z481,Z481⟩,⟨(R u71 Z1174 71),(R Z5290 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z6814,Z2220,Z2220⟩,Z3341⟩,⟨⟨Z595,Z4925,Z595,Z595⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5409 u90 90) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2418,Z7051,Z2418,Z2418⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5705 u120 120) u124 124),Z1822,Z1822⟩,⟨Z2673,(R Z7527 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4396 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1056,(R (R Z5181 u84 84) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R (R (R Z5844 u48 48) u112 112) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7792,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z518,(R (R (R Z4792 u48 48) u90 90) u112 112),Z518,Z518⟩,⟨(R u121 Z1274 121),(R Z5317 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,Z6852,Z2239,Z2239⟩,Z3386⟩,⟨⟨Z641,(R Z4944 u90 90),Z641,Z641⟩,⟨(R u96 Z1580 96),(R (R Z5488 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2516 57),Z7096,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4992,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5559 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7217 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4096 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R (R Z5100 u84 84) u124 124),Z909,Z909⟩,⟨(R Z1868 u98 98),(R Z5759 u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2719,Z7629,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4652 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,(R (R Z5206 u90 90) u124 124),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z555,(R Z4866 u124 124),Z555,Z555⟩,⟨Z1376,(R (R Z5362 u90 90) u127 127),Z1376,Z1376⟩,⟨Z2277,Z6899,Z2277,Z2277⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R Z5019 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R Z5660 u120 120),Z1735,Z1735⟩,⟨Z2640,Z7300,Z2640,Z2640⟩⟩,⟨⟨Z289,(R (R Z4226 u48 48) u112 112),Z289,Z289⟩,⟨Z961,(R (R Z5136 u84 84) u124 124),Z961,Z961⟩,⟨Z1911,(R (R Z5787 u120 120) u127 127),Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z7717,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z453,(R Z4691 u127 127),Z453,Z453⟩,⟨(R u7 Z1145 7),Z5250,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6764,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3318⟩,⟨⟨Z582,(R (R Z4905 u84 84) u90 90),Z582,Z582⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5394 u90 90) u120 120),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2332,Z6988,Z2332,Z2332⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,Z5047,Z785,Z785⟩,⟨Z1797,(R (R Z5689 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2660,Z7470,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4311 u90 90) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z992 u28 28),(R (R Z5163 u84 84) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7753 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4758 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1189,(R (R (R Z5295 u48 48) u112 112) u120 120),Z1189,Z1189⟩,⟨Z2224,(R Z6829 u28 28),Z2224,Z2224⟩,Z3355⟩,⟨⟨Z599,(R (R Z4930 u48 48) u112 112),Z599,Z599⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5424 u48 48) u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2438,(R Z7060 u98 98),Z2438,Z2438⟩,Z3606⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨(R u65 Z845 65),(R (R Z5070 u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z5712,Z1832,Z1832⟩,⟨Z2679,Z7564,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z337 7),(R Z4418 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1064,(R (R Z5187 u84 84) u120 120),Z1064,Z1064⟩,⟨(R (R u104 Z2078 104) u112 112),(R (R (R Z5848 u48 48) u112 112) u124 124),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7814 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z525,(R (R Z4797 u90 90) u124 124),Z525,Z525⟩,⟨(R u121 Z1280 121),(R (R Z5325 u90 90) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z6881,Z2244,Z2244⟩,Z3413⟩,⟨⟨Z649,(R Z4948 u90 90),Z649,Z649⟩,⟨(R u96 Z1585 96),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4998,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5568 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7254 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5108 u48 48) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5768 u48 48) u112 112),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7644 u28 28) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4658 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R (R Z5215 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6732,Z2136,Z2136⟩,(R u121 Z3059 121)⟩,⟨⟨Z564,Z4871,Z564,Z564⟩,⟨Z1381,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1381,Z1381⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6922 u28 28),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R Z5026 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z5666,Z1771,Z1771⟩,⟨Z2645,(R Z7359 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z293,(R Z4255 u90 90),Z293,Z293⟩,⟨(R Z968 u84 84),(R (R (R Z5141 u48 48) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,(R (R Z5797 u48 48) u112 112),Z1922,Z1922⟩,⟨Z2828,Z7730,Z2828,Z2828⟩⟩,⟨⟨Z460,(R Z4712 u120 120),Z460,Z460⟩,⟨(R u71 Z1158 71),(R Z5266 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6791,Z2198,Z2198⟩,Z3323⟩,⟨⟨Z587,(R Z4915 u84 84),Z587,Z587⟩,⟨Z1461,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6998 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3546⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3827,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u96 Z796 96),(R Z5052 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1813,(R Z5695 u120 120),Z1813,Z1813⟩,⟨Z2664,Z7487,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),Z4356,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1030,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1030,Z1030⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5832 u120 120),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7764 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R Z4762 u84 84),Z493,Z493⟩,⟨Z1205,(R Z5300 u120 120),Z1205,Z1205⟩,⟨Z2230,(R (R Z6840 u28 28) u98 98),Z2230,Z2230⟩,Z3373⟩,⟨⟨Z623,(R Z4934 u120 120),Z623,Z623⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5451 u120 120),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7072 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3611⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u65 Z853 65),(R (R Z5074 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u40 40),Z5721,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2683,Z7586,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z361 71),(R Z4504 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1073,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1073,Z1073⟩,⟨(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R (R (R u104 Z2082 104) u112 112) u120 120),(R (R (R u104 Z2082 104) u112 112) u120 120)⟩,⟨(R u121 Z2961 121),Z7830,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4821,Z538,Z538⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5335 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2251,Z6886,Z2251,Z2251⟩,Z3424⟩,⟨⟨Z653,(R (R Z4959 u48 48) u112 112),Z653,Z653⟩,⟨(R u96 Z1637 96),(R Z5504 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2544 121),(R Z7136 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z669 30),(R (R Z4972 u48 48) u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5525 u48 48) u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2556,Z7168,Z2556,Z2556⟩⟩,⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨Z1852,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1852,Z1852⟩,⟨Z2690,(R Z7593 u28 28),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4594 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1078 30),(R Z5199 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2100 57),(R (R Z5866 u120 120) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z7851,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,(R (R Z4852 u48 48) u112 112),Z545,Z545⟩,⟨(R Z1364 u28 28),(R Z5352 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z6891 u28 28),Z2262,Z2262⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),Z5007,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5580 u127 127),Z1723,Z1723⟩,⟨Z2620,Z7289,Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4176 u84 84),Z269,Z269⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨Z1899,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1899,Z1899⟩,⟨Z2758,(R Z7651 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R (R Z5228 u48 48) u112 112),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z575,(R (R Z4884 u48 48) u112 112),Z575,Z575⟩,⟨Z1388,(R (R Z5381 u90 90) u127 127),Z1388,Z1388⟩,⟨Z2310,(R Z6936 u28 28),Z2310,Z2310⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z5038 u48 48) u112 112),Z758,Z758⟩,⟨Z1789,(R Z5671 u127 127),Z1789,Z1789⟩,⟨Z2651,(R (R Z7445 u28 28) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z976,(R (R (R Z5150 u48 48) u84 84) u112 112),Z976,Z976⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5805 u124 124),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2842,(R (R Z7744 u28 28) u98 98),Z2842,Z2842⟩⟩,⟨⟨Z473,(R (R Z4744 u48 48) u112 112),Z473,Z473⟩,⟨(R u71 Z1169 71),(R (R Z5278 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,Z6804,Z2213,Z2213⟩,Z3335⟩,⟨⟨Z592,(R Z4921 u90 90),Z592,Z592⟩,⟨Z1490,(R (R Z5405 u90 90) u120 120),Z1490,Z1490⟩,⟨Z2401,(R Z7043 u28 28),Z2401,Z2401⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5057 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5701 u127 127),Z1818,Z1818⟩,⟨Z2670,(R Z7512 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4393 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1051,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7769 u98 98),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4777 u48 48) u112 112),Z514,Z514⟩,⟨Z1235,(R Z5308 u124 124),Z1235,Z1235⟩,⟨Z2236,(R Z6847 u28 28),Z2236,Z2236⟩,Z3382⟩,⟨⟨Z632,(R Z4940 u90 90),Z632,Z632⟩,⟨(R Z1577 u32 32),Z5469,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2509 57),Z7082,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z689,(R Z4976 u120 120),Z689,Z689⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5547,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7198,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3978 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z885,(R (R (R Z5086 u84 84) u90 90) u124 124),Z885,Z885⟩,⟨(R u104 Z1862 104),(R Z5749 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2716 u84 84) u124 124),Z7615,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4647 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1088,(R Z5203 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z550,Z4863,Z550,Z550⟩,⟨Z1372,(R Z5357 u90 90),Z1372,Z1372⟩,⟨(R Z2268 u48 48),Z6895,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R (R Z5656 u48 48) u112 112),Z1732,Z1732⟩,⟨Z2634,Z7296,Z2634,Z2634⟩⟩,⟨⟨Z284,(R (R Z4187 u84 84) u127 127),Z284,Z284⟩,⟨Z943,(R Z5132 u84 84),Z943,Z943⟩,⟨Z1905,(R Z5783 u120 120),Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7693 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z443,Z4676,Z443,Z443⟩,⟨(R u7 Z1139 7),(R Z5233 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6757,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z579,(R (R (R Z4888 u48 48) u112 112) u127 127),Z579,Z579⟩,⟨Z1392,(R (R Z5389 u90 90) u127 127),Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R Z5044 u120 120),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1793,(R Z5686 u127 127),Z1793,Z1793⟩,⟨Z2657,(R Z7451 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4306 u90 90) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z983,(R Z5157 u84 84),Z983,Z983⟩,⟨(R u7 Z1990 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z7750 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z484,(R Z4749 u124 124),Z484,Z484⟩,⟨(R u71 Z1175 71),(R (R Z5292 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,Z6816,Z2221,Z2221⟩,Z3351⟩,⟨⟨Z596,Z4927,Z596,Z596⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5411 u90 90) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2423 u48 48),Z7055,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u1 Z828 1),(R Z5067 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1826,(R (R Z5706 u120 120) u127 127),Z1826,Z1826⟩,⟨Z2675,(R Z7529 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨Z1058,(R (R Z5184 u84 84) u120 120),Z1058,Z1058⟩,⟨(R u104 Z2057 104),(R (R (R Z5845 u48 48) u112 112) u124 124),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2945 57),Z7793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,(R Z4794 u90 90),Z519,Z519⟩,⟨(R u121 Z1276 121),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z6878,Z2240,Z2240⟩,Z3388⟩,⟨⟨Z644,(R (R (R Z4945 u48 48) u90 90) u112 112),Z644,Z644⟩,⟨(R u96 Z1581 96),(R (R Z5489 u48 48) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2518 57),(R Z7097 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4994,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5563 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,(R Z7248 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5101 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5761 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2732,Z7630,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4654 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,(R (R Z5207 u90 90) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z557,(R Z4867 u127 127),Z557,Z557⟩,⟨Z1377,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1377,Z1377⟩,⟨Z2283,Z6900,Z2283,Z2283⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R Z5020 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1736,(R Z5662 u127 127),Z1736,Z1736⟩,⟨Z2642,(R Z7322 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z290,(R (R Z4227 u48 48) u112 112),Z290,Z290⟩,⟨(R Z964 u84 84),(R (R Z5137 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,(R (R Z5788 u124 124) u127 127),Z1914,Z1914⟩,⟨Z2825,Z7727,Z2825,Z2825⟩⟩,⟨⟨Z454,Z4696,Z454,Z454⟩,⟨(R u7 Z1146 7),(R (R Z5251 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z6769 u28 28),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z583,(R Z4907 u84 84),Z583,Z583⟩,⟨Z1447,(R (R Z5395 u90 90) u124 124),Z1447,Z1447⟩,⟨Z2334,(R (R Z6993 u28 28) u98 98),Z2334,Z2334⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z787 96),(R Z5048 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1799,(R (R (R Z5690 u48 48) u112 112) u120 120),Z1799,Z1799⟩,⟨Z2661,Z7484,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4342 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z994 u28 28),(R (R Z5164 u84 84) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1996 7),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7756 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4759 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1195,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1195,Z1195⟩,⟨Z2225,Z6835,Z2225,Z2225⟩,Z3357⟩,⟨⟨Z615,Z4931,Z615,Z615⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5447 u48 48) u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2440,Z7061,Z2440,Z2440⟩,Z3608⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨(R u65 Z847 65),(R (R Z5071 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z5714 u120 120),Z1833,Z1833⟩,⟨Z2680,(R Z7568 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z339 7),(R Z4419 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,(R (R Z5188 u84 84) u124 124),Z1067,Z1067⟩,⟨(R (R u104 Z2079 104) u120 120),(R (R (R Z5849 u48 48) u112 112) u127 127),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u121 Z2955 121),Z7827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z526,(R (R Z4798 u90 90) u127 127),Z526,Z526⟩,⟨(R Z1282 u90 90),(R (R Z5326 u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,Z6882,Z2245,Z2245⟩,Z3415⟩,⟨⟨Z650,(R (R Z4949 u90 90) u120 120),Z650,Z650⟩,⟨Z1590,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2538 121),Z7124,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),(R Z4999 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5569 u48 48) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7255 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5110 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5769 u48 48) u112 112),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7645 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4659 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5221 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2138,Z6733,Z2138,Z2138⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z569 u28 28),(R Z4874 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1384,(R Z5377 u90 90),Z1384,Z1384⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6924 u98 98),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R Z5028 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,Z5667,Z1773,Z1773⟩,⟨Z2646,(R Z7360 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z294,(R Z4256 u90 90),Z294,Z294⟩,⟨Z969,(R Z5144 u84 84),Z969,Z969⟩,⟨Z1923,(R (R Z5798 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2830,Z7731,Z2830,Z2830⟩⟩,⟨⟨Z461,(R Z4716 u124 124),Z461,Z461⟩,⟨(R u71 Z1161 71),(R (R Z5270 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z6793,Z2202,Z2202⟩,Z3324⟩,⟨⟨Z588,(R Z4917 u84 84),Z588,Z588⟩,⟨(R Z1473 u61 61),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6999 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z798 96),(R Z5053 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1814,(R Z5696 u124 124),Z1814,Z1814⟩,⟨Z2665,Z7490,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R Z4360 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1032,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5836 u120 120) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2877 u127 127),(R Z7765 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4765 u84 84) u120 120),Z499,Z499⟩,⟨(R Z1207 u32 32),(R Z5301 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,(R Z6841 u28 28),Z2232,Z2232⟩,Z3375⟩,⟨⟨Z625,(R Z4935 u124 124),Z625,Z625⟩,⟨Z1553,(R Z5453 u127 127),Z1553,Z1553⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7074 u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R u65 Z854 65),(R (R Z5077 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1843 u40 40),Z5728,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2684,(R Z7588 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4525 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1074,(R Z5193 u90 90),Z1074,Z1074⟩,⟨Z2083,(R Z5854 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4822,Z540,Z540⟩,⟨Z1341,(R Z5336 u90 90),Z1341,Z1341⟩,⟨Z2252,Z6887,Z2252,Z2252⟩,Z3425⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨(R u96 Z1638 96),(R Z5505 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2547 121),Z7141,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z679,Z4973,Z679,Z679⟩,⟨(R u96 Z1649 96),(R (R Z5535 u48 48) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z7169,Z2560,Z2560⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨Z1853,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1853,Z1853⟩,⟨Z2695,(R Z7594 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4596 u48 48) u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1079,(R Z5200 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R (R Z5868 u124 124) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z7852,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,(R Z4858 u127 127),Z546,Z546⟩,⟨(R Z1365 u28 28),(R Z5353 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u48 48),Z6892,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z720 7),Z5008,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5582 u124 124),Z1724,Z1724⟩,⟨Z2623,Z7290,Z2623,Z2623⟩⟩,⟨⟨Z270,(R (R Z4179 u84 84) u120 120),Z270,Z270⟩,⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨Z1900,Z5779,Z1900,Z1900⟩,⟨Z2761,Z7672,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5230,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6746,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z576,(R (R Z4885 u48 48) u112 112),Z576,Z576⟩,⟨Z1389,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1389,Z1389⟩,⟨Z2313,(R Z6938 u98 98),Z2313,Z2313⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z779 u32 32),(R (R (R Z5039 u48 48) u112 112) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1790,(R (R Z5673 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2652,(R Z7446 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z977,(R Z5153 u84 84),Z977,Z977⟩,⟨(R u104 Z1954 104),(R Z5806 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2848,(R (R Z7745 u28 28) u98 98),Z2848,Z2848⟩⟩,⟨⟨Z477,Z4746,Z477,Z477⟩,⟨(R u71 Z1171 71),(R Z5284 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,Z6807,Z2217,Z2217⟩,Z3337⟩,⟨⟨Z593,Z4922,Z593,Z593⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5406 u90 90) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2412,Z7046,Z2412,Z2412⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z5702 u120 120),Z1820,Z1820⟩,⟨Z2671,Z7518,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4394 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,(R Z5178 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z7772 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,(R Z4783 u127 127),Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R Z5310 u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z6848 u98 98),Z2237,Z2237⟩,Z3384⟩,⟨⟨Z635,(R Z4942 u90 90),Z635,Z635⟩,⟨(R Z1578 u32 32),(R (R Z5474 u48 48) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2512 57),Z7084,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z699 u94 94),(R Z4977 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5551,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7200,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z194,(R (R Z4024 u48 48) u112 112),Z194,Z194⟩,⟨Z887,(R (R (R Z5087 u84 84) u90 90) u127 127),Z887,Z887⟩,⟨(R u104 Z1863 104),(R (R Z5752 u124 124) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7627,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z387,(R (R Z4650 u48 48) u112 112),Z387,Z387⟩,⟨(R u30 Z1090 30),(R Z5204 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z551,Z4864,Z551,Z551⟩,⟨Z1373,(R Z5358 u90 90),Z1373,Z1373⟩,⟨Z2270,Z6897,Z2270,Z2270⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z733 71),Z5017,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1733,Z5658,Z1733,Z1733⟩,⟨Z2635,(R Z7297 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z287,(R Z4192 u90 90),Z287,Z287⟩,⟨Z954,(R Z5134 u84 84),Z954,Z954⟩,⟨Z1908,(R Z5785 u127 127),Z1908,Z1908⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7695 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4679,Z450,Z450⟩,⟨(R u7 Z1141 7),(R Z5234 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6760,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z580,(R (R Z4901 u120 120) u124 124),Z580,Z580⟩,⟨Z1393,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6967,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z5045 u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1794,(R (R Z5687 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2658,(R Z7452 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4308 u90 90) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z986,(R (R (R Z5158 u48 48) u84 84) u112 112),Z986,Z986⟩,⟨(R u7 Z1992 7),(R (R Z5818 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z7751 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z487 u90 90),(R Z4750 u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1177,(R (R Z5293 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2222,Z6817,Z2222,Z2222⟩,Z3352⟩,⟨⟨Z597,Z4928,Z597,Z597⟩,⟨(R Z1499 u125 125),(R (R (R Z5415 u90 90) u120 120) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2425 u48 48),Z7057,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3579⟩⟩,⟨⟨⟨Z153,Z3860,Z153,Z153⟩,⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R (R Z5707 u124 124) u127 127),Z1827,Z1827⟩,⟨Z2677,Z7537,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R Z4414 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1060,(R (R Z5185 u84 84) u124 124),Z1060,Z1060⟩,⟨(R u104 Z2069 104),(R (R (R Z5846 u48 48) u112 112) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2946 57),(R Z7812 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,(R Z4795 u90 90),Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5322 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6879,Z2241,Z2241⟩,Z3390⟩,⟨⟨Z646,(R Z4946 u90 90),Z646,Z646⟩,⟨(R u96 Z1582 96),(R (R Z5490 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2524 57),Z7103,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4995 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5566 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z7249 u28 28) u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5105 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,Z5763,Z1873,Z1873⟩,⟨Z2735,Z7631,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4655 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6727,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z559,(R (R Z4869 u48 48) u112 112),Z559,Z559⟩,⟨Z1378,(R (R Z5370 u90 90) u120 120),Z1378,Z1378⟩,⟨(R (R Z2289 u112 112) u124 124),Z6913,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z742 71),(R (R Z5022 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,Z5664,Z1738,Z1738⟩,⟨Z2643,(R (R Z7354 u28 28) u98 98),Z2643,Z2643⟩⟩,⟨⟨Z291,Z4239,Z291,Z291⟩,⟨(R Z966 u84 84),(R Z5138 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5789 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2826,Z7728,Z2826,Z2826⟩⟩,⟨⟨Z456,(R Z4700 u120 120),Z456,Z456⟩,⟨(R u7 Z1148 7),(R Z5257 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z6783 u28 28),Z2194,Z2194⟩,Z3320⟩,⟨⟨Z585,(R Z4911 u84 84),Z585,Z585⟩,⟨(R u30 Z1450 30),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2336,(R Z6994 u28 28),Z2336,Z2336⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z790 96),(R Z5050 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1805,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1805,Z1805⟩,⟨Z2662,Z7485,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z4348,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z996 u28 28),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1997 7),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),(R Z7757 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4760 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1201,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1201,Z1201⟩,⟨Z2226,Z6837,Z2226,Z2226⟩,Z3359⟩,⟨⟨Z620,Z4932,Z620,Z620⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5449,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7069,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3609⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨(R u65 Z849 65),(R (R Z5072 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5716 u127 127),Z1834,Z1834⟩,⟨Z2681,(R Z7578 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z340 7),Z4473,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1070,Z1070⟩,⟨(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R u104 Z2080 104) u112 112) u120 120)⟩,⟨(R u121 Z2956 121),Z7828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z529,(R (R Z4806 u48 48) u112 112),Z529,Z529⟩,⟨(R u30 Z1294 30),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2246,Z6884,Z2246,Z2246⟩,Z3420⟩,⟨⟨Z651,(R (R Z4950 u90 90) u124 124),Z651,Z651⟩,⟨Z1591,(R Z5496 u120 120),Z1591,Z1591⟩,⟨(R u121 Z2541 121),(R Z7133 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),(R Z5000 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7256 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,(R Z5111 u84 84),Z917,Z917⟩,⟨Z1894,(R (R Z5770 u48 48) u112 112),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7648 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4662 u48 48) u112 112) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5223,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R Z570 u28 28),(R (R Z4876 u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1385,(R Z5378 u90 90),Z1385,Z1385⟩,⟨(R (R Z2294 u112 112) u124 124),Z6925,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R (R Z5029 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,Z5668,Z1779,Z1779⟩,⟨Z2647,Z7409,Z2647,Z2647⟩⟩,⟨⟨Z295,(R Z4259 u90 90),Z295,Z295⟩,⟨Z971,(R (R Z5145 u84 84) u120 120),Z971,Z971⟩,⟨Z1924,(R (R (R Z5799 u48 48) u112 112) u120 120),Z1924,Z1924⟩,⟨Z2832,(R Z7738 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z462,(R Z4719 u127 127),Z462,Z462⟩,⟨(R u71 Z1163 71),Z5272,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,Z3326⟩,⟨⟨Z589,(R (R Z4918 u84 84) u120 120),Z589,Z589⟩,⟨Z1484,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),Z7005,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z801 96),(R (R Z5054 u120 120) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1815,(R Z5697 u127 127),Z1815,Z1815⟩,⟨Z2666,(R Z7491 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),(R Z4364 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5838 u48 48) u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2885,(R Z7766 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z503,(R (R Z4766 u84 84) u124 124),Z503,Z503⟩,⟨(R u96 Z1210 96),(R Z5302 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2233,(R Z6844 u28 28),Z2233,Z2233⟩,Z3376⟩,⟨⟨Z628,(R Z4936 u127 127),Z628,Z628⟩,⟨Z1566,(R Z5462 u124 124),Z1566,Z1566⟩,⟨(R (R Z2452 u112 112) u127 127),Z7075,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨(R u65 Z856 65),(R (R Z5078 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1849 104),(R (R Z5732 u48 48) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2685,(R (R Z7589 u28 28) u98 98),Z2685,Z2685⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4562 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1075,(R Z5194 u90 90),Z1075,Z1075⟩,⟨(R u57 Z2086 57),(R Z5855 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7837,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z541,Z4839,Z541,Z541⟩,⟨Z1353,(R (R Z5337 u90 90) u120 120),Z1353,Z1353⟩,⟨Z2256,Z6888,Z2256,Z2256⟩,Z3427⟩,⟨⟨(R u30 Z655 30),(R Z4963 u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5506 u120 120) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 Z2548 121),Z7154,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39484 ok39484)
