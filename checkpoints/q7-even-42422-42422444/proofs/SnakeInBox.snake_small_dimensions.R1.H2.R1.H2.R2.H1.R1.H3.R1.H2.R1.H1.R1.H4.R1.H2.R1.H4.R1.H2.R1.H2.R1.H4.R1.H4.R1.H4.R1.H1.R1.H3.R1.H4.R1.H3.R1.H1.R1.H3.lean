import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s40341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 954862082686615592) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023607) (lf 8855464093750886432854) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384981) (lf 8560199054298754662412) (lf 14564384981) (lf 14564384981))) (node (node (lf 1155085) (lf 3506485) (lf 1155085) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 837764096744439852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235342531) (lf 1103466581033435156) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 8560199068592405823526) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510409228) (lf 954863182198341686) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 1103483074916057126) (lf 58829979623499) (lf 58829979623499)) (lf 66528037642343)) (node (node (lf 972878684649324680) (lf 123154362990688) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12282405043) (lf 1008923970718318656) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069697327248) (lf 6493974564656153624584) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2007251))) (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 10805829789) (lf 102262634922024) (lf 10805829789) (lf 10805829789)) (node (lf 105016045559963) (lf 1026943868396666976) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 8560081966206000955414) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 139275) (lf 3547567) (lf 139275) (lf 139275)) (node (lf 26940786663433) (lf 8855401020266358947884) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182403) (lf 1103469879702585366) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7969903268128231079992) (lf 15504007331) (lf 15504007331))) (node (node (lf 12147990677) (lf 3309935) (lf 12147990677) (lf 12147990677)) (node (lf 8707709976289488486564) (lf 963870383869182006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173263995074) (lf 1103483075587145776) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 131957033582820)) (node (node (lf 120409073868947) (lf 810733702887145500) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387137825643986964) (lf 1035953265466703936) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 8560117987306438590472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679))) (node (node (node (lf 4630814725) (lf 3178785) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 1008922871206674472) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 1103469878763061256) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 6789149506826970382372) (lf 15101304989) (lf 15101304989))) (node (node (lf 1695903) (lf 3342667) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678565896) (lf 918833285130879028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736550504854511622) (lf 1103473178505953306) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 128108474179749)) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 11879702699) (lf 1053944574500143162) (lf 11879702699) (lf 11879702699)) (node (lf 15906480269) (lf 1103492972534120516) (lf 15906480269) (lf 15906480269)) (lf 15906726061)) (node (node (lf 88521223397517) (lf 85769960554524) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638441930791) (lf 8855446073854818779212) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 7969660049559096819724) (lf 1761367) (lf 1761367)) (lf 2007229))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 123153356161064) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356228145) (lf 1103466580496564236) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025162911) (lf 6789167522324991524902) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 8486466143189543338036) (lf 129204361715875) (lf 129204361715875)) (node (lf 14564253833) (lf 1103503965234642976) (lf 14564253833) (lf 14564253833)) (lf 128108608643239)) (node (node (lf 12416376969) (lf 123151745286151) (lf 12416376969) (lf 12416376969)) (node (lf 91880723694654925561987088) (lf 981896874993221696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1695949) (lf 134705744560232) (lf 1695949) (lf 1695949)) (lf 7584211049)) (node (node (lf 8117414155484147122316) (lf 1008892086491807772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100617327796375) (lf 8486529211176512684116) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8560027917512914272268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 794689)))) (node (node (node (node (lf 155659) (lf 3195149) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 1053941275965161512) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 1053959968602800214) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777879) (lf 6789095454835348815892) (lf 1777879) (lf 1777879))) (node (node (lf 80999653353768227677749252) (lf 3522871) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875298467) (lf 981879282807078956) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 1103475377126588436) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 8560081977201117233194) (lf 15101272225) (lf 15101272225))) (node (node (lf 46731190509587) (lf 3309929) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915460059301) (lf 1026920777310011446) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 1103492970520854566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454227497)) (node (node (lf 50031738724379) (lf 819740897712603164) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 1080981565829988416) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 6789140484234552836104) (lf 6107619411) (lf 6107619411)) (lf 2023603))) (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 119852807749672) (lf 15100813469) (lf 15100813469)) (node (lf 855787295844221098) (lf 1080987063925211232) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 6789122479731647971354) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 253963) (lf 3342661) (lf 253963) (lf 253963)) (node (lf 57727112241161) (lf 1008900882584829996) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295801989) (lf 1103478675795738646) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 1044942873072304196) (lf 1876069) (lf 1876069))) (node (node (lf 14295670933) (lf 3359091) (lf 14295670933) (lf 14295670933)) (node (lf 8707709976289488437388) (lf 8634085132875273601078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524098199620) (lf 1103509463866605616) (lf 182524098199620) (lf 182524098199620)) (lf 1630363545429098538)) (node (node (lf 981886983818403986) (lf 8633895967397272535068) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996995749) (lf 1053968763756265536) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522516036) (lf 5534689831825006821388) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023639))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 116556286296104) (lf 15235113123) (lf 15235113123)) (node (lf 96111964126363120197550110) (lf 1103478674856214536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265136760400524181660) (lf 6789167521225479897124) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1140957193) (lf 3490125) (lf 1140957193) (lf 1140957193)) (node (lf 58827831894059) (lf 1008905279020466228) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503777987) (lf 1103489671180615706) (lf 15503777987) (lf 15503777987)) (lf 9003056068993060733092)) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 12819226795) (lf 954865383637680186) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1103500669249847366) (lf 5302214727) (lf 5302214727)) (lf 15906676941)) (node (node (lf 121506572230797) (lf 8265096193911231774748) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123407855654) (lf 1035940072535146572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 5682272791614206427148) (lf 47834326425623) (lf 47834326425623)) (lf 134156258083004))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 1080990361923141672) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362477601) (lf 1103475376589717516) (lf 4362477601) (lf 4362477601)) (node (lf 14967070927) (lf 7969786164642314584102) (lf 14967070927) (lf 14967070927))) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 1008905280631341108) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1613961) (lf 1103478676735262756) (lf 1613961) (lf 1613961)) (lf 127008828350631)) (node (node (lf 12416458901) (lf 131948912050183) (lf 12416458901) (lf 12416458901)) (node (lf 132503030833297) (lf 1053954470104891456) (lf 132503030833297) (lf 132503030833297)) (node (lf 1974479) (lf 6124949611188743929864) (lf 1974479) (lf 1974479)) (lf 16175177905)) (node (node (lf 2214846487) (lf 1035913684256079900) (lf 2214846487) (lf 2214846487)) (node (lf 135801968320663) (lf 1035944470581657684) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7453232280287582666764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 963870381587218472) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 8855446081551400173658) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 6789122476433113088020) (lf 1843417) (lf 1843417))) (node (node (lf 112711552868493) (lf 3506491) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981061849222) (lf 1053936877918748716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953868503918561476612) (lf 1103489670777962516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 8560262121186212380714) (lf 7181475939) (lf 7181475939))) (node (node (lf 10182981046450943836164) (lf 3441003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915728511141) (lf 100063611715638) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314784459) (lf 134701315375142) (lf 129207314784459) (lf 129207314784459)) (lf 13282160193960349040680)) (node (node (lf 87421711769747) (lf 85769960357916) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824083) (lf 1053962166686400576) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 6494001586253917896712) (lf 14698586323) (lf 14698586323)) (lf 1108019663920054450))) (node (node (node (lf 1409359877) (lf 3162395) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 128649974513704) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 1080989262948466788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 7010591495007622332442) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81605370723245044590002182) (lf 3260743) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 31338833158153) (lf 1080958476622889004) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 1103490770423824406) (lf 125907840311429) (lf 125907840311429)) (lf 57731139018789)) (node (node (lf 117110136283269) (lf 3506547) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228259887) (lf 1026920778652483638) (lf 4228259887) (lf 4228259887)) (node (lf 13758980293) (lf 1103492971728814136) (lf 13758980293) (lf 13758980293)) (lf 129758144512202)) (node (node (lf 18143888236557) (lf 918820090991345692) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 128650914381888) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902627) (lf 1080981565829988392) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911309487) (lf 1103490769484300296) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393756454942) (lf 7453277329477995986980) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 3288473609) (lf 3424597) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267570048622602) (lf 1080962874132135988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486466157489704943750) (lf 1103473178908606496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273482311)) (node (node (lf 7896026205551422750854) (lf 100059182333963) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 8855446063959214129210) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 1103500669518282826) (lf 7449731143) (lf 7449731143)) (lf 62129856929895)) (node (node (lf 103914654638221) (lf 954848890963263516) (lf 103914654638221) (lf 103914654638221)) (node (lf 101717107957911) (lf 8412679184486756958292) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 6789095450437302304780) (lf 119311441649815) (lf 119311441649815)) (lf 16510599358))) (node (node (node (lf 1188972292462395396) (lf 3522861) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1026915284114751620) (lf 810742495222071340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5033730115) (lf 1103489670241091596) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 7305739406784581795878) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5570224147) (lf 3277151) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 8634112153373526245428) (lf 1417261) (lf 1417261)) (node (lf 1908953) (lf 1103490771363348516) (lf 1908953) (lf 1908953)) (lf 1044962122311188646)) (node (node (lf 14564139157) (lf 112159246712908) (lf 14564139157) (lf 14564139157)) (node (lf 131953275027600) (lf 981901273039798336) (lf 131953275027600) (lf 131953275027600)) (node (lf 1679505) (lf 5903624711100845686792) (lf 1679505) (lf 1679505)) (lf 974931)) (node (node (lf 4228112411) (lf 963864884028997672) (lf 4228112411) (lf 4228112411)) (node (lf 9076626847213796245654) (lf 8486484176279750525014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 8560054939110678544396) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 102258876825640) (lf 53330676293649) (lf 53330676293649)) (node (lf 1414164371814629418) (lf 1053962167626055770) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 8560036929110215540756) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 918820095555379332) (lf 3277119) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31338833174565) (lf 7896161321232462676012) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295802051) (lf 1103503964429336596) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 7305766438277950718008) (lf 15369789635) (lf 15369789635))) (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (node (lf 130304007577741) (lf 954863184614424630) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1103492970789290026) (lf 129207314768067) (lf 129207314768067)) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 774704905868115996) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 1035951066443415616) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 7231889363602151653384) (lf 14430134467) (lf 14430134467)) (lf 2023543))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1035940071326973992) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 1103458883646619656) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 6789149504627947126816) (lf 14832853197) (lf 14832853197))) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 57728186064937) (lf 8412535051706494795828) (lf 57728186064937) (lf 57728186064937)) (node (lf 56630687883331) (lf 1103509462121775126) (lf 56630687883331) (lf 56630687883331)) (lf 1603336999258325028)) (node (node (lf 10256777031044682629126) (lf 3408249) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7449468971) (lf 1080963974181027894) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 134702523334712) (lf 121509793849541) (lf 121509793849541)) (lf 129207784521898)) (node (node (lf 1279039888305635340) (lf 1026906483658850332) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9002839869819446395028) (lf 8855401037858544992332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7010429357724455305228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66527500640313))) (node (node (node (lf 73735) (lf 3326247) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 119854821228584) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 1103509461182251016) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195727) (lf 7453313358275015016484) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 11879456909) (lf 3178841) (lf 11879456909) (lf 11879456909)) (node (lf 102815948431523) (lf 7896161325630509187124) (lf 102815948431523) (lf 102815948431523)) (node (lf 1777863) (lf 1103486373048336416) (lf 1777863) (lf 1777863)) (lf 61029808136231)) (node (node (lf 14563860629) (lf 131948911853579) (lf 14563860629) (lf 14563860629)) (node (lf 62126769446957) (lf 1053944575440011322) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827023) (lf 1103503968992739416) (lf 1827023) (lf 1827023)) (lf 13503521126143666798638)) (node (node (lf 6936696433977169445004) (lf 981870488727535644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 135802102669479) (lf 8412724220483030745172) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 6125039685380314759180) (lf 135804653068487) (lf 135804653068487)) (lf 991329))) (node (node (node (lf 106507) (lf 3375413) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 819749694476828716) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 1103503963892465676) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 8560118003799113007142) (lf 6510288929) (lf 6510288929))) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 8264979114614571089974) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874094915720) (lf 1103509463061299236) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1908841)) (node (node (lf 14564139145) (lf 1008923973335646294) (lf 14564139145) (lf 14564139145)) (node (lf 3959857203) (lf 1053958868151468096) (lf 3959857203) (lf 3959857203)) (node (lf 1974497) (lf 7305586267904576503816) (lf 1974497) (lf 1974497)) (lf 679987)) (node (node (lf 6375858207) (lf 94566053412904) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558581) (lf 8486511197877514797142) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248486510676) (lf 8560081960708442816524) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 963869282075574312) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 1026938370838528086) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384981) (lf 8560262104693537964044) (lf 14564384981) (lf 14564384981))) (node (node (lf 42333143965709) (lf 3522869) (lf 42333143965709) (lf 42333143965709)) (node (lf 88859811084653856798556166) (lf 918828887084367916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 1103469879568367636) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 909818391576526886) (lf 15101321377) (lf 15101321377))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 963870381587300406) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 1103486373450989606) (lf 58829979639883) (lf 58829979639883)) (lf 62129454243881)) (node (node (lf 972878685320429704) (lf 1053968765702455398) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12550840499) (lf 1026938369496236096) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8560009900915381501960) (lf 1728595) (lf 1728595)) (lf 2007219))) (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 112155286831144) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911276715) (lf 8855473106447699329120) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 7010591492808599076886) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 963864886311043116) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295867589) (lf 1103472078725873686) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 8560199078488010473528) (lf 15772442819) (lf 15772442819))) (node (node (lf 14295474325) (lf 3342703) (lf 14295474325) (lf 14295474325)) (node (lf 8707655931444491223180) (lf 8855419040162426601526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053962173398212802) (lf 1103489672657010736) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1925227)) (node (node (lf 837756402579759250) (lf 819740898383806492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387139475112755220) (lf 1053967664244621376) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 7453367386077380771848) (lf 1744981) (lf 1744981)) (lf 7986798647))) (node (node (node (lf 9463472261) (lf 3211553) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 1026937269984591912) (lf 12013854883) (lf 12013854883)) (node (lf 35738356244535) (lf 1103472077786349576) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 7231871364596804927524) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695919) (lf 3375437) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 954862082686713908) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 1103475377529241626) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130307497435301)) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 11879702695) (lf 1080966172667019322) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1103500669115629636) (lf 121509793800333) (lf 121509793800333)) (lf 16175177957)) (node (node (lf 86322065875085) (lf 8633995046589074866204) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638441930775) (lf 1008918474770874444) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 8191020978444014092300) (lf 52232775721031) (lf 52232775721031)) (lf 1941725))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 1035953265466703912) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356228129) (lf 1103469879031496716) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321423) (lf 8560054953404329705510) (lf 15101321423) (lf 15101321423))) (node (node (lf 11879587985) (lf 3391835) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 963869284357554228) (lf 129205167055019) (lf 129205167055019)) (node (lf 15637995657) (lf 1103509462792863776) (lf 15637995657) (lf 15637995657)) (lf 135805324288199)) (node (node (lf 14563860617) (lf 123154362794048) (lf 14563860617) (lf 14563860617)) (node (lf 91882494582086001678942224) (lf 1008918473160097856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101190349) (lf 5460866824533992112136) (lf 15101190349) (lf 15101190349)) (lf 62129856913457)) (node (node (lf 8117414157133615890572) (lf 8634103132980131954716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015642742935) (lf 8855464092651374805076) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 6272640659568023879692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)))) (node (node (node (node (lf 286731) (lf 3244301) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 1080962874132037672) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023593) (lf 1080981566367072342) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 7969687075554907602964) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875364007) (lf 1008900880973955116) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128323) (lf 1103478675661520916) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976714764448) (lf 7010591503803715354666) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 46732801122323) (lf 3342697) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119232770189) (lf 1035927976698970166) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 1103500667102363686) (lf 120410416455883) (lf 120410416455883)) (lf 66527500738601)) (node (node (lf 85231410240267290920763402) (lf 85766202261532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282388643) (lf 117655797940288) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7231862342004387381256) (lf 6107586627) (lf 6107586627)) (lf 1859795))) (node (node (node (lf 873787397950718084) (lf 3277079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 123151745286184) (lf 123705863938193) (lf 123705863938193)) (node (lf 855787295844221082) (lf 8855473108646722584676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 7969714100451206758426) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (node (lf 31339370061861) (lf 1026915281094344748) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369543813) (lf 1103483073842315286) (lf 15369543813) (lf 15369543813)) (node (lf 57731139264581) (lf 8560199086184591867974) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (node (lf 1433647) (lf 8855446061760190873654) (lf 1433647) (lf 1433647)) (node (lf 182524098199564) (lf 1103486374658949176) (lf 182524098199564) (lf 182524098199564)) (lf 1630361895557480490)) (node (node (lf 981886983952621714) (lf 819740902141902876) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 1080990361923141696) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522515988) (lf 5682263784414951669772) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023607))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1008923970718318632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11732417495893935570990) (lf 1103483072902791176) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1826911) (lf 8560054952304818077732) (lf 1826911) (lf 1826911))) (node (node (lf 2214731789) (lf 3539277) (lf 2214731789) (lf 2214731789)) (node (lf 58827831861283) (lf 1026919677798383668) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430101703) (lf 1103500666297057306) (lf 14430101703) (lf 14430101703)) (lf 9003074083391570215076)) (node (node (lf 14429905047) (lf 85770966990876) (lf 14429905047) (lf 14429905047)) (node (lf 12819226791) (lf 963872582892437562) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1103503967784779846) (lf 6375989323) (lf 6375989323)) (lf 15906676909)) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 88521223348365) (lf 88521223348365)) (node (lf 93696104730989123407855638) (lf 1053954471044661324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 6051225687487578062860) (lf 52232641372183) (lf 52232641372183)) (lf 16577716415))) (node (node (node (lf 9740061023700435124228) (lf 3375405) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 126451891093544) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238511067168) (lf 1103478675124649996) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14967070879) (lf 8560081975002093977638) (lf 14967070879) (lf 14967070879))) (node (node (lf 1543675923) (lf 3539291) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 8634103146174271488052) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15638143173) (lf 1103483074781839396) (lf 15638143173) (lf 15638143173)) (lf 135805189808295)) (node (node (lf 14563942549) (lf 131950455947328) (lf 14563942549) (lf 14563942549)) (node (lf 97318457409680) (lf 1080976068271767616) (lf 97318457409680) (lf 97318457409680)) (node (lf 16175079631) (lf 6493884492663606050824) (lf 16175079631) (lf 16175079631)) (lf 16175145137)) (node (node (lf 4228128799) (lf 1053928082765594652) (lf 4228128799) (lf 4228128799)) (node (lf 7010591510958326464662) (lf 1053958869091172436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 7969741114352389636108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 35736342749213) (lf 1026920777309929512) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576115755) (lf 1008926171352268890) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 7969714097152671875092) (lf 1794139) (lf 1794139))) (node (node (lf 95118293049477) (lf 3522875) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 1080958476085624876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953940561512599404548) (lf 1103490770289606676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181492323) (lf 7453313364872084783152) (lf 7181492323) (lf 7181492323))) (node (node (lf 10537312403) (lf 3457387) (lf 10537312403) (lf 10537312403)) (node (lf 97318390243469) (lf 918834387595395126) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 1103478677137915946) (lf 120410416439491) (lf 120410416439491)) (lf 13282196222757368004648)) (node (node (lf 102815008792731) (lf 774704902110019612) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 1080983764853276736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 6789149491433807593480) (lf 14295916739) (lf 14295916739)) (lf 2007269))) (node (node (node (lf 2483101701) (lf 3195163) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 131948912050216) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 1053968764695822438) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 6125057710773940551712) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1187975) (lf 3293511) (lf 1187975) (lf 1187975)) (node (lf 57728185999397) (lf 819754092523339828) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 1103492969447112726) (lf 125908377182341) (lf 125908377182341)) (lf 1603338648727339076)) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 8855473083357955145782) (lf 7449485359) (lf 7449485359)) (node (lf 14832738507) (lf 1103500668310323256) (lf 14832738507) (lf 14832738507)) (lf 129758144512170)) (node (node (lf 15944730714125) (lf 954848888547180572) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996881045) (lf 131949449314368) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (lf 8121032793))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 117655797940264) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911309471) (lf 1103492968507588616) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393488019486) (lf 7969786163542802956324) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288604689) (lf 3473749) (lf 3288604689) (lf 3288604689)) (node (lf 90068884532267569981440010) (lf 98964100087860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630405) (lf 1103475377931894816) (lf 1630405) (lf 1630405)) (lf 61029942616135)) (node (node (lf 10805764245) (lf 116557292929064) (lf 10805764245) (lf 10805764245)) (node (lf 35737416605737) (lf 1008908579166224442) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 1103503968053215306) (lf 7449862223) (lf 7449862223)) (lf 62129856929871)) (node (node (lf 121506840682637) (lf 8043744272225569259548) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015777091751) (lf 8855401042256591503444) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 7010456379322219577356) (lf 122609976631495) (lf 122609976631495)) (lf 1818814))) (node (node (node (lf 1188972292932182022) (lf 3178801) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1026919682161262724) (lf 8633886968994110799916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033746499) (lf 1103490769752735756) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 7453313359374526644262) (lf 1843297) (lf 1843297))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 1035926878395613236) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777801) (lf 1103492970386636836) (lf 1777801) (lf 1777801)) (lf 9076843046387410583718)) (node (node (lf 12416458889) (lf 963886877550231636) (lf 12416458889) (lf 12416458889)) (node (lf 131953275011216) (lf 1008922871206674496) (lf 131953275011216) (lf 131953275011216)) (node (lf 16175079629) (lf 6124985639985762959368) (lf 16175079629) (lf 16175079629)) (lf 974899)) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651826838) (lf 8855419057754612645974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 6789194529629104635916) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808796176) (lf 963872580610506792) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1414164371814629402) (lf 1080983765390327898) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 6789194534027151147028) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 918828891648401540) (lf 3309887) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 22542605918217) (lf 8265096202707324796972) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369543875) (lf 1103509461987557396) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 882806689416904760) (lf 15369789603) (lf 15369789603))) (node (node (lf 117108525670547) (lf 3244399) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915460010125) (lf 8265105215404137693238) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 1103500667370799146) (lf 981897982156300482) (lf 981897982156300482)) (lf 15638257893)) (node (node (lf 120409073885339) (lf 810733699129049116) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387139475112869924) (lf 1053965465221333056) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 6789194527430081380360) (lf 14430134419) (lf 14430134419)) (lf 8121147495))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1080976068271767592) (lf 11476967587) (lf 11476967587)) (node (lf 12685058205) (lf 1103463281693196296) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 8560036935707285307424) (lf 14832853149) (lf 14832853149))) (node (node (lf 1302663) (lf 3244363) (lf 1302663) (lf 1302663)) (node (lf 57727649128457) (lf 8855256909476329340980) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027664488512300269574) (lf 134700241633302) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1603338648727093284)) (node (node (lf 10256777044238822162438) (lf 3449251) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243495) (lf 954865381221597242) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1103500668712976446) (lf 112713566560397) (lf 112713566560397)) (lf 16175177963)) (node (node (lf 1279038238836817932) (lf 1035913683047809052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9002857884217955877012) (lf 963882478497087564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872496543862660726840))) (node (node (node (lf 188423) (lf 3408169) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 1026943867054456872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 134699302109192) (lf 12819292335) (lf 12819292335)) (node (lf 15101321435) (lf 8560118002699601379364) (lf 15101321435) (lf 15101321435))) (node (node (lf 1187981) (lf 3227993) (lf 1187981) (lf 1187981)) (node (lf 129204227498147) (lf 8265096207105371308084) (lf 129204227498147) (lf 129204227498147)) (node (lf 1908935) (lf 1103489671583268896) (lf 1908935) (lf 1908935)) (lf 108203214782563847118798886)) (node (node (lf 10805764233) (lf 963869285364187188) (lf 10805764233) (lf 10805764233)) (node (lf 62125695672337) (lf 1080966173204283450) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 1103509466550960216) (lf 13893198023) (lf 13893198023)) (lf 13503521126143398363182)) (node (node (lf 8117288054694580748428) (lf 8412724189696705167388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 135802102669463) (lf 8486511196778003169364) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 6789122472035066576908) (lf 122609976533143) (lf 122609976533143)) (lf 991297))) (node (node (node (lf 221195) (lf 3391797) (lf 221195) (lf 221195)) (node (lf 30239321546787) (lf 7896026213243641315372) (lf 30239321546787) (lf 30239321546787)) (node (lf 15235326147) (lf 1103509461450686476) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 828753598283710502) (lf 15101321437) (lf 15101321437))) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510458404) (lf 8855274924974350483510) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 134701181157412) (lf 1663051) (lf 1663051)) (lf 62129454243941)) (node (node (lf 828750302433935496) (lf 117656804851798) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3959873587) (lf 1080980466318344256) (lf 3959873587) (lf 3959873587)) (node (lf 1843345) (lf 5903651732698609958920) (lf 1843345) (lf 1843345)) (lf 1666396739890462770)) (node (node (lf 10805829787) (lf 819754091852234792) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 8855446079352376918102) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956297302) (lf 8560117989505461846028) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178761))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 1008905279020367912) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542185) (lf 8855473100950141190230) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272279) (lf 6051225691885624573972) (lf 15101272279) (lf 15101272279))) (node (node (lf 42333143932933) (lf 3359031) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811120685952419553286) (lf 954857684640202796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15235375299) (lf 1103472078591655956) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961569) (lf 8560262118987189125158) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 981884780365217846) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 1103489671985922086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66527500754985)) (node (node (lf 972878685320413320) (lf 126451891093515) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12148170915) (lf 1035945568885194816) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 6125057697579801018376) (lf 5839167571) (lf 5839167571)) (lf 2023651))) (node (node (node (lf 1335443) (lf 3162391) (lf 1335443) (lf 1335443)) (node (lf 15100813471) (lf 116553870213160) (lf 15100813471) (lf 15100813471)) (node (lf 105015911276699) (lf 1035951067651424352) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 6051252716781923729434) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 385041) (lf 3195205) (lf 385041) (lf 385041)) (node (lf 31338833174537) (lf 981879284820557868) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369609413) (lf 1103473178237517846) (lf 15369609413) (lf 15369609413)) (node (lf 15772442787) (lf 1044936276002537528) (lf 15772442787) (lf 15772442787))) (node (node (lf 12147925125) (lf 3457393) (lf 12147925125) (lf 12147925125)) (node (lf 8707709976289488486540) (lf 981884782378696758) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1103490772168654896) (lf 1679437) (lf 1679437)) (lf 61030076604459)) (node (node (lf 981871590655615122) (lf 7822239228152575868956) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740197) (lf 1080989262411497536) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 882780301137838088) (lf 48933972369429) (lf 48933972369429)) (lf 7986667575))) (node (node (node (lf 10000343173) (lf 3244321) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1035944469373550632) (lf 15235080355) (lf 15235080355)) (node (lf 35738356244511) (lf 1103473177297993736) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832803997) (lf 7969741127546529169444) (lf 14832803997) (lf 14832803997))) (node (node (lf 927837191354318982) (lf 3440973) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 963869282075672628) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165251) (lf 1103483074110750746) (lf 13893165251) (lf 13893165251)) (lf 9003074085041039229124)) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 102262634971194) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 1103509465208782916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 103914386186389) (lf 918820093944234012) (lf 103914386186389) (lf 103914386186389)) (node (lf 31339772698647) (lf 1026932873280389196) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 8559955859918876213260) (lf 52232775720983) (lf 52232775720983)) (lf 1941693))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 1080989262411497512) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356162593) (lf 1103472078054785036) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 6789194543922755797030) (lf 15101321375) (lf 15101321375))) (node (node (lf 1319057) (lf 3440987) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 981883682867068980) (lf 129205167022243) (lf 129205167022243)) (node (lf 1777861) (lf 1103473179177041956) (lf 1777861) (lf 1777861)) (lf 135805324288167)) (node (node (lf 14564139159) (lf 123151745286155) (lf 14564139159) (lf 14564139159)) (node (lf 91882494649641645491159056) (lf 1026932871938015296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16174932173) (lf 5682227753418909384712) (lf 16174932173) (lf 16174932173)) (lf 7584161841)) (node (node (lf 1302559) (lf 1026906485001322524) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 1026937271326900308) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 6494001588452941152268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 3260685) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 98964099989544) (lf 14966841503) (lf 14966841503)) (node (lf 12416639157) (lf 8412724223781565628506) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 6051252713483388846100) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 819750800901554310) (lf 1026915279751872556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042086981) (lf 1103483073708097556) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 8560118005998136262698) (lf 1859683) (lf 1859683))) (node (node (lf 46732801187861) (lf 3359083) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739125925) (lf 1053942375476887606) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509478091) (lf 1103503965637296166) (lf 129206509478091) (lf 129206509478091)) (lf 66528037642281)) (node (node (lf 85232590831888008332066826) (lf 1008892084880736284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 1008926169741606976) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 7969732104954111623176) (lf 6107586579) (lf 6107586579)) (lf 1859763))) (node (node (node (lf 1089541) (lf 3293463) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 125351036977192) (lf 15100813457) (lf 15100813457)) (node (lf 855787295844155546) (lf 1035953266674679908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 6789149501329412243482) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 1035922480349102124) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 1103486372377247766) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264549) (lf 909835983762571334) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 117108525670533) (lf 3424627) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719403) (lf 1008906380142968886) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 1103489673193881656) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 130307900137643)) (node (node (lf 1286173) (lf 837755296893321244) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 126451891093568) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531270608053633044) (lf 5903624713299868942348) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3260709) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1026938369496236072) (lf 1351717) (lf 1351717)) (node (lf 11732417495893935505438) (lf 1103486371437723656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 6789194542823244169252) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 3288473613) (lf 3375445) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 1035926877187342388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 1103509462390210586) (lf 15503843527) (lf 15503843527)) (lf 9003074085041038983332)) (node (node (lf 100615985488019) (lf 963856091224653852) (lf 100615985488019) (lf 100615985488019)) (node (lf 855780697969082534) (lf 8634058113476532584506) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7449731147) (lf 1103509465343000646) (lf 7449731147) (lf 7449731147)) (lf 15906480301)) (node (node (lf 103914654638229) (lf 8486457122796149047324) (lf 103914654638229) (lf 103914654638229)) (node (lf 93696104703966975552176150) (lf 1080976068808933452) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65427317907479) (lf 6125012663782550487052) (lf 65427317907479) (lf 65427317907479)) (lf 2015454))) (node (node (node (lf 1188959098322862084) (lf 3440941) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 810742502000967812) (lf 128650914381864) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 1103483073171226636) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 7010591501604692099110) (lf 14967038159) (lf 14967038159))) (node (node (lf 1812111379) (lf 3162463) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 8855464075059188760628) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14564237449) (lf 1103486373316771876) (lf 14564237449) (lf 14564237449)) (lf 1108013067185963206)) (node (node (lf 12416360585) (lf 131948912050187) (lf 12416360585) (lf 12416360585)) (node (lf 131953275027628) (lf 112158239719488) (lf 131953275027628) (lf 131953275027628)) (node (lf 1843405) (lf 8559919828922833928200) (lf 1843405) (lf 1843405)) (lf 132506990739632)) (node (node (lf 6375612447) (lf 1080949680529866780) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925158) (lf 1080980466855444564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 8191102043237306908684) (lf 1777753) (lf 1777753)) (lf 3260675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 1080963973643681832) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576050203) (lf 1026940569861783642) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 6494001592850987663380) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552966797) (lf 3162431) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 94566053576748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 1103492969312894996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 8560118009296671146032) (lf 15504023779) (lf 15504023779))) (node (node (lf 12147925139) (lf 3506539) (lf 12147925139) (lf 12147925139)) (node (lf 130304007577765) (lf 8265096208204882935862) (lf 130304007577765) (lf 130304007577765)) (node (lf 129206509461699) (lf 1103483075184492586) (lf 129206509461699) (lf 129206509461699)) (lf 13282196226605860044840)) (node (node (lf 120407194837147) (lf 7822194192156302082076) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 119854821228608) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (lf 2007253))) (node (node (node (lf 4630585349) (lf 3244315) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 8053588008) (lf 2885984291) (lf 2885984291)) (node (lf 12685107373) (lf 1080990362460094566) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 6493992592248802672672) (lf 15101305051) (lf 15101305051))) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 57727112224777) (lf 7822239241346715402292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 1103500666028621846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1603338648727339044)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 1035927977907241014) (lf 3154468903) (lf 3154468903)) (node (lf 15906480331) (lf 1103503966845255736) (lf 15906480331) (lf 15906480331)) (lf 129758144315562)) (node (node (lf 18143888187405) (lf 963856087936139292) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857885867424759972) (lf 954875279242330188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 6493920523659648335884) (lf 121510330671253) (lf 121510330671253)) (lf 8121032761))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 1035947767908483112) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325111) (lf 1103500665089097736) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 8560081973902582349860) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 9731940489) (lf 3490133) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 8633995059783214399540) (lf 102816082665643) (lf 102816082665643)) (node (lf 15637995717) (lf 1103478676466827296) (lf 15637995717) (lf 15637995717)) (lf 61029942616103)) (node (node (lf 10134659209) (lf 117656804573224) (lf 10134659209) (lf 10134659209)) (node (lf 26941055115281) (lf 1026922977675739194) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695947) (lf 1103509465611436106) (lf 1695947) (lf 1695947)) (lf 13503521126143666995246)) (node (node (lf 103914386137229) (lf 8265105201110486532124) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015777091735) (lf 963886876543598676) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 7969687071156861091852) (lf 122609976631447) (lf 122609976631447)) (lf 16510599358))) (node (node (node (lf 1122437) (lf 3244337) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8855247897879028072492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 1103492968776024076) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 7969822193439333613606) (lf 6510338137) (lf 6510338137))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131661) (lf 1053941276905127988) (lf 26941055131661) (lf 26941055131661)) (node (lf 1908873) (lf 1103500666968145956) (lf 1908873) (lf 1908873)) (lf 1108013067185733798)) (node (node (lf 14563942537) (lf 1008922873824018516) (lf 14563942537) (lf 14563942537)) (node (lf 1466419) (lf 1026937269984591936) (lf 1466419) (lf 1466419)) (node (lf 15101173905) (lf 6493920521460625080328) (lf 15101173905) (lf 15101173905)) (lf 811091)) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 9076653868811560468630) (lf 981902374564741206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 7305703363693911605260) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884652048) (lf 1008908577555300392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1414162721943142426) (lf 8486529217773582450784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 8560081965106489327636) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 918828892453732493) (lf 3350935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727112241189) (lf 954857687056285740) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289283) (lf 134700107415572) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 8560181064089500958776) (lf 15772475619) (lf 15772475619))) (node (node (lf 117110136283283) (lf 3260783) (lf 117110136283283) (lf 117110136283283)) (node (lf 130303739076749) (lf 8486466144289054965814) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053955576194228418) (lf 1103509463463952426) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16175145191)) (node (node (lf 102815008776339) (lf 7822230220953321111580) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387139475112869908) (lf 1080987063388209216) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 7969786148149640167432) (lf 14698569923) (lf 14698569923)) (lf 8121147479))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 112158239719464) (lf 12013838499) (lf 12013838499)) (node (lf 12684992669) (lf 1103464381204840456) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8560081971703559094304) (lf 15101305045) (lf 15101305045))) (node (node (lf 1695879) (lf 3260747) (lf 1695879) (lf 1695879)) (node (lf 57728185999369) (lf 819754096281436212) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736546106338197510) (lf 1103469879971020826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 125909316706469)) (node (node (lf 10256777044239291965446) (lf 3473785) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7449468967) (lf 1008908577555349562) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 1103509464806129726) (lf 13758931085) (lf 13758931085)) (lf 15906726117)) (node (node (lf 1279039888305586188) (lf 1053928081825726492) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9002857885867424645268) (lf 981896877006602316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7305577262904345001996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007277))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 1035951066443415592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 1103463281961631756) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 828752498772082724) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 10805715081) (lf 3277145) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 954862085102796852) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630345) (lf 1103490771094913056) (lf 1630345) (lf 1630345)) (lf 108203214755541699262988326)) (node (node (lf 12416458903) (lf 98965107179572) (lf 12416458903) (lf 12416458903)) (node (lf 62126769446953) (lf 954875276826345536) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972619) (lf 134704670818392) (lf 14966972619) (lf 14966972619)) (lf 13503516619794991923246)) (node (node (lf 8117414157133615939732) (lf 8486511165991677591580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642841255) (lf 8855446078252865290324) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 7969714092754625363980) (lf 135804653068439) (lf 135804653068439)) (lf 925793))) (node (node (node (lf 352267) (lf 3424565) (lf 352267) (lf 352267)) (node (lf 30239724216359) (lf 819749698234925100) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729795) (lf 134699570544652) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 7969876236634862157862) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 12013723795) (lf 3457381) (lf 12013723795) (lf 12013723795)) (node (lf 1351106279510458380) (lf 837769594302578742) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829174317131) (lf 1103475378334548006) (lf 58829174317131) (lf 58829174317131)) (lf 66527500755045)) (node (node (lf 972865490509791368) (lf 1026943867054456839) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3691405347) (lf 116556286296128) (lf 3691405347) (lf 3691405347)) (node (lf 1974417) (lf 6051252706886319079432) (lf 1974417) (lf 1974417)) (lf 2023669)) (node (node (lf 10805829783) (lf 98960341893160) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136309) (lf 1008923972329013334) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956297300) (lf 7453367388276404027404) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3211529))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 1026919677798285352) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 1035945570093285462) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272279) (lf 6125012668180596998164) (lf 15101272279) (lf 15101272279))) (node (node (lf 42334217805837) (lf 3408183) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 963864884029161516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8338874188302428700867) (lf 1103473178103300116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 7453277332776530870314) (lf 15101304993) (lf 15101304993))) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 130304007577771) (lf 1008906378532094006) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 1103490771497566246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66528037642341)) (node (node (lf 1269787) (lf 131950456012912) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 1053959967663112256) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (lf 2023635))) (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 117653516058664) (lf 10805813393) (lf 10805813393)) (node (lf 105015911211163) (lf 1053965466160939104) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 6125039693076896153626) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 647185) (lf 3227973) (lf 647185) (lf 647185)) (node (lf 57728185999399) (lf 8855446056262632734764) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369674949) (lf 1103475377260806166) (lf 15369674949) (lf 15369674949)) (node (lf 8634112179769926238370) (lf 8560199085085080240196) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14295408773) (lf 3482023) (lf 14295408773) (lf 14295408773)) (node (lf 8707709974640019669132) (lf 8486511180285328752694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1103500667773452336) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545429098570)) (node (node (lf 981886983952629915) (lf 8264961085922410414108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973740181) (lf 125352379449408) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 8560262102494514708488) (lf 48933972254741) (lf 48933972254741)) (lf 2023655))) (node (node (node (lf 11074084997) (lf 3277089) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 1080980466318344232) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 1103475376321282056) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 8560036937906308562980) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 981883680853590068) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430036163) (lf 1103486372645683226) (lf 14430036163) (lf 14430036163)) (lf 9003074085041039229092)) (node (node (lf 12282224791) (lf 3416479) (lf 12282224791) (lf 12282224791)) (node (lf 11745452199) (lf 918836586618650682) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 134703328641092) (lf 1695823) (lf 1695823)) (lf 16175177901)) (node (node (lf 121506572230805) (lf 7896161312436369653788) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638307581975) (lf 8855473095452583051340) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 666609718046916620) (lf 48934106488855) (lf 48934106488855)) (lf 1810621))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 125352379449384) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592289) (lf 1103473177566429196) (lf 4362592289) (lf 4362592289)) (node (lf 14967070935) (lf 7453277330577507614758) (lf 14967070935) (lf 14967070935))) (node (node (lf 1450129) (lf 3473755) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 8855446060660679245876) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1908933) (lf 1103475378200330276) (lf 1908933) (lf 1908933)) (lf 128108608413863)) (node (node (lf 10805747849) (lf 126450682822667) (lf 10805747849) (lf 10805747849)) (node (lf 132503030849709) (lf 1035940071326974016) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843407) (lf 5903588682303826657288) (lf 1843407) (lf 1843407)) (lf 1657386792662138928)) (node (node (lf 2214846491) (lf 8634112140179386712092) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322647) (lf 8855473099850629562452) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 6789149493632830849036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)))) (node (node (node (node (lf 286739) (lf 3293453) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 100059853537320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416630964) (lf 8486511200076538052698) (lf 12416630964) (lf 12416630964)) (node (lf 1777877) (lf 6125039689778361270292) (lf 1777877) (lf 1777877))) (node (node (lf 95118293082253) (lf 3440955) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 1035922479140831276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412128261) (lf 1103486372243030036) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 8560172049193664806954) (lf 6913040483) (lf 6913040483))) (node (node (lf 10182836931262867980292) (lf 3391851) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 130303739125901) (lf 1080963973643763766) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206375243971) (lf 1103509463195516966) (lf 129206375243971) (lf 129206375243971)) (lf 13282196226605860044900)) (node (node (lf 85232590957989897410068490) (lf 1035913683047612444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824099) (lf 1026940568519524416) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 8560027915313891016712) (lf 14430150867) (lf 14430150867)) (lf 1728691))) (node (node (node (lf 872488965) (lf 3326231) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505680) (lf 126450682822696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 846779546229620890) (lf 1053967665184194660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 6494019610548032061466) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (node (lf 57727649128485) (lf 1053936878858616876) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 1103489670912180246) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 1044946171607187530) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 8486529194683838267446) (lf 3288719399) (lf 3288719399)) (node (lf 182524098150412) (lf 1103490772705525816) (lf 182524098150412) (lf 182524098150412)) (lf 129207851638955)) (node (node (lf 18143888236565) (lf 837755300651417628) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447573) (lf 1080992560946430016) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531272257522401300) (lf 6051198665889813790732) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 24741763391523) (lf 1035945568885194792) (lf 24741763391523) (lf 24741763391523)) (node (lf 11732412989545260630046) (lf 1103489669972656136) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 7231916400593078714404) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 2214731785) (lf 3391829) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 1053941275965259828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503909063) (lf 1103472079396962336) (lf 15503909063) (lf 15503909063)) (lf 1892455)) (node (node (lf 118209782145171) (lf 98965106622504) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 981886981401952314) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 134703462858822) (lf 6375989319) (lf 6375989319)) (lf 8855504637150434525356)) (node (node (lf 121506840682645) (lf 8634031075386093895708) (lf 121506840682645) (lf 121506840682645)) (node (lf 101717107957927) (lf 8265105231896812109908) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 6272586616372495335436) (lf 122610110881943) (lf 122610110881943)) (lf 2015422))) (node (node (node (lf 9740061023700435124228) (lf 3457325) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026919682631049378) (lf 131949449314344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4765294659) (lf 1103486371706159116) (lf 4765294659) (lf 4765294659)) (node (lf 14967038111) (lf 7231952430489609371686) (lf 14967038111) (lf 14967038111))) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 1026919679140855860) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15637979273) (lf 1103489671851704356) (lf 15637979273) (lf 15637979273)) (lf 1108013067185963174)) (node (node (lf 14563844233) (lf 9060679744) (lf 14563844233) (lf 14563844233)) (node (lf 1080961229026328720) (lf 963886874261880896) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1974477) (lf 5682263782215928414216) (lf 1974477) (lf 1974477)) (lf 974947)) (node (node (lf 2080595991) (lf 94562295316520) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925142) (lf 8265123247394833252438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8560036924712169029644) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 100063611633704) (lf 53330676293661) (lf 53330676293661)) (node (lf 32439015923739) (lf 1035947769116541018) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 6789149498030877360148) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 774704907479523460) (lf 3244351) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26940786663461) (lf 918828890037256236) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565911115702276) (lf 1103500665894404116) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772459235) (lf 8560262124484747264048) (lf 15772459235) (lf 15772459235))) (node (node (lf 14295408787) (lf 3539307) (lf 14295408787) (lf 14295408787)) (node (lf 103915728511117) (lf 8486457137089800208438) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314800843) (lf 1103489672254357546) (lf 129207314800843) (lf 129207314800843)) (lf 13282196226605860028456)) (node (node (lf 102814874558611) (lf 8633850931400998748188) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 1026943867054456896) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 8560036922513145774088) (lf 14698602707) (lf 14698602707)) (lf 2007221))) (node (node (node (lf 1409392645) (lf 3277083) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 12685107357) (lf 1080992561483350122) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 6494001599448057430048) (lf 14832853205) (lf 14832853205))) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 31339370061833) (lf 8264961099116549947444) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 1103503964563554326) (lf 1630279) (lf 1630279)) (lf 13134550210374361710628)) (node (node (lf 10256632915856606773254) (lf 3375481) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228243499) (lf 1053942376416755766) (lf 4228243499) (lf 4228243499)) (node (lf 13758980237) (lf 1103509464403476536) (lf 13758980237) (lf 13758980237)) (lf 1062978719843958954)) (node (node (lf 1279039888305635348) (lf 1008892084880932892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9002857885867424759956) (lf 8486466156383682871372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 6789068428839538032652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8120901689))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894308389) (lf 1053962166686400552) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 1103503963624030216) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 7231952429390097743908) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 10805715085) (lf 3539285) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 918833288083767348) (lf 129204361732267) (lf 129204361732267)) (node (lf 13356277897) (lf 1103483074513403936) (lf 13356277897) (lf 13356277897)) (lf 57731273252903)) (node (node (lf 12416376981) (lf 126452897726504) (lf 12416376981) (lf 12416376981)) (node (lf 62125695672361) (lf 1035930176930496570) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695943) (lf 134703731294282) (lf 1695943) (lf 1695943)) (lf 110620845065368920025317422)) (node (node (lf 121506572181645) (lf 963856090218020892) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107859607) (lf 981901275053113428) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 6051252709085342334988) (lf 118211661586583) (lf 118211661586583)) (lf 991345))) (node (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 1026919682631049348) (lf 810742498980167724) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13624713411) (lf 1103500665357533196) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 8191183122324250886182) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 12013707411) (lf 3375461) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 1080962874669400116) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143113) (lf 1103503965503078436) (lf 15638143113) (lf 15638143113)) (lf 1108012517094375590)) (node (node (lf 14564139169) (lf 116557293224020) (lf 14564139169) (lf 14564139169)) (node (lf 3691421747) (lf 1035944469373550656) (lf 3691421747) (lf 3691421747)) (node (lf 16174915729) (lf 8559955857719852957704) (lf 16174915729) (lf 16174915729)) (lf 811059)) (node (node (lf 6375596055) (lf 1080958476085461032) (lf 6375596055) (lf 6375596055)) (node (lf 1515577) (lf 8412724221582542372950) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977364) (lf 7453277316283856453644) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225552) (lf 1080966172666970152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105016045559979) (lf 8855464099248444571744) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 6789149499130388987926) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 918828892453707908) (lf 3408193) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339370061863) (lf 8265105209906579554348) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840311491) (lf 1103466581167652886) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 891813888671662136) (lf 15504007363) (lf 15504007363))) (node (node (lf 10537312389) (lf 3285391) (lf 10537312389) (lf 10537312389)) (node (lf 6936768500368374268044) (lf 8855401025763917086774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173398221003) (lf 134701583810602) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16175145189)) (node (node (lf 120409073901723) (lf 8633886960198017777692) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 123153356161088) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 8560081958509419560968) (lf 14698569875) (lf 14698569875)) (lf 8121147447))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 963886874261880872) (lf 15235063971) (lf 15235063971)) (node (lf 851282596235411612) (lf 1103466580228128776) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101305037) (lf 6494001601647080685604) (lf 15101305037) (lf 15101305037))) (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582308) (lf 837768491032854580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12027736550504384708614) (lf 1103472078994309146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 130307766132901)) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 1026922976333267002) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 1103490773510832196) (lf 14832738445) (lf 14832738445)) (lf 15906726093)) (node (node (lf 88521223397525) (lf 1080949679992602652) (lf 88521223397525) (lf 88521223397525)) (node (lf 1499191) (lf 8412724216084984234060) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 7453151215494289850380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007261))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 1080987063388209192) (lf 99517413499043) (lf 99517413499043)) (node (lf 860289795624386718) (lf 1103464381473275916) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321431) (lf 8560262117887677497380) (lf 15101321431) (lf 15101321431))) (node (node (lf 11879456905) (lf 3342681) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 8265105214304626065460) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638143175) (lf 1103500666699710496) (lf 15638143175) (lf 15638143175)) (lf 128108608643271)) (node (node (lf 14563942551) (lf 116557292929088) (lf 14563942551) (lf 14563942551)) (node (lf 62125695639569) (lf 963882476215304256) (lf 62125695639569) (lf 62125695639569)) (node (lf 14966972615) (lf 1103509466953613406) (lf 14966972615) (lf 14966972615)) (lf 1974385)) (node (node (lf 8117414157133615939724) (lf 8855446047466539712540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015642841239) (lf 1008922872817385556) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 6493992581253686394892) (lf 135804116066455) (lf 135804116066455)) (lf 925761))) (node (node (node (lf 614411) (lf 3473717) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 837764092986343468) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 1103464382010146836) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 7453376409769309945894) (lf 15101321433) (lf 15101321433))) (node (node (lf 14161207443) (lf 3506533) (lf 14161207443) (lf 14161207443)) (node (lf 1351104630041640972) (lf 918834384642506806) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829040083011) (lf 1103478676869480486) (lf 58829040083011) (lf 58829040083011)) (lf 57731273498665)) (node (node (lf 972878685320429716) (lf 1080987063388209159) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3691405331) (lf 981902372551442496) (lf 3691405331) (lf 3691405331)) (node (lf 16175079569) (lf 6125039683181291503624) (lf 16175079569) (lf 16175079569)) (lf 2007267)) (node (node (lf 12819112095) (lf 918833285130780712) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558569) (lf 8486529212276024311894) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 7969903243938975268876) (lf 123709622509781) (lf 123709622509781)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p40341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62a80cc6a30055405e39f87c8a02b21fc437c92710dd076e2a0868683b3076c3e381d8a0270cc4069846506c13ec60f8805d078e3ec2772c6831dc94046416889b089d134603384d090cf3de444b483790ce20da44dc8f31135230644e88c09063250c418500f80f2033417c8039011104de0758136a01b009c25a500b840e3d9a804c0f50055401e0fe80c4a00b00a425a5003847209c2800c5e70da6171c5278bff0e16301a7ffc4cf0bcd205e339821e8163205c0584ffd81ce3fee2ab80c49ecf039c414c55901891fce3f9808c9047247c411481580b202c402c8815126a20a47b34ff988ca086a7fbc8ab0ff53fd641988ac9fe724ac4824fd988e63f627f8c0591fe101ce02c80729fe31fec0394f759eea02c27a3c3351e8d3fbe45688b9928a22e2408c341018901be02c80b11022250c3fd806f000a251a7f6c36901893dde0588f77027122be0588811102a250c49a87fb115e01b400384ba9fd703647f4c065068603127f3c3c710ad3f9605c83709fc71aa41384fe1805e02327efc15d07d93f7606d83289037206c0584fdb828e0fba7ecc7250a113f5e221821a8fd701643f54f49902202c25a6c4150e4a18545a649479e920a0a495c94712561dea7eac76b06e13f4e02c829b006601aa7e8c7ff10e93f3e7a180729f9b033c150832f10ad3f2e02c803500d93f2623283649f0302d405f875b1eb31d7c1b8485780b23e0447988570502003c0028f589f030164401882d1f013dd67ba82849133247c44c4fc78ed60dba7e2cf7910693d8600a80b11ec21f9a453c935114d3f0e11d8324916b227445a4fc19e6a3e723f9c7f301613efe026830b1f7b08ec1364813902602c27ddc49b1da13ee67cb821a9f6f08e47b54fb580b20324044806d1f671ffc4054fb181de04da166c41505993ebe2c4864d0c31249603289249f5b01f4166487b928e21ea446c9471119219e48f8864901f219c479880e9f570364189836a9f5326f43ed89ea812f036418980969f4f0d0c1464fa590fe2176493885c924b0d0c49248e3928e238a7d1cf7910c5206640c80b0919f251c4674fa186f20e727cfc37908353e761bc839a903f207c4a287fc9f270de47c94861859e02c47b0886090bf250c42f4f9b841a03127ccc2370db20a1a429c93510a53e5e42287ff926a1ffa7cac05b01623ddc09f4f9387363cac20d488b9292222a43dc87b073520264a2880890e721cc1b14f918d6a3d3e3bd8f4f11ed025e02680969f0b01f402e82371f0a0b3c4288f8f928a21827bacf7510a53dc602e8f84909f02c404587f39022250c40347f1916a02c43f9881a8fcb213c42b87e50fe21fec4598f709f1b205405847eb8162204440a87e50fd61fec4578f719ee201ba7c5c0b1097a20547c4c935115d3e1e42b88f311653e1611b82829f0711cc2e584c28fdf016c3f74f8180d6000c09b4f7f80b604da7bec55501893dee7bb80b08fdf1fbc0584f79926a20a27bbc8291eeb24d440a47ef8fde205a7b9c4dd0dd921de3f888769ee3001c25e4825928620927b7c05b0066033c7b6c06b1e8702c47a187fa9ed70d2c03283d305193da648f8836905722ac42047ef8fde20ac09b4f67851a0efc09b4f559eaa213a7b2c1ef026d3d8e4a1884e9067251441948ab928622aa7b0c94510253d7e420821c9ebb02d41b54f5b9056247c42a4f59826e01ac7abc8251eab250c3fd4f5390863d464a2881e9e9f25244944f4d873200f412d4f4b8fe2215a487c947121d3d2642b80b10fe2206213bc34905d509be137801b04ed3d1e11b82809e8b03ec0d54873816221cc7a1c94310213d0602580969e7f01941a5892584720a323fac7f512493cf600e802904d922263ca84a30c8616da3fbc7f711113cae795888a9e77090c12287909e73052c1f84f37831206da79ac9391e67251c43d4f318f2e0e041db4f2f9dd600aa442c94911093cb63ca858f0c06191409185b89e57252443c4f298b0e16aa496c37704fe0f22470c92d0ef5234649d88d08ff31fe447086169e4f186420d8f2591d223d44484f23919a3c864a488e09e3f038c1b54f1d8afe031278dc6191e331dec472893b12593c5e215842d071e0ba278ac83b10fb24ec43e4f138b121862788c025004e1a9a787c34905cd3c361a382e89e1716142d4423d847a08ec2174f09885610bc783c23b1e0b0d241744f0384760c241734f018bb6174c08245e988fa17a277fc55b08fa148a77ecefd0df61c1c5e44efd979a1bf45e34efb86c6213c4a188729df310d42174ef78f52179a77ac55f0416176c338489592862252779c8b11de3247c41546e38dbe1b8c3c84eef88660e0c1da4eed817a00aa775c23d047e1e42774c55d0a453b9e07c85a09dcb1564771c2010ce13b863d48bfc91db250c4764edf952a10d45a24edd817e08ba76dc0e306e13b6608a825f005517a62ad851a8bc717a43c385e28d0f1a1c3e44ed78cf61f2276ac4770a623b4e2aa851a9da309ac131802a9d9f191c21e87c89d9b191c3e44ecb84820b9a764c93911f3251c47c4ec78c7e1f22762c5010c393b0e07c810303b93b062b3857b01893afe08181a49d7b1e2c3c386ec9d773aec5ee85f117f53aee2f985f517a53ae62c9859500553ade1bd844308313ad6120834705293ace32685890c2d2856200840b14293ac613f83ff057d) (q (ReplayFast.packedGroup 6 0x44c634b8730a25f18e4288862aa25b18ec894512b921a230a894c19b0c59449e34d8699005544962c8862aa2471e1c3154fed86ce3fb2890c4350f9108ae3be87cc844708ac11180c4a23f04bc1dd511d824616e288dc7870f99446608681ba884310843e451178cb61f3288ac2dd0e65444e16e8428a223231c473510f86f21072886c23b05d1442e3e5842a930b085c0dc4967930a1f6c4b351098ab23c72883c6910e5544162c3861ca2071ea43ea510180ba22cc7c48f4b1f1a002c14150ff80fe153447a50fd803209b287dc6390c613fce7f986daa1f3013c04c50f7882a113a87ac3b100a209ca841c0e5210543ce23990f1897a43be7fb806aa1db157c0fd85d321a2189c1158670a1d708040728828a1d3016c2e589311de604fa873c03700b6032c8728137104a201a872c1b50111438e3cb879304e5438601a80d1057601aa86fc69d0e61112619884651032226c22450dd8c82078a86dc035097a43667fb806ca1af0d147ea50d580860262869c20301f6068a2a2c74d0a8943463138ebea19f1ea43e750678112419c10e50cd83ea0f1c7bf45cf82a2173c0c250cb81ea07ec0df81a2901f0cd411b880ea0bf1cf482f50c98346069c081862aa18f1fec0354f81866a08dc20a83c71f0140663529018a18b1a9c3c850c385363d1a860c6450f9142fe3d587cc8903120423f8790a17b3d5414150bb878e3ec47ad8280a0d341a47a350b991e2194a85bc03300e140b614d807086330c6481650b591c2239430b50b389e605fa7d1cfa305a53e067c082d2a163161c30b5029a05220d2857c64d043942b62318fb8924f00bc4934fd384663f4c7aa8280a1570e041da50a981da41927eac0e71fa9429e2af84d0a14b018c10480c4a1470d141b550a18f52197c3e8509f80da42767d9808aa1371cfc39b50998d2e1b1284bc209068a42561ea845ea1271cec39a509189ee05fa847c6730ce1401e0319006a11b1da43e4508b81924226017806ca10f0ce47c650858c26063a841c683045d420619b82cd2052218a83fc03300d941f6106845ea0f7105419b883110be41e400782d2a0f310540f8818aa0ef0d141068f66a0eb18042c78888a0e711bc25d507186e241be2b480c4a0db1d143e4506b81e60542834cf5500e1419e4048842a0cb00f41cc810ea0c7004c25e5061802612ea82fc6970e6d4176410880aa0b73e5c10e50599062063282bc02f0192203a82ac3790831414e2c29034a0a304e47ad8286a09f04e47788014a09b07543e4504b81b6075c29f8098a0933bac1384f939f26043a77dc32f0daa1d8c77d8282a08f172c09f4f5f91ea3d7a822c8930ef5410e358825ca083169c088503f82723f140c6503d877e117a81dc47509a140e62e086cf09a140de32187c8a06b1fb443c4f819f02218a819c46f097940c604c81db045d40be2ab84d0a05b150404d43238f521f3218fc3230f8a0c7a815c84520531ffc03650278822117a812c7ff00e5408e3fb877aa043036c29e809aa03f1d04192480f8112203c1674ffd9de23f86400806c9fb307440e987c888f711ec23c879086370c7418d4fcd80d63f267ab8f649f6b1ea47ccc65f0f993e1644288789f070344196803305e608d416788630ffe01aa7c0c8531e8d3dd67a5880300e50fce7a388551de23d921f5c3eb0f120fca7b7cf870979205603288149e93154c7c047f380f21fca4a3c05d128d3b6602e8f748fcb017c3f2494983d23dba4a2c1251db10b3603e82cc92870cc47e4493b80fe3f6249ac5530ca924ce02f8f989263152c7c1492780f23ed209bc1e9026d248e0338ffc924307a47e6491f80f23f8248cc3351f0901ae02c806a80e30164038406d80b201b20c5c07b03150a0602e8280811b01e404642cf80fa0b3a0c6c07b0319063e03d818e897f017c25f44bd80be12f2044c0790111141e03f85068977017c25d44c380be130a260c05f09810a1e02e828685070174141428580ba0a1209fc05b027d04e602d81388277016c09d413d80b604f2282c07f0a09022e03c808a85a701f4169450980fe1422168c07d05a1238649d88e091f724ec47d47e9926a1fa246dc93511b5212e49a884a904324d441048f592863d223f1c9430fc522de4a189189143250c45b48939142224a441c8a1110521c64508870907f228441f48e991ea23a246ac8f511a9232647a88c8907b23d441e4913924e244a483c927120d231e49388c691fb249c47e47ed92921fb2486c9491219240e4a48902913b2274491490b913a242a46fc89d11bd22a644e88a891e723cc490490991e62422478c91f11e1237648f88dc908f247c42347e7928a1f9a452c945114921264a288488ef724cc3bd492f92621dea494c92f0ef51fb6494877a802b1fb400a47e98fd200523f3c7e700291f8e3f180149f73033c02c8fb8a03b10540f8833708913d1e02e8f469ecb03bc02d8f64a037079c80d4fa780ca3e9a363c7930d8d0ee63cb83b887771e5c1dd428d80ca0a3214ac06505290a460328290851f0194147429380ca0a4a2dcc7950b71054603181508d8b1e4c36246cd8f261b32364c7930d911b2e3c986ca8b7f1e542df45bb8f2a16ea2dbc7950b6d16f63ca85bc876f1e5c1db43bd8f2e0ef21dac79707693bbe3cb8eee9d6b019475a431b86361f227dccfb900d5406e03d80ed035e) (ReplayFast.packedGroup 6 0x19fc963c6130ce14b1631481a49e07107c78152c384da1b2a960c3bf22e14afe77984c292a7246c3ad494b92a6252c086894ea57b16843c84dd5836a06bc6ea52bb8d12060295cc1f7256f172c09c52b585f20222959c1f50de94a5e2d1811092c74a5c4b152b180ce005c01090e319e14abe01b81b302214ab6293808aa0bb00dc065905ca5570efc09e505ba0b601aa954c2f9011942e685c88b08fe70cf43f952a7858e3ada952d23d0f754a8e11b8946a54309641d1929fa3fe1aea7b8c3351ee13f4e14d8fd2a53b0044261529b8e8e1f2294cc29724bd499e3d59266a52f1f6c4c052958fda24da949c7a70ded4a464588f891de23e340048138a51f23cc3ad528d8d2a1b1a945c78b0f0a179a6cfcd9f1b2d3b363cb8ecca51343fc3fd526f9172214237ac33b1fcd1bc637a87850de141760da905c9af714443984d718f4e49ba6b7c4730a09359e3ec87e112dd35966b28d711ac606c46b74d659aca359c0d98d7a9acb06d40d78d64a0bb022c82e8110a50f1d1439d851ca30b461403650f180260014878528590fa0e6a941c7430d894a0601a806d24ff124c93ec8a50ff949ee34786b2a4f31d2c3e450db88de436a93bd0350735367614b829b1b3949d68a9916a9fa33f441b1527386ee095c347916b24e31e8c7a74d9f852e367a937c06700ca1bd2936c4330f913b3621d8ecca4d735fc1518d80a4d30aa415d8e369c3b18ec3e44d759c3a35d41548e14a4cf0194031845507120fd2932c2a105363932931c74b04ce45441da52618d2a1bca8eec7c123b9497e19789468fcb1f94141525d85de0ba41c4925b886a10aa92cc23324af0cf41415255897a02bc14152538dce46fa71ece3d054238ea928c53b249f11dc28d524d8f561f3a925c333019a3e32924c6270355491e79d828c917f141c3ab88f3117d491621b8ecca48718540c7521383f20cfc22751f583de03bc09f51998c5217a2434c335050d0d7e0fa813e86b701fc392823706be251c141891910b20d6c44e875686bf466416788691f1e2274409835f0ead46661ab835523ea1d5a302c60523323b028fcc5ff23f23ecc0a99212a483244c473523f921a21e291ec79d0fb21f5c3ed8b9d1f6a2e22355c87911061fb44a086ab0f7548ee03280c49e370dec0c48f1aa4731e9c3e652378b1e1ec43c8502fa05e13e23b9c6910d651dc63b8877323d545ce2069172a46b07fc8c8521b8d2a486a919c8c911fd453643e88fb229a0e728abc69122ae1c9a918c387023a0eea917c7510d261c9a916c43d0e9a0254192522b893612ac015500d80324032914c25506a60c02913c60d229d4896027809ea447398473987251cf54886201921f84fe39e290ec6910d6a454e8a98900a17b42f4035521b8e361b1290cc7a70f9d485e22087cea42b23ec44752138b1e197c3d485e4a4231234907c92f241b23542d4520b91aa24ba904c7430f91481e2808eb2a40b09fc7164e118c121792704ce111c1206c46db52038c1616da900c6b523ff23f443f51fd86ee0e728fdc7ad1ffd47e631e85ff227547de2a6875b23eb23cc40c4dd39c1a06c46d74dc99b9237341e38dd2a3e71a4435a51f18a02185a8f7c691058e47b6280872aa3d716ac8f4c39d23cf220c46b51e58b123b128f1c61923c3192c3e851df8c9618628eed0e3064d476e47e86b2a3b309548b550f38a9243ca8ebc5270b59475644688869f67197c345491f805e01b47d9891e9bbb06cc6ee51d38b2e47463338632a39f0d1c120828ea39b3f2c8e5cf571efd4726071834306d5471e1a191bea38b013c04d4247848e09243c851c38f22092421751c180fa0cb440c51bf84720a3a8ded155087a02628ddc54908e6130c7f78508a373039c2c051b78a9a11cc36c84c2a36b1b6426051b381b20c1404d51b1840a109c0d1518381c6460a8d7c76b06d946b610080c4a3571cec39851a986820c0c8d3c23b05cd105e20b892aa34b46946cf82a51cd5469615c829f056e365a8ccc063233144a62cb9128a3471a4435c51a18fae2eba8cfc7df1835467686c84baa3371ce439f851aa333019c2f151978e4a141a8cac34508bd1d6645b8758a08300fc82051938e4a1d628c8c3490189463e77f85e90e7e1cca8c6c0d100d9462e2d385f6903f169c40f806ca313040421286670355461e07580ef1b55207e40f81108a83150404d87470b0146163f387fca30707fc0625181806201b27bbc05b1eed3f160f7818b1f8a04e28bfc055005545f634f917b8f5e1e42048c091064945e6196823505e60b3a8bbc5510da612f28bac20301f605427bdc1e91ef604f28b9c38108760eda8b8c205084e0d2422f516f884e3c3a1b9c0d901350db61b980b706d945b6308868a95db2bb48b68a0d0e122bba8b6c70d0e0e281a576caf714161c2c576516b8d1e1ad28b4c5850bde16aa7c8c68f1f21459e09083b6a2cb18f43e451638c7a16da8b0c5970c59457e07a81a2a2bb1e2c362515b8b2216da8acc73b0f91455e35988fb122144ae895852ca2ab036c04d515391060e6a8a8c78d0d95453e31b85910b7145363bb86b2a297233c47c86b30eea16a28a4c5910b79451e13383baa28b1c7c36251438f620fba8a0c4a7227f163c2dd513d894e16fa89dc58f0b7144e61c083b8895b12b436551379e563e8289ac7b102960fba899c2dd1df1))) (q (ReplayFast.packedGroup 6 0x30841bb83f9220e4f4e91f839c922b1f845d39107091a24549e8c8c90a514cde5b687e117854cae21a863527864cdc3c0932aa29b1f6c3ec93ad172e26dc5838b9916c6441c246810d07fa1bf48a68910a79f1b541e453cd88821f4a9e5c407081228c2776ceed2793009c9934eed8d2a1c6436386c504d211dc776851ca78f102451153c58d2a1c6436349ff881627fa9e1c63522414f062cf81a10c594efe12b916aa6bb04349ae53bd984217bc60153bb891a3c2a9dac7ad0dd94d8e23e855b0a39446e2f98bd88a1718ec0cd93628123446c28580bd276a10d422b84590aca02429dac4352639142e88d863922421e4c21a878308524c8c0cf850b08ae024429b93b4a63b4c743e853b98be227529dbcef9085208140d253b5802e0084139832681233fb404880c4a7671ea43c8538d8f5a1bda08dceb90b6e16e423b811b00554dee2aa8522a01316dc2dc8477201122263078888a237446c9bd938ca7633c9420e4bdd97ba1f743eb8bde97bb2f743ec8beca6f74dec21a87cd0efa3b1c9c9d33f26a12e765ce87df0fb61f846144b9da7261f643eb8b9ca7272ecc3ee8b9ea6f710d49c98435058613ec91c87cd0efa1e643d487ab1d8e4dec3ec87db160e2e045cd8b9906ee16143499364a6f74ebc9bd87e11826309459685870d260ddc9b2537b972a2eb45cf8b8b1622161c9bd53af97621f846135393a7264eb69d687d90fb62b229d6cae90fc22b4a9d5caf50fb62b3a9d4c34105dd4e9e00e8272a74b479c2d453a3880e0ff458453a18fb62eba9cfc571018902f601180bca73b1de41cd539b8442031205ec0bd0a454e662428522a72f11549c8539581ca077a9c9c22b1d8d4e463d587d4a71f235447f538d8fa60d2417780290a464e2e06092e2a713092411d86c6a70f166c01553858c0e17829c1c4a524354e0624486c4a6ff0fbc9bec20301f606929bdceb306ee1a4c78c537992723ccc467839d0ef216aa9abc7a326ad4dde0738370a6eb00ac1c893738b361e42791c587220a3c8c2d45371880a101c536536f8efa1f2288dd11b0c7210f49b6c22b0f914dae97c8182a6d3443c7958f9ca6cf1a4c822536591c22444395533d8aee464288dd33d0c72446c31653638c5a1e04890536187f247f29afc3fd23f94d7644191fc896312c49adc2690d954d664f6810d17d94d5e4708910a6ab07ec0625353894a1b2a9a8cbdf0fb62dca9a7c7db17353dee02d8f7aa69b0ff458644ed82fe13b40bd5345842e06da99fc7e10fb22df299ed33f0a164d1499e534989e24d229a5c241068e0bba9a4c4d90de14d1e26d86f70e414d1605b80b505de00940d15343881e05fa99ed33d0fa54d060fd822ea67f18e421a8427266d4cf61a491b1040a007c062533b8f261f2299cc5f50bde2b8a99bc7c90efa1f4295ac6fb24e9416e067905a917f153445f50678196419a2e7c20b0b9d1fc62a787f0a4d3034c95a51dd8f7a477271ed2691c79492e03c924aa4431c149105335819e08728c4c20d231143a60fb90e8a1ef0cdc87b50bb867642ea77dc2a31df54b5e071822ea55f1d0496b52a981da4aba01cc039255149961529264a2631f14898524383e6490a91bc795246d150606d8540a36b15448da5183868a460a7e2c0ef1f893f1e0738fc6a1cb00dc87242cd866e0b324a1c0d3128524ee2a4893a926b07e449a4933867224ca498c05f1261480e31e9202a62f18dc98b530784864c1a976c05525d94b1610392c4a2cf10ec8b353338df645aa8dec0db237944a631d9128a1070804841431981b60c6209bc05b026d4c2e1c1930aa65f1cf48985249840e4922781c3491e0545ce0909172a1a3081c868504b8096412a765c3471d954c7e3a3873b0e8a4c7c99780b9013a026c992801d0a414cbe3a3873b0e8a4c7c28f851d264a007404f531fa63e4cbc04d53318a3e14742c884770b794cbe00d801d05d2030c28e532d8f861f343e987872657109c31653298db21f92993c5550a394c963e287c303364c8e316878f085d4c8603d807d221d4c7e05b80b905d200a428e4fb98fc23ee298ec78908514c6e12c82fea633183c2db531783364ba298ac23905194c4e1c483eca62318042db530f88824932986c6090bc54c2e2198428a3b31bfc8ec530986860a4a42dc8f910b54676012801904e522be4578001001a4672983c3cf05214c1611c8290a6071e3437953018d2e1cf4363519ba3361cca97fc0d10fc94bf61c1843308554bee23784bea5f341ac0c250f181b60272809c2f320251f9687887e490d308dc43452f78f52165c33385e09c5701440994ddd891a468a6eacdd51bba38aa97ac63d0b714bce06f8370a5e32fa42468bc8a493040c92452ef84660cec14050d581aa4352976c3030d824bae11d8270a5d3164431652e78d4200aa786c2411e194256102842706924252972c6b109254b8e85f845ea4c710e493152e18e7e1a8c2878730a5bf0dac3a38370a537190421e929aa5bb034403550ad83d642b296dc6f10dda0fa43d68150a5b34b645b985f1173d4b662f785f316f94b5e16e8320a5ab0d0c147497980f603bc0f78f608fe301ec02f85c303e61fc4839497592f225d42f9897292f317d42f88978a4af1b6492b52d38c8e078a95ac1b525694b4632185bca59f070404c52cd8cbe48e2965c5870b514a661199298a593) (q (ReplayFast.packedGroup 6 0x4f0e9d690098aaa14740148023003a183480453858912041c2de537b87121144214536d8e8e024431b879522414d7e30785b8a65b17b42dc532b8c6e164402a80510b794b0e3a192c2a64b1f6c5bc53238fc22f7a98fc389086148361bb9276a2a71dcc90688fea297161c895c58517e926c63a189b093df096412b89ee9beb30843f08ba6812302446fa80bd8aaa02f43e9845708b215dc0624fa98fb21f6c2f88b809dc31f643ed8b969beb0244594c5550a3d07260e4832692bb231c4898ddd12ba14b2578c8f311652bae1fd839a95ab12348a54a8f85860c9a539c5550ae6147a4d8d2c326f526a605c80c306d526762038a2c88d31df43bf86ec812313ec04887470e861d142349239272e232c4d4899d133e27424d4d2391352267c58c8bb5153a2f948a98b7c933f1f6c5428b7516ee2c044c9c2590dfa0ddc1fe927488d302443a287430e8e1f0c27d9239119611a44c98fa91dc22f2c61793e3155d264e539899e88d302443a288cb272e1d0c2348a8f132626c44f289c51356270412c8ddd23fe279a4d8c7db136226e24c9c7471326232c4cc49938e8e1f6c4658992951f2ca4465d32d264911a604887c30fa611043a2939724724d8c3a1931f0e8e13ec23488cb151e2b54348825927c64f845b64ad5978a2b545d34a8f821a1f6c575869127c62bc2465c10d11962aac54b8a7d155a2a54348848d06ee4d843d183f910fe21e447e8913110a1dcc9e7872691971f6c9e18a8f0b2e1ea49c24469a4721d143a187470f8a1f0c99593f115ae2bbc5698af32256021c2468691058614b499188c51186232c0c388fb121a20fc0dc87730e4e11a436987691be94cae9f88a76a3d30b0c88345afa3d216ba829c5850fd9245648a88fe97531e1c3e84a8f821a2a545478a79150e4d7c3cf869306ee414a048c0910c72108253dc377206a4d824e7c3770f461fb2210c7d30f9a1e1c3be84210c5927361bb839a93871e3478449a5965a278c5544997886e066c99549958f62052c2f2495d85ee441a048c09124724e5c53d899712ba270c4ca89cf139a26944d989cb133a096434989e710fe23f435a86fd13a1270e048899712ba2ea44e1515384b2021c4f3852b10fd2ea69cb84fb17522dd45428b5d1602096404383770a5621fc1cd83fb14492ea69cb84fb0fb62f945da8a9d04b2021c295887f1632279e1bb83f9073514ae463852a93c70ddc1fc82590735270e048899712ba26a656187db15b9265e961932692bb024453d9397247225745d4936d1386265c4f389a913c626f424682590d1e0ddc1fc91530d714db627d939714f64db49f68691138a12349fa87cd0f321ea44d589d706ee161449453ed94f627929b6c7db1372264c4d8c9b127da268a5d4ca7b1653266c3ed89a094f718ec21b936c92bb48e404884fb12ba29ec5948b6915222e8c5d4848d04b2021c34793e58a5a48cc35c4b2989f64e5c770810d0fc230bc5e5848d155e021c9f2852d0c6a2314594887d26c13b8677087db269e2da4548863527c7123404393e49dc31f6c5d14a7b81222574086939726c613ec9f18ee114f62db424693f510fe234c2d785ad0bda1de42c292f7074209645434a7ba72e4d8c27d93f3091a4fd443f88d30b5e16b42f687790b0a4bdc1ce83a107f2096453d53f5918e14a29f9c691272e48e454b825927c32c4c99b8bc906ee0fe43d1839b10f21fb42c28fb517753b8627d8091272e25749f18ba709f648e49cb809112ba4f8c5e28aab15ab021c08693e1185a2cc477086930f460ddc8fe863515a94f8e08692390fb64f0c31a8aeb0d222bc424693e5010e2a3c53c86fd26be47fc3b94af196ce2bfc54186fd26be09649004aeb821a2c245468b6517420ddc3cf935f010e1a4c56ac87911021fb441e93e292bb48e427d895d14e72b545398aeb15e21234043868f0a5a231447d86b30dfa2bd24aed23909f64fc45778ad7091a29dc043852d118a23ec3b986f90fa61db422b84590aaa039c4ae80c4a7e31f6c5608acb14e22b34043848d0dfa14b49198772a7df013404f53ed84b20ddc9f5c3fd22a637729f4c37707fa0e6a9f3c27f010e379a9f2c10d0a5a231446588d1107e16b49f1d1190b06061c31653e196620fe45d353df8be217d45fb52c38052007496153dd81ce0daa995c62d0f021f22895ca7715de2b5c043848d2256441a961c48508ee4b0a7c2c71f0d8d142e0268098812310d4048933f26564d42048c4350122142c995934e8a1710d4285931d272e110499593ad1f0a4f6e9eb93d38fb21f6c4db4f85a47204349e18ee116222eb41bb87a3146a09fc1fd83c91f0a47f2770c10d0fc2309459686930f460ddc1fc91fd10f21fb42c28ee10f994f0e08687d90fb62c1c5cc83770f3e4d7c34988790fda16141918b80a75f095c51a4eed91fe240444188d51dda0e829a6c40726994cae31a936c9ddb1de42d6491591aa16ba048c09126564e4a048c9150f264f0c9a789150f264f0c04882d91dda142c27d82c3275a4e5c9d793d7021a4f6c3f08c25165a1a4c1bb83f927a61caa9edcbad16221a4c395891110fa47f49ecc3fb14694ebe3ec87db173226dc5838693021a4d7c91f872a922b0b0c048850b09f648e49cb932b122a4d3e9d7914d8fb24d3a48ad3ad229a4cdc48a810d27af27849eac7e11381245648a8b9f165a) (ReplayFast.packedGroup 6 0x2eb4a5ec6ff146952ee91c90770ed914a63ec8528a87f50fc47b54b98fc22a52a58c66d0f9914a61c18797225210dc9a78b9d0fc24fb4a57858716da3c8c280848d0cea14a430b516787ee459a96cc37707fa1fb490786ab126e0e6c35887ba94bb1bf43858a5ca4ef0ddc1fe927696374b64a58934f26a24eb43489441285a52e43ed8b1b15162e0458382590b0a4832a5ccbfd0b0a52de5969499134952c696c933f269e1f643f093ad0d222e2c54a858504b2510458883770f4a1deca35c88327b20e6aa23c7a5241d4b6621b8797070651aca58934f173a52bca3a935125b21f6c554812114c20eec12a8f091bba061c47b8f21288d4b665cd8b8125b25252a5ac939291f23e446791f3291e16aaa59c081245152c6a3583830f2e10dc5ce933f0fb21f84a578b9517162ec45b692d91e4552be3a29244a95b479c2d6545da8ba21e2a55c7a506ee24baa54c5850d22483aa53c501292152969c78ddca947235496554a1a3fe468aa4fd38f234514a68888528a9231e942c494908ff31fe447b549d816223c4327549b899e1bc29e1c38927864c4aa4cc7a5292f0ddc81a5495971a3c8c5b1549386ee1e9447054919e323acaa47c107049a0eea8e1d1c31e0952364388900a917279c8ff91f290b7096490e42c190b60b02a44c6930f461d4436dc27f0db5521e2519408a90b19b426585e2a73f157433845618ac24e7aa41d2410e4d520601485a0a8ff16b49c78772a82f505ca24547d8a0214a28f4c25913993c8e280848d25963c8c4698187122647a421754779e0a10bc0129476a8f73c8447b547989021342a3bc0290b42091aa36c48d25964e3c35d49c3891a454a463c8c728da2e744b189c2a8eb4cdca39c7db16c547ae1bb858723d5502e014940aa8e31e84a37c585241d51b64638d6713862e72a35c4370706066ca34cf0928cf04841dd546591ca510aa31c6710fa5508e3d386ec9f771664263848693871c7c21b8383286e508c3a189c3228a3eec36354618aba147a7ddc1971f75517e7a888aca8bb3c8430c543f9e42510aa1bc12b04d60eeaa0bc8e511a24b2a575c37704a62baaa09d22b0d89500e25586c8918f231c5ce863b086e4822942c55d0a39231e46393aca28b1d0c8a248c7918e4fb43ec89b18fb62e32463d4011362510494287e1282610dc99f8b9d266e4d3c6b38b110b0e1c7c4e1850106ee061c76288e7118e500c2448528a8071d0c98c945d0f462eb2942d441165a0ddc5548981282610dc5ce94171386061c942944693871c7c3a1943f13860e3c1c8922a9363500c3db87b30fb24d3ca2094010fb62e745b1871f13623a8e280840f1d45500e9a794412802517c2c387db0fb210dc5ce8b0728062d8c3a1871f06ee1e7c280945d091250daa2fc7db0fb2504c5b9545d93861b140c3868d28b73c6476254598296503aa2bc23b2829515634a86c8a8a7133c9da53c58e864f12a28c7890f9d513e32587cca89b1d0c366528594c223941299284a86f10dc9658f2311a6235c46a8187118e220c49f94370a5a0e741cd87bb0102041c12686f903c21f0c363544b8c96185aa24c5870c31511e5e1943518263b14613544583ba078406b809aa887161c762544188aa4932a1fd4371e121b1a8bdc7930d2a45eaa11c69b0d32508a894c6672251127e24f86caa87b101c5804b0b8f3e1e6c58549fb93f6100420189fc93f727ec2058ab2956f2b242008ab6a8772c641fd8a48a8730ddc3cf83c8a86f1e3434d8f04a86b304c2c38bdea86716b45ef5419941e4f66a0c83f927b1283e203840907fa283aa18c40708122892a17c407080a298255acadd1586100455a542da806505aa05c0250b42502aa15d41f08513b0e76185a0a85307fc0ee5427a83e10aaa12c58f2765508e21b941f0056065c7825421817219c2a0fc38f072200aaa0ec33b1fa5506e22087d0a833285c2028b10a82f2cb41fc8b9ea82b0d041745413886e1914a08d20917392c6e3ce879f1635503e1c484550f564f0c1fa4f53818619c2088c1111ea60872904c7932411503623b851ca8171e4c1c7869b0f21502632281230c1e16faa03c253073550160c38ec493871b144e186cca8070ff42038b06a7071d249c154018f261d2492253ff9dd609b29fec38908aa10aa804c38908aa10a2539c4770a4102f68048a73017940260488637017a16443168573201102f605e934ea7f71d1c89053f9a3fe45aa9b8d371176110861a1876c817b108405e8b28a7ef2a945ca89e3164926964d28b9ea7e728d49f8c7e114c14fb660993e38fc22e5205ec42101794f863d786a10f214f0e78684289407102c5014f05885e3c1421553858c8a048c2de536d84ae21f447d83a1270a1ae2764cec90f7522263f089e0884322243a180910c6e108298cc7430d2a1c6436248898122222431b87450841222604893170b2218dc316888920124f5c04885910c6e18b49f0869126da22249e184fb27c62db498c8a94a7c702442c886370c5a40249f0869126da22249e184fb0fc22aa45e1931984b2021c9f2848926314f8604885910c6e18b444493e10ae637d29f0d0091be94f0e9e185732759264e3d68790911302444c985911111264e04885910c6e18b4804936d27c21f6c77087d924724e5c5458b9913262c1a9f0c0910b2218dc31693c3279f1f6c3ec85731591)))) (q (q (ReplayFast.packedGroup 6 0x1e742c4927716021eac49fd3970aea4422302c7db0a521e5ca579173118e18147d98b9116d22c34246879f2596235449f91670f761c2c5184fb38a5210dc3cb94af22e6231c88385871e462bfc3cf8fb30f2e52bc3858a22a20f52bc5b0848d1452454c7da8bf494531c2c51446058f2e52bc5b88b7916ba2c043cf91670c0a24e43dd870b14491816280843711c6243c88382c30c0a10bc5b7818723c9468646391a104464b343ed923d15a22dec5c98baf152609642c3869124ee510458752cd8fae088a8d0c223118e1f6c96691a0a6671f6c3eb8a92a59b1f5c3ed923d13c610dc5c985871f323ece8b394b50f753e663858a3297eb161c2c28b7e93c71f5c3ed8b7a8447088c7d98783295e0e241c1878906ea1e3c294940f1f324b344f18fb517e9278e5578bcb18322cdc5d8848d13c52fd63488bf50b0e4ccc5518a97288e29f2999c5870d220964999848d16262db4a358bbaa59b2b5c57a8abd15ca12343488587241e1e943d18ae3259a2bca7ccc52915ba3e64a3a4fb384461e0c29486410cbf10dc98b865e8c0f190430382291f6551de61b93c38fbe2ec25facbf50b0a4f0aa3acbd5153a2fac58c8b7d17ae1624a3a5447891a511a4f1c9e323ce4b2aa34c5290f1e503e32d912ca74b2db43ef8bcc8cbf1d3c3e442238cbe088a999d49f2595197e29486058cbe064c4cb8604a4532b4c4bbc7df15ed25c6a468300844710dc11187ab262e4ccc465897112ee2f5454e8beb16fa51d458c4971a62e4ccc46587a7086e25c4a4a9229155e2f2c619848d0b52234c47e91d914d948a63d38529086e3c8c5b68a97179208a409090dd147a02048ec948d245125c646587a7153a2fac5da8add17d225c40c38ec511ca23ec8ec8a48a6671e9c4638c1917ae2fd45de8c170b0a270c37f8a58a3bf3d3c9994193886e11640c9842a92e310dca344223886e4c5ca4588cb044625c4a20897792ee2abc5d88bcb166e12349d289e292ef1a447918b6d152e2eeca358b1292e314a421b8bd5153a25dc5f58b7d27ee1a442ba946b1632503c9cb81472211088e98b948b1196231c29484370c82088ca4a87970f9251dc3a78187032615d44b8848d0b521f348ef88cc92e325c4a4bd1090f99525656b8f232755088ea4588cb118e14a421b8a9d12ee2fac5be8bb515ba15d43cb9477030e3b143e688e70cc621bc111812121ba52cc524548b918e30645eb8aa517ea2ef43488585091a16a446988fd0d72095452c51df9e42477aa3ac69128d71e94a4b89e2a7ef2df43ef8beca7872c94a4c93f6a62f15b4294499788ae1f4a4aec6630f99232e2c3858917a915d622b87ce8ac715d42b180c4918f14a4320865b1196265a294c529118e25747708c20a41b4904762495d8fb2257289dc5f317a125764ae85298a524d3a829d4a1073514a69e187db20a644ec2948691262e4832829d05307064eb29e1d3172276414c1c18ae928d614a289dd13b0a514c5e9a787d90a523cb4294869120a60e243c183750fc22e745c58b11295e4cdc89d94a727d944ee829878f0c8a10dc98b819b0c6219a409186450b7a078429d9330a0a74d3c294913b2786414c34894750fb6483654582591e5a1f6c5c694411702162490654758a5244ec9e1905328d73cb4609869117fa51042c494b6a8b31eb43c892e78d3e4b9a96cc79f25b150ce46685aaa80b4f8401553c3a69e14a49e19405275a1ecc2f686910c8a1e543ed9053086e04bc1dd914f0b7209342c186b511ee3c8421b8f09030e2e745c694af1d8a51d2a02c6910a524f0c9d69053086e04bc1dd824d076e0fdc3ed9441160e28ac3cf870b1d921ad224ec49d0b794f0e8298ae920a610dc294812f07763c240cd8c13030e09343ca8c271e5a2ff42c493c311ee3c847628b9d295e2f0a9e1cb1b2345414e3ec9052a3871de430c4a998be617d454c50538a523cb4a20905323864d3c9d685290f2a1a445ce87e1295e2e2c588933706ee529a9a8c4550f564f0a8e1c52927da44ee0cd843708561e542c893170f96470a829c5290fb2414a894c6012275414e9a78437025e0eec784819b0326061c12683b70f2e1a445ce87e127da52bc5b68501146a414c35a88f71e423ebc30d8b8b0c960c8a829c6f90dfe2eb491c92191f6e1bc4267855f0ce12c6e2449408934b1c74a4d4981a0a623da294c529118e3b84294895d918e37d2294c95d0a524d4429489a51302257458d9129086e4d3c3ed93ad0d222e3412c858728b24836583942d0f3e48329a8c7db151526964c0895d163644a429483830f2e10dc9a78b9d0fb61a44a578b8d28ea52542c3848d0f6651fc359810711ee0eec79094051e112606294935092bb2c6c3d487cf0a52309c3488bdf163644a4a1a8aa9130211545cf8b2d12ba2ba412c89a506ee522c43f88790fda1be447e87a31bba2e746128bc30e8a52ea4aec529184e1a445ef8b1b2252304c55484370f2e2e74a5794750a021234a198187220a239447388fb12b950ce1c19435184e10bc78482c307761cac083891111a250ca294c7d9163614a486746758fba306a294d4b9163644a499f85290fba4fb43f0845515a62ec45888bb304b20ddc33a91f328d6240233ac96f0b0e52fc33a94c316da14043fc8ddca987115c22c8560a97f52fc5b694c1891a37749c792caa97f1be44b787452976) (q (ReplayFast.packedGroup 6 0x3447e8806a84eb01548028274aad7015413a5569a93200ac08a83b6aacf10cc1dd55658e865402ab1c1290c1e16eaab0c78b0c5a18c42429284aabf1ea43e686672abb157428d517d8f2e45f2477c64f031a20cc477555b8d3a1bbaaacc5550e613e6e2bb8f9aaaaf146431555558b36179a4c2c37b130a110c41c888b08354a7e333929e9e4b3c9430c55538c2a38b274ec6d90daa3a7297fc32f25fd178687585570bc1554617182d50a51553e0fd80e51ef955360fd81a2aa97070c0d2554980b23db2aa3cf3b0521551613694cf1e1d40a601880ed035e033c814818ca60f4c1c268947900520f64148554383ee1714a6455418a9e41caa9fc0e100c20834414553d88fa3bfc8c7869d09a154ee1a380c4aa73152423984baa13f149c84f424985d60b9c1248730aa6f19dc0f69334aa6b03ec962481f8062207a823c1f7208d54ce23785a7092154c606d85550a6e026400e851aaa5f1a5c39952e98c6e4ba2a96d5291f4154ae8fe9529a3ce45a2a93c44123c1549612b9052a56b095c95a5523894e1d2c90d5521819e04dc0188ffcaa3f1a74791512d8bda44744ba510b8f121e1c0cd912d086e442aa8ec55104663dba88ec6452239546e0c48faea6bf1914091935eaa33183c8a755178c1e39d2a8ac4a72289544e1bc87ec89d713ac2de551186ea1fb2a87c37b08860f22889c4352225543630f8730aa17129c90d550984e609c4a83c439070210341db5269806e49a287bc1f121ed50be39d87328a8b02542a24d67887650ba53cc63b14f1258e6b38962a86f10eca1b44b18e9a12c2256c74909594abe21a92ae8073033401c50e58196439232bc6350cad479631d91e4a9e31d2ca7854cf8866533a8adc63722b547e631e91f8a063036c8184f49867e3d228fbc07f23ed11260f58448a523016c9484f6f8db23dbc92b550583d25322a81d4e10a515406a5d9218a9ff04347d054fd88721f2278acf371e2a3e82a7dc60d25e93b2e3998ecb0ded53e60a183f0a9ef1e1c3c4810481ab035404d54f58d3212843624ab7a85a2ada586cb0d156953ce2c385aca9e31a6c13086c6a7134e24177533b887a1d0c323933aa9df1a6c7c254ed8056065ca1354eb8b32121aa74c1230452183434581d9249216e2a73cad7080a28f29e3d3c7158145f61c0917ca9cb0b1c17d46578cae4582a71c22921b9538621b8e58a9bf12842c985bca6e71eb49b954dd841a10aa7c2c7431f0947960cc91e4a9b74b0c28e54d986821ccaa6bc2c70831535602a86c49ebb02fc7ae54d3a5962e32a68c23b05d9533e1c183b6a99b08140d550fd804a43f2a65c47700552f6e520827f17b5532607581388437033c10d54c78e4a0b3aa62c4830a35530e09194c18c1a16fa4afc78f0f1a257aa5fc57322a9450e0a5943d228652de1a5828ea96b07040e18184a9670fd420754a7a50a18c2895c8cb22562f5a0cac1950c5949963d794950f2122fe39288be9b37366c6c492651c81528e571937194a610145c54af5a6e22bd2501ca03158a50c62048a26940350c4561840b14010afe12982bea943094c7ce549f8d8e1e3434c869b0776526e08c802aa9330e141c3802aa92b0e2ca4a5021809e4082a46c20b03054a7e2cb929e9b3752346cd5495871a00aa1adc33d06b5280e2038a02a4ef48c41dd83850055281693b8a0497df16a4965858517dd523615682971b25522e0ca822103b951d66d08e95054239e20c8c19103b151a60f181e1044206aaa23c14702f94e6e9cd8b7ca87b1ec479c542f82420ef29f5c78f07d94f665a78eb71649366e73292651b354e861978fd287270e4c3c848af80be22ba9cdca49080a2b728d2d1a5057a0ae41538d90a69b03dc07c8790a64b1d043e452cd844e4e6a8a9d1531cca0aa46cd45458c8e15126d3cda7124e380a94fc63b0c552be61bc837715f149dea178b9f081228aa502cae9140a102c564526794c209fc61251e58b3e18b28d0ca6f22cf10145d9515385460aec6c94e5d93f6397288ac6971e471d0488a4f1d8e8210f472c4e5da7b22af456983ff1419396632087c8941f023c19249fb941e27ea5b4c7d71d752d8600b802300c2019c25a84f8961b50f41fe8ab48a6b14d43e44b05a2ea05f2548d29f07352a263eb93a0933f0b0c4cf4a79833618c2514c7870b6d267e27d872a8cbf096412b89f88447088c2bc8528844714a432082230f2a197a4afc487283d24fe7248e5d0e4a3962463c56b1e391aae49c87ba8c0b161c2c28bf28447088c29486050f1e0e0c1c488c70fb62de4a0786aa918f18141c483830f060dd43c782230a521a4446387db12be52bca34893f133e161c8a98a7915fe0964a60499f95122c145b0825927d5257e3ed87d7161e2b44a0791530b0e2e4a49fcac715662b042c3879f2421231e348860507120e0c3c782230a521f5c3ed8b7b1586503c4cf895f08b24862302d1a10446231c302893f16d228a43ed86ab959e2e445488b0d04b24d341bb85870f3e0e6c44086ab294528a630287db127e231c5148a71151229e42c39152945324fc4638529086e28a42c38f23220e454c2b98afea2a71a4496c51078ae62b02514cac7160a28a41fe8fb386ee216a5b4c22316d24c9249fc1930a521eac933893e96d3088c8d088c70326181434887db12bf14a45618b71150a257c12c8fb516de) (ReplayFast.packedGroup 6 0xddc3cf887b079a09e49c68bda879758442f681072a0a05f409a818507ee16943be87950f2e588cb13814b2c4a2f7c56d9615162a1e7c1bb887b28360f2a43dc87b110d589e3ca8bcf2c4b136c67186771abd588eb0885ed020e54140be87950bb658865ea87d9179d5846b10879517aa15e4b0856218bda041ca82817d0296587e0c2961d8f2e103ab0dc0cf00d954162f681070f2e54141fb817f2c3658740a58e5cac3b1e543cb8a3f17aa102456c561b8b4e1694b0d55058b4a54142d3961b89ea13a46a2561789ea34da5e8c7930f2a1e5c51f8bd104ae2b62a82c5a52c2e169427a8d3702c232e4a82882f11be5802b0cc8ab11b1585e27a8ce2ac2b1e4c3ca879717b2290412b8adaac272bc42604ff79fee54e2b08c7d717a5583e3478f4f9e9e1acab06cb7d2c171f5c5bd560984660cbc14156079fee01c2b02c6730b01580e46e96018bee1f642fc453b8a7612d2affc53d21f157f626984db1a89272e3c989cb13c950ee34789ce965f07d4a644b0d8f2e2cba55acb0d28762ad2a87c7bf044a08343454d418f7a1dfc3998d171a0a350469f8d470e4a1b646194b2f95c61e545ea810d13ad178659989d50efa1e042f080c492eb17b43ca80c5165e25d44bd506fa59a0314103950e96671df43c0820103fa1792597c9d520dd2c9e3f08c24962f1e4c3ca8b17166a2cbc2fa8707164e15e45994c01965a2f863f08b1095e71f7c5d349cb8f261e544e585f513b527563be878100c6019c2f345a58f26169436889d514a629342fa8707149615e452849d58df21e4c3de89d5180625ec37f8709180e540460549d58f2617d4386870b17ee15e460046d18f2a27545ea45a597c2169457985f50df21e4c36895ad0af2297452d4af38b4a1e4c57995ad2bef15e49f955f58fc228d2579c6f90da116962f685a50df22f8437f870b0f261dfc3be8af32bea56b2579c1070f261df43ca87bd0f2e15a42be856f16c21b44579810d13d257dc06295fb8eda57e61a287ceabef1df43c08149044257e42f346d18efe1df4afa45a58bda2f842d286f90efe1df43c095f72bf6179c09a814b0dda1e4c3cb8aef16620ddc1fd86f90f7a56b46168fa504fe1e8c68383cd0da2408aafdc793099e56b43c985791be957e626e817cabef1c14afc8705099e57daafcc77d0df21dfc37695f78f261e54ac195338af256b25f0c6f90f261dfc3be87952bee57e45f2870517c254cc37655f98df21dfc3be87950dfe1c2cafa8be8abef1be43c9877f0efa1e545218a490dfa2914afac4cf0dd954ce3c98795099e2f824eac7930f2a2f443858a3e92e700fca99495b8f2a1e5c4ea8adf021a2f3a4a6c7950f2e25cc4a6810d12b557ce3ca879716de2b1408689b49a97171c2e28d4aabe31d04af655ef85ba0b9413846db8f461b6a7d2d3090ed90afe7d282beabdb1a7439955eb81ea4b12af4c20d0ce143063ca843d2181579e12b83fb06ee4872af2c6f72bc20f743c855e386963cfc777845eabc30d2c92355df8906189429155dda89e1fe2aedc2d91df15766025809eabaf1d2c133928cabab1d2c36355658e325592ae9c7a90cde1f42ae8c55d21bd537610394dcab9f1e9c37755cd8b2e5312ae5c27f06f60f226cfd5cb1b3e363aae5d5cb05420a6c72a55cb9c8e0ab473555c98c1612d26bcc05900b6017c6bc55c780b2034419680b0ab8b00a4010801b086e50aaae1c23921e957062c787b10296179aadfc7950c6e1f22088c0eb03d20442adec6350c820692addc7c30f8e0c9206ac04301a94fae0269154860f0c1c1b647f98b0e1a4424686b30a021fe239bc58923e110b63a082dd085a10a43c68101258a1cda714c69d285d37469f58dd1036638a2adcc0f501f218b2adbc6450b794c462c79310ab6b0f0493f550f8f821efc0ee53eb836a3742994c1b5035e373293fc33b05093abe3c393ea9d5b15449944eab806a11c4293927f1d0703240354e818f4609fca874e7f9d023a0c73f8e95052e39e2741ce83055e0a747324e839c9a0a8c7204e819d020ae415982a71c7d3a0673f8299055639aa73fce551c8e0a7c72d4e138c8616fa707ce0f1d023aac36c8eae9c1f383c73f86d31d05383e36b86d51d5931867078cbd036a3182707c1b3035e318a703ce071b61382e6e08e0b0362384a703ce070362383a6edcdbb1b6236f42a8823308de3dba6e8cddb035e3742ad9c46f046e15447b755ad985656b45338a6f0df629aaad8ca67141a09644fc55af84a609545774c2b985656bc532870114c556be37e870714d130ae382870b0e1a30aaad6d5ad18621c0c61655ad8dfe1c2461a55ab854237baacbc0332b2d56a615d8072ab4f0a4c14783d91e7556960178088ab4703bc09c55a18d2e1cf4a6c8f66ab3f081421390c8ab3b1574927559b848e3c3aaccc6e10f21565e156806aab2b171c2fb559388e6152425e559181fe0542a06c5552819563e1bd841aab1b081c0d1556b8d7a55aa7c0cdb91b5236ac6d88f811b65562e1968364ab131d2c362558784820d1c146558586860dc2ac1cc1d17c217d461655818ab611f4268557f8daa496442c890b0e2155f688084bd2af700340098946aaf311dc9424af195e21d5aa97c73d2a5d55de2a9875caaeb1bf436e50fb8a2243eaab9c6350cb618b232cc6590aaa18aaab8c10d23f955be0a58182aadb))) (q (ReplayFast.packedGroup 6 0x563b5801497ff328c2e38cf097b71e543cb8bdb17fe17bc2f98adc97ff2f6c3cb96332c292f6e3c98bdb2c2a17c4610825714c12f6e3c987950bde17cc5ed470f8efa1e042f387930f061e5c1f88e5d19d634b469c8d33195634bc680846f0b8e1b64a8e8ae104ae2ffa00ac3690e1e0d9c00a4bd18be229325dbc5c70b8632da527ccb11a92324c6a5810a802b1e5c3c9919d003e00943bf877d0f02137427485790ad215bc27986ed018a0a3c0f281410bce00546a28caf1a7e33bc6a18d051a9e171c14e8a4e802b1df43c085e70efe1bb43cb8793233a03a43ca801519f2328c67a8cf11a9e171cac186d1091a2eda00ac77f0efa1bb40208bd128ea358465c8d4d1a1e0efc02d8f7f08de08cc36c8ef112ce00525e8c6b117a2353e88d86d50dae353a88dcd110da6341a5e8c7930f2a298cac1829d1a151c3e1b480190f2e1e4c8ce80e9004e00943ca83670ebe310cb1a83bf028630f43b58c5918b658c462081e91efe20b47a589090af215bc25a8c4f0d621c3c1478c450daa0a7492c470f98b21e4c3bf877d0f2a1b3c376870f09b2133c62a93df22362f42b18d6350286007c3be87830ad2460c96683ef02d258c2b1ac797081e397462556338be22ba2b18c7830f0258bc0fe81fb020958be2bc822eac5b1df43c1962b828e0fd2b13d1cf238e0c9ab12c553129157ce0b183f0ab5714dc9b154758f2e103c72e8d36a3bb00a400e91dca3270ce48c9526b833e4bf28d2cf772522454e00884ba9c8f362472d8e79053636826c4ce4705520a746c44e479c820ad46c94e3d9c7a391c15e8d849c7b0ac41598d969adb3be410284289ad708943454d699ada38f46b582a31ad138f615482bb1bc935b66fc95ab1ad938668d2915328e9360e1038621034d35de71e926b1b0535d66ba8e33055235f26bac2b5053a35fa6b9cd751ae635dc1508e189c2b04040d14d739c2a0a8c6b94d9f9b3e589caf996251b3e589caf98d86ac5327f44f78a2cac4f367c15782b5053a3642b12c2a31b09588e39d94d90ed93f5e077880b100e20347bc8831108e3d947eb818aac4314e430f959c9d071a543d38e830dd9264e2c78992ac3f134c36256178a0237de0438df6a273103489c41bd810e04340de4e0b8b0a17c42d54dd59baa382a8aec4a722ba480aa41c4a726214c6631e860b22793b3e28094830c2d3a0e26993189c2b0aa415d8e149c4b0b1c7434e0d8e9a3b3a702c7890f1a1bb238bc02f0e2e3a0c48588049ba7374c7024dd79bae38940d98e0cabe70aa415d82b51c7d4056a50901529c937660d98dd8a6071e2498154b39b5e1ac46dd5493836208727fac9311fea490aa18c7490d8924462c4850129262444393535b8e9612cc9ad52af85ba10d4957941b864e036404c53718cce0c8a89aceef299e0144af743cb8be60f2a896c7d9170141be3ec87d716553fae3eb8b889e731f645834ca98fc22cb2599c48d0ee525ee3ef8ad2929b1f5c56845a580aa09ca297d371080e50c2113c77d0f9d042e08385ed079614bc4a6810b1952089c59983f70f2e3974117814b01ba0602113c3f70efa1e0c3cb8781044e39740a591351e7226542f3834b0abe41ba085c94d0b4a17b40838feb0216585c0c0494d8a5e17b43c089d5129a44b44bd410b9fd60f2c2f6877d0f02042c6548b330bce132ca824bcf8f2a1e5c5e7410b8a5e1e543cb810b2be62f3e5e78ad882173fac2f6877d0f02042c65484cb0bcd32a62978ca928362c5658a8bfca83714bc7d44ca98f2a58824adc20103fe1f42085d5f329660f2c0b98feb09b6139c0858827105e3bc47a888b5100232a4075941b189e41040d6895aa83700c403680a701a234948398d22995330f465480312319042ea5984e72be60f2c0b98feb0f2a1e5ca0d810b187a32a44ad8a3f05424b34652840f06964932a0dc79701d6506ab08c6291dc5042e3cb85a70216506c65755f38bda3fac3c0877d0bce136ca59c3cb02e63fac2d2879718b232e4694803101d60344a59550581c64e32a59c06d0ff62094a0dc13b077e103a9c6c77d0f061e5c8c18fe929654cfe7f486eea4671dac6544b0d8ed633a24adc52f12b61f645864feb879605740ad8c4b0b4a34dc3c987971fd6052c2738d2d0b4e2f4499f8ceb019203441378c6d062634827f5c3cb02ba169469b81fd0f261e5c7f58151233a33ac5e885a727193fae91983cb02ba056c2d28d371896506c11381fd0bda1e4c3bf877d0bc2030c99f80c901a231b4690876b1fd64d1a99fc3cb02ba056c62580310f2a01b440088dd267e17daa0dc3cb02ba16942d38d37271b139c6965233879607f429780e5045d14be7da852e97b72f9412b8a488a5f0f2c114852e979f4ce456f43cb8796041c2f6950502fa2f3c3cb814b15c61f6c5624bcf8bda041ca82961e879717b40839505030a1e5c20781070bda54140be814b079614beaf987db16190f2e08385ed2a0a05f40a583cb0a5e17d458ac7e1171514be08385ed2a0a05f40a583cb0b4e16943c9852f179e041c2f6950502fa052c12b8a530fb6289a297c7c10f7e078c0408b150ada1e4c2978bcf98061f6c5c1452f8a5e2d7c3ed8bba8a5f14bc91986ba962b3ea45fe487b8eee0e6a1e5c5ed020e54140be81852c220f2c43d8795267d21ee09a83f70efe1e543cb8bdf179e2b6cb0a814b162a) (q (ReplayFast.packedGroup 6 0x1b4c4ab439982d605a40a9891f03fe0e640d68229124e31dc5ed856912e90e663ca87970266005c1cc491f8efa1e0c3cb83ef1cba561c6558c6d1a56340406483c728390e660ff96372321015e3a387c1004609341938059002a1df4178805718ba03244939089193a06b43fd83991906420c3e64399835a01e40d88c812362323c0f5833f11ea43fc2a98c95258a326202bc7470f82008c126832700d21efc3cb836905e20e6448f840f129e078c51c8147288e1efc3e081e314720efc3b5802300660934034877f0efa0da43a384e509b2015cb1f86ed00da589c3fd962d104a0814630963b056a353c4c74a398ed61d1c3e08023049a0c9c3bf877d0f2a1e5c1b4836712461bb4b1385691022252c15a829b1a1d256e6b08d4d0db2343a4a7c797081e05dc0ae894f12b5260e2e3810a92b71dac3c987950ade15a45b09504929f1dac3df877f0efa1e0c3e087810e8e08040fd81ff0c5a496cb16934b2c4e1cc4376856f0bd1247e6368927035a06d40d98cd7198a07ecb17439980d21df43c1879707ee39741cc82b10ad2253c408814702f616968c183ee8123015425a40238046169418191dd0f261e5404880550ade12d23f9c0c9123d024601187f306ce256c0488c7d0aa6154463c92b121d502464ad80a7002a1fcc2d28023060647741788a39123e249c29281ad0122420c4c18d570aa6354a4c1c54d0a4e351a4adc0230b4a0c0c8ee87f30efe1d1c586873312b631d42b7932692b731f418187470efe1ccc3b58c7b18d21df41b3872512b6248c63986ed0da6260c92c495b8efa256a586c2f10192247c01185a50606477402c877f06ce1d1c2928b0d18d231c43b5807d006a31ec3998c7d264e0ce463a847100da1fec45588f522ee07944918c72961b149401185a5060647743f9801506d20bc43af8a3901222c342938d171a8e00bc03687fb116e464a586c02f00f2016468c8d57067201b449387fb035a23d40f2962e81231efc3ca87970f0202440d6892694730c0c3bf87470e65024628e92850a42030404881a30c59169601187f300b21f041b483670e8e0bc41938c6500f20324017806d123e249c3fd81ad0b4a420c67d8cef19ee149c2a98cf30aaa401c65181f711ea0cfc19e8ced19ca07fc0329190917f012c099453b809e1e4c3ca853a8047008c189830519ce1fcc3bf8367069e1d1c58685a50e6633ec19c8a3919e2154445f4a3986260c1467387bf0f061f043c08a3880470c4c1828ce70fe61efc3bf87830f821e041b48367069e1d1c05280a7161a1ccc67d8023117e28e60338557124656ac875918303f635b4679862b19ee33b45a68cbe917f33bc67d8cf90ebe33c423791770da64a3c45940238f261e54027853d013212d42b4802325991fce1b387f3019e03246678fab18c5218602981328a7711dc29d47f38ed61dfc3be87470fe61bbc03295008fe701643bf83670e8e1fcc03291c7051e473c014823119ce1ccc67d833900fa0bc42b78569264e3fb467981e50e4a153443047f38b4a1dac51c87f30042005c87147f38e8e1dfc3b585a514720c0c39983671f56477402c82f10ebe15bc2b4851d1fda079445f8d451ac231ec6aa8d0f006a149c2a687f2917f22fc6a38d1118fa355c1548eab0a4e3f2437e8a3c917f40147e482a91a0a319c67e8d09067211c429388bea00b016436a8c6719fa3424844833925113f265358a638fb628ba51cc7930f2a33e467d8ce519de1b541548a63148a15bc2468a388b4b1dac3c9877f0efa1e5c1b3856f09a61bb4664828f0b4a33e467d8cf119ca0cf41548eac99931e4c3ca801b2009050619e82a900dd00563c9879706d20064074919d002a050407980f5215e103c0b48113077e33246518cbf199e07bc7b280cf1de2200484491cd18ca33bc29e809899931e4c3ca9633002a1e5c857840f077e0504089816901ea03cc00c83692c7e58f46648fc9195d58fe06780c918c615bc04c563d8f2e42bc20783bf028203cc00a80e90f261e54b1e907f0ff620942bc8bdb027658fc65c82b50d62290c53385f514b558fe1a79232ac7b1e5c857840f077e05040b880f501e600546658cb51f933f2483f563b99723d9466650af86ce00943be8783028203cc3cb90af1cba0fc414783ef003e1d1c38e94baac733bc4b0ac80100e142be8579614ac6f15ac11750af818205040798cab01ea33143cb8793233a33ac00a801f004a1efc3c08367197608348c18d350c5a335c06796371a5a41fc85787fb046620946808f65077e3e9ab1bc7930f2a58ce2b7900ca15f005400f8367004a050407987970f26467467580f5198a32ec8c18cd7019e32ac0f7807b00660164074802720fe1fec40088250fc642bc95c813908e206c469785c11a6231b42688eff060a38a2857c1ef1de23da44238139215e063265dccab0efa1e0c1f78d2b051a340414d82332175050600a80690f2e1e4c8ce80e90f061e04b0a81e5028204140fd817b081e0efc65d8c851946333c0188f7f2c63033c7fe4cbb86ce0094b0a87830f02050408282050efa1e5c00a806903f605ec20783f5051e1b3c1df820701d200cc3b58cbb0ff641fc03880cf056a338a65dc1e5104a22dc7bf8cbb195a3d2465b5615803e49662b48feca2370efc05580a303ea3f4c69d83d31a15352e3cb840f1cba34ca69fcbdb0215) (ReplayFast.packedGroup 6 0x41dc62c86ef18b6543c4ca8c570daa171410cc67717f1077e63b8cb521ce325a078c0170efa1e0c0ef4023802e1df43c1876b004603c40efc3f109ba58d2078c78306260c1400b877d0f2e0d9c20783f501e2248c10284dd187a311c62c8c3f053a0fca078c4dd1885008e3b5877d0efe1bcc3c18313060a092c00b87470e66008c27480f109e61c3a011c0230efa1dfc379875f188630f46238c5b18a23164119829d03d201f42a886d92afe28bc53589470af2086452e40f1802a1efc3bf87c10f020da4030804302da13a401585690ade121c7f680992916147a011c335067a347a00bc221019e077c3cb840f01e20f541e983bf002e0c14011801520fe1fec4128f6304b63f4c19e829b1e8e347a12dc7950f2e329409b8f65190e33040e188be8443077c3cb840f01e20f4c11083bf002e0c14011803319a6334414d906881e308843cb81df081e0efc01180330a5e05940b880f119b2320c65081f501d63dfc77888010ed6338c15a807081e3077c2978165069e03c4919894b03be1e5c297816501e232b419b81eb019e008c11a807d0f061df420783f500ca005c01982f1197241fc15a87fb0ffa552442f88490a8e0b3412e8fed193e1ac41038caf196e14ec2a58cb281e3033c011894b046a01f43c1877d0f2e077c207852f02ca0fd40328171077e0fdc01982f103d22554647884d066e32043b58c9b20fe0ad43fd87fd1292217c41288490a8e3eb47bf813d04b609747f6841301e23e84356820710f232642e687ec92ab033c011879703be103c1df80331ffa04da4a5c79703be103c297816502e208841df8017060a008c0198ca71912334cb1881368a5f08843cb81df081e0efc00b8305004600cc03480150f2a252c4aa817d117e070c4ea852f056a1dac68e49d5802e01a43cb81df0442008c182840f129625540be8795002a22fc0e183bf05e208d458680cf13a92c3666c8ca1104632f24eac01700d21e5c0ef822100460c14207894b12aa05f43ca8015117e070c1df803313aa32b46638fcd056a1dac69e49d5804608d400b80690f2e077c110817d0f2a005445f81c3081e0efc17889d5196a332c411c8231ec927560118235002e01a43cb822102fa1e5400a88bf038600cc17889d52102327a4eac1eb002e01a43cb81df044205f43ca8015117e070c0d6840f077e008c01989d5266a416c42282b51ef21dacb1d49d583d6008c3cb81df081e0efc019867317b63ff409e4955877e055c1eb8c831912323c64380cf066e3f4a4a5c2210f2e077c2078069020e05f4a23806324b108863cb81df081e005c1828023002a1df43c1836905e205a40bb815d04420894114895512960fd42b58fe892971df43ca879707a627544a5895d2305275615a829b0ed6343a4aac7bf0f061f043c08c97191231fc4268c812a9a0694214865907a64e34643806713aa0a6c64985c712a9213611a83bf1eca209c4168f8f1e960b34586422183be1e5c0ae817702d2103c1df8017060a008c1b482f10442325c6448c7f17b608d442681ad038232047b28fc5105a10547a58b0d991e0f4c8618c86909b4b5c9a081e503fe320409e8c8f1047209c7c782cc8443077c3cb815d02ee103c1df8017060a008c019805906d20bc469f8d1b196a01f411a80eb22363dfc4138f8f0fce088496b934103fe332c1668d3a844311b418287930efe1e543a38093012a12d46a1846f08e235246a8873326c5077e3cb8795002a005c0ef898f060a008c1b4836705e2088472e82b1161a057c80381fd029658dc0d681c10452015c68d8c97199608d47a690a910462132586c7971cba1df43c183ef07e207fc7f48a398efa20de2ac87cc84431e5c3ca8015002e077c4c7830500461e0c1b4836705e2345411a8c8d147206b40e0822904423be46628d3f01da34cc0af8b0d1a560b3441b9078961b32ac6628d150efa1e0c3af845f077e0fc47b28fe9105a151c3e688f31a7215748c98d309473077c1b483671472401c0fe963694731e5c3ca8015002e077c4c7802300d20da41b381810d1208bc9a081ff198a15bc65d801b0131263e0e588be83bf15e40ef802314720ad44c74a3983be335c0678023002e0c1468a823500660da4178806b0ffa2004424884704ba28e45a681ad161a070c66281e71f720872586c069030a13945864a39947214f46964b4da1f22c366968a398d62263e3b58d3683bf005c03480150f2a1e5c72e81df117e05ec0318975828e49621ccc48d0b0a51fa0efc7971cba0efc50280230562005c182803300d20bc40d681df073205ec0e18975197a3284b1c8f6492eb0ac40198975193e079c7dc497583d23ee2297ccc3194e334c0678fcc87330ac4019815900e21fec3fe8f631ea221241cc8c891e9a003c8324399877e0ac401982351e8e3d346438c8307c642b464741df835a1e5c01182b11cba005c182803300d21e0c1b394b503063be403181470296015c66f90ad1a763d9c971405797b614bc5e740178e8e1f04011824d064e00543be87950f2e0da41b382f100ae0e640ef8133002e089c4a7d0770f99247e3ec8a5a83bf00cc3df87c10f2e06b40ef892718c61dac0678c7b00da0ad43fd8801104a211c48f8c6f03d642b410e8c6d0ce6103c0b88157077e31dc62f8bdb0279247e63e8c7b0efe1df4102842712464b8c3768c732016))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc0358d63128e370c2a981f310e5251e1a4953e8eab1d8c36a832f0ea90bae3b186d505460cbc439807d00f6002c6d98dab1df60a0c213834905e22164175889d0e461d5a439c32f00ba251c40c929910e608c411b88f31b5e0bc46d987571e0645bc787872308463c120a0c6d512ea05024cac1e5015a27540728dad03ce07b44ca49d58ab6019c3b186d505460cbc8c88db31ee221647b1889d0ff61d5c39193630a6236ec87089cb89ba358a4cacdc30c5236aa4bac001001642f24aac0731ac5252e7f38da8909b10dc9694849ab0e36ca411c4e91b751fc63f881e703da07ac6d58dc31b7245d42ea85dd18ba208caf08db0904745d42ed90951b6636f40b08d630b82371c41191b5000e4362411c5510db208dc03e833d00c6017462e8f6f097a0a6c4598f89116a36bc7a5880512660efc4078f8d02ba436c0368dad1b7600b40f381ed03d636ac6e18db901f645d42ee85d51dd6462423d802a901f033c3f8c15d1b591b4627a8dc5054e1b42387c23709c636f492b829f0da305846db46ad8ec636d41a289228bb31b6423785510985174e89b8f9e8b9b107c21e8f0e8b4b0c4c810453b887a023c0f1452f906e0312209cee11be90f2e5cb85f516e90c16a5c8aa884b7374470442218ba6176479d41df8d1e55d20cac4351ad9015e2328c4c807b2df44e0810d15a5008e5428a8b0bea2a5200bc63b0329005600b80150046310401e816902ee057461d8c55187a042c2e385c518a2315c0338056807b005c0119635002a31043be8783007a0fc403181fd24b100f60118017002a3104b1a877d0f060da41b380650ad2401c2d24023802a1e5c01e840f1cba335c01181751a95008e3cb803d1cba103c00a8cd702b632ac0118c8d00c2042c2e385c51a5e34d402bc20100ad00f60118061002a1df43c1803d02e605e40b08c8319be3284209810b0b8e17141fa8cdd19c2083402b403d802a00f466b81df02ea34ca0efc023007a323400a8cd700c2042c0ad801519ae1df43c18cab07de171c2e281ff1a5e34d402bc55f1fd900f601180150f2e13cc01e815b0442320c12d8cde807b13cc011877d0f0605fc1f7806103fe4962011c061002a1df43c187970f0205b40b3815502de15e466b8cdf1cba0fc41f78023199e015c2f285e7099608347f64015802e00541df9635007a05540b78d4b0f2e39742078cab0f261dfc3be87810ed61374a3a8d391a5e1bb4800403d802e00541df96350f2e397420782f1191a00f463690e510163e243b584e928ea34e469684dd1a5e04de2379176807b1e5c00a83bf1cba103c64680172c6a0c4c67585791a7e13cc6a54023808e03c200ac0150046005c3bf877d06ce1dac01e84d90dda471c149816307c60f5c62c8c5b18a2310c6268c4b0da60acc2318a2e807b005426c876b002a008c00b877f0efa1e0c3e083670e8e1bb48e39627239e0a3c1498231007a077c1f7403d82f205c461e8c511af2310c6238c3b007a01f40758137104e1f9c2378473189e14ec62941df80ca1e4c3be878107a641dc70884f309ca312c62c8c3d18a2310c62b8c4f05661ac42e58a4c802b008c032877f0efa1e0c1b3801503be1dac18284dd0ad21bb47f6829308ba0fba182c76b00ca1dfc3be83670ad213747f686ed028e0a4a0efc2110796060a00ac0230422005c00a87930f821e5c3a3840f07ae0f4c0ef8c3d02fa3134ae18c43060a4864b1343058f2a1e5c1788305117e311c0e18235104630fa0efc0230efe1df43e0874703be1dac2978f732c4d14be0b684e919221dac64d8c970f2e103c1eb87930efa1e041898c8509ba15e45ed86b10bce1b449ef8c0283bf05b43cb8023081e0f4c1eb82f1082632d40ef8d3b00b603ac09b83050626209c68d8cf51f1e01f411a8337059e00f43f3846d0e4615bc9938d5d0e4a3542209c797081e0f5c3bf877d02161dac26e86ed238e15e469f8bfe81e31e4c3cb823904e5008e1088017004631140788d0b082605b40b08c87194a042c2e384dd1a0d104e00b8c4501e2342c3be87830f2e340472e83f102aa0884643825b84b62812078c77d0f061e5c0bc8d012be63972011c02301e20f2e031801712ea58d2078c02300c61e5c0aa816101e232344ba8e5c81e30844011815502c608840b08063002e1e5c1b380f11cba051c51c8fec85834bc4616425b8f2a1e5c08583cb0bde4e6a078c0f11a65088603187bf0d1615ac1058fec81e308443df87c1069e0bc469f8ceb1f560c0c0f18c6d1a2a032c0da90e5006e203c4e5880b10a63d1c43486ff058247ca011c2f100460884078825b02f214bc873816f082514be3be87830f2e0fc472e8caa88271df43c1879702f20fc472e8c8c84b71df43c1879702f20fc472e8c6c81e3088401182f101e2096a1f9c1e904bb171c09e425b8efa1e0c6a581df02da0fc2078c76b044213a43be80f100c2008c3c183670ad23fb412e825b07ea54fc1028a4f176e0fcc08580cb18b90fce5db810b193a324464c8c81067a1fc212dc77d0efe1bcc12d425d8efa1dfc379878302da0fc412dd4751a9e2c5a110c0f10046005c3be878305e258d461e8c5118720fc40f490e7187605c462a85c7027a20bc45a91b518b503c601180170efa1e0c3cb836705e203c420783f509ba30f461c90e7187605c462a80670efe1df43c0876b1246) (q (ReplayFast.packedGroup 6 0x36bc12282931b720f0c6db894909ba05e46de8dc10b8e13a427a8dbb28aa37149da86b1149925266b1820f129237142a886e71b7908861078dc51ac6033c6dc81e5017e016411083bf262a561c1498daf1b661b9c6de8dc70aa20cdc3ff907e8443083c6e28d63019e36e406080bf18ba337c6d782b11b6e371c19f8d091b7a1b9c14791cf260e36cc2e0822100fa370c2a98f7a9a13079419f85511a12172c6e182071b56461c03d87ee9a134a447bd807d19ef00346d984c30d9e473a66fc20f1b8a358c06780bf04724c5492991bf1b7a1b3c6e3855121b636ec02a86c12a11083e6e38d63019e083c6d582070fa53366ac3807d1b65083e66f81e51ac601ec1078dbd0da615443f58ced056a08e46d7420f842204d40c3820f00f6337c0608d6318ba33640148245047209041108daf09a20ad437589491e7615346618dbe99b303bc05f8d6319ee33621b2c76306c933de0f280bf1ac64c541df91cd19e7134c6dd4ced81de01ec0f280bf1029337e05f8d63014a0ce419f83331b6636e46da8241041208146d48dab199633666d78033056a3f34669c3bf0519332e49284532351331e47a8005218d1d5603380c523220d2c1a28db31b6236d403e8237196603443aa925e998b1b4cb0384c08d4307fc1068dad2c4a370a010cc73048236cc6e3833905120d2c35080250d9e12dc2a88021098233146d4820909ea4b6a662c8b11de204ec6d6834b03d24a4409c80d3230e36d41028fe90ad24dda010c0250b8232fc6d480210b9608346e14cc38c4a466caef40219b52172c6e180211051330664b8db2997f08240a84463ab0e118c65ecda9027642cc09d8dad1b8a0efc0bc8dc109d213746dd8dbd1b8e11bc1f98ef322ed118e274813b1b5a0d0c6e283e307ae36e46db8463197a0a3c65f80471b5e52cca2a82b3145932fe1a1828f07d2019426e814300561a7c3764cbd9b6e371412282391b5e52cc3648163056637043dc8a66996f038c803490b88e2141a38ac4e31b890c5695f813c84bb11cc25e413b82e604ec6e2831502ea370438a8cb71b7236dc3dc825d02b636a41e18a1684bb0efc26e8dbd027637140ba8dc109d236ec2378715196e36e40ad8da903ea097441788b522ee371a18ac715027637140b98db705660ae46d78db5008e08e48e389252392542418a84e924351c566d88dc7197a36d409d8dc50daa0cf40ba815b02e637046d48db7054e1ee41e2828510b2242c27486d51b761c54389875f29660db418184dd1b6656cc6de4cbd8276371436a833d05461d8c0ba8dc102b605cc6d48db70f720f14142885912161c5265dcdaf296655fa65bccb71b8a04ee271813b1b7932de06e81751b82056c6d481731b6e0d2c0ff80610df232dc3dc80c51b7a151c2e390eb09d2208c6e1930d116207dc778825d077e4c5414994b328aa300a65bc06101ba07fc1a58ffa99671b546e34cad8d9e0d1c6d983431b6a371c02d832b23820cdc4798f890eb61d8c6e286e7098236f2655c1f500b60f1c6538f8d1f2a214c0078286994f00240059050994b0cac1a183451b6236e411b83c719470a1c7ad91f49943371c2a884cf1b790d6e2a6835a993f07a40f58da907c636e264bc3391b8d325619682f3204e3eb2647c011002604e47ad8282991b22c44598ef11e9604e4007828281bf018406f80c499130efc1f18f651b5132163af836c99070cfc6e34c81882206b40d14c7983d60cc447a433780fa0cdc7c64c7198ee052c63895811b7e31d62a68dc698e3018c63a8c8118f2358c6e3854d0aa636fc6e18c7121d60a2c6d84c8189b231da638c279029601a44f88dbd2b02134c3d784db269236ec3778c7918e21e347ef4c7d9eaa0a1263cc18507aa36e40a583bf014e151c62e8c751ac606141eb83db07a236c44f88dbd28f21b3c26984db1b7637147e582a90ff63d8c93f4c7793e236f2638c3bf07aa0f8c6db8db118e2061463acdc70aa231ce26e8dbc98e3018c053854702b6358c01a82a500da1fec7b18f471b66039491a4c6f85620a6c6db83d71b6131b623d917e98cf019462e959700d636bc0168239006a00ac23d8dba98c70f8c6d84c618db2371a62fc15f1b8127ce6d98daf1b6a0c7c17982af13e531361998dc693e315446e34823a0e6208a4a3c8b520e504ee6e3894702b636a46268db502e636dc09d8db102ea154406e806109de36ec83988b11de2317c1df83c32b0e36e46d981ff06963cfc0628daf063e0aac179948513e1317e09e81f503ee36e46e18c5b869654fa09dc3330aa22c5c36c83c5050a215442c8ef1116a4a7409d4c4d928e15442778dbb20e622c44598ef11e9605cc6db8c4d1b620cf436c83c5050e003c09d4c4d9b6e31341df83c31b7207fcaf18e5c989b037409e81e503ee3fa42ac8dc2928f251c2e38c4c98a7249411c9508989b05d46e04c47856e1184ac54c4580e20aa415a8db118734c546d74bffa8f236f25fcd34b084e2f3e7b28daa96c301f49514b4d850a3b647b18001218d254e27a8dc50ec60cf42a886d912a62c5e15182a11b8a2c3627a8d6292a7254c4eac6d90aa23e2442984bd0026495a4cac5312819251e0ad8da890eb18a477f47558daa0a8c7b88859113a1d5439187251b7e265477f48738ec61b54151832f0462002c00282371b660d2417482ef05e2109c1b18dab10ea) (ReplayFast.packedGroup 6 0x841998d57924636d26a9c0250519354669a832b004a0a3469a8dc7067236cc9a5833f08aa36e26a5d0e91b5134ee92d8f0d086134d66d88d33867a371a68cc7cd0f0a1cc2651c33d0b961b646514c6380b601746318da899db154466fc9231b7905061a0814099970a8496e4cbd856236ba4a4c6cf129131be23785510d9e12f445a8805006a586c6d68c6f1b62246458b8db498df00d423785510d9e12f445a880511623bc4637918d1b6931be01a83431faa31bc6e28da91f9631142e380a32555246636784b70276358c6d886f1067a2464152829b1b6e36bc86b91af060636e46d9823702ba139c6d48dbb078e171c1438f870bb1246625b86f10ed636c43678edb235e0d0417895f11b662464ad987251b7626546df400790b23d8c45a87fb097a001c0384c6f80c6039c0109070979f1c943ae4a1d8672531a50dd5851b61252636c8823a39e36c2330d29109750d967a5886886773f2c6dd42b39f96058e26a8dba817701b400384bc804300846d880bb1ac604ec6d683651b8a0acc1538db702f205846e084dd067636a46de88b11de2058a159c0bb1ac604ec6d68a1b1b82208c41786611b5231cc0b1c0211b620fcc0b182b28cc302ec6b1816112920d946e280bb1ac600846d88db7143a36a41048db90cc256d250eca1b0176358c09d813502fd286e05d84f31ac5252642c8823916a0cee1b28dc50176358c0108db109e613742748dc11b7a36ec36b92fb0b86171c19d8dc28cc31b5c639436581762c3219dc20b1b5102ee05d8dc5067636e40ff8209040a08346d68da9230e370c06784e709b636ec6de80351ffa4ae219dc0bb1b8a02fc63786611b5207f46d680cf0416370c05d8dc5004236c40f282a108ca0cec10f867709e2370219dc6611b5207f46d680cf040636ac03d80211b620cec02e81e510820d9447a4661804236c41e381e50cc23ec409e8dab040e370c2e285cb12923702330c0211b6202ec6e280bf105a3d2c33082a118dd19860108db1078e02ec6e281e5017e1bd49778f4701a236bc6d98db502830c0c7e340bb804236c41548141019e36b40fe81fb03fe36a46d58db9078e02ec85d8ef1000a58520a0c0211b6219840f28dc705520cf40a046a1848e0bba330c0211b620aa41b2cdc7014e02bc0108db103ca154c6e1820b041a252c6dc42b3878e36e2121c2ef0a461044842420f81a603446d6813b1ac5058e0f28209040a08346d49187256e370a0a4c33306c902ee0fe81fb179e36a2010c0210176358c0a38148817702ec01081fd1b5a033c02c820b1b8608246dc820f03ca01ac3ff81632b0e36cc19b82218aa6371a0b1c147004102ee01080bf0176317401980351b5e36ec11c828f051a1ebc1f0814d18d900861078da91b8e058c6b182210042090a0b1c4f302c508866d4820f03ca358c12180cf0566088409e8ef1100201ca121cdad03fe36e41008dc303f636ac05f8243051e0a3436783bf1b8e3d942a9833f105a33b447980d10d41090e6d681ff1b7207ec6d5820f048609046d98431082a089450e87e114310ace6e38d63019e083c0f28a4d00420acc000800300661fbc6d783330672337c6da8ccb1b650ace1078021019e0794159806b0012472a159c059041e079406780211f9a3db46d5833f040a36e2110cd63041e02fc6e085c50b8e370c6de8207040234646d58dad1b8a371c067925300423f340198dae82c7137409d817f1b8236a40a483bf1b5a36f42e383f3104e20b44178833113622d40b18dc30a9e208a0b1c14907b20f3c1e983bf027636b410780bf040e461c0b18241239e497434e84f50dd9058e1038dab1b7236cc2188415203a41e450d82170cc228720a4c13b1b5a083c05f828d2b0e090c26e8db31b7a05246d4816302f237042e38221041a081c6dc8dab0862105450d86610cf22872110c20f2b0e02fc146824309ba36f40a48da902c605e46e085c7027636b49868a110042371a0b1c13b216505266d982090406082c0a481631b7236ac2188dc31b8210542e18a1a841f079405f82211b52082c0fe8dc31b5a083c65e8293262a36bc0b081631b6e370415986771b8e37142a984ef0dce36ec68b8dbc997b08840a38da8844332f4110820e997b083c26e8cbc9a63081c3e84cbd817e0a341078245052613d4a11422189ea04d465e420f817e358c1078dc5044246fc6d782ad18df3f546da4221841e37146b1805903ca02d405f86cf0dce1b946e38dbd0aa208846d48209040607f46dc8dab1b5a0cfc03d80cf21b6204c40c8dbb1f1e23cc3ad875f18de0a34ac382311b660b34178835706de36d2637c0bb18ba0a2463783e1029a31b46d74221841e37146e386e71b7a15446998d311b86083410082209a67358c05a80bf051a561c11c8daf055a0ac46da8db706d64b7c1938439081d08861108dac9a6336f42e586cf03ca0efc09e882f116a0f0a107cd63017e346415a82bd0576370c6d78db71b6a4c541eb83d3077e36a46dc820f1b5a07ec78f8dab06063d946d9882d082a34ae44d92131b8d347e779813c9a33082c10682011b52083c6d64d178b8642e4aa04d1591e222c2684c63d0b7929362a8894989b236f2350cf491b690f0e2e584c080430efc05a80bf051a561c14982391b6636bc03e833907861a840108d6287870efcac38db3067201f405f828d0472))) (q (ReplayFast.packedGroup 6 0x90e05d80c301fe03f4013802518ba090c6d882b91b7a0c1c268814f05210ae607d8dab0176090c6d8834b1b720d1c6d98415050e083c03d80ab0572358c02c85510162226401280fd01fe0bac2718db708c21132271c0fb1b560a1c03d80ab004a0f5c14886cf0fd50bae62e82bb056e37146db83d705221b94acc42b981f636ac05d82431b620d2c6dc83471b66105407e8431041e01ec09d8dad08ca0bac15c8dbd02c2017c2a88db70892100c5a242eb9b7204ec6d6846514310ae62718dc502c20ae46db4243962e083c14380bb01f636ac03d80ab0486370c2a982eb1ac6254c6de86330daa1c52319c9531b7a04ec6d6805d041e206443b8b611b660d246dc89430ec61c52175c28700ba03ec6d5807b01563f3a0b1c1631b89090e10780ab00320094121855110ca36f436784d309ba136c6dd8d631b8a1d8c8708cbb100621dc48483630e220bc47f1424380ba083c14380bb01f636ac03d80ff01fa02ac013881910ee3d2c1218db905d6358c09d8dad12861d8c27a8dc485d70a1c02e80fb1b5601ec0558f8d0176030c01382eb13aa36f2175c5db09a21b3c0374243841e030c05b834905d636cc6e282370e1e495c6b182431b790a1e05d80c3016e03ec6d580ff01fa02ac013801f014602b40f981e703e2370c6d68db90276460c1a58dc71ac636d46d882a104863ab46de4243804231743aa85db1b8a1b8c26840bb803e008414380c50176050e0728dac817719446de80bb1b7e371c0a1824310ca2c3434e84db2b9d090e07d8dab03ce195405d8dbf1b8e18cc00f8021050e031406381431b62017403d80ab01d2009c01280b110323da44798b610eba36cc39182428cab19446de8dc7028636c436a82cc8ca3371c319801f00420a1c06280c7028636c407d8dab01561b642a886508177371c319801f00420a1c06280c7028636c407d8dab0156153405d8dbd0db219463288dad03ce55f2328c0c702763ab46b140bb9b8e1534319801f00420a1c06280c7017636e40a18db100ba03ec6d580ff01fa02ac0138c5d0ca2134436787a70f221a7436f8dc50d5a47dc3ad81e7123636b44298cb7050621cc6da46519b8e153400f8021050e031406381431b62017407d8dab00f603f405585c11e02370c0f98615016223c432a4633803e008414380c5028636c4284cb1706d7039c6da4287817636e40a18db101f603f405c87f10a120a1c58b8db50da2358c1528db7212e3be41b54287828636c43f885091b6603ec6d580ff0ca236f42af855b1b8618cc6df8dc703e61854392828714ad19460a18db10fe214246d98dc7046e151c07d8dab0156495c36c885916c222d40f986511b8611cc2ae8dbe8fe302ec6dc81431b6203ec6d580ff1b8e155c2ac85551b7a370c3198dbf0db218543f888551ac603440678db51b5a057c6e085c3123205145f848559b5615546df85591b8618542ab8dc710aa13d437848559b62155c6de86d914a91fc658b8db50a721b446b145398552435c6e245098a8e02ec6dc81431b6203ec6d580ab0a1207cc0f38dc31b5a157c09d8dc71b7a358c36c87e5054a36dc1ea87f08a13151c05c80bb1b72050c6d8805d01f636ac03d80ab18ba02c440c8f8d1ed23d2c4798f891b8e14242ad8dbd0db21944009846f24ae36ec58b8db50a721c8c7ac87568a7303a4013802505de0ba4208841f031e184c290874d0a721f22328c5470979142607d8dab00f602ac2a381431b6201740588f691b8e3e347c480e9004a36fc14382ef0822490c28442879b7e371c2a3807b0156017440d88c11f1a1ffc7c48723050e1854284cdc30abe36f436c825c850f151c284847308e236f46dd84d709aa358c6e282a900e5085601082a3055236d406f8d62817703ec6d581f10882050c6d880fd015603a400f80250042371c05d80c7018a155c2ac85551b7a370c6df86d90c2a0a1c2e18dc1042a247445e957712761c8c42a8db2842b15646e185551b7e18540538f6911e2063432882150dd7057c6d64287a36e345449a40bb9b8e1bac0a280fb1b5601ec05581f1028636c402e8865103223cc05d8dc3050e1b6436a8dbd059b136c6e24287815655dc39182cc8177050c6d8805d01f636ac03d80ab03e221947c68f8910323d2c01390a71b7a1b6405d8db70782418c14340bb828636c436c805d01f636ac03d80ab03e23e343ff8f8902c202ec6b1486581fa03ec2a985510a9a370c6de8dbf1e025602375c7a71aa10b3607d8dab03e211040a18db100ba01ec07e80ab01d2009c01288551b6608dc20a86eb10ca0f0416682d31b6e0bc439281611b7e358c58680b116c23da4150818f1b6a184c4d485229aa3371c07d8dab03e211040a18db100ba01ec07f80fd015603a4013802518ba1e4434e88551b6608dc20a886505a61c946df8b0d01623da40c786131dd21f52586c027003e00842a385610a39219603d80ab01d221947c78f691026063c2a8854d0c2636f477f8dbe90ab0bbc92d82e88dd721a442a889921ed050e0a18d52860f1ba437587908157371c6a88d350656009419c83331b6636d4055828f015f437c39d8306815734d41958025051a354419c8db30e5e0ccc6da833f1b7235b46de8d35015e02ac052832b01d200941df83e307ca36a414786cf0dda2c3486d8f7f1b763bc4976880120fe36ba6b6cdc70656) (q (ReplayFast.packedGroup 6 0x24cc6e18dc110a220cc964818e817701bc6de80731b621b6402e8da901d2007c01080bb0486031c05880c5078e15642aa8db91b8636fc8138ff4848701bc6de855100e636c402e8da903de01ec02d80ab10323d2c1218db5162e254c92b8cc71ac5090e02e8da900e636c40378dbd0aa207bc055807b00b6206447986d90eb61d7c9bb416380de058c6de40bb80de36f42a880731b621b6402e8da903de01ec05580e9077e1fbc058c06f1b7a01746d480e9003e008406380c50ab215546e190e91b7d01ce01280730162083c96a8db4816301cc0588025048602ea058c06f18ed01ce0378dbd004a01cc1a580b1051a0efc15c40b18d9e01bc6de805d1b5203a400f80250042031c10780c51b6a15642aa8fa71b8636fc1df90e880e701cc6e280b1041e36d419dc3431fa902c63678db900e6371437080b100de36f415ccdc702c7154405dc05d1b5201ec0f780e901561fba058c06f1b7a371c2a8805d1b5207bc03d805b015603a40138025077e03fc6da820f051a561c4098819018636cc41988f3082a063c309919b0a462f3c6df4073830e01bc02e86f929ee3814376878b020901be26e8d6302c61b3c05d83bf00ba36a4055801f016236c41e38db900de028c0fb81e903de370c6d68dab0abe45c48c18db31b6a08dc1508f75050501be02e8da9017602c46d883c71b7213746b1807302c61b3c05580210292355c26e8d6300e6058c36780ab041e0a844ba806e82930d141a48db51b66083c1508b60816313746b1807302c602ec1df805d1b52016c01286e71f4e561c1468dc71b8a36d46d9834b0ec6083c15d8db903ea02c48e0844310ee562a039c9cb00e6151c0b180bb077e01746d480250042052405b82b91b8a0aec1548db51fd236c215cc6e71b620f1c1508db90a7236d20a4c021051a36c415082b91b6901ce0a480a700e505262a380e9015a01746d487fb104a04e403480bb09b2136c6e08dc50b8a370c1598db505760524175c0e502f9052640188770ff63d8c05385470176007c01080c505d636c41a5953b1b8e36e46d98149088602c2175c1630d9e02ec02e8da9003e00841e38f711b7246446d942b380ba36a400f802105d5058e02e8da901d2009c2ab84d10b8213746b18163015a029c09c8f570675058e013855709ba358c2698dbb006a017426d8dc509a217046d480e9003e00841598dc303ee04e40b18ef1018e034440080c51b6a01c41a182a91b610ace2ab80bb00ba36a400f8021056636d4175d07701ce36e47f483c71b610ace2ab84dd1ac6136c6e2805d1b52008410782bb02c607a40fa8dad1b7203943aa8dc682c7009c2ab84d10b82038e02e8da9015603a409c82eb1eed02ee2ab80bb1de2200426e8d63056636c40718db5041e3f2cad481628677134c19d40e38042038c1a182b8856713746b180bb1de220044168f4b01560d7c1598db5014e038a159c0ab06b60aa41598dc486b70d6c035435f8542332c1adc005050102ee02e8da900420d6c6dc835f015a07a40718dad1b6a04ec6b180bb1b620a840728dc709b61d546e240bb869602ea1afc05d1b5203a47bf435b80ba36a407481f51efd038e02e8da901d2038c1a183450682371c6d88db91b66136c6e286d510d23d2c41690cc860f3d6c43440e380ba36a405580e9003e008406280df018e038c6b18dad03d23dfc3f782eb9de200047f040bb803e0084062805d1b52009462e81f703d207bc6e18dad1b5643b40808307051d02c603e805d1b5202ac074802103ea02ec6da80b11b620d0c07f87ef057333b46e340ff8686009466940b180ba36a40fa807d00b602ac1e382eb0a8e157c0588dc31b8e226490940bb80ba36a40fa805b015603a401380bb1b620f1c07f85470abe47046958dc2817702ec6d58103020201746d481f500b6009462e83070572030c2a3855f052a47046e18dc7077e226c90942b998ba02ec6d5810102060c1c1ad8dbf00fa31d415c435b817636ac0818101004e009462e855b06b636c418384d10b82090c02e8da903ea02ac074901106bd0d6e2ad82eb80ba36a40fa80ab01d2009c1e380ff81fe225c22740ff9ef2214c09f903910d102ee02e8da903ea110416180e9030e02ec0c7861305d603fc6d8835b1b7e3bfc3918f8105420a8c38a8d6286b703a402e8da903ea02ec0c780ab00fa184c17580ff1b620f1c11b805b004e0d6c26885c11f2a47d42818fa286b71b3c1ad8dc685d7157c2ad8dc30c2a36fa07fc07d015601746d481f500b60b0c0c380ff238223cc6e382b90d9e1ba4373918f1b8a36fc3b187250ead0ae602e8da903ea02ac0748027004a13442e082879f2a090e1df829081ff151c6e385530a9a370c6df953d231e1e3478040bb906a1ffc26984dd09b636ec6b190e11b8901766e38287017603ec6d5807b01fe03f40558c5d048636d41a083431b6636c415c885105d61b3c7b886d11ac60aa46e2805d0dc636f202ecdb100ba154440980cf1b5a246462f42eb8572214405d82431b6a0d0c6d8805d01f636ac1a28db9068236cc11b828700f602ac432881305d636f4499925707821b446db880f1ac50bae05d82431b6a03ec1a280fd0186009c2688f0122050ae607d8dab0176090c6da83451b720d046d98415068636c411b8287018602ac07480271f1e20cc169818f0e461c9430985231b7d) (ReplayFast.packedGroup 6 0x248a037c85f00420d2c0398db30e4a01bc6de92531b5e45e46ab4073904a153427d80731b6a561c8e783bf07c602bc5fc8da880e709041a5807f003e0d3c1078073237e3ad41f18c631b5223d40f78dab2362109c8b785cd05de1d04194407391561b3c373825d1b7901be1a588b710be1534392806f22f236bc03991be80df153445087251276184c45b8db500de01ce367875c80df1c941a5882510be007c0109309051e08c41698411035632246d5405d88e6153445584bd0db236c436795390b82017c450885f00fe007c010805d1b6624ec392861300de36d41a1828f04620b4c2088415035636aa037c85f0042083c8bc88f518f236bc0fa81f903e236b48df8da91b8636ac061937d045219c202ec4730a9a22ac4a484bc803f01bc6de89f11b8e02846e1813f00e636ac00f805d201636d202ec06f1b7a038c6d886d90142370c09f80b1017601746d480ab003e2c5c0a481e921d636b209fc0bb01c636c40378dbd00ba36a40558163027e371c36c8cab1b720d141a48db51b662c5c7b88859116a46dc2ec8dbf1daa36ea09fc0c30176038c6d880a11b8601bc6de805d1b5203a4051820f1b6a0acc1a0813f1b8e36cc41686d906c9058e6e3816300e636ac0508dc30c5236fc30980bb01c636c40378dbd00ba36a405586d9195646ec6dc8725069236ca0b1c0c3017602846e1805d1b5203a4051820f1b6a0acc1a0813f1b8e36cc41388b9031d02ee0718db10142370c0378dbd00ba36a401085c10b8e370405d820f016236d4061867f05660d043388dc71b661b64434926f031d02ee0378dbd00ba36a42e38dc10b8202846e180731b56007c05d81e91b5a43ac34080b701863b8c0cc93408177038c6d8806f1b7a0ae46dc80bb068a0d246da8db31b8e01f411b86d9162e497a05dc0bb02c6371a05dc05d1b52038c6d88287078a36dc1df82b91b7201bc6de85c71b8201cc6d5805b0156008440d8813113a3e3c630830704f602ec6da8dc722e2117c6d984111f5a1d6c1788c8481770a8405d430781c636c40398dab01562d848b88db2857301746d480e31b620f1c143cdc700ba36a405580e90fde058e0378dbd01c636c436c80a11b8601cc6d5802700fa01fc4b38db31b7e157431485230e5e4a4a071c0a11b8601bc6de805d1b52016c055802101c6030c1a3834b068636cc6dc8db51b8e01f40fa820f103623040c782871b5a058c2e085c70ce21a046e0416382c601746d480e3068636d4107834b1b7207d4656428781c602846e183471b66371c03e80ab068636d4107805d1b52016c1a58db903ea206c460818f11ea210406180e90042119415c8f7682c702846e180e3068e36cc6e3807d01560d0c6da820f00ba36a402d834b1b7207d440d88c1031e23d442080c301d2009401081631b5a119414382b983ea170440b8670831f01cc6d5806f1b7a184c314893b1b7d058e07183471b6601f405583431b6a083c02e8da900b60d2c6dc81f5103623046e380c30142370c0398dab00de36f40b185c10b8e370434080ff1dc636fc309893a82c7038c1a18db5041e01746d4834b1b7207d41a38db300fa02ac0748025050d03fe2ae961081c702846e180b100e636ac0378dbd00ba36a405580e9003e009401090eb0ab236b406281e901c2358c07185c10b8e370433f86710c5236fc03f88148163007c01080c71051028601280a11b6203fc1a58cd3014236c407f834b00ba36a40fb806f1b7a172c0398dab0206040405580e9004a3174823882f116a02c47ca807d00fe00346d98dbf0986109c367934b052a1cbc1f287908163009405840ff814236c40128db901fe058c1078db5068602c605886cf051d058e6dc816300de36f4074805d1b5203fc823882f116a3de40508db103ee172c0398dab0202016c05580251f2a0cdc0068db309860d1c36782950f560fba0b1c06f1b7a03a402e8da901fe411c41788b51ef202846d881f70b96016c05581631f2a0cdc67b416380e636ac0818c5d041e36d41a195a70d9e02c207fc0a11b6203fc6da820f077e01746d481f700de36f42e58025052232b414640a180ba36a40b183c7014236e20b1c18f1b6a01bc6de8dc70db20ae402e8da903ee172c05580e90162329c7ca40a1814236b40c78db500de36f46e386d9057201cc6d5805d1b5202ac074801f00420efc8b88db300fa058c06380cf018a358c121c56925e5058e0fb85cb1eed02860c78db500de36f46e386d9057201746d481f70b9601cc6d580ab0042058c03e80a1194e36cc65583bf1b72109c22f4163831e36d40378dbd1b8e1b6415c805d1b520084121816301620efc1e3845f1b710ae60378dbd00ba36a40748341068a36cc6dc83c7060e411a121cdc7031e36d40378dbd00ba36a4074841104860d146dc83c72426219c82342438276358c0c78db500de36f46e386d900ba36a40fb85cb00e636ac055801f02c602c41e3954f1b7236fc29c8c8d1261063e6e3820f00ba36a40fb806f1b7a172c05586d9162e05220b1c05d1b5202ac0fb806f1b7a172c0748f7682934404abd84c2817705e46b140739b8e01cc6d8805d1b5207bc0378dbd01561b642a880bb031e36d4107895302c6358c1e381491b71063e05d80c300de36f40398db10db201746d481ef01d200841a083451b6636e411b8ca5082a0f1c65185c10b8e)))) (q (q (ReplayFast.packedGroup 6 0x358c031805d1b620cbc150820f1d59019602c8fce80bb01941a58db9068e36cc6e3832b00c6083c09d8d6300de36bc02e82bb056e37146db84db09e2139c6de8dc11b7631bc050405d868e36cc03e834b1b72371c195820f0276358c05787631b8a136c2738dbd1b761544237803500d655243fd81f903e207ac455805d1b8636ac6d684bb1b7e1a0c2e080fe815f0cac6e383471b660d2c6dc80af041e04ec6b180b10eb23fc2058c32b1b8e0d1c6d9834b1b7202bc09d8d630aa215342a98dbd1b7e370c26d84d31b8a36ec87087fb100621dc4a18dad0d06420c0d6907b1b5621d48cc80ff2a5e15bc65095ac815f04ec6b1820f00fa016439187251b7e26546dd803500d61fec40188ab10ee02bc1b18c4712860bc41638db71b5a05746d481f511ea15442a98dbd1b864d8c34190830ade14a450f40af8ec61d4c3a88dc509b640cc6de406f80fa016401982ad05e608d403587fb1006217c43b91791f5a02ac1b084450ea623d2032c06500c6083c09d8d6300b200847be8dbf00fe02bc6de806f0a9211cc15682b71b5e36dc6e391bf1f6e4c541eb83330d9e36e46d481f51f1502be03280211ff501be032802100de20a46e1406f8a9201fc031820f0276358c0578dc51b8e0ccc03787eb2a921b3c019814880df04ec6b181f91b7201bc7f840af88e6018c107813b1ac6371c8bb88b5100a56a2055c32d031d018e6da80631b8a136c0318dc50ed6286c6de80631b8a1dac2738dbb08de371c2a880ab0276358c02c84bd015e3e2429c814106e236e46d68341019e02c20a0cdbd00c6371c2a88dc5015604ec6b182a50a7236dc6dc84f109ce05746e08dbb1b52171c23783c703ea0c52057c5511ede547411b8daf028236ca055c0ab1b62371c36c8dbd00c60b32055c06306763712031c063015636c40b185571b7a1b4c6e340ab9966018e09d8d6300c601946d882a912ae018c03380650df21bc2031c13b1ac6007c0108c5d00c60aa415a82bd1b6236bc6db8fe9124a08e41ec83d71f6e151c1e780af18da36ec05590db1b7902ae2af87d480c7371c09d8d630042018c6d88243102203146d980ab1eea3dc2031c0631b8e04ec6b180211fd213346de85550ab236fc6e1847322ee22d44028215124a42dc6d742158276358c2399177116a20143d7821500e1018e010827b1b62058c1a191c71b5e018c1428cde850f3cec14742858276358c01990f30aaa36fa13dcdc7027600841218811018a36cc0558f711ec61fec12ec13b12a9090e19e813b1ac60084061854700c61f9466f40638276358c03180ae842b04ec6b1801f18ba000c01a80331b7636bc492823918da0efc1f08d4a8277371c27a8dc502761b4c639418f85e60d8a09dc4f51b8a1374274813b1b62063c6d7829d1bb5063e26e8dbd0aa213a46dd846f097a22cc7a5813b1b620cf410a80e100c200844a98db5031e36cc7b886d11b520f1c6dc83450486031210ac0e109ea37140308021050a21a4151829d1b6636d46d7818f90220d04181856906dd04ee10a896709ba36f42a884f509d236ec23784bd116a038402f813b1b5a00848e78db30672097464f881b041e36d47f48343238e15a4147818f29e20dba12ed1cf1b6613d46e29309260a36d418f8daf055e0bcc4fa421589ba36f42a884f509d236ec23784bd1f12017c09d8dad00c2007c01086f1042a011c11c802b0d3e1bb496d87af1b522494ac38f3f03d236d46d98db9041e0cda10ac4f509ba1bc46de85511b8a13a46dd846f097a3e24070805f027636b403080211b5e51540c784632b0e54ec6da8569041e1d8c1578959193e06661998f8c831f13d46e284e9296636bc26e8dbd0aa236ec23784bd115a3e3c07080211b6627cc11a8fe9068615542b48dbf06de0bc450e41638042039c7f4413d816e46fc6d7880310ee1fec42f81631b7204f46d483d7031d04f63fd885f02c636e405b91bf1b5e200c43b8825017231740fa818f077e0f641e7813d0b82171c5ff418f9d6a36cc07290131b59058e05b91bf1b5e00841e982951d6a08c464a8db2829346fc6d7413f8542083c81240e39b5207d44a540a18aa20ccc10780a11b6601f40718db1162e3ab2071cdc11f6e4c146dc83d71b52171c0fa91a481430ccc10780a1239e2c5c6d840bb8d2e1b2a058cdb303d60cda050cead1045018e03180cf1b5a01a41078db5014e029401080ab12463d9c0508dc71b7a370c45986d31e96242405880bb1b8205746db82bd0f723314389802d000a00cc35482831b5e314c6d840bb819e1baa058c5c318bd02be1078db5004201a405589231b7a033c6d680a7014a36a405785c70b9637046e181771ece36dc03282bd1b621b5c1e28007050902be6d4820f1b6a008403480ab124636f405380a3014a02bc6e18f670ab201946d882150dae323c64684bc815f36a41078db5004201a405589231b7a029c05180af01420f0c03286d71b6102be45888b51de2201409e92b9077e000c62240ab9ac6083c6da80a706860d046e38db11b661b541548f710156001c6de40ab9ac6083c6da83431b620aa46e386d5068236cc7b88f630ff601c401a8cf281430084063820f1b6a371c49180c51b7a15548bb84731b7d01ce1a1828d07a636dc0398dbd051e1b3c010846f006a371c67684bd116a20140388fd5057a3712039c3430042) (q (ReplayFast.packedGroup 6 0x9722a3c25728d914ee39f924481771cf405d42158882085229cc37b1255148e12c88f91e66142643d86b4862b17bc9dd42a7854e0c52281c1e90439138e3c6838d071648ac94144c38d1e1e843bd44af86f22a42251c7a712b9118e37e927488c3068c0d482070c55002e2a6800a889f0d2c83e444d8e3e4c0206ec0dd2469112e2fb88d911b622ac42284bb015a029c10e44498a9e19dc2e184bb2c3217da222c7a70fa10fa645687fd0976029c03643e584120d2c22f43e1856a1ac4038927d09290f76a9b8f972c350f6e076881e83c3014402681e087b343bca9c43d183fe08bc05b845e879f1234a3f43c7870245f4a0243c5a24e099c05443c18872099c93b436b81ea06921b2c0f503f606921b1c0d706bf012c04c435b810e0b1c13f8de282771f0c3e3813b22a20eea19dc59f0b3a3b4219bc6091ffd0cc655b832c854f391c1538e3c865b50b457443159c8e38f415282991b1d0c1e39f8d7a85d700a497082ec83eb095c0fa83a285a71444849429785a60a5c6c0829b1c6d0a5e15682971afd0b4e71a8d7d054238ca166c42724910af6012801904e10ae64b886b48567083490c42a38e820b7421a8326853b1d14763428584d6018a140c48d2a4909ee21c94990775097624686b2848712bc96842218d2a1c6ca01421b8d3a007400d86f7051a561c061919a842b0b0c20c420f887a07720fad1ff0d6d06661c0840d2879063e12b921c82c7133c93041498872451a0a1c5550a6e147a0a0c55d2359007e00f8df91bc20bcc6f8413f840e4e7a09ec79324f104ee25084b30b6a49da08cc439070e04648a340ff8c7202ce3cb94fc8163128c70940af894e16ec3c5914481531d2c36540a18876447a039c0ef207d01be2f893ba80cb144484d405d84ca04c41dd402d81ea552a010c0d30331007e00f8e8905ee395200fc2f905ea392a005c471232d00263c187c8800300241df80731b62000464b8848801300040328001198202a46dc80731b62002c0378da90276358c004805d018e007c0108241014236ac7e6802d006636bc7db83032a8902a664180008143109c8d8916f035618ec29d40739a660002005c0011a6a00040058c831b71002e09d8d6301520f4c0058cbd1b6d01966268db48003000402e806f0276371c52682ea8017017405b8239051e1ebc059813b1ac6007c62e83d307ba36dc63682b71b7601cc6da400180ba02cc09d8d63003e317400580651b62000405483d307ba0f946db82b7056236d46d78239014201cc6dd40a980ba04ec6b18f3f1b5e0ab41b540638706559a000c06f1b520004031800981ca0172000c00b00ca36c4000806f1b520174063813b1ac601647b6800300661fbc6d783bf01fd00060378da900ba031c05b813b1ac6008403e807b015200040048db31b5601ac21387fb104a40f47bf4065815e002c0378da900ba02c403281e902850196057806500b902c60378da900ba031c09d8d6300fa01ec0548db31b564b0442b4065818e04ec0328d62815f142402e400b801602bc6da400b816204ec6b1800b055a0a8409f8daf047236c2005c05d018e04ec6b1806f1b5236e40fa800b0dea36c2005c0b10276358c00580331b5e03fe11c805d016e0a32005c06f1b5236e40fa813b1ac6016402e80c71eda02c46dc806f1b52017405b807d0002002c6d980ff1b5e08ec09f813d0ff63d8c0a093151b6105061e38280827f017405b813b1ac60a841468db0827b0174063813b00d6358a07fc0b100de36a46dc813b1ac60ab407f8db1078e254207fccd9016302c46dc40e38d0203fa058c0b1001200041df806f1b5207d402e80c70276358c8e5806c81630efc0378da903ea0174063813b1ac6016447a8f8d10823de40378da903ea0174063813b1ac6016400f802101ca039c6d68db51eca11942248dab1902086a050c23918d901be02e80e70276358c6da80b11b620a8403787fb00ba031c12e406f91da01bc0508dbd0bb6370c2e88dc10b8201740728dad03da19dc1108652814336d405080b180de017405b8c5d029602c46de85d70bbe491a058c06f029636d402e80c7016e04ec6b180b10ff6565c61c40b180de052c6da85c100ba031c05b813b1ac622ac0588165262a37046d782ad2b2e04f436789f1098102c6037814b0b8202c46e1805d016e038c367829281c7153c45584c08163017409d801f01ca173a037c05d018e02dc059813b1ac6007c0108c5d02a231c40378dbd015e36d40588db107c60f5c1f483e11b7236dc1988461056e319c3fd8803112a21dc1b080e31b5e08e46368dbb21b61b3c8df40e385e2118419883bf00ba02dc1798db304820b9c208844a816301bc6de8c61015e36d4197813b1ac60a840378dbd003e00840a88c7100ba031c3f240af81ce0172037c4d9003e00840a88c71077e017406380b90276358c62e80e501ce36b40c28db507ae0f541ed83d11b6236e4a3c82a1065e07ac3678b4c80cf17cc2fa8b6e80c707a46d6405d9b8e01bc6de806700c601746d8832f0276358c26d813f1b8a246c3b186d50eb5019e0378dbd00ce018c02e8db1065e04ec6b182a1041e00842a380af01c636e48c88db31b8e134c6dd803500d6136c3fd8dc51ec61b547b840af80de36f400f802118e205442ed82211b8502866d8832f0276358c150820f1d5a371a037cdc70276) (ReplayFast.packedGroup 6 0x31762d88ee690c338ac43086ca8a87150c87c4c538182146a626cebb1852302c2f78bec988f1d043528c4585b61cca61cc43505ba407a5ffc59f02092fee2e2882697f308142128e1497e3034415d8fd121c12f3e35186a512492d867e087ba969b1e5481b4b179d523a3c3928ea68093012425a4b0d8f0e1e1431687c30e652bd67528e9d1cf12ade32d92389437154486d4a098b8e54e24f9c6431fde54e2134c74b0e3e09a4a78922a85730d4c12a82b8922b123448a825c939751ec76249578f121e34377470f8c1e1c3a2e8c58903121742448d5d10ce11b8e21e89c1112215e437148918fbe27b241fc45b243102c630780b08dc710f49eb46df887a3ed44f986df11123ed44f993710dbe282421c84350dc62d4c502883e90a317b40bf483f8f8e20fc428810714352146609846783123e8443c8881111620f47cf84671e6d20fe60981890b460434a7f8af510f222045968f21111620f43d88ab68dc71f8436fc9f31f6a2e7c9b889f3172a27cc3718b7d0f8e520c4f98ba713e61b8c5be87c710a22eb48948107297a21444f98bad0d1e0bc476f8a09275e1b7a371c5a3141227cc21e843905e23b7c4e0803d031222447cf8441161a1ec48f0944911ca23ac43e883f12ae1b8c1fb821113952c364f982f11dbe282421e89c10312168c21c803d11223e7c22087a923c25124472887d1cba255a55dc18912a9295e563899b03122afa52ac95523aa23ca428cfb508724eb47da89f3087a4dc452a87ad08720bc44288edf172a2e7c1bc818914ae00f45be8891083611048f0944911ca23ac468883f1e5219e43714891911e2244468883d11d23ca437186772891295e4f982f110a23b7c52a9371172a06241bc896f1f6a1f1c2c78b9d2aca486491c8ba70882192c7cf8f27146a223c3ba936c90a33ed44f98435159e29549b88fb513e6295c55d87e112c6304c0c48af510a22cb257ad3611e56255255dcfb508722aec3f08a049577295c7da89f326e229543d6843515762b3e3f08b5295773e8443c88811e42222c41e8ab703124fb255bcf9f268a1104609943523c5295e7da89f314aa1f1c083810d0fc2286e8948bde90a31f1c3e0858f10a2286a52ac43d1f6a27cc4f0843d27aa27ce3ec89f2939718240a5817f139600942cd80f7066e450a4f9ca570fb64dc47da8b8d0f8e520c5b9858714aa10f44db8189141227cc5ce856f16c62adc7d0887911023c8441e88d5220a475c0dd4ab79f6a10e45024a579f6a3b847da87c514ae287c5ce4a578f8a3ed44f98a0914aa295c3ed8b990d1e1b7c548c2571455295e37e8a570fb62e6252bc6f90eb62e7252acfb5086a1f64526c7db1679287e38e875a9437163c8948603117a249423a85b694133ed421c93ac93ff1c6c9464215a49a0854af844a5894a02ea4fac9b70bea26ca4f9cfb5087a10e44f993d3021a4eb24f9cfb50f8e041c894939293e3110c4b8426984d21b124eac027003a04ca4e5c14b02fe55bc0228132932711d445e4269a24e09a43664979a9e2504a4bac4db2c3d25c60c4858712b120e641c884492b33c94ac7483b8bd253142f348399ef2209a1cec58f22c506de0db883b107221f479091c30739255e01e8fa115a52556221958e831f0de40c7495386f248724a8c40713fd252e87c831e92931394269928a92872e943ed8c30927713d43b646a18f121e0c3c786a0926b1f643eb8bfa926703f465f446188c218c2498c7dd1799249608b8127005520a60f388288e1f18dc38747eb8a761faa19bc7ad066d24760f3902887bb00d41ee43c38a9e0f0a48dc7191d0524663ca8992885b10d421641df8f36077a479c3ff1d0123b603e95c68cb318d432c48558e765562111c6a904451d6e42a92188c8715246b740dd8c1e1d6a030c06101b903fe3a680fe87cb0f8c1f2405d8872017224ec6430939236e34e95ce918308fcab548bd8c065702459c5c32a812276300914086c7072c1b14365837e0d9244dc73d213122663d494b0912f1cec86f487b84063d1243ac0db2bfd21ce31e94c090cf10eca4f4865886e53b242cc05b12f1215e32094e890ab35c4a5d411b8c8a046a429c3fd287121461c593e0909309bc139823b2b75035e06b92ce827f18a409f482d80a23cba414c0cb2925209e0f795a290470bd4ad2481b840a464240cc34b05251b9634786fd0be21b9240bc12922512056307913c901f199c31b92f726c644923f8c68f062a1bec9c7825c8fdf1d1c86047eb8a521d3492247e58f46572a372c6e51e151d762c8935e8eb7049c25485ba84970a241254759ab2241ac2dc4755824606123a9c60d22391c563d593fd071211549bf470fa2b6265489246f58e9a4482375c48d0dca4eea374c79522c91b9e22d924c8dcb476c46946e3821a06da370c4e902f91b7e35a91ff07411b4657a93cb1412102c56743f987f22b4457b840115750fe61fc8b0f080e2ce21fcc3f907fa2eca35bc7ad0bcd1ab62069569024a3cc233fc66b0d5a18bc3158205175119a606286690cfe1ab63e18d188cff18bc31590c90f0e1e2c9cb87d522e21ce232ac6690f99194e32185b68ca343f4715463385260d2c21446158e0652221d0c3790741177e21b819b1e0917661f783f106960a1a20ace61082a39b214ac34b0529175e3fb84c28ba3140490687268b9f0624ac745cd8d1e))) (q (ReplayFast.packedGroup 6 0x221442945ff8b0e52b47d0439d8bfe0e72766c5190e611d163a28ecc9f7304a491340b38c7e02ca7dbc37b058e3dfa7d8c64d1e353eae1928eeb1f4f01341394fa38712082c1038d3b07e93e6e9be83f49b8f1cec6e387ce9ea748e47a992189f330d246bc4f978e76433c3e787d30f121e146bd842a9f2b19342c48f1a9f170deca484f87858e4d927bdc1890b123dea7c0c37708c53dfe280858903124ec430e4f7d8c7a1834a7d87871ef935463f78d509efb35ac7be4d518f2a19146a84f7d8aea3d1a6b5c6651ad53d6e21b8f5a912348e415988909ef748348f74f758f52199c3e84d51886e35426e3cdc71af13dbe0c4945c92b3192c4ac4f6d83123b127a9c20d1ea6117a76ec0b71db919b633680c49ed33bac1394f67a99a06ac7b2c6650fa13d6e0918645045218340f190211955025621e80948bd708242f54cdf840a50a242bc64510ae1d4c091860d045232ac345804f0a7a492466f4f598b0a38d27abc1a506d60af40314f5581b20272653c68f0573021c15c496392c6329a7a6c96326a9167e4b1859e8b3b258c2ce46ad92c61ab2641c963190531de4b18c76979f258c5e7482d92c620b2492c963124909a64b1826892f3258c4bc481b92c6206a1e0c9630781138e4b184e284f7258c13d433b92c60cea1e2c963078905064b181409e97258c9734f4992c6516209dc96302750f1e4b183c69e8f258ca4b4f4592c63df2636c96318d914be4b1852e9e77258c9324f3792c6449a798c96326e93cbe4b195a09e57258ca154f2592c6553a432c96310c93c364b192cc92bf258c4af486792c6219a780c96329953bfe4b194988ac7258c2b148c792c6231a77dc96324ed3bce4b194948ac3258c2b04ee992c6507a76fc963284d046e4b1811a9db7258c9154ed992c648d2408c96310213b464b191909d97258c8c14ec192c63fb275cc96321d53aae4b190769d53258c805494592c62512753c9631da103164b180c49d4b258c760402b92c600aa74ec9631d713a0616e8e809d1f11048674e899e460b743c6878521263be409f87cc9d07243c4824e819af21f3237ac455214102ce3a680b28cff196c897453b8dea14ec98b46698dfe270a169c9630a220b4c725867f05ae15dc3344e4b8e8a1444169830704921e146ed4e478fa61f343c387850f5618b48b8942e9c7b196c88b8d8f0fa61e1c3d5942f22e255ca71bc24d23e538d634787a123bd38ce864862e8d572b543554e15a08a2552708c18914a938263c4878d070a1f3c787942e9beb1a4c9054df192c61df43bf87cf0f9a50bc42a820d2679261e706877d002a261c916823b1bae37861778ddb86921f3a6ebc9631c1a0054916877f0efa1f3c42a82d71f361f326e9c69d1d95328e65191f2812b1d3404a83269ba3476412a83531947328c4804dcb92c644226e3c349049236d4acd4dc58c2e49048f74d79a12635e4a174dc392c648e490c820d0f4e1cec34e88971c5257442f48db50a3646449498ecb2bca00741b480f10f823f726e0c94f1ae136fe28091569b7b258c39d8d711a321cc483b87850f9d253e4b187ab129e49326ddc107286536e632592389b6f0094a404db58f0e36ce64f87cc9b6317a4af24daf84ba0dec9384dad8f421a3c8224009886a00226d5c09f244a013405d4da99b52109c87d4da98e7e144439a40658c721444032959f0c5d36564b1859d2aae00aa6c7c785222d361e3c88d8192c640626bfc603229d35f631c90169af704fc3984d798d4655726b8c73b0ed935be32d868a9adb00d406791849ac7258c095949a9aaf11bc2484d538b0a14e2050c12f01421e3cadb4d51a2b214a2223c7410e6509f61bd827d088e0f2268fcd1f0775352e347946e8603021c1804d358dfe49ca699c6ff24f534ae3c9873d0f91347e3c792f49a2b18dc8a44cf79aee06d46b44cf38c26146a676c8f90ee5337e0ee91bd03b1261e21e80950e9a0ca24b7c0a300d925ae7ab882692c725ac4b789630fbe15e44c34cd3825e10ecadb878f076d25be3ed896a853f0a7c6c3496b92de334c3eb896a99b31d1c0594cd38af2258a663c48d0dc9330634e9292997b17c47854cbb855a3652004c741001244ca65bc5911d7d297e3eb87d914bd1a861a486a099671f745ad4cad82065112655c6450b7d02be30780ae994f1e549a685b110592a7e34d82390d8d2a6e22e95d295332a6454f85f1153532966e98dd7036a06bc6e54ca390e25392650c0870001198622a87ce878707dc2e58d1f078500368d2800d0cc1327e312855d2989325e5d387df1861307e3ec8c1e990b08e46424c95886a10a2481c9030db90d761a9835d1561323e31e85be942328446478b8b0806289a647c40107fe294a646c7d7146528465088b2108162c0a644c5a70891316e11c8c5b260a3216a5b924c98b7486462d9238990724942dd43ef870210341f74b718b122dc224ac5a7007e1252640c02725891ab663886ac8b3f1e442cec59f0b3931de19b8599270d083e1148641041d16762ce802a942731dc5988a1308162c2263bcc7714ce0ffc5d34c77880610045164c7596722ecc2218b5a98e731cc63a89a30806270263ac3ff081626aa639c989132210044c54c71890645f2637c991080a2702633d1a115ed318ea738b6c949717c42fa8a4a98c329bc4fc83591469317e5d28f991765) (q (ReplayFast.packedGroup 6 0x37fe24387870de536e67da8b9c995b407428e80c122be40925fccec717392fce3c78bf92ae52ebe02984b4893b47e45ce411d8f1e127408e42438b1214e208ec385023a090c77f4b7188b2115c0624adf88b253742224a2996e22dba3dac4a9093204743d9ce9d29f51c163e18791269a32b223fcb831c162dd2097c7d7025d06f622b9218825f45047da87b30fb61ed43ad87050c2204bc0de82290c8215b4345861116d62ebc32d8b93165214042078ea0825f1f6c382812f02524c6462f412f8fb61c1462f87970fb61c1437c90630d2a2a8456f87a7156e28a43c882290c8210ec23f8ec2814304bc05095b704d643b21b9c31306e511fe23f8ebc97c72e9437e8baa95cf009c28e4adf8fae1c140de914115be2a8451486f92bae18449c190f10d2a1e5c3ed87b3266626fc5d78b6b0f4e128c55b80870f2253146ff8b9295bf1c147f84aa797c61c2c5234a298df228a2550c26b0441285650a8a3308062c3a514ce0509923bfa2d7c433168516ae28090b4880317c42c292d8837b06f48a08a290e0a41da0dec5af0fae1c143ed8401037a2b42200c70516f506f638284010b563ed43d987b50fb62a9c4df9571021a220441e88d51c163ca45508bb917e606f432d8635042245b2553c7050eb62c3a2d5c40121e21c143ad87d90f6a1ecc5ee8aa716562b9c5e089df010e55c40868881000220f446a89d522323ca42d58e0b264e061c608858323a224d24a1c5f50be22b7a387c0db2079100637c840122821c3c3a5915c8e1f28a4387856d0fae1d6c8fc8b1d128528a631e86f90f4e1f343328ea524320d2c51486f10f16134c90149438e0a1d6c3ed8b6b174a2b445d78b0f17262e2437e869106ee162428090b51b722eaa387c65b0e1d100620085af8ada4502200c7050df210043a590770f4e1a544ba86ec88031f5c3d9870508021d6c4a187db16d62dec56889bf161e12341bb85aea2831c145ce4cb7996e3be257dc37715f510063ad83f90e0e100289eceab0f99381e2c78e06a277180489f5137865e55b2795c3831e5544be09483ba94531bc49a486ef09a628a2894c4a900a216fa191c66f0645449e26e8c5b0de13cae76083030329067621a802700323cac76f82d5033a0312809c2690872099c88181150775389e132812500c5381e30090cf0bcb1ea406290a50cde1792382c57920261c126ecce072652376471351258d26447e2808f86a23718843e946678cce1f325ecd3df17b1442622c95d2963b1e6c58e51038f1a0e141c391019db6451281bc58723e1409e9b1899509f13db681b86fd0e1628ba60ec5871ed92916522902714ba3072669c12f0876334c1db90fb8952126477f4d638fb6019a104c20d0412178a0c8c2631d4e358c0c85013923615e480950f7825254624d3c7d9134d3ce63ed8f388f5b183c8ad41638f5a058a7c3c37b1f0d2c763ce879f163943ce3ec89dca07b40f419045af821a16ba877c12900c543b61318e9ca1d70dec7bf50e9a03a453a873c74d16992fe632d8bf89bff14046ff50bb8c1a048c85d8caa97f32fe43e850d981b6142a5d1ca8d17460b1c59f4225844a05f2866c7d9172d431e3c987491d8d430e3ed8a32a17b445c7b350bb8f8a08a481090dca1730b1c43c888b242e415255cc4d30de110069d18ab908022b2a85bc20b0ce142ce3e38814a15f1b9c3d58f651e8d04f621e813ca15b03540f150a98fb61f6454550998fb62d0a7edc45d1fb53f863eb8fe081b303641af483f907e42067b28ea48687473c1a1475b8eb641dc926908108b6117425190978af6031284ac04d00a2078a844cf0d03c542167f78b9ca1032e743adc75b0e8641ee37c894f0ed941e6253944c8e0b1f6c3ec8a2b0e0a2e6283bc7db20c7418c3868705175541c654d90698dce4042832c68d2701418e8318a3286df02fc05a836ea0c71c045174343851e0d0c1904ebb816e030c2c04a4b9d761c3451fca4b147d416e74e905a878304741e0505b924a53ea828c43f0dd1411e8e78732a07f129ca0444218fb228121f5c421051d051e0a3845307d5019e0338b810be22dca4e4d3b9139140f628583248aef15dc2b280c49fbf02e4060822e9ecb1eac22e8f649fa3183c8a78fdf22b5298e8a792e90c6e56e4869954d0305281e31a87c88eb71d6c503875b0dfa1c2c5314a07940e1c147e84a078fb628b24cec99d140d40e622e9010a04f17d48139582948b1bf43858a5d0bea291281bcba10e0a28b2819c029003a09c2814d0b302f5409e3828a42983b307452d5025a5d2157480e4c1d8e0a307280fc02905cd09261248734a03b164431b846101ea18c280cc45d08b6404280bc7950b221e423adcff10df21d6c3e18fef2027104c3ed87d90e1628aa808c569201715f40624bd9a2762f6251fca3f0be62902802c45b018911463e2876c87e3114422980c482630fb41f8845121490476098811ca0030c847d383249fff00547ae4ffd8f861db27fdc20d01891d5611487549feb18f47f74ff19fa61c1c3ed8c5e9fdf20fc7e44fed81ea06a27f3c7db1711308e3ec8c229fc71f6c5684fe18fb626fa7b7cf6f1f41047608e802a8cbb18d4345865d1d493f7e24c89249fbb0e34a7c4fd38fae1f6c5d24fd18fb62e827e7c6410d163f363328ea49f9719047e4c6111ad63a9260fc7d7183d2a3e1268a8e9f83) (ReplayFast.packedGroup 6 0x2a144d982ff05863f8c98584330706115c22c842f030e3d5c0dc82110cb928a654288f923e6095451249b98fae1e7c09784390af22dec5c48a2d0be23b0a3dacbf5145111fe20081df012a18340948fb90fae11fc3da8b8313722e3c5d28f7d0ae62e8c59f90eb16c91ed630681290f3e18f42dc85bf08fe1f5c2448583025e334c1bd81290c7a1e5c05885790e9e49b45a1447f8c7a16e42ca878f0f0e16fc3cb84391a3e097c63644019cba1ed404a8401159626e45ba8cab021a220446a847e8803077c3da87d70f3e04bc2008ac515862b442f886ab220d10063488377243a095c5128401144d32ae56589b92ae22dd23dace5d0f69243e21a838e8f6b02540ef87d70c7a18343cf812f121e460c3da80b1244e4bd42df8583091232ac66989b9174a2d945c78f7d17463dfc59f4cab86ee3e8c7be8ad0921f1f5c31e860d0f3e243c97a85bf0b0612246558b6f19a71a447a74cab8c7a1e541bb8fa327f62b42487c7d70f3e1ed608387b5121e2dbe2bc8ba4921f1a443b9848906fd1ed6480888323fa122e2bc8ad086ff041c31e860d0b6e160c2bc8ad106ee40d48fe41dfa3121e7c09781df0fb22e744b289611702246c3a1871f15923e945cc8067272628ac13f92210ade1eec7428b63127205dc0bc88cf16de38ec6cb8cbd06fe0df42458d6c8447099c11181490f1a0e1c4874223820e049408a8e0b0445077e5ce87b50f3e04bc3ec8ee117021a440ef806727261eec2c28939126e14e475089cb88662cf20efc6910f3e04bc09490f701622e345b185890a0232ac48289390f76077c5458f87167a10cc1c190ef1e1243b40c389cb23e5077e5b185010b121a443cf84390e8e287c5cc8a2b04fe077c2e18737216a23941ba88fb1c6e44ba655c6910f3e23e429c91f3167a093487747b58f6a0ff49d647b5973a025409787b50e3e2b243cf80670f7624e43a193ad1e66019c3cf837727262dbcab889b4959302bca8a8127022e3cda4a6c24d24391ed63da812f1956253456485f3158932ae5cb85f3170525363ec95e714550e3e1c782d9085e06541b547b58f3e04bc84f4095812a08a432087b507ee2534090843b03ba45d4308817e929b27ec3dac0950f6a25340908641045210ec0ee917502421904114843b03c6184408c817d218e03524a6c12f012a25343da4b6f919e16147859065125525364a6879f0af22dbc516810712723ccc46791fd1c162b124bcc43710ad25362bc903f2c151ed604a856d025e1e7c3da80950c8208a42bc8a2d127a241c49b89391956253421d897903b932ae3da809516de253608381210af21e7c0978a2d129a24e2516c7bb0be23faa4a6cf3323fa25323dac0950c8208a40978a2d195610ec0ee91750452190421d81e30af218440be87b50ada03523dac43b2c1621cc3da825f1a3d32ae0978095145a2dbe32082290c224d0c8ba81dd03b215b4345820b237a00640a84a2d824604845ba8ac32bce28924bcc12f012a23e44718b6f0f3e25e42f88b8316662d7a4bcc979030e238c2c28ea1174a28b45b286151d8a2e8455b8b8e96df1904114875302461834913858303c60774655818709121dcc5c78ec50a7a2d9204ad189012925e65b78b82812b025466980670fb22dcc5c08585025e1e7c3dd8939119e24dc7858e0b173a1224083891b228a2e6434689cf0a722b2459e85290233099c08c81490f1a243e1c28edb0151088e3a58f3704d225e45bd8a250e3618545bb409599a61f64097879f00ce1eec49c890f11f22dcc5c08b970d561614348877323e62d8c29c8489049a2cf404a822296df2d7c56a8b6e99a704bc0918cd30bda4474655903f0b0612243cf87d91dc22e746a88691167a0dec7a751898806450a8c3c591294e4ba2669c12f0f3e461c49c87bb0fb20fdc6698330a30f5024244875d11f2238c3b99487207e2d945cb8b83240e2e3a8c2c63d290545fe0978a8b170245fc83a86450c6e2d8c4db8b8d010e14048ae871f2a2a226487893991c01460e5628a871f662e0a6dfc48d1b7d317613384a718b93e8e1bb8fa2a2fb45f4515517fa9062e028bec12f1592579c5cb515d8fae12745c4515780a24baa8a8c25713993d269b98f48a2930c9c9d48328a28f2dec3558b6aa2871f64515514189423bfa89bc27f1ce5449e15091369e7f3cfcac3930aa23318d466c50ed951609545154a83a1da095454286ab150543b651286ab1445427e3dd89391e66427a4f7c9ef2c520954538509f8fb24eb47708a2b04ae4fa283cc7db0fae2c3a831cf11276540962c38538a03b39645ce4fe396760b1c5424fa386f62afa336c66f0cd9219e3a586c70f1a50dc4334cc38c964f3262ec43924620f14054878d00b90f063a594f529e21b3425983c097e70324661475589ea449a229c4531f45191e30687548a77191c29d48238192208a241c55d090524ce3c48bf28d431c7c83c41638e36058a23cc47918b9108e21186a087bf0f7c49943e180660f821e3c797078d33162a88cc49faf07c47eb4f2984765512661c03b213d23be0f988ee98f3034c63c44838906330a68bc54f1a2d3ab63a092ae867b0cf475645e181ca17824cfc2a125fd138e38f84e28a8b1f6c3eb8ba50a464cca04ac095133e15124e4c7d71fc5271e4e485f50be6271a761c939126e3a8634885852a22523a702c7470dd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7e2178b3f06d52d7605f82e9167f10a4102842e95b752349b548c98966450234fcb4716da2c4c54b92a71795143e34f88c90dd9121e3c38785090d0bae35182eb0a1d2b6634f8dfe95871614b074ab58aa212ea4c2c18913092a862c38f4e9517506c1904a858f0a46aa541c73f0e6128b67808730945318d49e04a238fba2ff45a98b2d1842304c612837b0b1238d2509c97118251ace3598be493eb2fb459c89ed183625c45ad450f8a1e426a2f9c5f31795272e2468bec899b133434e919a8be72fac61985f3185d26e624085e69287250c6b249b38d8229b24b6ccf71ae5250e652829b1bb1245659687dd1671241eac3952e91931e1c24346d791921b5436b8e9e919339c43698e7a8d4b1a9413848c5a5d6214e6c08732902b09fc6ec47e38fc636746c682a11ca51f8e7348cbb1c891c667208de705ee398215bc30328ad0a9615b82b1054a38fa000c031005e000236dcd991b4a1c946d146c1947a140452c46b393ca2d5459889711829194e8b485850f4a0dec6fa45f38df61a3c48a45af896604b468a44b98dce3d1a258c0270345127e3d5911688ff3d2c79d44238f361e745c243f996c612345b94023804641e42bc83f888031a4ca8943f980463ce2084c61102110f2e31a8d6e86fb1dd42d643318e8e287a011c023151215e4011914c84bb1a343654223943e2e6204ac2670e9a0eec04a878d093d025613383bb04f61e342584023812a008c6dc41df8c06163c32940238ade008a08cc7190ed9008e04a8fb5004502a63c98e5880471f6c0978095015204640ef822313ea008c3ec8b7316c6021c5ce825d0796246c3a1871f14563e945cc90f1050b09fc6f7425d9666123447f88c90a5a140412e42238232077c0978095015217b43ec89b715162d8c043880f11322e3428f8501044604a440b913f091248942968e01118a23ec3b98ee10d8204ea111c095023204bc3ec85c122fe088a0efc7db0152046429480951e5a1e7c09780230fb22dcc5b18b3d06f60b1c0ef843b173a0a141e587430e3e440c48d8a2b1f4a519c5cc827f29a2398a142c48d19a6161c12ed3711719077e08c8529025e02a404a8f2d0fb22cf45b18b7300461e7c5ce82231132536c48d929f17322e343498587223d04663ed81df02320254054825d173a108c66c425d8bda04a462e8d7f227e122409787d916c62e5c5c686910d6614049e888fe83bf1f6c054812f03be09743ec8b9d0e8e287c8be8b9904d21c7c2078a2b004a0fac90f41df81521edc04a858f0f2a077c3ec8b63172e0fe45c68b9d0a021ea448d8899081e28ac5cc95470a3e44da0efc6a903bd04663ed82850242025479680a9025e04641e587d9173a4e4c5b187a919b218ecaee8b8c850b1f6c05480951e5a097409787d9173a2d8c44c917d050a1c7c5c6851f1d45097619885f5156902a63ed80950f3e04bc12e80a908020df43ec8b9d12362e6451584030f7624dc44290cf26e2110432487e5139648221bec40104ba1e4c04a86030b1e04a440b913f094212cc09d8eff0d7a4eca054c0a904ba02543cf812f0a523cb41be843b2286100c3dd89390fb22e749c98b3d123648245cc863b0d2640945c6437d812a3cb4054825d0f3e04bc3ec8b9d275a4e4c198891b11321eec5cc94db126e1a4c4e7929f06f902a612e80950dbe02a42008c5d173a4824211d3710c91100612e80950f3e04bc3ec8b9d275a0cc4515891b0f762e6449b827f110a3a3c42943f98e961b7cadf40a9812a1b7c12e879f025e3cb41fc82670242359c1dd83f70f1a1eec05489390912233c14287d929a64e4a1fcc0951e5a1b7c12e879f025e1f645ce93ad27260cc448d92090f762e6431d89370d26273c1bec58717190a163a586df0f26387212ec1df012a1e7c09787d91dc22d8c12e93930d56100c515425d8f3e180c2c781290b761224515877308063b22111c7d91dc24eb454583311f65077e3ec917c812b1f6c04a410984521904090843b21ba04240ee41bda2e21f4a0dcc78908461f3a084c0d51609027e4a18ad90be62b6a04ac25d012a100c64640958f3e02540ef81b904ba06f41fc812f0fae2dec5c48a2d127224f448387d716f626fc4678e0b0212041c65e803f0b0a17c43cf861104464ccc14293830e362a8404f8b6b010e380a142ca3312d226fc4b686a917561a4c13f892b0a721b741be8b4309721f8c219828500c6228c86393050926027c0438dea87f318f40948814837b097404a879f025e06f43eb83f915a22dec4df8a2d1e6a55c21bfc7a712661e420dec25d0372077c04a89fb0c7a1e7c25388150f5a480c08385830f0e1f5c56889bf17260dfc3e686930c962eac7b78fc9037a2d0a12ec57903bd037e7ae89a91e3e037c9b541b984ba284c0dc425d83721f5c50a81b90806077c12e8a110f6e04bc2c289c30ae6288a12ec47f0372100c51241b983be06e43eb8b6e837311fc200879f025e1a443eb81b916f62e2451685850be224e449b85390b5e3a820dcc09503be100423f89b90f3e04bc0dc825d120a24e43dd85f1136a2a1c51386db0ae62d7a36dc25523e6240443888ff11921a4424680870a5a0bfc280872516fe1b6c55b8b8484bb1a4447c91f304ba15cc5af85f1150506e609789b3150a28a449c87bb0bda289412a91f311fe240441e88710372021c2b98b5c8373) (q (ReplayFast.packedGroup 6 0x1ce431b914f1a2a537cadf817702f248941d69137230e061c99393d70c6e1644230802505da0a448a58a9516222eb45a28b6d06b62ec28a5c7e122832cb46128a5516a544de723932f027e241c4a193d5102944be01193f2a24b1ce49f9911f8046447634b952f223a1c7cb11511da34e53bc17351078aca1ce45ce4bbb8bde2eea876caa9165a30946f28bc28e7315e439c856d0e42489c31a865b0c22445c1e58d6b0f0e05cc71995732b02553480684f88e731ce42b68c338c6a196c3089117079635ac3c38e330ace2b9cab947398f2e1cf450383ad1f45159639c8565186643ae2b789849f631a3c7d84c05984a374461049858f2e427c0118da5130a1f84602509f8e762dd43c2942f0e62314c3e9855d2aba19c401480bf05cd3ade37f8e348acb1ce42b78564983330645ac456598661ce42b280231b4a2ca46b28fb706a602bc3249209075a53bc14888891cce30643f082c718262cb45fe90eb178521ae44480231b4a0d4c7338c1929ca0b1c4358f2111161a7c75b93d9165a481c5904fb794b229b44c88a53142e28847db8a3c9833306459b45658e861594226509b98322d624f8ca591492264450b89f1144130ce2bc873893b327644e289d7135e27a44d589eb119614043d08f58983330647088c329ccf2d5c57e8b4f168e2d6413f8501010e399c7aa8de89acb2a944fc47398e722e72556cb95174e28d454a8b11175a2e2c5a28bb30b12359239cc739155a16fc6d68c97213628d454a8b11175a2e2c5a287b51acb09546b2509b8e722ab42df87598fbe36b22dfd4fb0c1a18f43c385bf1ad61f343ac9099a1061b8239ccb9d155a0fdc39c80b116851ce60118aad07ee2d0ca7d860d0c7a41f43c58db50b7e0eec02a92eb0e712d0e6528b42a0fb1f14a7d90658f163f8e6da8730955b3f8c5ce4aa594fa2ab454089991c222a92831c17702f225b2822c9e1207f2744811c5ef13ad3f8e7f183ad218e38fc7f183ad0e7a408c81f8c1b176629bc61a8b5b167238444f6503fa18e4fbc982836d0fbe28d454a89c116222eb45b6903586ae379613f80871bc940965eb8b1917d229247088b48a0474c141d690c727de1e5c8b28feb8c2237ae3eb93330fb641e46528a33137e2dac5d5808704fe37aa7f1cb9d0ada3eca7edc7df14693ece7d18e3f804638fa7d1c0bb1eff139c98048c5857a23120dec1bd2a5d3dee4f687dd13c124c64988bc29eb31a4c7c34f478df2226c0974dcd84fe06240438dcc980b2aa45fe8b531826309c4f08f7b178520565308b2d184a20544f04a858f2e1594819856f150915963cb82630d2e54bc2b2851518093ca6a97955d1e521f4a79dd4df206515962b28a849e6b11649354f1f9672302c61b8bed0b9e0dec2c287a50d2241126cad5f12472486416b8d949e031e94a544eff8b2e4eca766c38308664bf41b594dd0fa53b265b78b9c9d870dec8114ead984a3d645fe4ea3a6462df2750c7ab1fb5394e5d38b55185a2f945988e53185e452c3d1837b26cd398e7318ba68d67305460186b30c9a308274fc9e9180e305ca8d8c249d1f2d143ef8b5a9b5b30d46058b5b17da30c459c85cf0b0a36b22e7c9ed16b631d459c85cf18351ace5d38e630d652fe63a68bf89bb7376c6b34e85a2b22e72734c34b219d38d65ab89e9180e305c59a8bc91f6e2ab255dcb5713d2305c55d8b349397272c5e64d6586f638d24fac64b1aca27d2731cb5508862cc258ac5ed082637fc6fa88ff272623547858b149ca7394c5984bc5978a30bc5aa89e5166230545558fb71805394e6178b55254e2aaa722cc0717d217bc6124985978a2d544f28b31184230545558087130938fe6d28e3b8fbe367271bc3bd0f8a1cca705c7a90aea2264062459b8b36418a16cc63b2216066c217956105b2167a6d6c37b1b59380654a8b11175a2db45a287b5172a2ec43d191249b1b196c8f2878f0f1236326ffd337091a4e4a6fac6b923461a3c6194def8d1e37262c29210852b0a543e74ae795ce55326e3c785285d369654a89c116222db45c58b45172a3edc5d84da38fbe2eb26cecc37179a2ce46058ab113da306c7db8b5a9b331d442e84d97964e2eb26cac66508bd09de13b87ce9acb1f7c6b28a949b1b42f4ab94d7f9e1e1f3a698cea5173927d663a89f4840b1ccc39a86a30a35069e0d382051a6106f63e381bd0c59314e787834908be00a46294d659aca2db26b7c7df152935b63ef8b6c9acb27045888b45172a021c6b245158a2a1cc2151cead00960a8a6b3c7cf20fa1f326b2c1891b9123263cb88c92849347e23d92bc99ef1e2439889332b3a1f3265ed55d0e6132ee3ec87db2726104c5c083f90dcb1b945cc4cab9b023b3401545658ae61594602942f0f0a1f3caf487cc980b469c78780bf28c52a165ba8ed315092f9eaae851b27161f4a5e3cbc7180a01bc5f34ca58fae1f6c5facb7b0be22e225f1c7db0fae41e45b58b9316f62eac1bd858717531234b074ba58fae42625d1c9330796445c1dc8ba18f0e432cab94b8f8f4e48e422787ce8e032f8c383870117412d0e7e987db171e1f5c5a14b8f963a1f5c5878b9317562f8c5c4837b0b121a3c94a92a496ff1ea49b88b759b8e1f3233fc7d91679019632d8d8f0cfe01945d44b738cb618d45148d9496df1cfc7634b4d8e7e2d325b2c69d28a52d8e7828b5d06d5) (ReplayFast.packedGroup 6 0xd663a4878d26a5096e030825b22062e7219dc0611c122e7212dc06112661aac19d93ef00c20eac1d483a5070e24cc0d487970f1e1e24aa38e090e7a45943e4848f0fae1f6c6f589bf142a1a1412d433b80c20cec49986aa86771e3439e8cf701750bfe5fe8399178509166048c270bde2faa03aca5f080641ba030c245075e0d643f8833b10b213fc0308e4b0c4644ba030c3590fe2018403a8245075e0cec42c84ff27e20bfc31144ff974e28d42b28b7c85ff4fc427f93f105fe14645d7873b024a231418284131bfe095472b48598046392c65d47f186b2091403a8061020e2e7488e86530ade1fc2329c023173e2c445d68b8b168a2df43298bb08fe3008c89784ff0046576489788890fe20d4c99b87e1010e2cb46128df304fe4c246f3481584c644023f8c02306091ce625380ba875f091419d90eb067615bc1d743b580462cdc5d8909b13d50ebe1228359067601843249209024a045479b83b31f090d66094806086772e74122c061048a184414ec3cb1742445a122c24500c21e5c092812906760ecc982903325d609c411f8359053a50bc01185211ca605fc6d28d6506a627647338c191ba238d21acc33b260a0184094824500ea15b47f695d902e62ab41d78d64867715e403a83b50f8e018409482450c2235ac83595ad0e420db40b98aad1b5a35941ac8c971d2a388472a8e971422171412a89f0848b15b40308075048a1aac30883cb1746432c19d95728d57008c6d287df0af23672352d02513a1091603a80610f2e1cf41228a07076618445d142458e7a1a5c03087971f460ecc3988245285e314c76b87d2848b018403a8fa3260a3fb4aec8245091f0d541d783ff954a2a521d7c35506da0ebc6398e8f07722db45888bad1b9a2e521dcc7df07fe2ce21d7c35b16da270458893e717590d6e1a987df1be62f3404389ec86ab3f6c537424580c23e8c3089305025257646f5407580c201d41dc83b1075e0fdc0b4817102da04940948115048a0b862b78b9c848b123c5ce835b05c20c145ce835b091e1e5c1aa82ff048a456428c861f175e1f4c81790d7052e145c12a8dff1c9e390c1508d8a8c5f2d5c4d78b47194e2d1228bcc2113ca085c5d34355a726104c311835485c31e5c011873b05fe09148ac8d810e6632ac30f82e10fa64b8c7ae8d630fc5123e4c282fc877301d41dc8060858309546fa91d905810ee61fb816902e20f2c2bc812905fb2d0c6d687df155901d603083b100ea2e7408a81251e6e3e1203ac57900c20ebc863816902e20f2c1d88fb280c301d41db83b90f8a1f1c03082fd091e2e7428b80230839188e01183ad875a0c122b2c3551529145e15e8a851c8e2314335804702a2420c0bd4515949229bc51e8a6114d6299c3f88a52891f2e7405890f713090bf6247856f05f913fe1ff8ca885fb01d41dc8061091e4474982824d09fe0ee41db911d04d6098c3e3851505fa15f481493411ea914569938027220113fe011912f165236944358d6489fb17bc596448f80c22e720dec5ef1631018603a83b7077201842bc856d0e4240cc3e381bd0cb6489c048848f0c2235ac9938e32891f40cc3e28611205e011c46241bd9c7e1c8481987c520fa02440de417382e62d0a0ded0330c2240bc76980470d4a1cc2030c57900c105fe7db89f880c301d41dc83b70ada018498c87c7037a196c19d862b0c5a45d4308817f279255320dec0231c763802030c26b037a123c2b6931922621a5c98287c70f8a4fbc7948611004e14546b581a902a205fc0c0952f00c227d43e9448f8ada4c6498293ef1fd506f632d833b037905ce3eb8a1480eb159439c910702e601d4725802321ee10769c98305082644bc1d6835596222eb45c58b4506f61e8c347898123b1093e3f08355155101d60b985650e720fdc87b835b00ea008c18293d70046093c1d6c7e116a60d566028c2680eb0fdc2b28739220e05cc87b835b0e760bfc1aa85170a32091487883ad07761f1c723866b027e123c03a841d138e40fc40a407582c201dc03a8bff018a214c170802a891f43c49ed894302f237521d6c73b0f2e0eb446291590036188c30f87d30f9a3c3c586441d8776250c3e386291c8d09161489587048a50ba1adc35b07a328fc5308a530bde29221add3f3163a1f6452d8a3714822974355435587a2420c3e942ff8e76424c39887851bb505ce883856f02e50bf686986310c5e19acac841738aca441c39c911f27ae159439c9107224a447c1ad911d07ee093c0b9932704fb00a4013801d2201093e5be8a9516222eb45c58b4516da2e7c5d882c706f61e8c13f86930b0a17bc0438f870ef6483c27f84fd10e21fdc449848f05fe0bf413e83cd083a093c1aa885882e7159439c9107223e44743a181730bda1c7c8788fa5160a0eb4131826b06764824880914b2132058403b81051b061db485187d2a13305f48698d158fc22052582c71f07763e14a2687c70f1655843159175213105ce2b28739220e449488f911d226e34549f781730aca1ce48839125223e447489b8d1527de2c148a5d1070aca1ce40ae8fdf1dba3d542be8f4c9eab09ac1318bff22013456a7782911eaa43540b9c1731a2a37527aac7e31eba4b5c7aa8b05960a375289bc165226e098c135833b2202345408251019e6e440289bc3bb1f0a1f1cab08d15830e452a1add1250e86))) (q (ReplayFast.packedGroup 6 0xb6c1d480950046300204ac06100ea090c16d83a9225e008c1de80ff074a0254359839906f60e9a04ac06100ea090c16d83a9004644bc1de80ff074a10e404a81070fc2194a1dec0232026146420e84431cc62df45b68b9f175a2e2c1de8bb08a332d5c5a58b5916aa2d4c5a48b47077b16142f786688753008c12d80b32232159489583a9076a404c1c283bd166a2bf44d58b13164a1bfc0c4943f16650ef6348825b075614641bd83bd11c22eb44478aba8a3312343488b5716962d3c13f86ff1a66270c3fc88f70b86240a1dec37b0d2614e4470888711ca23cc5ca8c1d13810eae5a389c517922db47088bbc8753008c5368a6b142e28844c88a3514b21a4c1bd81891c290b6e5ce824300ea01840598c330046096c89582db076a0ef434983a916422bf44d58b391626366459243a98d263a3c1bd83ab11c21c0c1d443bd9b4630d21d5c27f0d263fcc47087510753223c2e742db80460d52121c06105b6336431b874708721ba41218c5d07550b6e16d8b9c85d7175c59c42db825216fa121c02300eb018421c87970e82090c03a8a0705b6336416982eb075211041de83991802107612d837b0826107475185bd0c5e1234722868f1a6623dc44287e50dfe14647a7462f97762f0a2dec25b06f610742de86238dfe365a2dec25b06f6107475193371bfe2b544438d9706f61a3c3f2920f0a331614508441d94d6294c52483d11bde28f21dec06105b61d0403a824305a60bac3cb8439140e32ea1d4c7cf0fa61e14a8642eb84ce113216dc79700c210e43a08075140e090c16d95ad05d6096c1d483bd0806107427ec3cd163110763cb84390e82281c07f837b189a2f743ee8931184a2ff42468ac288074ef45f243bd87520bac12d879700c210e43a08075140e090c16d89150f2e10e43a08a0701fe0dec5ee83af077a30d460589cb1a950ef63ee8931184a37bc5fe43af98421f7461843a98f2e018421c874100ea281c28c82eb8486018403a879708721d045038b6900c201d43cb84390e82281c837806100ea1e5c21c8741140e100c1758b1d00c2090c03a879708721d0450382db2b5a0ea407f87bb1272233c3eb8c1f15aa2f1c5dc868f1aa50ea63cb84390e82281c5ee42eb8f2e018421c874100ea281c20e42db8e8210e413383af017612ac24d8a8b04f60b6c08a8eda80eb090c030843905d616f41d495ad00ea14643598623077a0f4427e902313c113f631183cd189a096c895862f120a19d43ee8c2517fa1a3c13f8f1b0b861b721e6c4fd16410ef628c862322560f341fb8f7b122a096c1bd868518523094756868f049a1fb46dd83bc879b3dec3178887120a245412d95ad0cea0f34342c6850fba302a342c25b0cea06243268f1b282e1a3c3578a2318690f361bd8a61184a2ff413f868f0dba0f342e58f1a8ceb19d4609462f84b6238c74f868f0a722c84592951b1659188e12d912b17d22f7c4e88b1917aa3ec45eb451999662d4a03ac5bd04860bac5b4806104860bac2de83a92b5a146460f80750c45100e2018a5e8c472c743dd893917ba188c879868f0c5e14e44d3462f8b0e16144e94623963a1eec49c88e30fae1814311853916562c8ca8d8b1e8c471a3c61145bd85d6090c0308cd90ade192228cc2eb083b1f5c3ec8b50875f099c25242eb883a0ebc3cb806108722dbc12185190af256b42b282eb04b644ac6d685bd0baf1f7c58845bd86f635b42468f4f0d1e368a2b2c6a516f9146620e85791d1d14465238a51198e29a220ec5790a3210743cb806108722dbc1218511163a2f8a28cc3af2a6514461d7850d8af23f4a247c78d0f12359c16b942e883b15e45d243af80c20ea61338fa2874f0ea49f683af04b60e9a1d4c25b142e0ea452c42eb982a0bac53343a5874a2d4a121c0610e8210e4adf806118ba1e5c3a0843922ca090c1d5c38507320e945f083a504b60dec9f683a907560ebe4e089d713d216242eb88f28757096c1d293ed074f1f845d683a717150ea65358a5313220e9e3478f94874b2e7c6098a6113c206248a04399959e2d121c2cc1514ce2d54175c9e5185a2cc40c48a55174d090e03082eb0f2e1d0421c916504863ce21acc7db160d090e17e87d908062c741218a4d06f626c43ed8b99136e2e04347827f0b121dec78d87f7067717141e6424388061c2c3dd8939126e22344428a4d06760d645cc8b810d1e090a1acc95511e606244ee433b971a23cc60742fd8fb21f6c51542eb80c231743cb874108724594209425b84b62c843d08b3484b71e8c3d28c0682e72cb43d18c24823b1bfcaee406182e60b840b9857300c224cc175825b00462ab43ac806102e604a408e42eb80c20e143c481730f1a2a0c2888d7f05d614348cd417f8c7e3f220b9c25b00c21e240b9817f00460bf432a841d070e1e3c31b846102524cc217ec2fd02e6096c4c242fd82e62e720bfc33b02e7096c030893302e6008c5e28da502fe35941da83531d6e0954651862e82e70184499825b070a1e343c4878f1c1235fc1b687212b5a0bf40b98aad1aca0e641ac875887330eacaec801e82e70e6412d80611c1224cc0b9439985fa096c0308e092b5a1c841b683850f1235fc3c7878d06b20eacaec801f26650d6631e92f50b7a38dc79d80552b910bf612d80611c1224cc1fb83a70b7e0bf212dc06104b60d641d490c705c1) (q (ReplayFast.packedGroup 6 0x27045b68bad16222a54043828486e71f7c5588b39186a0d4c13f8e6a85b7018c9f79305299e41dc266836d0fb61f5c5b58b89137e2dec54980870be2418c701427b973a0184031872104c61afc9f7836d070610cc3cb87c904f62d7478480232b7a0d54013852105b62ac44f68c3717662f3460d83532c2d0b6e01183550fbe2eb403acbb1162201d4154cb6d176214045ca427b8c221a1c27a817d22ea10bc21582e3023b1164752406180c204743a282c0849f3bac862411d823a4dc4030811d0c76093c66c8b9d00c2048408e863b08761e5c1148d8d21ba0c6ca33424f823a018421d863b05b60dec0118385070e104c13d824f0f4e486491c8ddb0882113c9a483990de21bbc4ab936309a61374ab09467030e09341d282a9048a0dcc9c98dff079a468c90a958e85534d3c6ff86db055239f21d2d34f1bfe2c5a1ccc24f0e3a2e72127c023049d09ee1e8827b14410e1e16d811d00c210ec31d9410870b04743ae806086f70b6c08e8061087618ec3cb8e8486e72d4c5a485ef16950b6e0308121023a10ec1148d8d21ba4faca33427b942e28f45338a53149229b41bd848d1e01093e9f9824f09fd096e5248be50e122fb20dccb1917da2fa429f8bea82e701341b9413b94ca144451d411d80c21e5c13d874502e606e43a3929b0fde04ec0118a1f023a2eb45ca8b45162228d45b68ba716fa1bfc34785871b5d04769f8811d08264cdc9c98b27091a34cc47b87e1110a23cc596411d8a322d1c5ab8b49169e2d545ac87a9023904ee13d81b900c21fbc3cb929b02e61d14090843b05b6123c1dd824d070a04ec12d8b8b175a2e5451a8b6d174e2e7c1c38b7c84b7096c89593f10732104c1d28bc916261a3c76188f2874b096c8959393091a1f845968c2506f61bfcb074399968e2d5c5a98b49169e2d545a583878dfe17bca36413b8f5204ec867438580c206e413d874505b605cc3f7879725361f6c7b6867f08262c2c3ec939317322c1c5c683f90d1e0dec55041b982e6018413d87450372008c1c387a7247248646ed83850c9651841068f5308be3cb41a2841307322e545a28b6d16fa2a545d885870a0237121ccd34f266e4fb43f0850114c22d4c55483531c490e1e03081b9004609ec3a28173070e0eac20983a5175a2e545a28b1116da2df454a8bb10d1e0e621d5c06104f61d140dc8023070e05cc79683a5175a2e545a28b1116da2e9c5cf8bb117161a3c2808f8a874b0eb49f843878af209ea0dcc06104f61d143cb8579070d05ce13d8061024210ec3a181730292099c3c4848f03720c841b38d6682e7018413d843b241219143cb87431cb2246c3a28387004605cc5d68b95168a2c445b68b7d152a2ec434983998b0e14043d18f8682e701843cb827b0e8a10ec3a18e59070e008c904864512364e4c9a7933727da1f842c38501165a2d4c61281731eb22aa21c3cb7f213d0b6e34e874105b50e16090843b0f2e190411490dd03ba42f41c383bb06360af216dc7a7171e437c2f486f684f709ec160c56d173909ee5ce8061024210ec3cb86410452181c0f181dd0212024c18d827b28ce009c3c48f66849f093c28c41a7a18e2e7209dcd671f321f32030c0610f52199c16d813b0872008c91c864b00c23ed490c81a708824e4c2cd82c1073230044b893e285832cb45098b52834f205c3e18a1e82770b6c2b782db00c23ed421c8023074a1ea40d388990a3e04ec3248cd91bb644bc1da83ff0b360eac1c282c10d22095447b888b0d3e37fc9f680870a024f921d5c02307fe0ed43a1871f1f4a43c42df82c717c20eac0438dcf1bc606242de459b80464f5a09dc0610c0604a489f88170f8e163c21c87970276037487d84991df6166c015823f276504ee09d86bd119110e616d80610ade10e22e7c2471bc116fe0118b45150228844d783531ccd10e63d4879716ea359c8678439088633622dec27f182d15965d78091077514fe28080748a730d5c54a44cd8fae430a16dc2db17390dfe16184fb20bd0b6e7da806180c20b6c21c837f2472486466c820d08c3117c221c747016e0d9c1a4903d0a7e0c921bfcb9d00c22adc1bf806105b602cc2218461099a159429c85bc8acb0dfc266806105b602cc22184610f4e16fc29cc5390ac916fe5ac8b49169e2d1caee8b548b7b28845ad870916a914e629c8f1e8acb018416d8461099a325a1bfc06105b6133462e879706fe325c3d38e8f0aca306c59c89ed181631d43e681890b1225622b2c2db01661e5c030837f088614e63ef853916210dfe2c88d8f06fd14e61bd8d6d13822e2c5d88b950f4a1a440c4858928b513365ce8061083a0b6a230c71b2bad110e05984390f4e1e5c34e87412472437c5039219193e36c220ecd9500450ef654e8aa30bde2aa21d3d52f0e36561caad42db80c21e9c16d92392432376c106844f1c52246c22f83450af23d4c897871d0ade3ff437786f126c613743c58d9f057a118216dcb9d00c21e9c88b836d0486008c3d38277034e0e9c16d8ab116b627b461b8bb318360b1c0c483531c5d0b6e0118d6f00460e9c1b683570fbe27045a28bb105b62e521d4c71d0ddd0e9e1b689f914da28844c88c6114b20b6e16381891c5d090e91c86650f4e445c90c869d171e117c37b83490992133204aca3d14b2299c5368dbf149101d69178e830c290186121807500c2) (ReplayFast.packedGroup 6 0x1c84142851482770524095873b06da018403a819327de3cfc32d92392b5a1c841cc8061025601d432d81490e7648e4390826303263cfc1b6826b299e04ec70c816702de0f2a135cb1d029256b41fb838682771f5c09d426382561cec5ce8fb900e904ae03080751e6a10cc3cb8a0702561e5c03a80610866281c5ce422580c257bc429419380ea0184777806302e205a41e581930e762e720c9c06100c6049408a807510a601840318125022a0b94655414980c20e0c03a814904d610cc13381931e12068440a8b9d03260524133806100ea10cc1c1865b043610a422b86351f91086e78387d28327018403a952f05c63cd4808814900c209ac131807516e62e720a4c06100c6049408a8f371f0a0472084c35d02122eca08ec06100c63bbc03a817102d20f2c5ce410986ba14e203ac061070601d40c98109023a052403a811d00c210cc1c1819303730b6c2144149aaa24042095c2db1f2d04765ce810982120184219838300ea519c0c98797023a4a6c0a4812b25d6069e1dd842882930184219838300ea519c3cb811d2536190411490dd212a52fa08ec075023a1e5c29d8060823b0184219879700ea19041c19467023a0c6c090843329c504760308433070601d4a338f3f02121e5c72c874f06da04747e5410980c210cc1c1807528ce1e5c1338109295e48243a186412a063e5c34b952f08ae109c09087972a0610cc1c1946710aa3c349f581d88213018403a94010211047622b82e3069904265ce806100ea10cc1c1946704ce042204ac115024a00aa03ac0950ade01d204ac061012a10cc3cb8bf900e902560a4811d00c20e0c219809503722d7a0a4c061086601d43cb8bf9023a1c840308383086602545af958700ea0db40d38023029208ec777816d1b3e0d520d3c06105ca045409292e10055025603a856f00c201d4219879717f20184031807508661e5c04a811d80c201d421981a6812b0e9411d8ec9029101d603a80950662018403a838308662e743d38adf0aea3a9204ac07500c20e0c219811d16be02540dcd15700c20e0c2198b5f2b0e1e9c3cb90ef022a04947a587911dce067624086f6812b1e9c030838308661e5c34a80950f2243bc23c940b01762d8a08ec07500c2018c0308f3f07061e5c04a82bd20660e9411d92eb0292047446d4149870610cc1ff8f04823b1e9c34e8791043616842f484df22521f0c86f409580c21e9c1c184330f2e1a541318791074e3c145ae8ebe80eb09ec0a4812900ea0eac66c4075829204a413d8061070610cc5af82dd004644ac1c78e27022a00ac16a8107033a56b404a81b900ea04741d7822528fe1f7c4e54225848a17cc61b419d89360f120a4c06104f605240ce822506e50e163a3876c86e7018c3a385691e561db2112c06100c6097c7138cd90c923a742739562833b15e40a4419585ba371c7404149973a0dcc030838304f60524390806304be4c140ca8023070a2ca40ce83ad004e131426e86110af62dc492d937d044a06921d6c61109ba40ba0cec6111c4e13e403b856716e2067401584870f9d0256ad68a6d012a29bc3a88a6a870b0e0c0a48433201a29cc2b28475070a4edc03182f108661e5c16a830d06060c2c27486731ae635a401b86871d4a35dc4b681e520cd0e164d98e0f14d506561c182dd22661d040ca81a5004e3b4c39a437380c209ec031825f1c4e1ecc5ce427b80c20e0c219879704f60dcc0838b5f02525764ac383cd0c9248248ac843916c6008c777802902e205b42908baf070a4234895864922b248243f18d9f0806091437c9393079e4cda1c2ca4913f2264451e89b314ce021c2468dfc86e709ec0308063260a4fbc1d6837308720e1459483cd0c920ee44e08b6d175a2c4454a82a9010e09fc6f4438580c209ec031843906e60eb49f79305086615e41c286491f2e0ee421389c116da2eb45888a9517162e545cf808704fe19346ec8ded089f3f7c7714439870610cc3cb920922b20e94784823b07ff2d747ab43cd8af209ea1ddc457118d0ee6030827b077202bc1d243b980c209ec7be83b91eba4b5c1b9806327de4c14219823b282a3e5c2138d148773018413d8f7d06e60eb4031930527de1f8455489e106a61f8487643b588b240421d6c27b2bee0dce030827b08661e5c011915906e60eae2bc8648870b54bc1d2437388663df47cb835b88b20b6e22b901084f701841c1843306da09ec5af95d92b0e0dcc1aa838505b60ec41ad438593822db45d68bb3162240d454a435b8fbe0ee41ad8ab085b7018413d838308662d7c1b983552b0e0db416d8b6305be2e7408ec11d1d9906e65eb81b917690b6e092811505ca0b6c0154373870610cc5af95872bb204a47f58b9c85b704540928d811dde05b46cf87210e7a126c365427b86da01841c1843300c64c149f7827b04c60b6c5ae8f09004606940138521070a0dcc03ac023175a01d45d9438586da26cc4fc8991147a31846fb427b84f6018403193ef260a533c1fb836d2b5a0e141ccc28507310e961c18433085e2cfc7ab439986da27e44c88a3d18c2021c6fc4385963a0e641c28b9c873356b41c3c7d70fb63f4c6529146870b18f4a7d878706f715d47e442db973a01843cb84330e7a459413d806327de4c141b682db06aa0a141b98bad0e062eca1b9c7df156227b45e68b39186a0d4c6f2428586e6)))) (q (q (ReplayFast.packedGroup 6 0xba209ec01f0372052c2558163051231da00fc13d02562e740dc801f05ff1eac11486111f9e116c3e7413d803e0bfc21e874b027a0fdc0dc8793203a10f43a58f8529de1e1476d83431fb90bfe19d8b9d05fe1edc09e42ff861a007c7bf81ad0372053430887ab04ee0bfa186c13d1efe0fdc00f830d03710cee2bc831b02790c3621b9350827b04f4186812b17390c3609e8b9d037253bc38f8f850e8612ac1f585690f1a1b9c79b8125201504f600f8641027a0b6c2bc8fb5194a3e8c2bc81b9012a053495289371f6a127ca2087d715121f6c91e8ba50f6a2b442008baa85ff139c27490211cbe3a4470182f71b4d0b6e7ad885684d725449e3401f84d62e740dc82db093e007c3d5809504d651043eb8a890fb648f45d287cd22ba2dac5688bab17260de432585890d2616aa16dc739003d0676025819c84d71a8400f42458fb251ca0ccc58f0c06320a00fc1b9012a007c186838f0676066417f82450fae2e745448fe10fb62e9424f8ad116d62eac5c983790d2606244f1860511c25192122c3f7086a091438a4199812a0c3419d82ff071e007c0dc879329de28043688a0305b61614373828f03321f6450287db093e0e64466826a87333c841cc84091432100451743999582295ca218ac6871f0254186844d06b90c3618689e3061a0dce2bc9392861b0cec04a814d061a0cec1b985791f510dce04a833b029a0dcc3ce87bb1272233c13541998f560e2421a845527fa4e5c9fd862103310dce3ed8372870f1614a894373958a09944da401f812a053419d801f061a0d763eb83558fb62b442048c8c861b3294174c7d71fc21f6c5bd826515a1007e04a857908420cec2bc81b90dce0b94a7782e90256489438f8095029a0c3454c93dd003d0cee0dc8db902963e144a4812a86370254210430da75a4f4c132939285ff1e743cd8423080e2b8217ecc9f0e610bbe3988c9f0fa90b9605d84ab0372126c779873d0d2e1e4c3d58fe30f210b6e50085f114050b6624d87931de61c1476d42bda1d2453c8ad847719590a8e3228019025a51a214bd34d10c1092e1c5824a850b12ac24d886481531d2c21e80a884f7129c10d426b84d63c2a132c10d04c909ae244812a84cb1dc49bc87ba84c7221c19d425f8e9627fa11ec10d295a55c210dc71b28a907863078c8283733e8c01141a1840e03120ceca8b06be02dc17741999f36496a0a6c6f9260204ba09dc6350c5904ae38f944c811f023c9ca41258f5604ea04ac06122e60252084c10918c1025603087ab081a0254219845527fa3bbca67871520124c4c0d08239024a09ac8e7409580c2103404a812b0332226437383811d4205320c0c6e71d424042095c0610f560e0404a812b0caa1b9c2068ea1029a018420687ab0702025480c83ec829b15f491d412b80c202543738381081a3a843d5857902561f32094c2fd27e502566dc8061048a08f410d809518b62e74030840d04c6486430892390cfa0f940c14095847a04a412f80610f560e04a83821b04ca04543cb8f4b033a0252094c061070208f410d87ab0f2e06e4144827b030204a408a81250766400c0a686ad03c23b9c240850e830308f40dc8c5b0302018213dc23d0372316c030821b0f2e060409283b320061afc5ce87c90cf648e20c0c40d0f5649343e683e5030205ec340844e837308f410d80610f560e043cb81b9025204940a68ee708f231c4240827b15b105361c0917b029909ee10d823d0e3640ca135c59d078d098e7f78060847b0184206821b21561f1c842421b9b72018410d8c8500c2086c11e8245893e2e7211ed13902521eac11e83e50f9d08f620683810f2e0fbc2ec8db7296d089606893a08437018420687ab07020fb422d8ea11a61078635e8d1e837301842068381076e1eac1f6845b173a1f1c7e441a78fbe1c2451a414d8f2e41220a4c70913d904ee22e814d07e904ae29780ff816a5082031c6a317ce424a030c06100c603fc88487a9023b15d480840ff973a018403190a108b215ec70540758fae2f02031c061070610cc3cb807500c6519c0cd863b221610bc11e81e10b3e1674a078a790e5e1fac16c85de80c703fc030845700c601d479a901081ff04740318cd900c204ec03a4063973a01d408e80630c6a196c030843307061e5c503830d0852097c1328a290056167431585130af62dc2031c11d00ea03fc031411d80ea01842198797023a18e48368b9d1e6a196c3e984570ac5047608e81490256018c0308075034e3cd490c8457032740445ce411d80c210cc1c1814900c601d409580231e7e3cd415e8151023a4fbc0d381930436533c02892eb0371086e1d881a708660e0c79a81b9049a44349758edd008e2c540be41a79e6a0e0c21987970cb6281c3a7821b034d047687b807480c701841c184330f2e018c0928115023a08943d392391e961e44868842f2b0e0ea2112c061070610cc11295870c65089609580230292018403180751dde05c40b483cb27e605b41128d750c46145a112c11d0256008c0a4806100c6041c87780751dde05c40b483cb27e605b479a84330f2e0914112908c848b1f8c14b824508064e4c33c82fe844b404422b813ba2364bf2095c14900ea01841c184330f2e04ac8998741034235f409d8265044904ee1518062825701d403084330f2e35f4095873b02762e720c9c36d2b5a) (q (ReplayFast.packedGroup 6 0x480a202c3bb080910e650194a2885b28049cd442186aa319a20fd09102f509863a5869b04c21b2a205c78b26b63a721fbc8bd098e24921f2cfd315e507d631e860d20b63a7425085b6830307d40c041a792f20f920c0c421034e10145ce84e307ee0602202ca6715de10145d344098f261eac3e7952f0f9a4cbc22e84552b361574312867087772674205840915950aae2c8879526564ffa0d3c095055615e41dd922905560bfc15590af077646840d383bb055631bc216939b021a468421c863f04d6123420f443987820aaa216c3cb0555108ead687211ca9107e20f82571fb5107e77686ba883b264437f89e8829305244c8440da0321f3a155c2ab17390ac6445930f20a90aae37387ab20721f3a152c10d14910a7e3f08a2483730a7c0dc89f6853f095412c8a0a85330a64152829f1b090a66155829905623642203c1891f3d10063ef8c3487ff2ba499c8adc85a71eac16943fd848e2a2a1f7c38908aa444a0bfc6e702fd0fb635489ee877702541dd831a87cb18f41148123215a191a1e7c095075710841aec57906b90ea622e857686f71d04a04935f09521e2c6228e9c8547024c151435b8f9e1f34106857685a7115498942c18ade0b020cbc197085d09e637b84df0ddd0996416824b80524e9a121c3ab00c10196219827880c3018401186a900ca1c1c37e82d30fb627245ce8bab06f6092c12c933280cb0d6c1d4837705a6090c011873f00ca3f843eb87db173a18fc1328795169a4484999825908c62eacaf6841f243101961ad83a906ee1e7c169802304860f3c3eb87db173a01945c9826507322d342c4843f083a18345d5868f09863d3c441848923fa041c7094265973a1f6c3eb8b7b04ca3ed465243cf85a63f821d4c2d313910d6e1699078860f0b0caf642d380460c1c169843506b60a22169c24300460b4c1838df10ae60e0c17283a90fb22c7412180230e7e2be43ed8b3d160e26dc5c68b99170206243478589125e3c6c474864b0c3a13ec68c43a9a79e090a1c1c6df219e0c8c2309158860f090c01183830e7e287c85493ad0fb61f6412c8b071f022e62169c2d3060e1e2c3c28da90f9d0e0e2b982438d5202541214279a99e44d41c18b5e80eb1f6403a42438fb6090c38587070751092e09786f90af22c3c38089cd11b6486443c827908823f02121c9fb0046090c0b1824d079e1f641258b07173a0ddc231825f1731092e011826f06f61d041268fb5188e4194139805100aa34241f2837708c62ddc1258b8487cb2c041258b02879f008c0b18ab30fae4eb45688e3d04de467420789fd04be0654566930514ae06a490243cd86f22bea121c99b04860ff420489888487266c0b1824d13460ddc23189bb27a6008c1bd826e82c7058c00f82431dc10f2e31e83c0878f42bc7e94243803e058c286419d833a45220b1c095048610840b143c19f9202dc1d7424382c6090c04a83bba15e0d721d7cf650f561f3492686632009085624685ac82c7058c121824503eb1b9c8404163812a058ca20824282c71f6c0fa8243042a058c3ad87d9075e0eec59e8379152248721ddc243075e1a443ad863d07720de490e825707761dcc47b890111fa220c49e8fa1020e0f04857923c8783544c3dd858326590eee8fc848910e6480c08385831f4221e4a89879d144d0ee68578ba4875f2a24857934e83eb1f6c10a816304861d6c0fa8379075e487412b898b07721dcc480888329fe28921dcc48d14490ebe9a78b79137a127c246810d0bfe2e420facb41135a2cec348848d021a07d450c42158fb6090c3d587d7275a0edc56841638fb6090c1dd81630fb21f5c1dc8257075e0de47ce846310f2222c1e0821517550f063d586e70f9e0cc43e6845d1b962e621d7c7ab0fb22e941db8b3c82c70eec121875b087e058c3ca83af0fae0f0412b83791f3a12bc231887f091223f435a876f16c217b48ad87ab16ea2e747fa8baa87831eac1e0416384861d6c1dd87ab0fb21f5c1e0825702c612bc24683f9078b15e44f14163967612340b143c1933629c49d68ad104aa021c71e8b7521e231921ddc2430fb21f5c51987ab0dce1f3c3e6845d1b9628aa1dcd3ad215e2b421dbcf6509710ebe3ec8ba5167a1cec3744163957e29fc0b189ac84870eac3ed8242875b184c2f4424384860e9c57f8023012a2b0412b837708c62d9c3eb825f16d5090e3ed824286f7547c6ca4243875a1e7c1d3870b0046007c1d7839504ae0ddc1c7840f0fb2396c231887f110623f44a086b50d761eec3468489091a17b41db8b9d0e42278c3d3863d06f6090a1dbc73b0e3a1cc45cc8b771b6a458a1d7c0950fae122c9d643ad8fb241e42bc8b06875701844fd43a998be15e48a143a78fb61f643eb8a2b0af228ca031c063285d0e9639d83490e650e663ed915c871f0fec8a84125871a04921a1c71d16c9099e13388668677099c1e0430d8f16120a174c8991c0d0b9639d889084d709ac63142d989624c9a144c2dd085a4c7213dc2591f01097e39d8a1e849717c4132422181263c8c3c68d81032e44ca10dc76d209613c42dd41b984ae29d20b1c10d254104f612b8462803f007c12f801f04f60b940dc801f027a1ebc34a821b044227fc3e2816304ee092c16c41638a5215d47e5414d886e402209ec01f0436007c9e2809506ba007c9e2813d194a007c9e28095029a) (ReplayFast.packedGroup 6 0x124c309806106d617ec103808c890b17b470f8e7304fa39bc0178d93006a0b4c1d287fb104a209c716934103050e966c980712116386415380971bcd0b4e13e8e6f006a06b45f98de70396070c71c8e2d12d6586a13ec01700a6139427484d309ce39d46c98e7105a6387c2e3827d1ce6167ca9c8de7116221d477881c30b5909f66c98e711cea387c2e385711cf200bc4ca84770aaa12d42c0827d0baa07fc0c142d380a6005c01780f305a6265429884770aaa36042c084b504fa0e9485242d3805e054c71c84d31ce213a46c984e51cea39cc288820305a606b40e184851bce39dc2cf85590b820314373917485a721d48698de70b3e170416991748a2339cc00b81531c72134c73884e91b26139473a8e2d0bbe21d46f3859f0362170428845df805e054c71c8e2d03ce134c7388e730a9213a46c980cf09ca39d40d684851cee156410580c5065622bc2e08adb0ce2116c31d8eaf0c6112162e184852a6d177645588250976004409c45d982ce364a2dcc069030516ce1af8de68b6305ac71c45718a7a14c46f3859f1ce51216415953886c705546c9420182a638e208dc8271c3d005e00b8e6f023639cc23882c10b4600bc3078e7502460d7c6f3803b0a4e124445188a9115620148458d9309ba05547388a091c3d067e26e8d928237545c160802f0aaa160400b85a30bda456c28d94c5165217a40148027003a11b424285b71ce2046c0cf85c10b8e15c470f419fa096379c7388e6f033e13d46c98e7b211615443fd88ab20e5067e737904b1bce00ec73885ed0aaa39e427c96230baa059c71c80cb089239dc962953f041638b47368e1f03623f147eb808908220bc4173942e802f0b0401785b30b62134c73a8e7109d2139c24c8e7906c63b544ca85550b024a1c2dc85d50402005c974819f14c50806100948c8bab1d7c3918e71005e03141958e7b0dae1544b0945b98b82171c2e18e1f1cee082c83d906a86c7139c2748d93058200bc2698e710b6639d42d18e730b720d8c73b85591b7a16022dfd08d1cc90d8e23985c30892167c71c83631bcd16e626984e70b7116f6b0c85f88b7339e437886d7025e10022d6c8271c5916ae2e3859f9fee422a2b8c1531c72112485b8e768983059c71c447b8dae13021b0c91d1c59084e07781551c3d03860d8861306d638b2017c02f1cf5031e9628e2c811b19dc73b402f81c2364c06d8de7005e031c03682131ce215441b08e7701ce399419980e11b26016406d8de700f2039471c80c70ff6023447a81e71c59084e10984d91ce90d860728e3903da036c6f380e11b26154c0738e65042639d423d8e6f00b2492c3ff90e109e239e2109c0e71cca0ccc0708d9300b2036c6f3802f00f2039471c80c72c361fec1098e770aa607b447a4213818e039c07080db1bce039471c847b1cde364c017961b04261ff440487ff00b2399405b808d1c5a06c40f38bf3104602241ed924b1ce639841788e170aa244340288e710e5e1cb44ba92ea811b1ff440487fb08f639bc0738e65066603846c9805901b6379c017807901ca38e4063836118f223d473681e91c3e03ec04685271ce618a4a9a887b035a208c2138e60811b023404582f5035a46c473043618aa215347388e730ae24662109c80310ee1ff440487ff1cca0ccc6c98059053239049348039201e0be470b8527035a06c41b08e731c5a084c07a924b258a154c73b447b81ce399419980e11b26016406d8de7005e01e40728e39018e34042698e710aa21394b0d87fb0ffa200c4558c7911ea202443b8e6d03da079c0f48e771c5a387c23d8e41201e0be4109829906c111ee07080e5030a03ec23d85c10bba175425d846d105911ee07d80e101ca02d497c83df07ce31b423d823f1dd6258c3138db68b3b12c4768459b99361f222bdc2590d6a15de8ff8f9c8013066c00445698fbe302a2b3ced10f9d15969ac8af68ac707ac47a437fa9fe21e4790888b220a0dfc88745398b0e043453d4401975a1f846128579080114d6399851c86fb1ae446a837c8a671ffc84545219356043458c41058c525572009c5591ff5001e3c5878d020900162a886d9000e495c00980052c0e12f203ec07d210d146683984c11d361b64737451584de33e41abd5b106ae56bc32f8a7686af299cad78aaa857f1c0c1ab827f057e2baa1a9c3530a29145e1ab851584a64052000c00100d9144e0c08e5c8a23271c822450fa3521db213ec74304fa1f4c2ae871f11361db4927866b1e5d09f613e92850fa513fe8a286990d2e4c9a276c05f00fe15247c643ed87da58a4565825315190a6614c8d9a89d701540279148832315bc0c842858db2267a0c8c191012a09ba136cc17164a09fc52c41918f261d0c38f819129c213aa0c8c71f047613b444d805509364fac2be856909fe554414290111db2064413644ff8e3e13aa276c52929a113ae8d48d7129a1138e89e87ce89bf448c88b44cd833638743c18ef88143129c05044c5824625e4a71431d809a46f49f5831d1dad12e602691bd21b2150470e43038d3a1ccc8d48303226a09ba258c0b7016a117a255c5db22e9128641288ab0b96153c8a992b8891f36dc775448b8a6614d2243c0bf016a0dc2241c6812a9a04ea23cc0c31fc9118627585b8889f39c42a78e76889b1c743794181812a060220fc41f09da1b12205c2610816))) (q (ReplayFast.packedGroup 6 0x206c73992231215003629380451ce5002e2f6800b0b8e17147388e77000604d426e86830305002e01d81ad001a22c4406800b011639c429285271ce617a430980451c5a07bc0394045835a46640df8e771c720f740cf400d835a000c3398ef1108e209c2818e2d037e38e2005c46f0976154473d40039a0209f47378003001606b400685250a6e379c01d80171b2605bc26e81551cea39c470f85c7008a022c4058f79104e38b40e2848a808b002c0d6800d0a4a000c29b8de704fa39bc01d80171b261374738816f1cea055470f85c7014e032c8398e39116206fc77885ac802f422c064909c801b002c0d680030aaa00bc2c080691bce003427a876b1b26399449382f10089003600180691bce002c13e8017001a38e40df81cf039a05ac0b38555005e160473a8d01211a38b46c984f91c32422c2f483d10ff617048b085db104a046a006ce79000601a46f3800b04fa39bc04f8e7108de003473a816f1b26422c046c1150ff5011617c82f51c820644730400d84fa39bc001800b0aaa00bc2c08069013e17b427c8155011a005c0aa8e1f03d239c42e3804504fa39bc237805f00d2379c065803b00f2002c0018d0107a20484089809702b2413c0778e2d027e07140e3800d0b7d05661188251220209cc720409f9bce06b426c84dd1cea364c84583dd100239dc42391991c5a19e44144097813e0ffa034c00b0006155404b400b800600bc005853706bd002e001827d1cde002c6c9816f09ea137473a8e791ce2059c71c80691c821ac40ac856f0256058c33c8c2082b33904358846f1bce00ec2aa802f0b02149424988a3022b22ac8bb8e7a80d3002c6c9802f002e1374738816f1cea055470f85c709ea39e402280030aaa09f468080690b0204541e88a4b18161c243818c032706391208ad28b286256b49818ebd1e9101a60058d9309ba05bc73a801702aa000c2aa856f00d20f44046d5cd1ded01a60058d9309ba39c40b78e7502aa387c2e384f51cf2059c71c80690eaa1b5c73b85e3043100360f48e710b8e39dc22784a10cee00344208351043d01a60058d9302ce38e40b784f509ba39c473a801702aa387c2e38e79008a379c001855504fa01a444d86f10baa291420082070dfe38b40d889e480d315bc59493270c3e00a401389d519b24404819400b9bce01e4001855504fa39bc017806900b2422c06487fb0ffe22ac00584f109b639d4738846f022a056404685810ed6399473d83330aa23e3483981e50b82171c7a28e1f0dce054c9b54159819201a40178e4105321dac2c085250fe6095494041158016379c13e8e6f09b639c4237908b0ff622ac2788e75002e0f4473d85c11569023600180171a0214943f982f10ca20ecc245400b9bce000c2aa827d1cde0234138800b04fa000c2aa8017005e05642b784ff022a4672138c0f51c5a422c3fd882501e6387c41385c1004e39e445580690006155413e8e6f1c320a9c138856f09fe1da428e8e7b060604dcac08e7084e3000c2aa8017005e05662c085250fe60bc408a8650811b39e46f3908b0ff622ac03480030aaa005c017808d1c320a9c71581590b0214943f982f106d90566028800304fa39bc2b784ff0ed239ec09b8e7108fa4d8c4a288c4811b379c001855504fa39bc00b800b00a238ac1d9808d0d5205643f982f120664bac138823f053e15542b792870a690a7e2aa802f1a02122c2c04159891a0a7c520408d9cf2422c3fe88a5019239bc01d8555005e023429285810ebe13fc48f8716811b4a0424b846d08de3a9c7388a5b09b239d42fa8a66801739e46f3908b0ffa20240178e410d62002c292856f0fe600e417887191cca0dbc408400b8b02058c3af87168007000c005802d82b239d2005c27d1cde000c0aa8d93006a00b40058de7011a586c1d281cb1c7102363fe88a50016379c0168e79005e005c001815504fa17b427c8e6f1b2600d4739847105a60d7c046852525ca3902169c02d0006055413e85ed09f2155c0058de7012f012c2a0904b1a024132046c15501e63d0445f8097128a386426383d0801700b473c800302aa09f46c98e6f1ce611c484580c90a4e1fec3f9928111420bc435486b11c8201449758e61001639ea016c00302aa364c13e8e6f1ce611c426d8e710a9200b46f3908b0a4e167c3fd85c10b86228473b85050ab2082c963402d9ce6136c738854904fa39bc017800302aa364c01a805900fe00b40d681cb038638e471680cf2c360f740f387fb1cee23d42ac820b06560312016c04b1ce6136c738854904fa39bc0178017000605546c980f302a604cc7a0835f1c72498c2b780cf21b61b3c39040039ce609f4737802f1c3e000c27884db09ea39d47388d930b8e00d4169859f2a72379c45888b506be3bc44028525104e586c4f98e2d1c72184c0fd802c800739cc04680031ce9023626c8e710a9205bc6c98e7904fa39bc2d88e71019e1b5c86d40618dae564a001ce1f0bda000c2e285c71cee39c426e80612106060a030cd930bda39cc13e8e6f035a2fcc6f381cb0305000e70f8e7304fa39bc24284dd1ce254e445688b110123bc44138e2d000606b40df81c31c72379c01d80cb2559000e26e8e712a7222c477888271c5a09f473781671c7207a41f98139077e000c03085250a4e43546f34061aa7222c446e88ad114a09f4737847113e6) (q (ReplayFast.packedGroup 6 0x1260698ff88003153c2aa86730006385c0178081006e02cc71c868903f63d3473a832b0b86012405181f903ee39b470f83491d9603ec7308e6505ea031c04481ad034610440ad8d9300021fec42f88ab20c23eb2063ce611cea000c40588071f12217c4598e6f08ee3b544ca8531229e1c8ca97917901223902024ce7500f21554001802f018e03240668d931cca204468b8e6f08ee3b544ca8531229e54bc02440c78b86153c02f8f8d293a3e2430988b31daa39ba059c0790a9e017c0018e17005e07b406581b51ebe087419588451e8a3de41018e1f0b965322056c0031c2e00dc03c854f00be19cc07681f30366012c73a86891c72032c41490671ebe210c178832b1066063480d861308220b14769901f1cc1012e0018e1701da153c2e188ef0c263b5473780459166517c820403b8cae04ec26884db0f0e1bba016c1751b25002e2858162800700ec73880ad1cde002c00184dd09b6364c01a83a480071ff4452803b1ce202b4737800b000600bc26e856d0af2136c6c9835f1cf200d46f3802d08da11f42648e730a4e3bf4249402d807639c426d8e79000615b426e80451c3e03cc0568e6f00163404016878f0f121e344168e41054e1b240b186b114cd00b601d8e71005e002c001856d06be379c40088470aae011470f867302a638e44148e2d21a600b42ed84ab214e1ebc098402d808a387c00180f3040656f401681530d15011601d8e71015a39bc0168e750016000c339802f008a03d471680b31b2600d426d83a50ff62004412884717f639dc2b6868306be38e44148de6808b04d401d8e71008a012c0cf40b38076016e26e8e70809700b42dc4045800601143418e76808b012c716802d1cea000c33985c517f620bc77888df100217dc2d185d90016000c017908b1bce3d04022835e8097016c0168e75016639dc2e281f7018e002c86580ad005a0d948ad81671b26000c30981fb007639c4339802f1a02155c7a6832b009604cc219903101c1012e19580030ce6012c070cde700f20324a4e85531cf5031e01681350076031c73840b3826a00ec738802d0166031e26e818281671a0c0014065806a586a01dc0ad005a39d400580030ce600ec2d1863d0b6e03e40328e1f0b8e565446c88ab104a1284a9c88271cee031c7394065800600ec056802d22b6168c737800b0ce600bc0a9937d1c7238b40aa8d93006a033c03687fd100222944238d57105214942d94045816622fa01dc03b0ada000a01dc02d1cea02b4737800b005e0d7c6f380451ce6149c01d8e1f02aa364c5f9908b0b3e1fec2e188a102a639dc3218e390416038201dc0451ce61524017800b06be379c0568e6f0a4e00ec237802d1cea000c33985c720e627cc45688b10c26229477888dd0926209c2fd8e2d048603d41b5814703510116017800b06be379c25b802d1cea000c33980451c3e171c032844f0d0638e407795eb1c5903be41c8828808b00b473a80ad1cde002c0aa8d9321161fec45588b31cee54d40224065805e002c1af8de7005a39d40568e6f000619cc2e39073116222d477888dd11e2201441385fb211638b40b18d9301ea4b1427a8e2b1cee39e40fb864f025e184c44d8065035102b60168e750016000c339802f09a639c402f88751bce01e40568e730a9213a46c9908b0192167c3fd88010b82170c2e388471cee387c2ac8683041638e456d88291c5a457c06283f10656158c73640ad805a13a46c984770a62265400588751bce134c73880531cea422c3fd8801104a211c46e80ad0b4612d4273930101de03cc07a8e1f1c5a171c41340ef9d4e04ca056c02d1cea002c00186732b2a17dc70f85c301e6054c73b92c51c5a20a471c407390ea379a016c6110005002e0168e6f0016379c0e58e39038638b40f38003035a19cc0398d93006a027e067902b043901ce26e80031ce215b40168e6f08de05bc73a805f0016379c0e58e39038638b40f3807b03aa012c0d68003005e340404d807306320c4c8d98ed71c82398473b8041046a22cc45682130fcd01ce17886731a023994069821d108a3e2442588b31cee0c7476b8e41061e010427a8e611cf239fc11a9042805b002c6f381cb1c72070c71681e7035a000c269802d00d313a46c9402d8ce6033c10e8845108e1ffc016907f1c8100b6810853d1a021694185831d1cca398422788ec801700b471680731c7201a46c9800b1cde000c04f80a789ca39d204fc0c9035a19cc017908b0ffa20044048847043a54dc0f58e771cda156440d8eab011739844118e64805b01cc71c80691b26000c339802d105101ce114800280d3002c006c4e91cdd002e00580c9019613046c9400b8006002c73a800d1c3e05bc0d686731b261a2471c8503005b14cc422400d805a002e0058e1f001a0d8c022ce2d000619cc8458801108e20a4100400d8016387c0798489035a000c339802f040606fc0e28e39001a39c402285250a4e39cc7a281551b260f748458e770ff6200431488ab108e06ac594821d05c602b49bd85190b8241aa022c03b002e0d8a006c1bf1c72002c70f80f3007606b40018673005e3404006852501162034423821d03da07ac73b8e6d0bb6157c25583df07ce0fc408f94790902492423f400d837e38e401d81ad000619cc017800d0116201c40688a1108e087405681ed03d639dc736855f2332) (ReplayFast.packedGroup 6 0x364c73c8037065639ec9a486d7026e15444b390db0146364c7c488b51f1a201406880711cca05cc6c440378002155426c8e71004239bc0018e17005e050479290071cee113c7168e1f0b9603b401b92b8805b00b43048000805b0004010802d02ea0232016c0790002000c70b815f1c3e03ac0718e7703ee3c9419580451ce2113c2e5802d1eed011626c800080774ae42e58037928e20ba010c4e50003000401d802109ae39ba010c045035a00ec23e855b011638b40108e7703e6000c70b80ed006e379c73a9041103a20c40c686130a6e146a022c0371bce0004021802f008900ee01b8de70002010c017803b008b14dc04c403b804239dc73a8e710002000c70b808b1c5a03b40d68045001900060108e77011638b401b8de71cea13ec0178d011b26000406880cf1cca38e42aa8537007605cc738807b035a074c0e8804b211a581203dc5c30006385c43a81631cde169c2de88b2804300dc6f385370aba000c70b808b1c5a03b401b8de71cea00bc0648e6f0042027404d80d5035a00746c9904107b6146c40e80a30c264162010c0031c2e0324737803f0aba022c71680ed00f600dc6f3802f05e2008400e8043009a146c9428d931c82184c3918059123a38e40a0832b05ae398411a82cf10c61ffc3f4806d08de00ec7384021819239bc2ae80031c2e022c71680ed006e379c73a802f013206b4820881d1062008471c81d301c2147c309818d014607bc40f80908043000c70b8e75011638b407690411042008410580b281c310f46809324819300dc6f3802f1a024714b10957921f202b621e93248123387c0ad8d92811700dc6f384fb005e34042aa8537011639dc04881ad21aa02648788d930002007406880cf0a3a399471c8741062e1a1c9a040918122000c8a7802f006e379c29b8e751c2e02b443a850b1cde058c2d389d0815b024401780371bce022c73b85370aaa39d427d81c123ca38e4056851d0192364c06780008193010c06a8c47005502b633b80031c2e11b423b847d1cde39c42d385c30895024601780371bce022c73b85370aaa39d40018e172a6249442f4851b038239bc738846d191238e2045c5370c52081c0828143004e007435181ab1e46026a01bce750006385c0178081006e022c71c80cb036a02b473b8555012238b431482071daa3d1473785a70192387c075811120ba19cc292813f0f5220ea064c6290aaa54d4079887b0a3e10dc17190dd1af23aea048c08b1c7202b473b80031c2e06d473a80b30416008441080e080432114010408b9cea000c70b80f51b26032484580911c5a06cc1ed808b018e39ba048c0f51b2639d4845880111ba13ec0488e770006385c3148ed51dca39bc2e085a72c0103d626e8e7509d213d47378e7901ea39c40018e170b8e03ec36b92fa81f7169cb0188b0815b13ec04880031c2e39d406581ed036a19dc10e84e9108a39bc7c488b300b502466c980c9000100ee73a80031c2e14dcad585e9229e134c26d84dd1cde39e444d8d930b4e034473281731c8236243588a42805b03240164001800239ca00bc0031c2e07f410183611c7100063258e750006385c6c980310002005c03687fb100222ac41288b711ba550c70f803b09a6139c738844f1cf2170c23d403b8aaa00bc2c08e750006385c73784ff0b4e22cc73893630bd2136c8a781851cf21c8c3af802f200e0cac73d85530eae1b3cac085c1148a17e200bc0031c2e00c401785250a6e379c00b81ad036a06cc71c93411c5900062b686730aaa192c73a80031c2e364c018800100d61fec40088ab104a2374aa18e1f012239bc2d388b30bee17f473885c126c617a423e84db2b0239e434e875b22ea00ea048ce751b26000c70b803109ce39e42698e710b86331473d40019b2602442738e19054e134c0b98e711bce00040568e2c812319cc73a80031c2e00c47378c8f0b4e01b43fd88011156237445985fd1ce24d8c26d85791cf2226c3868aa6802301a40018e17006e005c84589270a4a1fec3fe82f1112a22ac4188f51022639940088e2d01da4aa408785a3072a230413a86c30006385c076802f022a46a415b834108221cc47a281e5031500460018e1701f639ec08a84d31ce245dc2368011252e024208ace7b2a5e2654739811509a639c208ac47322ed03ee73282f100aa09340018e1705864bac8d482b7047645bc1a086c30d7a10447368ea91cee03ec08782fb10da21f44e692131cf5044e17880550006385c01b82f51cc23ef4975823b072a533c36186bd021e0bb407dc0e9145903e636b8e7881eb056c70f408b8006385c0d980ed0ff61ff4418880901160632046c0031c2e38b40d98d93019239bc1ed8e7509b239c4278846f2116023473c408b8006385c0d9802f03e607c473b8e6d0aba3b64765808a81e74df4426887a81df03bc2798d9281df39c407787fb1156139473784f11cf204dc73d40ef819e000c8c08e1681c3000c70b81af01da39d40709041001a364a010c02f1e8a15540018e17106a406c0108e6510220d1420a40218006385c07681e7106a06343098e7b01a608740778e7500421364738402183ce01ec02f8551004103be3398ed51cde000c70b80ed0aaa02cc8208677103a39dc45586711dea1704738855120e503860018e17019e0f6c7378ed50c262472063c6131da902ce108800310a1))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9a04dc65b0fa501ee32d807b0fa5024604a840e80f708b403d408d84863f4a03dc1ff222e1e1cab99171011a030c22b91170f0e55cc31a865b0c561e1404a807b045255340138011088e15b428e408da22e1e1c048407b8cb618d426f865b0c6a3ed488b87d30f0e1e14ab9917522e254bc03d808c81231964062408d812a103c95d407b845207fc792899508ae01ec27a943081170e8c1d0818115f90226256801e80ff1a5ca8a407d8f4a14e203dc2d9219101e61d88e2a80e753543634071821a386a036c61115b501a62908abc80430604010406183120dfa02fc73b0a1e54ba02dc6d715e9013e4d089eb13ca26acaf38990809b5144218404b86ae33aa024c3570fb60fb2022cc3b188634fc62a40439902041201dc4a5003d00de2448f46805f129c7a3402d93523d744084021812a3972004c63b0011004600887d700223f4c00893330022272400885130042148c49c92a5173a09bc01787db005a0f04207402f8c7e19040b1402d973a00442898021037209bc72d8721107e0b041218fb5034e2fd2010cff10021005e0a489e480230db4289826f02120d5c726840f084620fc5ce400f8a2629845cf8c2715522d4c1a98ae8801b0a4c3d3924680171b9c0624007840e001c0154003816e4cfa000c00b0002134c7374001802239d40018e17001e364c018800b001a38e40008e731a0211c42d3855709b639e41f08e41002e1ff48458071074a379c70c81d1009a3f640b981db0a81005e0018e17002239d42d3800f1b2600047398471001600c426d8e7907c239040068e39005e22947a884910a4a149c6f3850b035a0704010904080231364005400f89ba002e0068e39001e056c6c980031c2e00c400581ad002200047398e7108e6017c0068e3900fe34042cf953907d2379c45a8f51038220147168071230203b406887e7021e39941288fd91c82013418c400b8022003471c800f000239cc73884730006385c017815b1b26057c0188e750b3e379ca9c83e910ea22c44528e6f11ba25cc2d38525001617e2008c00d1c72003c0fe802f002208bc73880171cea170c73b800d0d0638e200bc00d1c72057c0074011801a38e4007815f0b8239c40068e39001e07f400080112b2245d400b863b0c61005e73a85c31cee17040068ee51c7100467388e750b8639dc0068e390dce3ae2007ce71001a38e470f8011001e171c0ba8e74801f003c70f80011ce639c4a9c80031c2e03ac0008e7308e6152468088ad116222e477885072572209c59787231cee38b47369223059a109c3e585ce8023387c73880011ce6000c70b8d930062004400b95388023003c70f8e710b82172c2e38e771cea003471c8e71000239cc77284f10c2639e432188bb1f120182007c0031c2e387c07580011ce639c42a4800d1c7200bc6808525001e39bc2938de70022364c01d8e770ab21a0c2c0802d0b82171c7718e75097213c4720812b1cf20a9c6de86b1025e299a016c03f20e6005e45888b51de220144b794c88023000c70b80eb000239cc2a4800d1c72010c86a80d702ea06b47168e7503de171c82085dd1039003e70f8e71001e379c03480011ce613942d58e74801f387c0008e731ce215240068e390006385c6808875038238b40f7800f1cca13a46c9803101a2029c2e3806d0bba1fea007c875009e0c647ec400d801a07b40008e730006385c0078e6f007e004400b84f309b2364c73880cf00da1ffc27640179cea0004739807f001e39bc006854b03da004401b8d930006385c2d3847109ba11247384011801a00b40088d9309ba13cc73885c31ce9004601680a50656003c73780011ce600342a58011002e39c486d85c31cea13c407c40178006385c01784d90aae39d4aa18e1f018a000473982032aa6005a016c0a5005a364c0018e17001e39bc01f80011ce600342a5806d0ff6200445588dd20e639c426c8e750cee462a016c0011ce6003c7378471001a000c70b84dd09e639c46448e7480233bc440080a50006385c0078e6f007e01b2007c0a7001e00340f680031c2e19dc0348031013d003e0018e17035a06d4039400d800239cc006854d1cf5003673d80111cda0cfc0f580011ce601fc0018e17001a364c02c8031019e3d0cb0d400d801a0044736833f03d60004739807f006e364c007805f00b5003e0008e7300fe00b473a80111cda07ac19f80371b26003c06580d31bce399427a8e79008a228c455813700b501160008e7308e2000c70b85a7007e125424886b10a4a05cc720400f800239cc03f81eb067e00dc6c984710006385c2d3803f1f1a204c87f8821114e3e3c42084910a4a149c6f3804321aa03540d682f100924104732800f23662874730403780b2033c7a18064802300b41088003030a004473d402181da38b2008c0111cee083401785591da23aac27a8e651cc20ce40008e730e4a39bc73c876300b604dc3698af0802301a406780031c2e00c473b820d005e15647688e612c361ff440480211bce06d4044882305e21c647328011068a3f1c73c40218ffa3d443fd885f0ffe033c0018e1700620164106802f0ab23b447308441000239cc810887500263aac17881ad1cf6488c1958e65143a01f41689179001e079c7c94001804238e4000802d89b203ba010c0031c2e0084737803f000200b46f3853709b239c427984f100be) (q (ReplayFast.packedGroup 6 0x54b48b48afd26ba235a045c9cd00d2022a0b7c2a5141905ae1e6816a829310045988a17157a2bf412b85770291059e200826d017619340ad415faa520e8a06bc0d70fa5056e5908ae30106294a0aac71f00bd053e2ac81a0829b053496593f511a505368cf8b9482973e7491f91ee82931bfc9df41458712053421890d10889050634a828b0e36573a05ec61f017904de04a93ac81f7375c0ca402b8f1616542c88593188e3c8c07d802a814f0b0401f87db014e04dc3ec90a927262e741fc83310dc904de121803f026e42a2053c0a70fb644b2053c2c10046029c08b8b9d025722649b890cf064608140ca859c822f00fc85440a7804600fc39d8741266500fe3ec8b9d012a4eb412c8a05007e008c39d812b06ee1f6c2318222807f02549d68259140a045c3d587db27a600fc3e7873b2882110404f8f9d06f221e4231888b17320c1c20c403f92c2259404a93ad05e214a45cd809f007e029a08bc2f10d5206b404a80e384de058c2b7801081bb3eac19040d59f860ca2057d0750b1e1e5479680af262244ec3d69563022e035459480dd01c60664130890f0f8605043d4826482831b7c3d4816e81c71f0c36f84c70292092c825832881bb037426580af073a41d407391b906ce0ba206ed0750c0202bc89d839d01ba055427c876b113246e206ec58f0c023bda06ac49d01aa0d9c1b482e881ab02bc24e807f26221f0c2c7956301ba1b7c0718140815f127424c80af0296311c2da858f01ba180401581450dc241d4057814b0c6e18f479680d50f2a3f7c0a782dd0705053e3a082048297056c05741278e8209cc11f8c44815f433c253858f01ba1e5404a87a91ed23cb483a8601101e1264253858f01ba03543ca81270996133c05784b121f217941a28349063d02be3d48459015e06940a541279e5a41d4300880f0f5212642c780dd0bce05149be8127029700ac77495da824f1ea42c7860104123cb483a80d50f2a173c25891951295035645e814b01aa05d40b3814f0f62163c3ca8337098e093a06ac14f1e5a41d445e80d508ea163c0a583370f2a1ec40b381750dbe057c91b40d5a0ea180c796814b02ce1ec436f858f0f2a44fc2db81270f862a2c06a82471249057e0af817282df05bc0ce41758b1e129c901814682e71a9c127816f80360ff20b5c39b01d9059e0b3838b07ee22720b3cf2d02ce0e341c583890702053c3d886df0b1e1e5430181df227616dc13287c30339059e254838b071a264c015415f8e8e12720a7c14f07160e340b3815f005611f445e415f82be1b7c3ca816b0b6a4c920b5c167029e0e2c1c6878d1f7600aa0b3c12702bf057c254913a82bf053c1c5838d0056264c89d415b8dbe1e54992414f82b61ec42c787952276053c2548d8682b72f3c91b4159946a264410b8a60829f053c3d8860909a655520a9d3ad1f3a29320a4c69929d5051e0a38b9d2ba641a20a3c45d08b6064a0a1c2391f4d050642483288277095c246839f10fe220447e837c81631a742f48730815f009400c8f111e61020e13f83fb000101d604a80af00ea008c2f68083215e2722041c56d004602c4208885702c6093403d818106f20e6c43c888b264204ec08390af0fae1f6c011818115122dac4b48b9301063f8209dcc8f0912008c0c0812f0ada4c64058841110ae058c12684af078d02c6857944101f102be03a8579194901d66b1802305c24d3c04a87d9275a060405781070246058c12683a310f23c8443f88fd025e47cc03a80b1126a2b245fb40758fb202549d68181015e041c0918163049a0e8c43f88fd025e47cc03a887911161f5c2f682bd013e4c8409d8ac912fa276c0418c0c8277277c608897f010501d603a8ac9177d02c60b187db0fb204ec05880f482771e542c88fd10f563baa058d3970c961cdc5c640afa88204ec04a87d9275a027c1bc8095275a0604097934f173a02bc0588413129a058a09dc181173a1fbc04a812f0fb24d3c5ce93ad2152027c057837910b6104a09bc7ef173904ce3b280cc8263561c46d412b86b22cb2092c43d0f860722090d3ab025e47ca005c8991536002a08fc68f071e095c37f920082371614785869311aa52aa08ac24d003d044e1568f8282230fec15f410f8ebe0f92082c4a7081503ee21e82a2811f10f4047407580ea24c207ccba51d1d03d6122933681e71914a6140ef83025062076c9c915ed038e3e1821a81c31e1c17740d78f0a32f206ac5991371034e086858703123dbca9385d2819b28cc3ed8a6e8197161c90594f280bf017c98040c98d2651c205dd267165902de36f87cf08860d6a042c6e704d2049480840838a02062478a85d31f4207ac43f88791102244c790888b107a3b1430d910f03761dd42c5858d05920b2c04280830e4e154c7b040b38d2e1cf400e84b326b654bc05d91a70e62030c28d403f84b21a441bc82c71f3a4da4829887f10f200fc437891311164c6ca7287290e56415406681b30a4e0cfc2a681f1109d029e16381811f420ac443c40a595d629ba051c71f1ae1027e59e87db16a5027605d801080f718d432d916d00f602740df95730f0e445a04ec6350cb601ecadc809d0f9a0a743c38482813b18d432d91170f0e18acab989971e4901ee24f807a81371f6c4bb407b80f6026c0ff80951c7a196c31a91170f0e18acab980bd08be030c05e85730452) (ReplayFast.packedGroup 6 0x1ec3d4912b0f4e051c04a87990efa01f44bd810f004610040a4807b0df605341bb89cf1e9e3e4443c848d04b235bc0cf816f1795067e01180951c1a07120a6c0230bad01f63d580230f4e1004012814900d201ec3d4912b028e1e643be8095029a18fc0e581db0e9a448476386e3021a01f40c8819f1a6a29ec51a407d9662300c60a807d174d076e034807b029a1ea43d58023225600943d384010292072c052857300d1072e04a857301d905360348095029a15e4076414d80d21eac011807b0f4e100401281490f5244ac0a380950f3205cc61b8c311672302c60d8421179a272c1bb850112220534669892b216a1b5413141c58a2655c44f2841d009d05ce2bc8068814b30c459c8c0b176651ac558402580d215e43d3840102e630dc34980690af201ec3d4809501da1e9c200912b0f562ce44e78879004a02945584025812a15e407680a9004905ce0b981bd8ada01a20cfcb110a26119c57e4173a78601a403d87a922561e9c20080950f561e640b98abd15ca2b5c29f8a0c82e71a4c03d85d706ee24ac494890512261854360922e82df1a4c1bb89290fbe244c154922e828f01a42bc89e300d215e49fb40698f5601a4053841300d21eac0118b9d0146051c0aa415f8f0a3c8a0a4c68f0d2630ba034c137173a01a404a87ab0292055406fc05b01bd052603480df028f1eac3d480951d12016a034c413012a01a428983770f4e100434781470f561ea43cc877d029229845298a490b0a057c0b98a210182483c43c848d073628f4706865e82bf29243d48a5314c20ddc0a3877d012a057c51e853b02de54aa0afc7a708021a3c3cc8dc882931e9c08f840080d31e9c200868f028e1eac3d4877d012a285c58c8b2d1642008412b86ff0dd62c4c03487eb029101a658c806902bd051e5ce87a90f56051c03a80a717b2017e38f805f222a028a0a3c7a9012a025c3d587a70802051c0de83d10042047c20187430e3e3e940e5416b83a217bc5c541478f52051c610871f0e861eac3d380951f4a0cb40e54147a7261ea45fe85850f562cb43d38401012a025c69a8a60827b025487e848f027a0e4a0a2cfbd0e65037e38f80de823705ac4e440fd867601ca07bc70f064903063d08386817b01cc2bc83ab0046019c00f8939049a0512042c05b000e42fa02dc007247215e405e80070e3e57543c287cc800f03dc039871f0af21d2c0ce819f000e051c337889908be486476080bd0641001e48d811b0e3e01cca78874b07d603dc9048085018208340e28023000e07b438f95892076016c3e74007841602d4a78874b2baa1b348a4869909d6150c0eb800681ef1c7c3a580f703da575207bc71f0e960c443b640bd8046076a042c71f0e96067475c871f29e21d2c0ce891b051e0214207878d0e9609a407b80fd083d01ce38f874b033a01cc3c68785017a0ed43e840bd886a1d2c38f819d29ba4042039c74b0e3e06740399109202101ce05e807308b2046e3a5871f033a4042039c71f0e9606743e984350e961c7c03995890af203fc0a7849b1dbd02f63c993fb017a07bc0f2811a83df1d2c38f81ed8f0a07ae271876c823751043a5871f033a53c4146958915721c7cac484890e9651040ce94f1051a10d4adf85790046144c20784010396000408d80bb03aa020c5f041e59eea3bfc21291d2828b3ccc0a241db8802144c982840f03b600020efd3ad1f3a027a0e2c7ab0389076e05d8be104fe57d20eacabd04fe28320acc159080202ec13f8b11042e26aa0e9c7db03a30dccb0641cf8cde17acae940c99546032455740df837e028c0118095081e037c48d84010af2144c00080bb039e09fc5f041cf804657d20e6c0211259056e207815a8397025420783d10396000208dc40114a6285c5248a6d023628320e5c401017609fc0dec1bd1641072641b95fb0189071e37387ab0a5d071622e962a838342a418241bf8e3e1b9c3a193dd0ed905163ec815281bf1d0c54f891b07d5016e3d384010f560254289840f260a016a051c14501461a5c2729144814715e420486970e86025420780a329b2037a0a2c095265e4b0ca9787a9219e557c1a4835a828315144e4413d9e7a43f42d040e18f261a543d783890f22038422a8141221a0512070c73d0d2a0e2422a80e122f501fe2bc80951391019e0e09071288206fc3ec81c50eb606043ed8095275a0de40e08b810f3a1eec03380750e7601fc50f8b97145604f45cc41c5a15e07063ad8181173a4a947da8b9d079632920dfc7d90772027a0ddc793052d06ce21e87410c7638749b7877f1af61f3209dc48d04ae008409d87770ef21ae49c7821482b7056c20041ab997e05ea098c1312bd906a62bc89c88343096490089e6832306440cc81a11835069e15992388347529418a41a1832206642bc93ec833f1d0c9c4819d86ce1db20ccc1990fb615e43ec8b8c83331f6c5c941958ada007a0c9d19d034906463eb87df1729063621a828883171f8404f405d80ba3a720c2c10b1925060e0c182f705f2344a0c1cce705ea33a20b7c16f132100963d384010f561ea43cc87850efa1e243c38095019a459c59c8c0b04fe0ddc20780831032561c0068291192a111c05f80c30fa600940148c7516b630dcac6815109a20f247188e8b0d26388c74c88870b92105a0bac9ab1322266408889ec82e7294c4c88a49021a))) (q (ReplayFast.packedGroup 6 0x1e4cae18d0f05420cbc3678283046243d2018c00509b613646ad810b0b82035c3c987970062092c81740318006136c26c8d5b02161704afe85a7020e316469480d1006a1b3c018881f035a015c65c817d0b8a420c6af4057800634a406a815d22ea032c671403181d600c465c400581ae1efc3e087bd00ae019427c81710b3600140b28cb8800b00141df952102ee338a002cd4d08d200149828d0e800b000c69482a1000a3582032c79309e21c8403281350d9e1e4c3cb826f01ae000c3e087bd01ce05f404f82392002561c1a383bf1d72293c1e18d5913063262073c7930efe1df407340658f26035c390877f0efa0194073d5c30ded01963c980d70e421b3c3cb8065192231fc01a840f0006322c1df83d701ce321a032c79301ae1c8436784f10f2a00c465a8cb1195e05f42d3810b176e1a0c9c940318062000cb0e83bf07ae019468280e71a4501960188003077e0f5c0328d0b01ce349a032c3d7077e057401887930f2e09bc17880030b4e035466a8cff00ca1fec3fe8f63101221a48728d131f7e31aa06ac15d0f2a0efc1eb83d501ce0744681846519a1015e06b80030f261e543cb8c4918a2313c62c846f09e246743908c550d9e035461e81571876169c08585c10b86315c105815102ba0f54620805703a103563c98797233a09bc00187c10f2a1ef42e3810b097e30ec45890f500f23bc406a8827038630fa06bc06301ad04563c9879508ee14c425a40d781ae34b402ac05500061e4c3e087950f7a1e5c137824b21c612d429e80d481af1e4c0318c4b01ae34dc39084db0d9e34bc0018d2101a203ee50d8d3881cf0a841978c7d1995035e0018d21057604ca05ec7930f2a1e5c202842d091a09aa052c035006633ba04fc77f0efa1bda04bcbd90805000e0018fd50efa57e2047c7930f2a1e5c04b83d117b6095c5ec8c028007039c00140158f7e1f043de8c5919c631ec69b892702e206d42cd4003811e02f4052809f000600544d48fe908d2353c2004003814a1e4c3bf877d06e211e4001409f8efa027c00a95f906e1032e0d78ccc802f1e4c00b4003800656b205ec0e7017a02943be95f9018902f605280c31245012e3c9879704de012a052cfff090d027e3c987970a29023e3ca803680c71e5c2894037806e018c9a7803700c6023c0118067127223e4097809523e64eb43ec87db1521023e0478063006e2e7404dc023012a06fc3738007017a0ea49c84063813e00dc770809b012a0eac03180370486019c49c8f3328821f649c98a4d03be53fc12b898c813f00dc02f8b9c813700dc09b408f806e3b82031c03700c62e72037c43700461c8c0d6809505e21d0488a82dd2a3e0eec1108c39064e471c3908c2b081e3a346fd8001066a08dc82b8da1008e049a031c03700c6029c011805f1dc1002600480fa80c700dc021809500ce24e4446806f01361b9c3e79441088202944c3808f00c60b0c9d687d9013d023e3e7845d0dce4dc431d86550366023c062409fa0aa027a052c09b00de51040aa8037007d026e01b8b9c80ff3b043a3843d141e14ba037c06f00ce24e447c875b006e1f643ed934f173a01fc77087730ade0fe203fcb9d0fb2019c49c8f3303020254a20933b022a054a037c037173a06fc01fd0a9007e3b8201bc03705fe00dc037802300fb1d04320807b1f9215b406182d7040901be7da807f004601ec021809b0fae01bc3c98697027a0652037c3c500fa01fc0378fd2813701fc03e83c501361f5c037c095139210847f382c10fb64ccc83c8b6b23d2479c037409b806e01fc011809b00fa3f4a04dc7930e7a538203fc07d006e019c49c88e300fe1bd49cb843727fa192c0c387d701361864789858717a5026e03d87d7033101fe04a807d139201f403f817f0117019c49c8f330302007c126808a80ff025403389390eb606040a0807d80860edc4ae807b00461cec2b987cd040a19942bf8566806f15b404a835d00fe010c03e86610136074c04a807b006d026e03e80430aea428444c8459212d01f67da807b0af2025404d875b00fa278a04dc09b12723294952409b82c60934799808b9f3a2e92038c0831755010e0218025012a2b4c03485790135010e04a8069004a06a201bc57900f90096034856d006e010c01280690f561df40388f1d04861432038c0690af200dc02180950f561e9c7e987d70fb64ccc83c835504f62eaa01bc043004a051c034807b012a1eac3d487990efa15e439e801f049a022ca7080a50fae2e940388605084216a401b8b60814b010c03485790f523292045c04300d215e40a3807b012a1eac3d4807d9fc21f5c3ed8ca520f2043421091eb172501c646b888327d241e2021c02500fa3e8c034807b032206f4012807d014a01a43be802500fa1cf472c824d012a54bc99782c300861f4c2208513049a1e9c20087ab0f32025403880cb10f2022a065c88511164154065407180d201f42bc87a7080200940a387ab012a44543288175081e0db40848070819728840e68afc808713ec034877d004a01f439e8e59037a051c3d58789012a192c3e580432162008421588e510fa022a052c73d00f60254a9783091e063cf406b407d82e61eac175814700d201ec0c887a922561e9c20080250f561e643be80950ada0ddc9d28c970d1e2ea424686fb0196029478e8564804b1eac011802500d2) (q (ReplayFast.packedGroup 6 0x5c009846900061ef43b680050f261e5c0bc95ad0a2634da00bc4f70009005686783490cd9004e2708005802a00cc00280130efa1e5c3c084f10bce005c1ea840e802f000c013801700c63482013c0211895005e3be800500261e0400a84f10bce170400b8027006a00c40318000806b018c69c4033a19e00163be87cf045600142bc856f0afa156401980030f7e1e4c3bf87c10f2a1ef43cb8781041a40647688671285e00dc31893270052103c2899001009500ce01a822b006600142bc813e806b08ac01986290efa004c3c086090bce21ec103811d000900ce002803304561df42ac857d10361f3a019c22b000a004c3bf877d002e11343af80030f2a1ef43b684e70afa15bc0a780370dce3504b1a8091017a00d40258d2100020bc489340318aa20a12013c0131a9206140ab80631a5d005e3ca80050af215bc00187930efe1df43e087bd0f2e005c01b8027143e0a5475a8401003608e4a17832122aa00c453e8a9d152e2aac53b83bd06ee12340644027800a004c3be8781039e39a48084017800a15f4115877d038e08343e74015800600540024013800a000c3de8012802b1ef43b6401389b61db2002c003000a004c37c8017002a13e40138c4918aa310c01982af0071009e00b80130df2005427c80050006009c6938ce91a460ad435880398f261e54ad68a671486133c5e84027802e004c37c801509f2001402087930f2a034415d806b0ff63d8c01c80272b5a1b3c26783d10ada0114533825b147a123467796091a0901163cb87b90eb6103c04740278072001400a804101a2004c15d806b1006242400b86f909f21e4c3bf87950f7a009c36784cf019a1d8c67d8d470d621c4c04b812f0ada1ccc39881630bd20d1c114865c8073001400a804101a2004c15d806b1006242443b87fb1ec6005c67a8d430d6200e402980450f2630c4055875b1d6a346a029c6cf0e2201163b18d5c8073001400b8cf500261e4c68595ad0d9e582200ac01309a60052019cc430d62313a018c003030631ac63282f318d1009e0188012802f136400980158df21e4c3bf877d0dda56b2009c01709e2316400284e5000634a467c82ad01a213646a68d45044e08ac1068d61067a343c1a58eb90026158406d80bd002a0be463d4017947200143c980171ab633d426d80650e41005e0228227000a000c00b80270066139c020803900a6015c02c87fb00aa33a46658ce480ab000c02a902d19fd016600187c10f7a0c844558f6300f2016415680d100aa582404f88031a0a33f443b92fb1166044c17980ab0b82343439187dd0d0601d45544079800633a46728ce705423dc2029c0790ff622ac7b180530006026402ccd2519fe348c237829b00b102661569609013e341423784bd0aa23442047c0030532000467596091a4100e60028227008a005c013803309ce010401c82411ed6015c03c87fb1156023c06780631a5e03ec696408f99b6337466b92fb116606042e08adb19c101e6001961b19aa0154667405781ca3b6202ac2ad25b900e600187c10f7a0c8401c405399e233bc237807880731e4c3cb80108067000c6948cf909f2353415680d1006601ac3fd87fd115620947b188092b2658246aa8d0f132a00e402b4027802e011411380050006136c2698d2919f2010415680d100d61fec3fe88251ec62024b048d0f007234740898723004e35843928d5480730d2c67c80031a521f043de82410072039406d8ce3065231ec8b7900f0362333201cc013214a206c6af8cb917f63332013c00309b634a481395ab0a4a00e463d4017808a089c00280030f7e1f043de86cf002e136c26995fd1a5233e402082ad01a201ac3fe8801114a211c029958109a2355400e846d004e166c2d384910a4a149c63d80db0132455466f8ed10641009e0138d550f7e1e543cb878113aa06b45f98c7b131e070c6718ccd0c620f740f38d5f266a08348474053800a005c02284db19f2000c69486cf044e014c6878225077e51d2029c34b052617841e9956e802f011400280030f7e1f043de80551a5233e427c8d4d055a034401980170b82042c1ec859b1aaa014c08a401780aa13e40028cf90d9e089c047856d199252dc00b40558d9e0152022cc590f261dfc3be934718b2139c62782270f2e01142b680bd18960f4c2074045844e0d2c3c98c590e42139c62784db000a310c62a8781011e01148fd820902ae158405e8c4a813f000c69296091a0d01e625e855119f5019636780031ab631546938d4909ce00cc15680d11a8601ac23787fb115612f42a88d5c80b308cc92a40579a3a1c8c08940558f261c82020c0a5189e0104621400580aa001200bcd4f12b5001602c8057020e001437c80d700061efc3c987c10f2a1ef43cb823901e209bc0a18aed2002561c1a3875b04b6043400b9095211205dc2ab84f880b3001437c877f0efa1bbc0184057800a1e4cad680050df2035c3bf877d0dde000c3c987972b8632741378c3b19163244199876305e22fc2018c7932b59001606b80030f7e1e4c3e087bd000a136cafe8c591a5200d4018859b2b86343c66587fb0ffa20244128f6300ae000c694815719721e4cae18d0f02d2338c49083bf054203449598d3d03d20cbc02c879500ca04e441380e9199a01e40e19171035a31ec4118d1c80cb1704ac08d5521fe358202bc0031a52) (ReplayFast.packedGroup 6 0x394117843d0e8e1fbc0258069064a0d242974005800a0342064c005019104ce0028148826300140ac412f800a0752096c00509f9049e002815a824700140b54121800a15a208ec00502cd02ee00280ba801f0014007404f800a013a08dc0050ac9045e0028400822b00149ac4113800a272a087c0051bfd04260028108821b001463a410b800a1b8a01ec005007903ee00288ca81e3001460540eb800a2ff2074c0051689039e0028b9e81c700145d940dd800a2c4a06dc005152d035e0028ad6816700145b640b1800a2f32053c00513d9022e0028ad2811300145884085800a2c6203ac00514c101c60028ab080df001454a406b800a30a2033c00516b501760028afc807f001459c403b800a270201bc005144100d600289f8805f001451a402b800a2922011c0950109006e00d934e803f12242c19384803715e4a3b8005805e00140118095006e00d400f801b0056004439e8697028a0222015c7ab05821d74035401b803e1eac01a8005006e191404a802f0046006c096802b00221cec6e086e70f9a1184173830d049100ae01b802f000a008c16085af0165007e015801f007e15e4770401f806e025401a80050046004400f8b9c806b001401b837b004500be0028023005610dc01b864500ae00bc1f7806e805f008c0028437006e191402b809500221cf40014017ab0e0a4440c95c4800b0014011805f000a005c5ce8105006d00160158fd30fb6104c8578004802f02540718023012a005c02f89c8802f025407187d7012a005c01183a7079e1cf434b805d04a6019c03a803b006e0b04038808b02362c74441802f12821eec5ce85ed0c7a44a401a407180ea00dc8c28b9c80cf01741d38253079e01c403389391e660e8c08380230e7a1a5c00b803b208e02541c480370f56115415583f526fa42cc9fe4071874e008c3eb8095002e103c48380750fb601c483c407580be008a02ed0a90af24cca00bc05d002e01d42bc80a6802f008c3a080170d3a00dc3d381312a3e0b045c78cc104f213548ad80b0802f0174011869d0f5e005c3c7838100ea486403d805501aa1d0416080b081ab097c008407580ba01d204dc71d0ed9005e02e809b002e029e04a801081370b0401187af0d3a01046d98896802f017404d80a70056005a053c0370136008c3a095f10dd20c2421e81628137008c04d805d006e1a743d7802b202e0b9460f409b80461a7448c803680bb008c39e950b006d008e02e802b1fa6008c857805d00eb00ac770405d81360b0404a89c900465104045403f80be008a00fc2c10c16007a015c03f0056060418d8075004500ae01f82c1006e029c3c780d50eb6019c49c88f91e6600ac0b1824d0d761ad4244877701ae311c02e8e9d00a20e6c43993ac81af03543ad8067127223e4160802b02c6093435a87771e6602541cd81208057036c0538037007e035c3a3802b1511036e06a8067127223e43ad803716361dca06bc03f218200da06ac037014e00fc011802b0485029e01f80a7012a00dc16080d702c6048c06d80d5006e0b0406b816300ce24e447c875b2b6e12243b993ab04ae1f6c51840db806e0b0406b81630c8a027c01f40d780ce24e447c875b006e00fc354824d04961aec24480d5188e078206ac75b00ce24e447c86bb091200dc90191f32299029e01180a700eb01f4121403f80ea1aa401f82db006d01d608b80d70c7e035404a843f0486019c49c875b03021aa403a814081af035404a843f0486019c49c8f3311f21d6c0c08163049a47cc35a877707364eac01b86a90c7a015c0a040d5812a0354121806712721d6c0c086a9007e42bc0a040d581aa1aa421b803f0fb619040e890bb007103562d18036800b090c0028b0881a3104c08785791861033e2c48f130f423c62064c6e30e8e018a05ec03717d902b612c83a281432e2c0508b83017a0324056893900ce008c05380cb86f60b6a056cb8b017a0324a04848901422e0c056809508722b1447c85230ee62a1c1bd8b86819300dc5c540bd85822e2c0508b830486019c49c8f3311f2025456280ad0872058c126850881432e2c01b8ac90731007e3228105003e028439e869722520512056c75b0e0e029c2bc8b88815701ec0c8400380064072052c00301b9027e00180ac801b000c00640998006123a04bc0030639023e0018286811b000c132407980064c9203ac00320d901ae0018b7480cb000c5bf40638006387202cc0031cb1015e001915880ab000caf240538006566a025c0031fb1011600193fa8083000c3c8403980061f22014c02903e900d6399823b03e900ce0018e0c806344540394027800652ba009c0af1d1100161df8023004e058c0188013012a00dc13780af000a3a22018c3bf04863f4c1df8243004e058c3ed8095004600dc866873b000a4142013c3bf0486104c1df8243002f15cc7e94013877e0232002c74100f63814184856b0409000e002802702da005c009800500061efc3c987c10f7a13d426e876d08d256b46a68cb91306166a013c017002617b400280030f261df43de87970f0213d426e876d08d2179cad68d4d197234dc2e38438802f001427a80030f7a1db400287930efe1df43cb81610a2634dc7b995ac8027001400187bd1276001427a80131ab61e4cad68d5d0006349c6ad8763000a1dfc3be86ef18b633d415780cc8027)))) (q (q (ReplayFast.packedGroup 6 0x363d38dd28017000407680098fbe022a003cb9d0003004c00686f9006a15e404a81170012006400081bf000a06049d681c10fc209649fc81de800300240008579000d002600081ad001a1be42bc80271aa2010c00a871f0192002c004800503221f4400d864b27261fe407a4015800215e46a88437004e00d408b8013001a1be404a85292882017c39d800500c61a3c0168015272500b602280d6802b06442c3848d0b9a23dc47f93ad002a1f84a1d88d5025a2fba009c001006a15e404a8117011600b400985292882017c0448005023e00ba009c0010af200b46a88043002500b60008579000e003400c818101d202540458035022e1be403781bf000a1a3c2bd4001806e00b42b78001012a003437c80350af21c7c08b800500921a3c8b5890111064eb49ed81c101ea0e3c15c8088808b036c0d080dc805b00b400081bf001a1be42bc8095003600140248181012a493422a805a805b00040df86e70f5615e404a873b28821f3c3e68249087e08342ae8057018a187c01680fe80471e2c17e400180020114011840c808b000401187470af200640228e89016e04aa011c7ab02be0062000c00d0e3e1d1c37c80350af2025401187890f561ea403480190016045c00d8005026610d492d8c952b7e061c75a81910042049c048804f000202ec097811d02623ebc06781b711ca0e5c47d91f28047103400c801380161f3a006c051001a00643d581810af2006c0118005009a011c009804b0381013602683848047003400c80510045016e0098953275901460068dc100310136006894f0031008e01181be805b0054002400d806a15e4016800d009a1eac37381bf08aa0e246e093971a7614a422980510c4e023a026c02d006a01342ba8292809b00b401a8eb50f1201343e28632809b00b401a8fa4801b00b43a3819d009a1e1c3d5800c809b1d1c0f5402d805a10d40268459070a138c3e9878929b900b6026802d1ae2116405a80bf0fa611440a78f16805b013422c87d30ed207ac3c480b5017e053c0168430809b15e480880c30aea115c3c287a900d21f4cb118671003618dc022951500b6115c3e985750f521b9c2bc80950682013413780210092024409f893e80b715d42bc806908ae0d3416f8fd080a3069475f81011e220102025c25921723e7200cc0950032017c06f4019812a15e40028019006e095c9d640378af204a200cc005006a045c2bc801910fe23f48b586ff025100662bc8095275a001400c8021071e012a00cc095003200da025cf9d00b9011e2bc8136806b011c02580350e8e026a025c743023100d602387a72432069c04a826f0096012428990110e3a15d41a583491ae239fc724801b006a0b1c01b404ba43240640484047a4323aac91c40338ec2046a00cc5131f39001e0198006802b00549b88190802b1ea43e682c10c2636e400c8d790afa005200ccfb50c960b0407a80950096045c9d680470036140400c916b11ee240479088830a264e7430b40198096045c37f801880973ed46dc804706861c742679239243215bc00d8ebd26e2269432580f503220d2c02593930c1e1adc1f1800c80973774a3d9036808f3ed404a93ad04ae0062018c1d10fbe02f2012cb9d00f606442c3809501da108408d80a70bfe08f407c8455007d007e05887df0165006601787e11f6a01d2007c007038202549d6801306f22e74502800f01460194002825f01d6096408b87a11f3a1a3c43f887911fa03043f686b9003e4e4a007c095001e001e0d6801301ea02549d68b9d0e8e1fbc06480432726009400d80190062001400387cc806302545029393275a004c1bc80f5050201d2012cdc302aa1f340f587cf022e00146bc86f908820b0c2e6921520a900663f08b9d0fde4e4c0d680c90322161c04a93ad01ea006c19881170d26006402d8089000a273c08788c328f900663f780430819004e0c580e88017002c3a384350af2009401880130036011c22c84550fde02bc87380f500960c841938a8b21aa036400c80910355012e21a87472b7e064428080950fde0014126804b0f1e0dd43c4839100a21224307808d0b7501468d193ad11ee414c7908a051d6610e2025c4350095011e38f80fc802715e400980318af215bc018874708aa0392018c4350e8e0094023832106d20c9c2b785790016011422c845500d200c40488ec10f9a226432a94610abe192406881250126075c0a88ef902f613bc4af4047812a15bc0128579086a002c3a3804508b2115c22a8069024601cc03f80470c92195476080f6808f10d43a380d1099a054404c8273081e0144023817a80ff01a43a3889900fe3b0432485970149048e3a380e582563a22068c391032d012e0c9842e8063116403481c8804b0d241da400b888207fc068800b086a011402580311c0a19f401287cc806300841b38369069e08443a392d71aa200c4004802700d2001400d81c9018a1be444c80e508d6227c0878cec81cb039c01781d10166028412b81a28097025421a836706d203149d6895d1c0a010a005c0d103fe46543d5800b12ba3b02005c1ff01a202548ca8369069e0844220874725ae06b421e87ef0066012c064819120f64eb43d5874701ca039c01781d101660724005871f0246151c00240e583021d1c235889f031622347998f9d151e4152018c71f04ce00c2068c1ff0af2) (q (ReplayFast.packedGroup 5 0x2c21a804b003600040839441000e007c05586e90a021d2c002869100ae162402387df007200fa023c0ab0b1210d4374874b000a1a4408380950016012c044803986ee1e949b282c30c7a1834a7d8d6b0f1e32da019c04d000e012c00d80390e96001402c85010d22010c00080951f6a1f3402380fb0c96239476788fb11a200c45998033042900e6a208043012a10d401c8fb50f9a1f3c331820d0cfa115c0628077081e01b2023c0431f6a1f3407d944a80830bc400080950e8200dc00584350082001c3398025007101063a084350dd2001a01bc00101f100568fc8006800702ac292810704521904001801b006e14044bc84c50ea603cc0ee80810b0612240c3852d22221872001c003019602f2001c2290c82161c00a8003008e10ec0208187009e1494114810703b2025c810809c809f08a4320916c8083161c0204047820e08a432081dd030e01060208618800710f43a080028083192c8b64015807a019c32088e510fa027c04a807101da00540664037820e02c405e82290c82006c2808041086e00dc0f188e7010214aa020c0b1003602f42c3810700ce011c43c80950086181c07680f106f2013c0c390bd02060404a21804111d623a434688932956106c987803e809f03b41bc820f00e200640664047816208a43208f21121a510c0c3820f03b2077403887c523de0b1c00291ed20424fac12e4037807a10dc00d803703b9003605585250822003400d85010ea2045c3d3923904ee011c1b681090fbe3a1c163806e801b14940558411265e1cf41d6800d022e1f7c29284110ea2006c997952f009e1eac92687cd193e014a027c06f01120444017403d80ba1cf402740358d264d5c9174025808600f404a8063000a017c3ef80a7017a01ac2108071022600d406980f9004a063201ec09500c6001402f80b300ca039c31e803d03a204ec01740658fba038a031c00700c318f403080630f86025434b805f008606ec01d803d016603a488a8dab194201ba031c0610d2e018c79180f880c7018c3e180950d2e017c31e8043037636ac3ef80b1014e0454650807080c702540054061812a002c04a8513006a18f402f806300c21f7c01d4061806a18f4030803080c7029c03080bc80bf1904003405d812a012c02dc00100210166000801e80af048405040518fbe01ba027c43700b2001a025c0070096115c7e5404b80960b543e98fcd000d01360558006809710dca288428806f061c01b4049a472045a01bd443006d011e2ae80458c26147a01bc19b032100d631a8190805b00840c7402980020332013c0210a2d007600e802880330084a03401580425282009c0212569) (ReplayFast.packedGroup 4 0x343a080ab001e1e9c90c869d2472437c01183ad00a9003e04a800b001a003c085801506f2045c055800100221eac0698025002600141d780b9006202ac00e8cf32261004600a810b06f2045c0088019004b1f7c0174019822e004c0828004802302ac0c4804301a607440428a550055003e3a082f1000201e43748024801b0254004801508220044007801506f20004019801f0fbe003403780350df20424017801910fe1fd43b340358e7a1a5c055889b018e1cc2019c09500b5004600a8411012a000421f8007002200040308d2a802f19cc0034015802a00dc02c80350042000404a803300e203b4066825306da00440038017014e021c180886d10fa2bac1d1803f020e045422a939729f621cc86890f109664c7c7de8dde802f001c0558001012a00441b6803301da01c40668253006a008401e801b0a02005c25180450071005ea2081170002033404a80ed081e00fc00b8082806702543ef808b0fbe00cc037403580020422019c7df005e001c0198035022d00e67288e9301c2103a01ad2392432115c7e640338fbe0444a208088802b000402080f9003600cc01c9441002a025400584350002001c00f805701561ba42c485010e96001434880470fbe02241bb87a5216a00d43258048808f00fc07187a514f500e60198015012a))) (q (ReplayFast.packedGroup 3 0x35408b400b8002001c03580ab0b12005404a80ed06f202c4210800900fa02a400d80050d22002c7d088791e421fb439b8799289d002e000800700d6002400180b08013001c00080950842038c03580ab0b12005407683790822029c0c48467020e046ca7d87870f9a192c7938441249a0432003c009001a001c00a801b0016001404a87df0116003c017400b8002007c05480ab012a005400d8011022e1e9c289800b0fbe00ec069952303a1004600a80ab0a0248bc48b88930d261d4400080950fbe002c01d84070ba211048508056801f1c240164009801a014400d80150012009c0124009812a0022006c021000e) (q (ReplayFast.packedGroup 2 0x3e8443c8f211116001400d87371986535a002c005000e0004078806b006a1c6c04a8001000e03b400a84211f4201ac005803510fe2174038802904a6045c37c800101c6190401481091d620f0401f40058002001c078800b00e201ac0558589002a025407683790162001407781b9015a052c441801b0986) (ReplayFast.packedGroup 1 0xb0400b8001000e01ac7da8001000e03c40048001000e01ac05880030002001c078800b00e201ac0558015012a03b41bc80b10842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40341 : (runProg 6 (evenMask 217) (s40341,get4 s40341 0) p40341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h96 h100 h104 h119 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R Z5078 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1401,Z5804,Z1401,Z1401⟩,⟨(R u100 Z2270 100),Z7025,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z247,Z3569,Z247,Z247⟩,⟨Z938,(R Z5233 u124 124),Z938,Z938⟩,⟨(R u65 Z1701 65),Z6106,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7621,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z430 65),Z3783,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5433 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,Z6410,Z1879,Z1879⟩,Z2671⟩,⟨⟨(R u76 Z596 76),(R Z4666 u124 124),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u121 Z1265 121),(R Z5618 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2080 104),Z6782,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z785 76),(R (R Z5113 u84 84) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1476,(R Z5841 u124 124),Z1476,Z1476⟩,⟨Z2325,Z7246,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z302 7),Z3620,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z976,Z5282,Z976,Z976⟩,⟨Z1746,Z6174,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z7755,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u76 Z478 76),Z3824,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1124,(R Z5479 u124 124),Z1124,Z1124⟩,⟨(R Z1922 u69 69),Z6494,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2714 u84 84) u124 124)⟩,⟨⟨Z644,(R Z4950 u124 124),Z644,Z644⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5638 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2131,Z6846,Z2131,Z2131⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3469,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z5150 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z7491,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3670,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z996,(R Z5341 u96 96),Z996,Z996⟩,⟨(R Z1790 u36 36),Z6242,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2602⟩,⟨⟨(R u76 Z520 76),Z3864,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u71 Z1158 71),(R Z5517 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1966 104),Z6606,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z2807 126)⟩,⟨⟨Z680,(R (R Z4989 u96 96) u124 124),Z680,Z680⟩,⟨Z1346,Z5735,Z1346,Z1346⟩,⟨Z2189,Z6897,Z2189,Z2189⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R (R Z5176 u84 84) u124 124),Z897,Z897⟩,⟨Z1611,Z6038,Z1611,Z1611⟩,⟨Z2434,Z7568,Z2434,Z2434⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3733,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1062,Z5385,Z1062,Z1062⟩,⟨(R u100 Z1853 100),Z6338,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2643⟩,⟨⟨(R u76 Z580 76),(R Z4441 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1203,(R Z5600 u96 96),Z1203,Z1203⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6710 u119 119),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u64 Z2883 64)⟩,⟨⟨Z703,(R Z5040 u124 124),Z703,Z703⟩,⟨Z1381,Z5774,Z1381,Z1381⟩,⟨Z2236,Z6957,Z2236,Z2236⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z5084 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1409,(R Z5812 u124 124),Z1409,Z1409⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7058,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩⟩,⟨⟨Z268,Z3579,Z268,Z268⟩,⟨Z958,(R Z5239 u96 96),Z958,Z958⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u104 Z2498 104),Z7641,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z447,Z3799,Z447,Z447⟩,⟨Z1107,(R Z5437 u96 96),Z1107,Z1107⟩,⟨Z1897,Z6426,Z1897,Z1897⟩,Z2679⟩,⟨⟨Z609,(R Z4906 u84 84),Z609,Z609⟩,⟨(R u121 Z1274 121),(R Z5622 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6796,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),(R (R Z5119 u84 84) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1495 u125 125),(R Z5850 u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z7297,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z308 7),Z3641,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z980,(R Z5296 u124 124),Z980,Z980⟩,⟨(R u100 Z1753 100),Z6190,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2560,(R Z7817 u119 119),Z2560,Z2560⟩⟩,⟨⟨(R u76 Z482 76),Z3833,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1128,Z5490,Z1128,Z1128⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6526,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z650 u69 69),Z4962,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1319,(R Z5643 u96 96),Z1319,Z1319⟩,⟨(R (R Z2157 u46 46) u58 58),Z6884,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z5155 u84 84) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1574,Z5986,Z1574,Z1574⟩,⟨Z2396,Z7502,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z335 7),Z3677,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1038,(R Z5345 u96 96),Z1038,Z1038⟩,⟨(R u100 Z1794 100),Z6262,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2610⟩,⟨⟨(R u76 Z526 76),Z3881,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u71 Z1169 71),(R Z5549 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2815 126)⟩,⟨⟨Z687,Z5014,Z687,Z687⟩,⟨Z1363,(R Z5745 u124 124),Z1363,Z1363⟩,⟨Z2204,Z6901,Z2204,Z2204⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z909,(R Z5184 u84 84),Z909,Z909⟩,⟨(R u64 Z1626 64),Z6054,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 Z2441 127),Z7584,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z387,Z3739,Z387,Z387⟩,⟨(R Z1072 u69 69),(R Z5401 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6358,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2655⟩,⟨⟨(R u76 Z584 76),(R Z4457 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1224,(R Z5604 u96 96),Z1224,Z1224⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6718,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u7 Z710 7),(R Z5049 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1387,(R Z5781 u124 124),Z1387,Z1387⟩,⟨Z2240,Z6965,Z2240,Z2240⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5093 u84 84),Z758,Z758⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7072,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩⟩,⟨⟨Z289,Z3595,Z289,Z289⟩,⟨(R Z967 u84 84),(R Z5243 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1734 u36 36),Z6138,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z7683,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z462 u12 12),Z3805,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1113,(R (R Z5441 u96 96) u124 124),Z1113,Z1113⟩,⟨Z1905,(R Z6446 u119 119),Z1905,Z1905⟩,(R Z2689 u36 36)⟩,⟨⟨Z626,(R (R Z4919 u84 84) u124 124),Z626,Z626⟩,⟨(R u121 Z1280 121),(R Z5628 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6807,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z5123 u84 84) u96 96),Z811,Z811⟩,⟨(R Z1499 u125 125),(R Z5860 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z7353,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3647,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z984,(R Z5310 u124 124),Z984,Z984⟩,⟨Z1757,Z6206,Z1757,Z1757⟩,Z2576⟩,⟨⟨Z486,Z3840,Z486,Z486⟩,⟨(R u7 Z1137 7),(R Z5497 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1951 104),Z6546,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨Z654,(R Z4980 u96 96),Z654,Z654⟩,⟨Z1328,(R (R Z5648 u96 96) u124 124),Z1328,Z1328⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z866,(R Z5162 u84 84),Z866,Z866⟩,⟨Z1590,Z6002,Z1590,Z1590⟩,⟨(R Z2425 u63 63),Z7516,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3710,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1047,(R Z5349 u96 96),Z1047,Z1047⟩,⟨Z1817,Z6298,Z1817,Z1817⟩,Z2616⟩,⟨⟨Z545,(R Z4131 u84 84),Z545,Z545⟩,⟨Z1187,Z5569,Z1187,Z1187⟩,⟨(R u7 Z1996 7),Z6658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2826⟩,⟨⟨Z692,(R Z5019 u124 124),Z692,Z692⟩,⟨Z1370,Z5755,Z1370,Z1370⟩,⟨Z2224,Z6922,Z2224,Z2224⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3534,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z913 u84 84),(R Z5195 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1666 1),Z6070,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z7590,Z2449,Z2449⟩⟩,⟨⟨(R u1 Z402 1),Z3754,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6374,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R Z2662 u119 119)⟩,⟨⟨(R u76 Z588 76),(R Z4546 u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5609 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6733,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z719 7),(R Z5064 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1391,Z5791,Z1391,Z1391⟩,⟨Z2245,Z6980,Z2245,Z2245⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R (R Z5102 u84 84) u96 96),Z778,Z778⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5833 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7105,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z295 u69 69),Z3610,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z972,Z5268,Z972,Z972⟩,⟨(R u100 Z1740 100),Z6158,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z7734,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨Z1118,(R Z5471 u124 124),Z1118,Z1118⟩,⟨Z1914,Z6470,Z1914,Z1914⟩,Z2693⟩,⟨⟨Z632,(R Z4935 u124 124),Z632,Z632⟩,⟨Z1302,(R Z5633 u96 96),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5143 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1544 126),Z5954,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z7413,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z988,Z5321,Z988,Z988⟩,⟨Z1779,Z6226,Z1779,Z1779⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R Z515 u12 12),Z3859,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5506 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R Z6566 u119 119),Z1955,Z1955⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4985 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1338,Z5722,Z1338,Z1338⟩,⟨Z2185,Z6892,Z2185,Z2185⟩,Z3091⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3506,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R (R Z5170 u84 84) u124 124),Z882,Z882⟩,⟨(R u127 Z1595 127),Z6022,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2429,Z7525,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z363 71),Z3725,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1054,Z5373,Z1054,Z1054⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6314,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2632⟩,⟨⟨(R u76 Z576 76),(R Z4179 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1197,(R Z5582 u124 124),Z1197,Z1197⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6690,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R Z2849 u63 63)⟩,⟨⟨Z699,(R Z5034 u124 124),Z699,Z699⟩,⟨Z1376,Z5768,Z1376,Z1376⟩,⟨Z2232,Z6933,Z2232,Z2232⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3563,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z5209 u96 96),Z917,Z917⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z7595,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3776,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,Z5424,Z1088,Z1088⟩,⟨(R u100 Z1868 100),Z6394,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2666⟩,⟨⟨(R u76 Z592 76),Z4594,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 Z1242 57),(R Z5613 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6757,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z725 7),(R (R Z5071 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1395,Z5797,Z1395,Z1395⟩,⟨(R (R Z2266 u12 12) u36 36),Z6990,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z5079 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1403,(R Z5805 u124 124),Z1403,Z1403⟩,⟨(R u76 Z2272 76),Z7032,(R u76 Z2272 76),(R u76 Z2272 76)⟩⟩,⟨⟨Z262,Z3570,Z262,Z262⟩,⟨Z940,(R Z5236 u96 96),Z940,Z940⟩,⟨(R u65 Z1703 65),Z6110,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2489 104),(R Z7622 u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u65 Z431 65),Z3784,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,(R Z5434 u96 96),Z1103,Z1103⟩,⟨Z1885,Z6414,Z1885,Z1885⟩,Z2673⟩,⟨⟨(R u76 Z597 76),Z4694,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u121 Z1268 121),(R Z5619 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6791,Z2083,Z2083⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,(R (R Z5116 u84 84) u96 96),Z788,Z788⟩,⟨Z1484,Z5844,Z1484,Z1484⟩,⟨Z2330,Z7248,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z304 7),Z3632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z977,(R Z5283 u124 124),Z977,Z977⟩,⟨(R u100 Z1749 100),Z6178,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2550 121),Z7757,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u76 Z479 76),Z3825,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1125,Z5485,Z1125,Z1125⟩,⟨(R Z1923 u69 69),Z6502,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2719⟩,⟨⟨(R Z646 u69 69),(R Z4953 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5639 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,Z6857,Z2136,Z2136⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5151 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1554,Z5974,Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z7493,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z332 71),Z3671,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R Z5342 u96 96),Z1023,Z1023⟩,⟨Z1791,Z6246,Z1791,Z1791⟩,Z2605⟩,⟨⟨(R u76 Z522 76),Z3866,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u71 Z1161 71),(R Z5518 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,Z6614,Z1968,Z1968⟩,(R u126 Z2809 126)⟩,⟨⟨Z683,Z5008,Z683,Z683⟩,⟨Z1347,(R Z5736 u124 124),Z1347,Z1347⟩,⟨Z2194,Z6898,Z2194,Z2194⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R Z5178 u84 84),Z899,Z899⟩,⟨Z1612,Z6042,Z1612,Z1612⟩,⟨(R u127 Z2435 127),Z7576,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z368 71),Z3735,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,(R Z5388 u124 124),Z1064,Z1064⟩,⟨(R u100 Z1854 100),Z6342,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2647⟩,⟨⟨(R u76 Z581 76),(R Z4442 u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1205,(R Z5601 u96 96),Z1205,Z1205⟩,⟨(R u104 Z2058 104),Z6713,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2885⟩,⟨⟨Z704,Z5043,Z704,Z704⟩,⟨Z1384,Z5776,Z1384,Z1384⟩,⟨Z2237,Z6959,Z2237,Z2237⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z5085 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1412,(R Z5814 u124 124),Z1412,Z1412⟩,⟨(R u100 Z2279 100),Z7064,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z269,Z3589,Z269,Z269⟩,⟨Z961,(R Z5240 u96 96),Z961,Z961⟩,⟨Z1717,Z6126,Z1717,Z1717⟩,⟨(R Z2503 u128 128),Z7643,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z450,Z3800,Z450,Z450⟩,⟨Z1108,(R Z5438 u96 96),Z1108,Z1108⟩,⟨Z1899,Z6434,Z1899,Z1899⟩,Z2681⟩,⟨⟨Z620,(R (R Z4908 u84 84) u96 96),Z620,Z620⟩,⟨(R u121 Z1276 121),(R (R Z5623 u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,(R (R Z5120 u84 84) u96 96),Z799,Z799⟩,⟨(R Z1496 u125 125),Z5854,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z7303,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z981,(R Z5301 u124 124),Z981,Z981⟩,⟨(R u100 Z1754 100),Z6194,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2563,Z7821,Z2563,Z2563⟩⟩,⟨⟨Z483,Z3835,Z483,Z483⟩,⟨Z1129,Z5491,Z1129,Z1129⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6534,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z651 u69 69),(R Z4964 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1322,(R Z5644 u96 96),Z1322,Z1322⟩,⟨(R (R Z2159 u46 46) u58 58),Z6885,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5158 u84 84),Z859,Z859⟩,⟨(R Z1575 u63 63),Z5990,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2401,Z7510,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z336 7),Z3679,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1041,(R Z5346 u96 96),Z1041,Z1041⟩,⟨(R u100 Z1796 100),Z6278,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2611⟩,⟨⟨(R u76 Z529 76),(R Z4050 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u71 Z1172 71),(R Z5557 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2816 126)⟩,⟨⟨Z689,Z5015,Z689,Z689⟩,⟨Z1364,(R Z5748 u124 124),Z1364,Z1364⟩,⟨Z2207,Z6918,Z2207,Z2207⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3527,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z910,(R (R Z5185 u84 84) u124 124),Z910,Z910⟩,⟨(R Z1627 u30 30),Z6058,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2443 127),Z7586,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1073 u69 69),Z5404,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z1858 100),Z6362,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2659⟩,⟨⟨(R u76 Z585 76),(R Z4458 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5605 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u104 Z2064 104),Z6720,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u104 Z2923 104)⟩,⟨⟨(R u7 Z713 7),(R Z5052 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1388,(R Z5784 u124 124),Z1388,Z1388⟩,⟨Z2241,Z6967,Z2241,Z2241⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,(R Z5096 u84 84),Z761,Z761⟩,⟨Z1458,(R Z5821 u124 124),Z1458,Z1458⟩,⟨Z2295,Z7078,Z2295,Z2295⟩⟩,⟨⟨Z290,Z3596,Z290,Z290⟩,⟨(R Z968 u84 84),(R Z5244 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1735 u36 36),Z6142,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2518 57),Z7691,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u76 Z467 76),Z3806,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1114,(R Z5462 u124 124),Z1114,Z1114⟩,⟨Z1908,Z6450,Z1908,Z1908⟩,(R Z2690 u36 36)⟩,⟨⟨Z628,(R Z4924 u96 96),Z628,Z628⟩,⟨Z1282,(R Z5629 u96 96),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6808,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R Z5124 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1533 126),(R Z5864 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2347 u125 125),Z7398,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3649,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z985,(R Z5314 u96 96),Z985,Z985⟩,⟨Z1758,Z6210,Z1758,Z1758⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨Z491,Z3841,Z491,Z491⟩,⟨(R u7 Z1139 7),Z5500,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1952 104),Z6554,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨Z657,(R Z4981 u96 96),Z657,Z657⟩,⟨Z1331,(R (R Z5650 u96 96) u124 124),Z1331,Z1331⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z875,(R (R Z5163 u84 84) u124 124),Z875,Z875⟩,⟨Z1591,Z6006,Z1591,Z1591⟩,⟨(R Z2426 u63 63),Z7518,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z3712,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1049,(R (R Z5350 u96 96) u124 124),Z1049,Z1049⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6302,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2619⟩,⟨⟨(R u76 Z573 76),(R Z4150 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1193,(R Z5570 u124 124),Z1193,Z1193⟩,⟨(R u7 Z1997 7),Z6662,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2828⟩,⟨⟨Z693,Z5021,Z693,Z693⟩,⟨Z1372,Z5758,Z1372,Z1372⟩,⟨Z2226,Z6923,Z2226,Z2226⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3545,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z914 u84 84),Z5204,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u1 Z1672 1),Z6074,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z7591,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z415 65),Z3756,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,(R Z5410 u124 124),Z1077,Z1077⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6378,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2663⟩,⟨⟨(R u76 Z589 76),Z4554,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5610 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u104 Z2070 104),Z6735,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1392,Z5793,Z1392,Z1392⟩,⟨Z2248,Z6982,Z2248,Z2248⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u12 12),(R Z5106 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5835 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7118,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),Z3611,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z973,Z5270,Z973,Z973⟩,⟨(R u100 Z1741 100),Z6162,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),(R Z7747 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z473,Z3821,Z473,Z473⟩,⟨Z1119,Z5474,Z1119,Z1119⟩,⟨(R Z1919 u69 69),Z6478,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u100 Z2695 100)⟩,⟨⟨Z635,(R Z4939 u96 96),Z635,Z635⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5634 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6829,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z5145 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1545 126),Z5958,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),Z7421,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3665,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z989,Z5324,Z989,Z989⟩,⟨(R Z1787 u36 36),(R Z6230 u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R Z517 u12 12),Z3861,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5511 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z6586,Z1957,Z1957⟩,(R u126 Z2800 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4986 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1339,(R Z5723 u124 124),Z1339,Z1339⟩,⟨Z2186,Z6893,Z2186,Z2186⟩,(R Z3095 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3509,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,(R Z5172 u84 84),Z885,Z885⟩,⟨(R u127 Z1597 127),(R Z6026 u119 119),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2430 127),Z7529,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3727,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1056,Z5375,Z1056,Z1056⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6318,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2635⟩,⟨⟨(R u76 Z577 76),Z4278,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1198,(R Z5584 u124 124),Z1198,Z1198⟩,⟨(R u71 Z2016 71),Z6694,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2850 u63 63)⟩,⟨⟨Z700,Z5036,Z700,Z700⟩,⟨Z1377,Z5769,Z1377,Z1377⟩,⟨Z2233,Z6936,Z2233,Z2233⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3564,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z919,Z5213,Z919,Z919⟩,⟨(R u65 Z1695 65),Z6094,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2482 104),(R Z7596 u119 119),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u65 Z424 65),Z3778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5428,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R Z6398 u119 119),Z1871,Z1871⟩,Z2667⟩,⟨⟨(R u76 Z593 76),(R Z4614 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u57 Z1248 57),(R Z5614 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6764,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z733 71),(R Z5073 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1396,Z5799,Z1396,Z1396⟩,⟨(R (R Z2267 u12 12) u36 36),Z6999,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z5081 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1405,Z5808,Z1405,Z1405⟩,⟨(R u100 Z2273 100),Z7054,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z265,Z3572,Z265,Z265⟩,⟨Z942,(R Z5237 u96 96),Z942,Z942⟩,⟨(R u65 Z1704 65),Z6114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2493,Z7628,Z2493,Z2493⟩⟩,⟨⟨Z436,Z3786,Z436,Z436⟩,⟨Z1105,(R Z5435 u96 96),Z1105,Z1105⟩,⟨Z1893,Z6418,Z1893,Z1893⟩,Z2675⟩,⟨⟨(R u76 Z598 76),(R Z4703 u124 124),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u121 Z1270 121),(R Z5620 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6793,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),(R (R Z5117 u84 84) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1485,(R Z5845 u124 124),Z1485,Z1485⟩,⟨Z2332,Z7293,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z305 7),Z3633,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z978,(R Z5290 u124 124),Z978,Z978⟩,⟨(R u100 Z1750 100),Z6182,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2551 121),(R Z7768 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u76 Z480 76),Z3829,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1126,(R Z5486 u124 124),Z1126,Z1126⟩,⟨Z1924,Z6506,Z1924,Z1924⟩,Z2735⟩,⟨⟨(R Z647 u69 69),Z4956,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1316,(R Z5640 u96 96),Z1316,Z1316⟩,⟨Z2140,(R Z6862 u119 119),Z2140,Z2140⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3471,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5152 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1556,Z5978,Z1556,Z1556⟩,⟨(R u126 Z2393 126),Z7497,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3674,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1025,(R Z5343 u96 96),Z1025,Z1025⟩,⟨(R u100 Z1792 100),Z6254,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2607⟩,⟨⟨(R u76 Z523 76),Z3868,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u71 Z1163 71),(R (R Z5519 u96 96) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,(R u126 Z2812 126)⟩,⟨⟨Z684,(R Z5010 u124 124),Z684,Z684⟩,⟨Z1349,(R Z5741 u124 124),Z1349,Z1349⟩,⟨Z2196,Z6899,Z2196,Z2196⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R Z5180 u84 84),Z907,Z907⟩,⟨Z1614,Z6046,Z1614,Z1614⟩,⟨(R u127 Z2437 127),Z7578,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3737,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1067,(R Z5395 u124 124),Z1067,Z1067⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6350,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2648⟩,⟨⟨(R u76 Z582 76),(R Z4443 u96 96),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1207,(R Z5602 u96 96),Z1207,Z1207⟩,⟨(R u104 Z2059 104),Z6715,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u64 Z2896 64)⟩,⟨⟨Z705,(R Z5045 u124 124),Z705,Z705⟩,⟨Z1385,(R Z5777 u124 124),Z1385,Z1385⟩,⟨Z2238,Z6960,Z2238,Z2238⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R (R Z5086 u84 84) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u76 Z1423 76),Z5817,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2281 76),Z7068,(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨Z270,Z3591,Z270,Z270⟩,⟨(R Z964 u84 84),(R Z5241 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨Z2507,Z7650,Z2507,Z2507⟩⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,⟨Z1109,(R Z5439 u96 96),Z1109,Z1109⟩,⟨Z1900,Z6438,Z1900,Z1900⟩,Z2684⟩,⟨⟨Z621,(R Z4914 u84 84),Z621,Z621⟩,⟨(R u121 Z1277 121),(R Z5625 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6802,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨Z35,Z3428,Z35,Z35⟩,⟨(R u76 Z802 76),(R (R Z5121 u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1497 u125 125),(R Z5855 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),Z7322,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z982,(R Z5305 u124 124),Z982,Z982⟩,⟨Z1755,Z6198,Z1755,Z1755⟩,⟨Z2564,(R Z7822 u119 119),Z2564,Z2564⟩⟩,⟨⟨Z484,Z3837,Z484,Z484⟩,⟨(R u7 Z1132 7),(R Z5492 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6538,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2755⟩,⟨⟨Z652,(R Z4966 u96 96),Z652,Z652⟩,⟨Z1325,(R (R Z5645 u96 96) u124 124),Z1325,Z1325⟩,⟨(R (R Z2161 u46 46) u58 58),Z6886,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5159 u84 84),Z864,Z864⟩,⟨(R Z1577 u63 63),Z5994,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z7512,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z337 7),Z3707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,(R Z5347 u96 96),Z1044,Z1044⟩,⟨(R u100 Z1797 100),Z6286,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2612⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,⟨(R Z1177 u119 119),Z5562,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u7 Z1993 7),Z6646,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2818 126)⟩,⟨⟨Z690,Z5016,Z690,Z690⟩,⟨Z1365,(R Z5750 u124 124),Z1365,Z1365⟩,⟨Z2208,Z6919,Z2208,Z2208⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3530,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z911 u84 84),(R (R Z5188 u84 84) u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨(R u127 Z2444 127),Z7588,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3750,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1074 u69 69),Z5405,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z1859 100),Z6366,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2660 u119 119)⟩,⟨⟨(R u76 Z586 76),(R Z4459 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5606 u96 96) u124 124),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6729,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R Z2926 u119 119) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z5054 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1389,(R Z5786 u124 124),Z1389,Z1389⟩,⟨Z2242,Z6968,Z2242,Z2242⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z773,(R Z5099 u84 84),Z773,Z773⟩,⟨Z1461,(R Z5826 u124 124),Z1461,Z1461⟩,⟨Z2310,Z7096,Z2310,Z2310⟩⟩,⟨⟨Z293,Z3606,Z293,Z293⟩,⟨Z969,(R (R Z5245 u96 96) u124 124),Z969,Z969⟩,⟨(R Z1736 u36 36),Z6146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2535 121),Z7695,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z469 76),Z3808,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1115,Z5466,Z1115,Z1115⟩,⟨Z1909,Z6454,Z1909,Z1909⟩,(R Z2691 u36 36)⟩,⟨⟨Z629,Z4927,Z629,Z629⟩,⟨Z1288,(R (R Z5630 u96 96) u124 124),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1535 126),(R Z5866 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z7400,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z986,Z5317,Z986,Z986⟩,⟨Z1763,Z6218,Z1763,Z1763⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨(R u7 Z1141 7),(R Z5501 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1953 104),Z6558,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨Z663,(R Z4982 u96 96),Z663,Z663⟩,⟨Z1336,(R Z5715 u124 124),Z1336,Z1336⟩,⟨Z2180,Z6890,Z2180,Z2180⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,(R Z5167 u84 84),Z877,Z877⟩,⟨(R u127 Z1592 127),Z6014,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2427 u63 63),Z7520,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z3713,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,Z5369,Z1051,Z1051⟩,⟨(R u100 Z1847 100),Z6306,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2620⟩,⟨⟨(R u76 Z574 76),(R Z4154 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1194,(R Z5575 u124 124),Z1194,Z1194⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6666,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R Z2847 u63 63)⟩,⟨⟨Z695,Z5022,Z695,Z695⟩,⟨Z1373,(R Z5759 u124 124),Z1373,Z1373⟩,⟨Z2228,Z6928,Z2228,Z2228⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3547,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z915,Z5205,Z915,Z915⟩,⟨(R u65 Z1689 65),Z6078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2460 64),Z7593,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3763,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1079,(R Z5413 u124 124),Z1079,Z1079⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6386,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R Z2664 u119 119)⟩,⟨⟨(R u76 Z590 76),Z4562,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1235,(R Z5611 u96 96),Z1235,Z1235⟩,⟨(R u104 Z2071 104),Z6737,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1393,(R Z5794 u124 124),Z1393,Z1393⟩,⟨Z2254,Z6985,Z2254,Z2254⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z780 u12 12),(R Z5108 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5838,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7126,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R Z297 u69 69),Z3613,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z974,(R Z5275 u124 124),Z974,Z974⟩,⟨Z1743,(R Z6166 u119 119),Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z7752,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z476,Z3822,Z476,Z476⟩,⟨Z1121,Z5476,Z1121,Z1121⟩,⟨(R Z1920 u69 69),Z6486,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u100 Z2698 100)⟩,⟨⟨Z637,Z4942,Z637,Z637⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5635 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z5146 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1546 126),Z5962,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z7442,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z990,(R Z5325 u124 124),Z990,Z990⟩,⟨(R Z1788 u36 36),Z6234,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2596⟩,⟨⟨(R Z518 u12 12),Z3862,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5514 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1963 104),Z6594,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z2803 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4987 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1340,(R Z5730 u124 124),Z1340,Z1340⟩,⟨Z2187,Z6894,Z2187,Z2187⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,(R Z5173 u84 84),Z887,Z887⟩,⟨(R u127 Z1598 127),Z6030,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2431,(R Z7530 u119 119),Z2431,Z2431⟩⟩,⟨⟨(R u71 Z365 71),Z3729,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,(R Z5380 u124 124),Z1058,Z1058⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6322,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2637⟩,⟨⟨(R u76 Z578 76),(R Z4306 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1200,(R Z5598 u96 96),Z1200,Z1200⟩,⟨(R u71 Z2018 71),(R Z6698 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2851 u63 63)⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨Z1378,Z5771,Z1378,Z1378⟩,⟨Z2234,Z6942,Z2234,Z2234⟩,(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3566,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z922,(R Z5220 u124 124),Z922,Z922⟩,⟨(R u65 Z1698 65),(R Z6098 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z7608,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z427 65),Z3780,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5429 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1874,Z6402,Z1874,Z1874⟩,Z2668⟩,⟨⟨(R u76 Z594 76),Z4649,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u57 Z1250 57),(R (R Z5615 u96 96) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6779,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z736 71),(R (R Z5075 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1398,(R Z5800 u124 124),Z1398,Z1398⟩,⟨(R (R Z2268 u12 12) u36 36),Z7010,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z5082 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1407,(R Z5809 u124 124),Z1407,Z1407⟩,⟨(R u76 Z2275 76),Z7055,(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨Z267,Z3574,Z267,Z267⟩,⟨Z943,(R Z5238 u96 96),Z943,Z943⟩,⟨Z1706,Z6118,Z1706,Z1706⟩,⟨(R u104 Z2495 104),Z7637,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,⟨Z1106,(R Z5436 u96 96),Z1106,Z1106⟩,⟨Z1894,Z6422,Z1894,Z1894⟩,Z2677⟩,⟨⟨Z599,(R Z4722 u124 124),Z599,Z599⟩,⟨(R u121 Z1271 121),(R Z5621 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),(R (R Z5118 u84 84) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1487,(R Z5848 u124 124),Z1487,Z1487⟩,⟨Z2334,Z7294,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z306 7),Z3635,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z979,Z5295,Z979,Z979⟩,⟨(R u100 Z1752 100),Z6186,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2556,Z7806,Z2556,Z2556⟩⟩,⟨⟨(R u76 Z481 76),Z3830,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1127,Z5489,Z1127,Z1127⟩,⟨Z1931,Z6518,Z1931,Z1931⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z649 u69 69),Z4959,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1317,(R (R Z5641 u96 96) u124 124),Z1317,Z1317⟩,⟨Z2151,Z6879,Z2151,Z2151⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5154 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,Z5982,Z1564,Z1564⟩,⟨(R u126 Z2394 126),Z7499,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨Z1032,(R Z5344 u96 96),Z1032,Z1032⟩,⟨(R u100 Z1793 100),Z6258,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2608⟩,⟨⟨(R u76 Z525 76),Z3875,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u71 Z1167 71),(R Z5540 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,(R Z6626 u119 119),Z1977,Z1977⟩,(R u126 Z2813 126)⟩,⟨⟨Z685,Z5012,Z685,Z685⟩,⟨Z1358,Z5744,Z1358,Z1358⟩,⟨Z2198,(R Z6900 u119 119),Z2198,Z2198⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R (R Z5181 u84 84) u124 124),Z908,Z908⟩,⟨(R u64 Z1616 64),Z6050,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2439 127),Z7582,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3738,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1070 u69 69),Z5400,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6354,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2649⟩,⟨⟨(R u76 Z583 76),(R Z4451 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1212,(R Z5603 u96 96),Z1212,Z1212⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6716,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R Z2901 u40 40) u54 54)⟩,⟨⟨(R u7 Z707 7),Z5047,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1386,Z5780,Z1386,Z1386⟩,⟨Z2239,Z6961,Z2239,Z2239⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,(R (R Z5089 u84 84) u96 96),Z754,Z754⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z5818,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7069,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩⟩,⟨⟨Z287,Z3593,Z287,Z287⟩,⟨(R Z966 u84 84),(R Z5242 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1730,Z6134,Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z7665,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z461 u12 12),Z3803,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1112,(R Z5440 u96 96),Z1112,Z1112⟩,⟨Z1903,Z6442,Z1903,Z1903⟩,(R Z2687 u36 36)⟩,⟨⟨Z625,(R Z4916 u84 84),Z625,Z625⟩,⟨(R u121 Z1279 121),(R Z5626 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6804,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),(R (R Z5122 u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1498 u125 125),(R Z5858 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z7332,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3645,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z983,(R Z5308 u124 124),Z983,Z983⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨Z2570,(R Z7842 u119 119),Z2570,Z2570⟩⟩,⟨⟨Z485,Z3839,Z485,Z485⟩,⟨(R u7 Z1135 7),Z5494,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6542,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2764⟩,⟨⟨Z653,(R Z4977 u124 124),Z653,Z653⟩,⟨Z1326,(R Z5647 u96 96),Z1326,Z1326⟩,⟨(R (R Z2162 u46 46) u58 58),Z6887,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z865,(R Z5160 u84 84),Z865,Z865⟩,⟨(R Z1579 u63 63),Z5998,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z7514,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z339 7),Z3708,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,(R Z5348 u96 96),Z1046,Z1046⟩,⟨(R u100 Z1799 100),Z6294,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2613⟩,⟨⟨Z535,(R Z4126 u84 84),Z535,Z535⟩,⟨Z1182,(R Z5564 u124 124),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z6650 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2821⟩,⟨⟨Z691,Z5017,Z691,Z691⟩,⟨Z1369,Z5754,Z1369,Z1369⟩,⟨Z2222,Z6920,Z2222,Z2222⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3531,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z912 u84 84),(R (R Z5190 u84 84) u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u1 Z1663 1),Z6066,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2446 127),Z7589,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u1 Z398 1),Z3752,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1075 u69 69),(R Z5406 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z1860 100),Z6370,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2661 u119 119)⟩,⟨⟨(R u76 Z587 76),(R (R Z4462 u96 96) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1231 u84 84),(R Z5608 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6732,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z716 7),(R (R Z5060 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1390,Z5789,Z1390,Z1390⟩,⟨Z2243,Z6969,Z2243,Z2243⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,(R (R Z5100 u84 84) u124 124),Z774,Z774⟩,⟨Z1464,(R Z5830 u124 124),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),Z7097,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),Z3609,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z971,(R Z5266 u124 124),Z971,Z971⟩,⟨(R Z1738 u36 36),Z6154,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2538 121),Z7728,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u76 Z470 76),Z3809,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1116,Z5468,Z1116,Z1116⟩,⟨Z1911,Z6462,Z1911,Z1911⟩,(R Z2692 u36 36)⟩,⟨⟨Z631,Z4933,Z631,Z631⟩,⟨Z1296,(R Z5632 u96 96),Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z6816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1536 126),(R Z5869 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z7412,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3661,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z987,Z5320,Z987,Z987⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,(R Z2584 u58 58)⟩,⟨⟨(R Z514 u12 12),Z3858,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5504 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1954 104),Z6562,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2770 u125 125)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4984 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1337,Z5720,Z1337,Z1337⟩,⟨Z2183,Z6891,Z2183,Z2183⟩,(R u64 Z3090 64)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z879,(R Z5168 u84 84),Z879,Z879⟩,⟨(R u127 Z1594 127),Z6018,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2428,Z7523,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z362 71),Z3715,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,(R Z5371 u124 124),Z1053,Z1053⟩,⟨(R u100 Z1848 100),Z6310,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2623⟩,⟨⟨(R u76 Z575 76),(R Z4170 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1195,(R Z5579 u124 124),Z1195,Z1195⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6670 u119 119),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2848⟩,⟨⟨Z696,(R Z5027 u124 124),Z696,Z696⟩,⟨Z1375,(R Z5766 u124 124),Z1375,Z1375⟩,⟨Z2230,Z6932,Z2230,Z2230⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3550,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z916 u84 84),(R Z5206 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z7594,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z421 65),Z3775,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,(R Z5415 u124 124),Z1082,Z1082⟩,⟨(R u100 Z1864 100),Z6390,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2665 u119 119)⟩,⟨⟨(R u76 Z591 76),(R Z4582 u124 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z1239 57),(R Z5612 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2072 104),Z6746,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z723 7),(R Z5070 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1394,Z5796,Z1394,Z1394⟩,⟨(R (R Z2264 u12 12) u36 36),Z6986,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u12 12),(R Z5112 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1475,Z5840,Z1475,Z1475⟩,⟨Z2323,Z7217,Z2323,Z2323⟩⟩,⟨⟨(R Z298 u69 69),Z3615,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z975,Z5278,Z975,Z975⟩,⟨Z1744,Z6170,Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z7753 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z477 76),Z3823,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1123,Z5478,Z1123,Z1123⟩,⟨(R Z1921 u69 69),(R Z6490 u119 119),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u100 Z2704 100)⟩,⟨⟨Z641,Z4948,Z641,Z641⟩,⟨(R Z1312 u58 58),(R (R Z5636 u96 96) u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),Z6837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R Z5148 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1547 u96 96),Z5966,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2388 126),Z7490,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3668,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z992,(R Z5327 u96 96),Z992,Z992⟩,⟨(R Z1789 u36 36),Z6238,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2599⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,⟨(R u7 Z1149 7),(R Z5515 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1965 104),Z6602,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z2806 126)⟩,⟨⟨Z679,(R Z4988 u96 96),Z679,Z679⟩,⟨Z1341,Z5732,Z1341,Z1341⟩,⟨Z2188,Z6895,Z2188,Z2188⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,(R Z5175 u84 84),Z895,Z895⟩,⟨(R Z1600 u96 96),Z6034,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2433 127),Z7562,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3732,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,Z5383,Z1060,Z1060⟩,⟨(R u100 Z1852 100),Z6334,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2642⟩,⟨⟨(R u76 Z579 76),(R Z4430 u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1201,(R Z5599 u96 96),Z1201,Z1201⟩,⟨(R u71 Z2021 71),Z6702,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2878⟩,⟨⟨Z702,Z5039,Z702,Z702⟩,⟨Z1379,(R Z5772 u124 124),Z1379,Z1379⟩,⟨Z2235,Z6948,Z2235,Z2235⟩,(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3568,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R Z5222 u96 96),Z926,Z926⟩,⟨(R u65 Z1700 65),Z6102,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2485 104),Z7612,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u65 Z428 65),Z3782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5432 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1877,Z6406,Z1877,Z1877⟩,Z2670⟩,⟨⟨(R u76 Z595 76),Z4661,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u57 Z1251 57),(R Z5617 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2076 104),Z6780,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z739 71),(R Z5077 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1399,Z5802,Z1399,Z1399⟩,⟨Z2269,Z7023,Z2269,Z2269⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40341 ok40341)
