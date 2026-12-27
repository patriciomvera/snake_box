import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s19906 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 117659958689846) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1417261) (lf 5973401685) (lf 3408241)) (node (node (lf 1269907) (lf 936859781422514250) (lf 1269907) (lf 1269907)) (lf 3557072917) (lf 13134568226422340206628) (lf 8412670144302153367576)) (node (node (lf 18143888236565) (lf 7969930278730879074340) (lf 18143888236565) (lf 18143888236565)) (lf 15235375299) (lf 1957999) (lf 117658213859356)) (node (lf 99517413531813) (lf 5302214727) (lf 3244301) (lf 8412634126500250615852))) (node (node (node (lf 11275468937) (lf 117660227125306) (lf 11275468937) (lf 11275468937)) (lf 95119165653132) (lf 104576584816600607743361050) (lf 3391869)) (node (node (lf 99516339658901) (lf 8560036922513145774088) (lf 99516339658901) (lf 99516339658901)) (lf 1107989974220161190) (lf 131407277777123) (lf 6641602571436743295004)) (node (node (lf 4228128799) (lf 8781695107665167712298) (lf 4228128799) (lf 4228128799)) (lf 1468229558850871362) (lf 1657384043480219696) (lf 98967321215016)) (node (lf 127005338443943) (lf 1712209) (lf 3457325) (lf 100067638165556))) (node (node (node (lf 1216014783430770704) (lf 1867876) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040452267) (lf 6241820749) (lf 92369177608216)) (node (node (lf 100066162573458) (lf 6125039685380314759180) (lf 100066162573458) (lf 100066162573458)) (lf 104466155389082) (lf 7047274597) (lf 8486313007608072929308)) (node (node (lf 88521357631641) (lf 8560226107782356140102) (lf 88521357631641) (lf 88521357631641)) (lf 129206509478091) (lf 135255098540210) (lf 117659019165736)) (node (lf 7046832169) (lf 14430134419) (lf 3162439) (lf 128654940913716))) (node (node (node (lf 5436219409) (lf 119861129461846) (lf 5436219409) (lf 5436219409)) (lf 3959857203) (lf 1859683) (lf 8486313005409049673752)) (node (node (lf 119307817394313) (lf 7969759133148945661972) (lf 119307817394313) (lf 119307817394313)) (lf 12819243169) (lf 131407411765419) (lf 117658213859356)) (node (lf 12013854883) (lf 44535388872717) (lf 1007725) (lf 100067101294636)) (node (lf 58827831877675) (lf 117112082825364) (lf 3244383) (lf 102266795671606)))) (node (node (node (node (lf 13020446866) (lf 128655075131446) (lf 13020446866) (lf 13020446866)) (lf 24741897609229) (lf 5973385241) (lf 3391859)) (node (node (lf 14161240211) (lf 1044953869060997208) (lf 14161240211) (lf 14161240211)) (lf 12148162708) (lf 128108474425541) (lf 119856968712216)) (node (node (lf 33537319477269) (lf 8560054953404329705510) (lf 33537319477269) (lf 33537319477269)) (lf 55531042086981) (lf 131407411994799) (lf 128653330300956)) (node (lf 810742502202319010) (lf 7449862223) (lf 3440925) (lf 8634031084182186917932))) (node (node (node (lf 9887652997286160605188) (lf 116561923440716) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228259887) (lf 122060489244874) (lf 3506557)) (node (node (lf 810733705035423890) (lf 8560081958509419560968) (lf 810733705035423890) (lf 810733705035423890)) (lf 434217) (lf 135805324288167) (lf 7822194192156302082076)) (node (node (lf 1319071) (lf 8560262124484747264048) (lf 1319071) (lf 1319071)) (lf 127008023044291) (lf 974899) (lf 7822239234749645635624)) (node (lf 1035923583082487970) (lf 14027440272) (lf 3244337) (lf 100067638165556))) (node (node (node (lf 1433759) (lf 8634031101774372962380) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 6376087639) (lf 94568200896536)) (node (node (lf 117659959279762) (lf 7969786150348663422988) (lf 117659959279762) (lf 117659959279762)) (lf 4094124061) (lf 860201) (lf 100066027552796)) (node (node (lf 10805813401) (lf 7969930299621600002122) (lf 10805813401) (lf 10805813401)) (lf 120410416439491) (lf 974903) (lf 98967589650476)) (node (lf 128104447402149) (lf 1744981) (lf 3293515) (lf 8043699249423435006004))) (node (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (lf 12550840499) (lf 15504023779) (lf 7822239225953552613400)) (node (node (lf 120407194837147) (lf 8191327227616722354196) (lf 120407194837147) (lf 120407194837147)) (lf 12752126112) (lf 130857655943338) (lf 7822338307344378200092)) (node (lf 8338730055520019054755) (lf 100344827939109294114897932) (lf 892989) (lf 8412553061706957799468)) (node (lf 129204361732267) (lf 119311441748167) (lf 3490145) (lf 117659958689846)))) (node (node (node (node (lf 2483134469) (lf 125356808634426) (lf 2483134469) (lf 2483134469)) (lf 90673421238059478307602444) (lf 14564376788) (lf 3408249)) (node (node (lf 46732801155093) (lf 7969624018563054534664) (lf 46732801155093) (lf 46732801155093)) (lf 4228309031) (lf 127558718603428) (lf 128653061865496)) (node (node (lf 88521223397517) (lf 8560199068592405823526) (lf 88521223397517) (lf 88521223397517)) (lf 125907840311491) (lf 131407344681134) (lf 7822194198753371848744)) (node (lf 1026919682631073957) (lf 16040730831) (lf 3195173) (lf 8486484153190006341676))) (node (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 999919527894007962) (lf 6641530511643681980440)) (node (node (lf 954862087519273109) (lf 7969930263337716285448) (lf 954862087519273109) (lf 954862087519273109)) (lf 94905178124558541550665770) (lf 9076870068535266394310) (lf 94568469331996)) (node (node (lf 12819095707) (lf 7969930293024530235454) (lf 12819095707) (lf 12819095707)) (lf 126458200121538) (lf 811059) (lf 116559507521576)) (node (lf 1384489) (lf 6107603027) (lf 3473717) (lf 8486340042399976734772))) (node (node (node (lf 1187857) (lf 8634103159368411021388) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 122610177982670) (lf 8633850929201975492632)) (node (node (lf 10805780629) (lf 8560262104693537964044) (lf 10805780629) (lf 10805780629)) (lf 1564735) (lf 15638249640) (lf 100066027552796)) (node (node (lf 2617548835) (lf 8191327260602071187536) (lf 2617548835) (lf 2617548835)) (lf 981897982156300482) (lf 16577650871) (lf 8633886968994110799916)) (node (lf 128104447385737) (lf 12544200349672429617172) (lf 3391829) (lf 8412670159695316156468))) (node (node (node (lf 11879587985) (lf 128657491050586) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 15772475619) (lf 102264782405656)) (node (node (lf 120409073901723) (lf 8191327230915257237530) (lf 120409073901723) (lf 120409073901723)) (lf 13356277955) (lf 7315742797) (lf 7896161312436369653788)) (node (lf 55528894341157) (lf 114362968260804) (lf 3318163) (lf 116559775957036)) (node (lf 102816082649251) (lf 135804250415303) (lf 3457381) (lf 7822338321638029361206)))) (node (node (node (node (lf 1188972292932182020) (lf 8486421110491804434490) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 97318390243469) (lf 14564360344) (lf 3506553)) (node (node (lf 117108257235091) (lf 6272640657369000624136) (lf 117108257235091) (lf 117108257235091)) (lf 12819292327) (lf 1892455) (lf 7895963154052764991516)) (node (node (lf 87971467575436) (lf 8781695105466144456742) (lf 87971467575436) (lf 87971467575436)) (lf 125358017388738) (lf 7449747505) (lf 98967321215016)) (node (lf 10847144912193109426215) (lf 14966972615) (lf 3260711) (lf 125355869110316))) (node (node (node (lf 94568470151309) (lf 128657222615126) (lf 94568470151309) (lf 94568470151309)) (lf 12819243183) (lf 6241869853) (lf 92369177608216)) (node (node (lf 14429708441) (lf 6124985642184786214924) (lf 14429708441) (lf 14429708441)) (lf 105015911211163) (lf 9076870068535266164902) (lf 7822230220953321111580)) (node (node (lf 14966841503) (lf 7969930296323065118788) (lf 14966841503) (lf 14966841503)) (lf 58829979623499) (lf 2023603) (lf 7822338313941447966760)) (node (lf 7046766631) (lf 14295916739) (lf 3391803) (lf 116560312827956))) (node (node (node (lf 2214731785) (lf 119860995244116) (lf 2214731785) (lf 2214731785)) (lf 11879653521) (lf 6376005665) (lf 7822230218754297856024)) (node (node (lf 14563877001) (lf 6125039689778361270292) (lf 14563877001) (lf 14563877001)) (lf 12819325087) (lf 109412288176133265261609034) (lf 8486340029205837201436)) (node (node (lf 11476967587) (lf 8560289168072744091736) (lf 11476967587) (lf 11476967587)) (lf 1053962173398212802) (lf 206716105719896) (lf 7822239236948668891180)) (node (lf 1044928033423917192) (lf 119311307415701) (lf 3359067) (lf 8634103146174271488052))) (node (node (node (lf 1220755) (lf 972858891627593748) (lf 1220755) (lf 1220755)) (lf 6863008549520194945170) (lf 15772442787) (lf 119856968712216)) (node (node (lf 981886983952629915) (lf 8560262115688654241824) (lf 981886983952629915) (lf 981886983952629915)) (lf 13624729795) (lf 892973) (lf 8634031075386093895708)) (node (lf 125905424130211) (lf 114362968211596) (lf 3211529) (lf 128654404042796)) (node (lf 1053937981860438178) (lf 14967038151) (lf 3391851) (lf 8043735279319965663286))))) (node (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 5973401685) (lf 3457393)) (node (node (lf 1466515) (lf 972891876976427088) (lf 1466515) (lf 1466515)) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 116558433779736)) (node (node (lf 18143888236557) (lf 8191327236412815376420) (lf 18143888236557) (lf 18143888236557)) (lf 8338874188302428700867) (lf 7449960551) (lf 8486484144393913319452)) (node (lf 125905692598437) (lf 6375989323) (lf 3162383) (lf 8633995055385167888428))) (node (node (node (lf 11275534473) (lf 119859250413626) (lf 11275534473) (lf 11275534473)) (lf 96768634421388) (lf 122610245066907) (lf 3416479)) (node (node (lf 117108525703317) (lf 8781397851398063046664) (lf 117108525703317) (lf 117108525703317)) (lf 450613) (lf 135805726957799) (lf 6715389547731715719196)) (node (node (lf 6375612447) (lf 8560181059691454447664) (lf 6375612447) (lf 6375612447)) (lf 12027736550504854511682) (lf 1007735) (lf 6863008542915004121128)) (node (lf 127005875314855) (lf 663629) (lf 3522861) (lf 7822239241346715402292))) (node (node (node (lf 1302673) (lf 1884262) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 6241820701) (lf 6641602569237720039448)) (node (node (lf 117658348617874) (lf 7969714092754625363980) (lf 117658348617874) (lf 117658348617874)) (lf 102816283967642) (lf 860263) (lf 8633886960198017777692)) (node (node (lf 10805829789) (lf 8560262136579375169606) (lf 10805829789) (lf 10805829789)) (lf 120410282221763) (lf 2023543) (lf 8486529186987256873000)) (node (lf 7046766601) (lf 14698569923) (lf 3211591) (lf 1474612))) (node (node (node (lf 9731940489) (lf 8634103164865969160278) (lf 9731940489) (lf 9731940489)) (lf 3691405347) (lf 6913040483) (lf 98966247473176)) (node (node (lf 972865490711117960) (lf 7969786154746709934100) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564849) (lf 129207851638955) (lf 119857237147676)) (node (lf 15235080355) (lf 100344827939109294114947140) (lf 1007709) (lf 102266124582956)) (node (lf 58827831894059) (lf 118761551593620) (lf 3318163) (lf 8633913996089433210934)))) (node (node (node (node (lf 872488965) (lf 112162668904506) (lf 872488965) (lf 872488965)) (lf 33538393350181) (lf 5973385241) (lf 3424627)) (node (node (lf 1220629) (lf 5460866824533992112136) (lf 1220629) (lf 1220629)) (lf 99517749035156) (lf 128108474425509) (lf 8634103130781108699160)) (node (node (lf 85837127663781805736280084) (lf 7969786164642314584102) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042021381) (lf 131407344877774) (lf 6641602578033813061672)) (node (lf 1026915284316102818) (lf 14027448523) (lf 3522845) (lf 116559775957036))) (node (node (node (lf 9887797112474236461060) (lf 119860458373196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 122060489244826) (lf 3539325)) (node (node (lf 954848893111279762) (lf 7969876220142187741192) (lf 954848893111279762) (lf 954848893111279762)) (lf 434201) (lf 131407143526567) (lf 8412490002516081475612)) (node (node (lf 12819112095) (lf 8781623053369664536624) (lf 12819112095) (lf 12819112095)) (lf 127008023109831) (lf 1007715) (lf 100066832859176)) (node (lf 1035927981128999074) (lf 14027423888) (lf 3309873) (lf 102266661453876))) (node (node (node (lf 1695903) (lf 117661435084876) (lf 1695903) (lf 1695903)) (lf 11215841098488869093392) (lf 12913148743045081579550) (lf 7527046284777389129752)) (node (node (lf 1253401) (lf 7969903243938975268876) (lf 1253401) (lf 1253401)) (lf 4094074925) (lf 128108608659625) (lf 7527091322972686172188)) (node (node (lf 10805813393) (lf 8560226109981379395658) (lf 10805813393) (lf 10805813393)) (lf 129206509461699) (lf 7986667575) (lf 7527082324569524437036)) (node (lf 128104984289447) (lf 12544200349672429731908) (lf 3391821) (lf 8633995059783214399540))) (node (node (node (lf 10805715081) (lf 128657222615126) (lf 10805715081) (lf 10805715081)) (lf 12148170915) (lf 15772459235) (lf 8633895965198249279512)) (node (node (lf 102814874558611) (lf 8560262109091584475156) (lf 102814874558611) (lf 102814874558611)) (lf 1597507) (lf 129207784521898) (lf 8412634117704157593628)) (node (lf 1351717) (lf 114912724082829) (lf 761917) (lf 8486340038001930223660)) (node (lf 102815948431523) (lf 122610110881991) (lf 3514795) (lf 126456051843126)))) (node (node (node (node (lf 4630618117) (lf 1523770) (lf 4630618117) (lf 4630618117)) (lf 97318390292645) (lf 119311374647448) (lf 3424633)) (node (node (lf 46732801187861) (lf 5682263782215928414216) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841255) (lf 1044961022799544484) (lf 92369446043676)) (node (node (lf 86322065875085) (lf 8560226090190170095654) (lf 86322065875085) (lf 86322065875085)) (lf 125908377182403) (lf 131407076245678) (lf 7895981175048344272936)) (node (lf 1368103) (lf 13893198023) (lf 3162407) (lf 8634058105779951190060))) (node (node (node (lf 112710479126669) (lf 119860995244116) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 761947) (lf 7822122132363240767512)) (node (node (lf 12282175635) (lf 8191327221019652587528) (lf 12282175635) (lf 12282175635)) (lf 94905178124558541550665754) (lf 9076870068535266394278) (lf 6862999529118679597084)) (node (node (lf 14966579355) (lf 8191327250706466537534) (lf 14966579355) (lf 14966579355)) (lf 126458200178887) (lf 13651140118577370775602) (lf 125355600674856)) (node (lf 2751782949) (lf 6107619411) (lf 3522869) (lf 8633913994989921583156))) (node (node (node (lf 1140957193) (lf 126457528238156) (lf 1140957193) (lf 1140957193)) (lf 11879686313) (lf 122610177982622) (lf 94568200896536)) (node (node (lf 10268876937) (lf 8781695091172493295628) (lf 10268876937) (lf 10268876937)) (lf 1432179319744348190) (lf 15638233256) (lf 102265050841116)) (node (node (lf 2885984291) (lf 8560262142076933308496) (lf 2885984291) (lf 2885984291)) (lf 1053955576194228418) (lf 135805122822326) (lf 98967589650476)) (node (lf 128104984289417) (lf 119311307530437) (lf 3424597) (lf 116560312827956))) (node (node (node (lf 14027071633) (lf 128658162139236) (lf 14027071633) (lf 14027071633)) (lf 12282388627) (lf 15504007363) (lf 112160387203096)) (node (node (lf 120409073868947) (lf 8560262112390119358490) (lf 120409073868947) (lf 120409073868947)) (lf 13624713411) (lf 7315742765) (lf 8043735265026314502172)) (node (lf 88255274414891845003001860) (lf 936861435992506508) (lf 3482023) (lf 117659287601196)) (node (lf 129205167055019) (lf 14564384967) (lf 3506533) (lf 8043699250522946633782)))) (node (node (node (node (lf 92919001391241) (lf 112162668904506) (lf 92919001391241) (lf 92919001391241)) (lf 792728653582860428) (lf 1794139) (lf 3187075)) (node (node (lf 99516339626131) (lf 6494001586253917896712) (lf 99516339626131) (lf 99516339626131)) (lf 135802505322663) (lf 61029808136231) (lf 8043537106642709839900)) (node (node (lf 86321998758028) (lf 7674638261661448142890) (lf 86321998758028) (lf 86321998758028)) (lf 125358554259650) (lf 7047094321) (lf 7527082322370501181480)) (node (lf 96218610196643) (lf 16040714439) (lf 3309863) (lf 126455380754476))) (node (node (node (lf 112160656195725) (lf 1753174) (lf 112160656195725) (lf 112160656195725)) (lf 16040468655) (lf 761941) (lf 7822176175558769311768)) (node (node (lf 14429905049) (lf 7969660049559096819724) (lf 14429905049) (lf 14429905049)) (lf 102816351084699) (lf 9076870067985174806694) (lf 7896017197248293535772)) (node (node (lf 1318945) (lf 8191327254005001420868) (lf 1318945) (lf 1318945)) (lf 12175328513094859710530) (lf 1859795) (lf 7896125290236420390952)) (node (lf 3288670245) (lf 14295916691) (lf 3309887) (lf 117659824472116))) (node (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 797232803100295312) (lf 1585318752055656528) (lf 7896017195049270280216)) (node (node (lf 88520954912905) (lf 7969714097152671875092) (lf 88520954912905) (lf 88520954912905)) (lf 12819292335) (lf 109412288176133265261609002) (lf 8633913981795782049820)) (node (node (lf 12013838499) (lf 8781695132953935151192) (lf 12013838499) (lf 12013838499)) (lf 1679437) (lf 1007723) (lf 7896026213243641315372)) (node (lf 1044931881915957384) (lf 118761551708356) (lf 3391835) (lf 125356405981236))) (node (node (node (lf 10403094675) (lf 936853184352747582) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 8634112179769926238370) (lf 125354526933016)) (node (node (lf 981886983818403986) (lf 8560289137286418513952) (lf 981886983818403986) (lf 981886983818403986)) (lf 14161600707) (lf 7315693645) (lf 116558702215196)) (node (lf 99517413499043) (lf 1695823) (lf 3227913) (lf 1409068)) (node (lf 1053944579064430763) (lf 16577716439) (lf 3441003) (lf 116560447045686))))) (node (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 26941055131661) (lf 729175) (lf 3482023)) (node (node (lf 1728659) (lf 999913474740699216) (lf 1728659) (lf 1728659)) (lf 99517816152213) (lf 13134568224772871192612) (lf 117657945423896)) (node (node (lf 15944730714125) (lf 8560262117887677497380) (lf 15944730714125) (lf 15944730714125)) (lf 1613893) (lf 7449927727) (lf 8634058096983858167836)) (node (lf 125906229469349) (lf 7449731147) (lf 3277077) (lf 112161729380396))) (node (node (node (lf 1155085) (lf 8634103149472806371386) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 122610245001371) (lf 3441021)) (node (node (lf 117110136316053) (lf 8560054936911655288840) (lf 117110136316053) (lf 117110136316053)) (lf 450601) (lf 131407277777063) (lf 6862963500321660567580)) (node (node (lf 6375858207) (lf 7969930285327948841008) (lf 6375858207) (lf 6375858207)) (lf 118211393151171) (lf 974947) (lf 100066832859176)) (node (lf 127005875298467) (lf 14027440332) (lf 3178801) (lf 7896026217641687826484))) (node (node (node (lf 1433745) (lf 1917034) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 6241755165) (lf 6715389545532692463640)) (node (node (lf 117659959230610) (lf 7969732107153134878732) (lf 117659959230610) (lf 117659959230610)) (lf 4094124085) (lf 860261) (lf 98966515908636)) (node (node (lf 10805829785) (lf 8560289158177139441734) (lf 10805829785) (lf 10805829785)) (lf 129206375243971) (lf 974951) (lf 6715425585324827770924)) (node (lf 97318121824421) (lf 14698569875) (lf 3227975) (lf 7822338320538517733428))) (node (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 3691405331) (lf 7181475939) (lf 100065759117336)) (node (node (lf 1269787) (lf 7674755343157132083220) (lf 1269787) (lf 1269787)) (lf 1564833) (lf 130857656139978) (lf 126454307012636)) (node (lf 12013887651) (lf 100344827939109294114947084) (lf 1007677) (lf 7527109346167288709164)) (node (lf 10994520702001000833058) (lf 1761367) (lf 3408225) (lf 112162400469046)))) (node (node (node (node (lf 1409359877) (lf 116560715481146) (lf 1409359877) (lf 1409359877)) (lf 26941055082509) (lf 729113) (lf 3252619)) (node (node (lf 29139004497941) (lf 5682227753418909384712) (lf 29139004497941) (lf 29139004497941)) (lf 12148048020) (lf 128108474179749) (lf 125354526933016)) (node (node (lf 85837127663780156267462668) (lf 8560081975002093977638) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11953940561512599404548) (lf 131407344877742) (lf 6862963506918730334248)) (node (lf 1026919682362613922) (lf 14027448519) (lf 3178785) (lf 8412679162496524402732))) (node (node (node (lf 9887797121270329483268) (lf 126457528238156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154468903) (lf 122060489179290) (lf 3383707)) (node (node (lf 954862087250813074) (lf 7969885227341442498568) (lf 954862087250813074) (lf 954862087250813074)) (lf 335897) (lf 135805726941383) (lf 8486276978811053899804)) (node (node (lf 14966595743) (lf 8560289146082511536176) (lf 14966595743) (lf 14966595743)) (lf 117661570228418) (lf 1007699) (lf 102265856147496)) (node (lf 1035927981531660455) (lf 1728595) (lf 3391797) (lf 7527109350565335220276))) (node (node (node (lf 1695919) (lf 8486484170782192386124) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 122610245099727) (lf 7822194189957278826520)) (node (node (lf 1677893641) (lf 7969930265536739541004) (lf 1677893641) (lf 1677893641)) (lf 4094074909) (lf 15638249700) (lf 7896026204447548293148)) (node (node (lf 10805780625) (lf 8191327257303536304202) (lf 10805780625) (lf 10805780625)) (lf 129207314800843) (lf 16577781975) (lf 7822230229749414133804)) (node (lf 97318121808009) (lf 12544200349672429731860) (lf 3457357) (lf 112162266251316))) (node (node (node (lf 11879456905) (lf 125358956118106) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 15369789635) (lf 100065759117336)) (node (node (lf 120407060603027) (lf 6125039693076896153626) (lf 120407060603027) (lf 120407060603027)) (lf 4765294659) (lf 893035) (lf 8486421093999130017820)) (node (lf 55528357437477) (lf 112713566560397) (lf 1711434935858593852) (lf 8633913990591875072044)) (node (lf 129204227498147) (lf 135804653084887) (lf 3391845) (lf 128655075131446)))) (node (node (node (node (lf 9740061028098951421956) (lf 7822338323837052616762) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318390292621) (lf 119311374647448) (lf 3449251)) (node (node (lf 83417800140907063963435012) (lf 5903624711100845686792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819292339) (lf 125909249589412) (lf 7527028272577902870556)) (node (node (lf 88521223348365) (lf 8191327237512327004198) (lf 88521223348365) (lf 88521223348365)) (lf 125908377247941) (lf 7449944145) (lf 94569274638376)) (node (lf 10846928735012546469922) (lf 14966972619) (lf 3211559) (lf 119858310889516))) (node (node (node (lf 112711552868493) (lf 1736788) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 6241869909) (lf 8412417942723020161048)) (node (node (lf 14429659283) (lf 8560262102494514708488) (lf 14429659283) (lf 14429659283)) (lf 105015911276715) (lf 8781695141208057757862) (lf 98966515908636)) (node (node (lf 1564831) (lf 8560262132181328658494) (lf 1564831) (lf 1564831)) (lf 1035945575865442498) (lf 2023651) (lf 126455112319016)) (node (lf 3288670247) (lf 14430150867) (lf 3277113) (lf 102266661453876))) (node (node (node (lf 3288473613) (lf 128656551526476) (lf 3288473613) (lf 3288473613)) (lf 97318390276241) (lf 122610177917086) (lf 98966247473176)) (node (node (lf 10805780617) (lf 6125012668180596998164) (lf 10805780617) (lf 10805780617)) (lf 12819325111) (lf 1925227) (lf 7822257242551085383708)) (node (node (lf 2886000675) (lf 8781623070961850581072) (lf 2886000675) (lf 2886000675)) (lf 1053962173398221003) (lf 974953) (lf 6863008545114027376684)) (node (lf 792726454291169416) (lf 119311307530389) (lf 3490133) (lf 117659824472116))) (node (node (node (lf 14027202705) (lf 128658296356966) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 15504007331) (lf 116558433779736)) (node (node (lf 837756402579759250) (lf 8560289133987883630618) (lf 837756402579759250) (lf 837756402579759250)) (lf 14161584323) (lf 893029) (lf 8412670146501176623132)) (node (lf 95119098552483) (lf 114362968260748) (lf 3514795) (lf 119858310889516)) (node (lf 129205167022243) (lf 14967038163) (lf 3539301) (lf 8633995060882726027318)))) (node (node (node (node (lf 92369178460297) (lf 8634031091878768312378) (lf 92369178460297) (lf 92369178460297)) (lf 96768634470564) (lf 104576584825608357357961290) (lf 3219847)) (node (node (lf 117108525670547) (lf 7453232278088559411208) (lf 117108525670547) (lf 117108525670547)) (lf 16577454263) (lf 108203214782563847118798886) (lf 8412471988117571960860)) (node (node (lf 87971467526284) (lf 7969786166841337839658) (lf 87971467526284) (lf 87971467526284)) (lf 125358554316997) (lf 1657385143260479568) (lf 7822230227550390878248)) (node (lf 100616656707747) (lf 16040845519) (lf 3162411) (lf 128654404042796))) (node (node (node (lf 112161729937549) (lf 1785946) (lf 112161729937549) (lf 112161729937549)) (lf 11745452199) (lf 761933) (lf 7895963151853741735960)) (node (node (lf 14429905043) (lf 6125012663782550487052) (lf 14429905043) (lf 14429905043)) (lf 104466155454634) (lf 1908841) (lf 8043591149838238384156)) (node (node (lf 2214846493) (lf 8560262135479863541828) (lf 2214846493) (lf 2214846493)) (lf 113813212455107) (lf 1859763) (lf 8633995053186144632872)) (node (lf 2751766537) (lf 14698602707) (lf 3547567) (lf 119858847760436))) (node (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 1466419) (lf 1585318752055656480) (lf 8043591147639215128600)) (node (node (lf 119307817394325) (lf 7969732111551181389844) (lf 119307817394325) (lf 119307817394325)) (lf 12819292319) (lf 109412288167125515646877738) (lf 102265050841116)) (node (node (lf 15235063971) (lf 8781695136252470034526) (lf 15235063971) (lf 15235063971)) (lf 44535388921925) (lf 1007707) (lf 8043600165833586163756)) (node (lf 1044931881915941000) (lf 118761551708308) (lf 3440987) (lf 126455917625396))) (node (node (node (lf 12013707411) (lf 936856482887630916) (lf 12013707411) (lf 12013707411)) (lf 4094074917) (lf 1876069) (lf 1245208)) (node (node (lf 981886983952621714) (lf 7969759141945038684196) (lf 981886983952621714) (lf 981886983952621714)) (lf 15235342531) (lf 7315693613) (lf 8412679153700431380508)) (node (lf 125905692565667) (lf 5436465223) (lf 3260681) (lf 7822338316140471222316)) (node (lf 1053944578930204834) (lf 9076798002144061571270) (lf 3457387) (lf 8043744286519220420662))))) (node (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (lf 33538124898341) (lf 729173) (lf 3359091)) (node (node (lf 12013756563) (lf 1044949471014486096) (lf 12013756563) (lf 12013756563)) (lf 12148162724) (lf 13134568226422339960868) (lf 8634058094784834912280)) (node (node (lf 18143888187405) (lf 8781623046772594769956) (lf 18143888187405) (lf 18143888187405)) (lf 55531042021443) (lf 131407411994831) (lf 119857237147676)) (node (lf 125906229502117) (lf 7449731143) (lf 3391773) (lf 8412670155297269645356))) (node (node (node (lf 42334217805837) (lf 128655343566906) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 120410684874907) (lf 3473789)) (node (node (lf 117110136348821) (lf 7969786148149640167432) (lf 117110136348821) (lf 117110136348821)) (lf 450585) (lf 135805324288199) (lf 94568469331996)) (node (node (lf 10805829787) (lf 8191327243009885143088) (lf 10805829787) (lf 10805829787)) (lf 127007486173379) (lf 974931) (lf 7527091329569755938856)) (node (lf 819750800968704162) (lf 114912791199888) (lf 3211569) (lf 8043600170231632674868))) (node (node (node (lf 1695889) (lf 8043735291414593568844) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 1826911) (lf 6862963498122637312024)) (node (node (lf 117659959279768) (lf 7969759128750899150860) (lf 117659959279768) (lf 117659959279768)) (lf 4094124077) (lf 7047258153) (lf 6863008536317934354460)) (node (node (lf 88521223381137) (lf 8781695123058330501190) (lf 88521223381137) (lf 88521223381137)) (lf 129207314784459) (lf 974935) (lf 6862999537914772619308)) (node (lf 92919941079177) (lf 8043744303020015894674) (lf 3293511) (lf 7896125296833490157620))) (node (node (node (lf 11879456909) (lf 8634112172065223917654) (lf 11879456909) (lf 11879456909)) (lf 12282405043) (lf 7181492323) (lf 7527091320773662916632)) (node (node (lf 102815008792731) (lf 7969930269934786052116) (lf 102815008792731) (lf 102815008792731)) (lf 1450145) (lf 130857656139946) (lf 1277980)) (node (lf 15235113123) (lf 100344827939107644646129676) (lf 893021) (lf 7822257251347178405932)) (node (lf 10994736874783114616866) (lf 12618104422856315822162) (lf 3440993) (lf 116560447045686)))) (node (node (node (node (lf 2483101701) (lf 119859250413626) (lf 2483101701) (lf 2483101701)) (lf 90673421238057828838834188) (lf 119311441764505) (lf 3375481)) (node (node (lf 46731190542357) (lf 5903588682303826657288) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 127558718603460) (lf 126454038577176)) (node (node (lf 88521223397525) (lf 8560172046994641551398) (lf 88521223397525) (lf 88521223397525)) (lf 117111747289283) (lf 1076488969238724782) (lf 94569274638376)) (node (lf 1026919682631049378) (lf 14966989007) (lf 3244321) (lf 117659287601196))) (node (node (node (lf 9887797121271134814221) (lf 1671244) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228243495) (lf 120410617757850) (lf 6346382606463792283672)) (node (node (lf 954862087519248530) (lf 8560199052099731406856) (lf 954862087519248530) (lf 954862087519248530)) (lf 1405152774043533336) (lf 135805726941351) (lf 8633850931400998748188)) (node (node (lf 1302683) (lf 8781695110963702595632) (lf 1302683) (lf 1302683)) (lf 126457663250626) (lf 811091) (lf 112161460944936)) (node (lf 1035927981531652258) (lf 5839167571) (lf 3424565) (lf 7896044232040197341236))) (node (node (node (lf 113261375897744) (lf 119860458373196) (lf 113261375897744) (lf 113261375897744)) (lf 11879702701) (lf 122610245099679) (lf 7895981166252251250712)) (node (node (lf 2214797321) (lf 8191327223218675843084) (lf 2214797321) (lf 2214797321)) (lf 4094009373) (lf 128108541542568) (lf 8412535038512355262492)) (node (node (lf 725166411895472272) (lf 8560262138778398425162) (lf 725166411895472272) (lf 725166411895472272)) (lf 129207314768067) (lf 16577781943) (lf 8486313016404165951532)) (node (lf 128104984289445) (lf 12544182333624451366932) (lf 3490125) (lf 7896161325630509187124))) (node (node (node (lf 14026940553) (lf 126458467762266) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 15369789603) (lf 8633913979596758794264)) (node (node (lf 120409073885339) (lf 7969714100451206758426) (lf 120409073885339) (lf 120409073885339)) (lf 5033746499) (lf 7315742821) (lf 112160655638556)) (node (lf 55528894308389) (lf 114912724033677) (lf 3260675) (lf 102266124582956)) (node (lf 129205167038635) (lf 14967054551) (lf 3424613) (lf 1490998)))) (node (node (node (node (lf 1188963496839159812) (lf 8043699252721969889338) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 95119232770189) (lf 14564376728) (lf 3473785)) (node (node (lf 99516071190675) (lf 5903651732698609958920) (lf 99516071190675) (lf 99516071190675)) (lf 12282388647) (lf 127558718357668) (lf 7822176177757792567324)) (node (node (lf 87971467575444) (lf 8560262118987189125158) (lf 87971467575444) (lf 87971467575444)) (lf 116561924366530) (lf 7449944113) (lf 6862999535715749363752)) (node (lf 10847144907794660253730) (lf 16040714443) (lf 3227943) (lf 8634103141776224976940))) (node (node (node (lf 112711552966797) (lf 119861129461846) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 6241869901) (lf 85772107743256)) (node (node (lf 12282224793) (lf 8781695088973470040072) (lf 12282224793) (lf 12282224793)) (lf 105015911276699) (lf 9076843046387410583718) (lf 7527082315773431414812)) (node (node (lf 1826975) (lf 8560199085085080240196) (lf 1826975) (lf 1826975)) (lf 1663051) (lf 2023635) (lf 1376296)) (node (lf 2751782921) (lf 14698586323) (lf 3359035) (lf 112162266251316))) (node (node (node (lf 5435957261) (lf 117661971955796) (lf 5435957261) (lf 5435957261)) (lf 11879686289) (lf 122609909481630) (lf 7527082313574408159256)) (node (node (lf 14563942553) (lf 7969687075554907602964) (lf 14563942553) (lf 14563942553)) (lf 12819325103) (lf 61030076604459) (lf 8412553052910864777244)) (node (node (lf 11208532131) (lf 8781695128555888640080) (lf 11208532131) (lf 11208532131)) (lf 1053962173263995074) (lf 860249) (lf 7527091331768779194412)) (node (lf 1044931881915957412) (lf 117112149942421) (lf 3424599) (lf 119858847760436))) (node (node (node (lf 7674638256168252833928) (lf 936825696562053132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 15772442819) (lf 117657945423896)) (node (node (lf 981871590655615122) (lf 8191327234213792120864) (lf 981871590655615122) (lf 981871590655615122)) (lf 15235326147) (lf 893005) (lf 8486457122796149047324)) (node (lf 99517145063587) (lf 112713499443340) (lf 3178761) (lf 125355869110316)) (node (lf 837765199746654370) (lf 14430134471) (lf 3457383) (lf 112162400469046)))) (node (node (node (node (lf 10201727113) (lf 8412679170193105797178) (lf 10201727113) (lf 10201727113)) (lf 96768634470540) (lf 104576584825608357357961242) (lf 3375485)) (node (node (lf 117110136283283) (lf 7969741112153366380552) (lf 117110136283283) (lf 117110136283283)) (lf 16577388711) (lf 108203214755541699262988326) (lf 92369446043676)) (node (node (lf 2214846491) (lf 8560262121186212380714) (lf 2214846491) (lf 2214846491)) (lf 1468220762757849154) (lf 1657385143260479536) (lf 8486313014205142695976)) (node (lf 100617059377319) (lf 8781650092566125297862) (lf 3195179) (lf 6863008549512073887796))) (node (node (node (lf 112161730035853) (lf 126459138850916) (lf 112161730035853) (lf 112161730035853)) (lf 12819226795) (lf 761885) (lf 8486258962213521129496)) (node (node (lf 14429905055) (lf 7969687071156861091852) (lf 14429905055) (lf 14429905055)) (lf 104466155454618) (lf 7047274597) (lf 8412526031313100505116)) (node (node (lf 10625473221738958618640) (lf 8781695121958818873412) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 120410416455883) (lf 1728691) (lf 116559507521576)) (node (lf 3288670217) (lf 14430134467) (lf 3178821) (lf 126455917625396))) (node (node (node (lf 3288604689) (lf 128657088397396) (lf 3288604689) (lf 3288604689)) (lf 3691421747) (lf 1585317652275527712) (lf 8412526029114077249560)) (node (node (lf 119307280490633) (lf 7969741118750436147220) (lf 119307280490633) (lf 119307280490633)) (lf 860289795624386718) (lf 131407411962027) (lf 112160655638556)) (node (lf 11476983971) (lf 44535388921869) (lf 1007675) (lf 8633895976193365557292)) (node (lf 1400875) (lf 972894631594852500) (lf 3490139) (lf 128654940913716))) (node (node (node (lf 14161191059) (lf 936857582399258694) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 13134568226422340206660) (lf 112160387203096)) (node (node (lf 1286173) (lf 7969786163542802956324) (lf 1286173) (lf 1286173)) (lf 14161633475) (lf 7315497005) (lf 8634040082585348653084)) (node (lf 125906229436579) (lf 7449747535) (lf 3195149) (lf 8043699245025388494892)) (node (lf 1053944579064422562) (lf 1777753) (lf 3285391) (lf 8486466144289054965814))))))
set_option maxRecDepth 524288 in
private def p19906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xedc1ed42f985f20cba540c037044529fe0b5828694fb15cc2904a7b80d200f253cc36d14ef0bcc18b4a758a7a1252539c5d50c4929c61db83dc94df17442f6847f0a5e0f2a536c3b707c129ae0c3828a94d309a41454a67806e03bc08d4a65876a0f7a531c1850519137630385fd09b9298629d848f05ea0c5a52fc3b507b929761a3842e94b70c5424a4a5988d6139252bc347085129562f2845a94a703bc2154a5188de0022527c181145929361d184f706c9292e237846d0011292620383cd0796022c182811d06f204ec1d0845e948f0edc2144a45814e0a2a521c46b092129064ee8558947f09a415e4a3d82b207e22fdc6130bf528ee23284dc940f0ec421049f5847e0ae44fa412d825a01cc5034a3988e2139251bc44d077a10a24b2c12f010203d2211c42312c928d6043826901e928160368a04832306440c5826b051100b602b801306c200b2044c0f501f2022421443a784b601341d34a3388f2284a17ec2fd05f61502518c2f7062d28be1da83da827f047c09f4a2d84ce0a1a515c1cf04b500ae0058361002e16040154a29826e0302513c46b091d289611d825a94470b64027418d89d614f40ae846b05120632510c0ab016201f41434a1f8a26144423884ea943b0bb418f4a1b80da007a501c079019127b617b831a827f002c081813e93d30e74311429d853a0a542a0462d88e212da315c38f08ad16662cc8a028c53098415843f987f20cb21f5c2f107d60cb2313c0070631188e12385128b0b05dc004415b82b60622000c5850001063e4c7818e88a70e6c229432185da0c82310c0b9009d187609a89e88b3316642da82ae8c2b018c01041e785e20c6a0a9c20302a50336066801482a7054c0f342f785ee0bd42a0460b8c4a17a422d460580aa004410689ec8bff173c312459d822a1672116c0c30aa20a820f3c22503cd065e116819689bb156c26e44db8ab6136a26cc55b09b10d8e1d183628563157c15844218aba108220fc55d083d0ace2af82b28bdf185430545d78c2a175a2f5c6150bdd172e31186208b7b188c2e545878c46161a2d9c5bd0b65168e2de85a28b1716f42c545e98bd617a22efc5eb0bbd17562f585d48b9f17ac2e745fd8c0a17f22fbc6050bed173630285cc8be318142f845338c5a14ca2dac5ff0b69164630e85908adb18ac2b646258c5215b2310c6210ad9187e30f856c8c0f189c2b6456f8c4a15b2299c6070a6500062b78000827f016409f49fb8aba27ea4c6c2f9131928660378980942f018c00f413f827e005250ac12901a227a2509c4770011279623584ea8b3b01940a7405f80be092a0f3c59d03cd178e22a8457077a10ba2ddc5e30b75186e4f281e10c352846094804e941f055c0c54a0d841a01542d24a0b80d6007a504c38d009d281e1c7804e940b074c01045858bfe1612501c22d13c92806281884493ff002c01646098c46182429949fd8af616a22c7c159031104fe2c7813e8b0315ec2c049fb88660ecc224841e8b73188c2dc49f980ce086401c49f7846e069a4eec56d0c22188c31040d781ae0ff200ec043003915d62ba85d4933708dc4ee45db8c46176a309c6150c25174631185d08b3b16744cd824a93eb04c416f458380ca160a4f9c0d5004527c61c8804e93df0e7422a460d80c600e22cbc60d0b2d163e2c7857b8c1a15ea2dbc62d0b6d25be02582de8aff18742bf45c78a6615b44b78606832f05540cb81e70b2a167e30e859e8b8b18342e2459b8b36178c2e3419782aa065a4f6c0290496169e2bf861d0b4d27ae1c5804e8b57017c2d245718ae216aa2c1c1150071010600a80410b0615da30dc99d0495164e30d85928b83186c2e0458d80be04fc02085830b1927a603c80c08bf3188c2fc49e7847e07ea4f2c1550329278e04080fc8b4b092c02085a50b07186c2c149e1808a0b7a4efc24313bb055c0d346038486055c0d445738ae6180a4edc0070311058e0c2828682c305840b185408aeb15d430c49d980660de22d6c6230b59275e05089d584ce0a224e9c98f001127462e983cc939f02844e6c2690511272e0a389c98146045a4e3c3b5081e271605183dc938709a44e0c0a50511182e30585328ba718542e945d98c5a17624dfc2bf058209d40fc45af8c2a16ba4dec003000a11ea4ddc167048207e24dcc14b006604624dbc23f03ed26d611e81f893670c541b849b1868e0dc21d5c6130c2a179a1d2c3a5008e0eaa4d7c005062d056e0ad8159058526b615f82c3135705644d4c23f03f1269e0e88022934b0e4c17c8358934703444d0c0790151267e0548003031926762c9899b8c3616924ccc0470096053a4cbc06b01b6007a4cac269050d264e24389918ada17bc30a8624931f056c0ae8540931b0e4c196498b80fe0f1a4c4c06b025203540a740e180d6038400f498780f202aa4c2c38f0751260e03681cd004126060e8802092ff025c0bd800892fb08ec289497b871e0ea4021845492f30e34229c2f1065d1146229804b08a125de037801e92eb0efc1e0853f050e25ce0bf8008883b10dc2ae833909e210744b8c56d0bb225be316861e92db09040fd496b82be07da4b4c6110bdb188c2f645a18ada1684302862692cf157421b83390841259604480f692c70ee41dd800892c3057c11e81ae92bf10cc2ae8449076610721b1c4f7087a0d8a3f4c4050fd1) (ReplayFast.packedGroup 6 0x10fc3794bb195ae2b1e56385f2975f052408e4bad854620125a1c46f16851d76151875c97570c24537485185aa068c4284ba985461d825d1c2cb17452e9e026800703f11c561548714974b05c43bd4ba382e22e025d0c08f0cc50d9e2ad836697172e2c2f94b3f82de1c521b3c44106cd2946528849095ab2e1c19f80ef166210ac29d853f135a0afc24a836d02322cfc56a4b9f884e15025ceca9105aa2c2259fc03302322cfc08d4b0980522c9a2e7c2a30ff50d9e18484f10c4a15bc58485cf0bd60d9c10480cc97370a8c40446bf85fe1afa5cac4ef17292e6627984f10e952cde59b8b2f01de046408d814901592e5e13782d5057d21462a78b268f2f1e5c27e84fb0f051e5e3cb84ff10a12e5627984f10f012cde0018005166d2e4e18b84948dd310ec21f843d0dd12e462d88282971f130456e4b8d830608725c5c5d507a12e26180847a8d9f1b3c5674b87878a03cc21546cb85461b2a5c2c26f15392e0e29f82be9703156c23284ef16ff26442404b7d87160ea25bdc54d09752de604e800896ef13642fd8b5696eb15244004b738cc60a9c3d44b7186b20e2c1bc4b6f88ba0eae1d5855896b32d643ef4b6d8096030252ac5db14a92dae156866296d32b743ee4b67800603f25b2c2a90e7d2d8e129822296c30efc0044a3b89de28ea5afc48f092a060c2684b3f828e02b2524c6110c3217442f48a488d872cfc3614b358a9a0ff226ec61f09ba176459a4b5d82ce05642484b5b8a9e0a825acc2cd0e112d5e2618adc96ab04bc04080f696a701cc1d44b51872e14425a7c2530306088a5a6c093012218da418c40510612d2e1e0854096931044367c0bb08311a7634e82a50d9d2d1e12b8222968b0b1416686dc9687056424a4b418ab2151c3ea44dd8ab6137259fc2c5059a1b6a59ec6110ab108f60af823d03fd2c262ad84ef08ca1372580c2410a2128ae2a487a88f67157c2ad87b28d871ecc16486c291df156c3ef47d989ea13b43ec4369888a0da2066c4ef11dd003600680cc881310d4204405780ea28aa015c05700552a9e0998b08954704cc58040d1825203424ffc4ef1545136627684d8897f12fc55349bb80a627fa211c1330845137e26f89ba92d708f44b54b2f965e00f259dc35506a60edc59cc2f307c12cde0fc804d06a52cd62978420966703bc2164b3181de10ac29f82c2965f011402381f9000e0d4a596c241009d0fae1cc83ea96570e8c22d4b2981de2c42593c26f05412c9611b81ac8357055c0d54b238a7a12da590c269057d266e0e2899a963f031c50180e2963b1c04164882091df0c2455148c389da13dc27a8850917f22fc46188ee87f315442a7833087270fe42a8854f07250fe61cc82fd07f1280650088429637153c23484b09633130c2648734907f13243994195898620fa00ac00b002905460a8822f03292c5e031803a962b01e406980aa962705640c54b11876e10aa587c13315092c362a082f7161711d400449b58cda0a8c331402982be26d200ac0530052005202cc0cf00b20052584c395084a11522cac477068a13920b0c29f052e05842a08301001114360ab81ae8a17142c026850c8b2307bc10e417382a206540b985910b292c1e27d847e960b10d41d883ca960713d428e4aa19542117a580c42501ed2bfe1e38540917f041c08088be95fb14ec1f04afb8832105c1da83e095cb03bc5724ab9886a2ae257cc6110ba20f4257bc46509de120244bc4690921225626984d1112711a424a44b988c611fa25ac4b90a6a12d2020c00b0081223e1a384e4911b00dc1bc488b911a2254445810311252236446888f020a225a446c1070202223257ac17109fa121a579c5770b820c7a578c3af07952bbe0a788da95db03bc08b4aeb830e29d653a828695d311a425b4ae783fe2b9613782be95c70db4570c2f306a12b7e0b081a68fa30efc35fc3010a811a06179800881a30344061465f867e28da31ac65f0d0218d404886f48d03023404986808cbf197c35f808f0fa12b762a2855895b70ed456cc5510a812b5e232847e95ab04ac54f4369859e0da2569c03d02312b461a3837694ef29dc247436989fe009c30385cd06d12b3e2a883fc959b09b404f828a8bff10f42ff836289b3140c23384d8959700dc10f421b8302086a305c3a30c152b26550845c958f17541e54ac58672257a561c0a514c52b0629e8286957f0c6c1bb45b18be216c255ec46509012aee25e84908813102455cc3b107992ade1db842e956b002c00a44a189421502158c55f058e0ac22c0c00b002e16044ff4ab38aea0f324e8c9d10add29ce53983ca956315643088aaf8bda172c2958480918704144614aad847a057c0d44385846e055c0e281a8856313cc0f0861f0b6e0ac20b2c16502ce1502191c38505de126c1914aab80ce085401e433387360cca554c235042624360ac81f69153001454e89630155228645088a9036e2432450c1c1036a06fc4504aa789ea2a2a552c3bd14a52a8e2328484805316040144aa18bd2189254fc23f009d079604380fc82ab08140aa81e4953b11cc54dc54f0a812a6602380450a212a5e12b8035043d2a56097808101910e4e1cc833285f30e4c17c4a9380ce00f2548c2d504de0af2547c03702392a36165876e9517118c2404401875e10041e64a8981420a22543c3bd08552a1603d80f49507)) (q (ReplayFast.packedGroup 6 0x10ec219885898270524608ca95022d29f61b2835908220c441828b9705aa2a440148bf50a8620c45f18b5d097a30340458113021e3044174837504920e8453e4c0d972e03ac16a894902920ba450280e29063101c4184a7d952200a45fa8543181a217c3c584f30ab229f430b4c1188a21084607c407181b10ec1e885d50c321562603c32d09692ca603989d894ab2db454a82c28f8f2fb452a837886b30d6459487c697db0ddc1b88111075201344df464585461912594c00512920312501c5490a8a201a4a4cb9701ce030a3e3c3590f822f8c548800301891f065a181f117c50d661b2841102920d64003846d091e12540c481cf03a20ba407182d50b9b0b645014359936600cc5f6835906e217341d4435993662fb41ac85cd97c6012c00180c886cb301c3e38365076e2ca4077842f072a25221b2c3650f8e0c4c18a85cd076a271c3e08b728cab103432a47c18aa223945f145cd8f7617343e04c0b87461eda3ddc4050f75136e233850309b51e962a485470f492f461ed8bd107c11f1e1b287c7076e0f8405387c298130d0c5b64c0784d23016053828898031f5c5bcc4490fa917365fe87b70f7617343de47c786ca1f1c1da89c707c2029c5b98b7917852b164e38b7294ab0cf41d447c79802028c6028c010146301c1b28c010146029c52a865b0f8e12f45624c058a7e301a3e3c53b0f8e124c07289ac958b2d0430885db0fbe1f5c3e68ac50fa91f1e600853b075a0d9405380a314aa123c3e3865b881a101432d47c7897a1f1c5a04c0187c6300420b412b8256045a600ca551802272a4b3c06704b51f1e30885db0fbe1f5c4fd89670f8d300e264871898030524600811c94ab300c52a8c05180f105c1ed4c058a7614fc1dc8a5b135a044c4d94c038146052408e811718032fb454a47cb89fe1f2a5fec43d08661f225f8cb6d057d19de20684050ced2f8e5b6800916e303ac4d447f38a921fca5b6c27504ee0022553c46f02d10d565b683548b9b0e8c2e649cb8146046c4e5803c8b9b0ce42e647f3887a10cc3f94a5595f60f8a4d9cb7106ed19ae1bb80690751137e11a81f8883b0c0c00443ed857a137c2a04365883a0edc59480ef085e0e545d38457138e25241ed83e107fe0fb404e88e5135209bc26e833700120d0c335855b06ca0b2c3bd4365978e10f41b2460b887a182a335c2a3055619aa4a4c31505e60d4a472c27508de150220ec41d09bb13b45f1441d954e211426e831513660e9420e82cb0f2a1e141d1833912920f6413f88e4883b0c54427883d0ab60c54182841d17e20ce42ff49b3880a103433e89c7107513764228bfd1366213c26e82cb0f2a1e141d183390b9a1e3c4e3895f8556194a2e6c44914aa257a26ecbfd0ab615bc30984dd16ae21bc5ce8bee89bb2ff42ad841d17e20ce426e83658c0e173413d83a315420d9409d8025023a028c5ffc2ab13692fc642589c7178f0aac33f441d8ab6187c2ec844913f60ecc20e80e505462e5c3fb49b3954e0ddc4d982cb17e22ea24d9caa706ee3004422855b04f615bc31286130bd226cc5e3844917fd2f1e5fe8b7917e2296c24784bd16ae29042a48bc6980310cc5ffcbf117dd2ff61ff8405081a0f6c1f183b501461a125fdc2ab0d211e0e27687828f2713b427c8792936726cc1bb83a108b60ffc1ed83e30a7614fc08989ad14b51a1e155868690cf2e5c54880e5005227ec59385510a9e219a5fcc0a3175d2fde2a781a308d2132c2594bf585aa2c9a5bcc53b08de11b45bc83e097e70e441d44bf1972e2a440898b4307c207c44b144dd972e2a4407281df09b92fb65cb8a9105aa04445a1823505d12f6e13b8540966312dc259839b06592a9e5988395154e11545d3c049027226fa598c27b174d10865d38b310f1621145d384f30596156c19b88590866181c30f85fd0bb213644af885d10ae11a42a685cf066e09bc2a083ad08412e9e5ed8b29174e2ea25edc84517da13cc1658b290ab60cdc5f886070c3e17f42ec8bdb12be2fba5edcb29066e13645ed835506ae012c00282ff05e60f8405180c097b70c545ed8495091e0a8c5e3c801100e0ed4265854d178d2fc62198bef8546200a5f6cb29174d2f1e4c78188974f2a445e38355174e0d5a5edc53b17b52f1e18a8b97152203ac5a18045009a07c41ac82ff07522f1a5e7c26f179d2fae16a8b09952215445844be98aba21c2524c3b114912cde1d1802706c92cc65988ad5166d2f9e165879c961b002413a8b0c97cb05c44c94b9d8a9e2e725f1c4f90f392f8617983568f0713dc27c878297bf175c2ee442188422f760728b9697b70c541f0853d08de0c044d4835900f6012c1c58bc701ed2f6625e848e97af10fc219870497ab1e7427e88729073101441c4485859605c42424bd3887e1b122d7c5af0a6314c41414bd18146105a5e7cb0905792f362a784750a812f2e2a68416978314ec29b8bc0979310cc3eb4bc780120bcc1bc811307c126a616189a9057d1af6219843f0d79213e219843d109d2f164b48558978709bc56d4bc1834a12ea242c56f0b5e17ac1418bb709092efe045810c97730edc5dc4bbd88de05e424848538a8a214a5ddc54d0a812ee61ed82f306312ede182808b07c11bae21e843f0dd51bbe21e843f0ddd2ed621e843f0d6d2ece42d8ba30f152d0e5a181f88ff310cc3fc46f38866) (ReplayFast.packedGroup 6 0x19b620284070f9d183e202883683e303bc4d689a9058600a40f845d9876e2122299cc0500010e862778a06860f151c2a487fc800300443c4843b080e19b41d0885f06b2000416a830710e225ec2e5861f0c2217645c78866860f00045cb80e5152200a4203843b060e1e541d88beb17ea1e3c2a1899086171c543a9430780022e5c0728a910052101c21d84c517461f5c1d88beb17ea30043ea8543083d00064dc8359080e10ec07f846510ba13145d187d70f5223941d885490c22183c5d885330ba20c1c185800094e71d443e1485f87421e240778b9710be26e640482a30fbd217e0778b970876131442e8ba30f8521765d487528743004433687890eba0e82336c4ef17a90e8652a8a89074220241538690874329545448407098a21744ca816b157a281c2f985490baa0e84336485d8d120a9c40147898022217c4dc8c150f121f4c5d982a309821fec5ce885c8f131e2442f8a8914aa1a0c3fd840d0a92131453f8a06937303bc5cb89ad0ff60a8c4ca87d283e303bc1618167000e0afc16c8aa5077a113421781f113720d4a52ac2691512152c50440cd86122e2c0664a49877e2a72504c2d5179e15444a4478989fa13bc3c44a078ab225a455e49918892107a423c1711321107e423841e93b3028c08e454b80062dc212fc8570ff60ecc12f854b0bdd26fe0728116934b1e6416587da93232cfc3a9497b97ce1f7a4b8c3a3154124ce1828376920713b45ea47f992e227ea2d1c43b0ff1083e0b8820f0b462af2424c0ef14a610bc5d380c68beb156c4c88ad68b47168c2fa433f867e10b2423cbdf07cd20a60778ab6900f022c1e847cb85ee0c623cbcb950f2d1f1e05681168f83091456f4793808e115a3aec0ef0eb910261df897287430e842044493830a124a3afc3bf0a810046008826902c61cdc1568a890cf9174e2e983a107991d7613489ad13290e86045828884cb10f421d87c484c70e541a940958742111c22d4001854e0f341328263000202523abc4690925108621d842080231f0c008875089e31d5c27f84f10ebd1d5e3fa84f30ead1d4615187ee8b1f163c27f84f10f11163e42484f30ef915d65cc87cb0ea10d9608b811b00ca00f2008c01106ca2a440148b9701d6039c16a8b270aa2030c0a482e9046a2d0c0fc8467800e0c5a1fac3f50a81108621e8433108d0f3e2938a72873311a454d436b887a20a21acc55b17d10ade1888494806711bc0bc849480230adc4dc801100662a941de865f089e10bc1a1835902b70b5c027403382b60adc5cb801106ca0f3c25e84cb06d600cc182831106b20b9408b808b1406303a019c3cf13720e641b28495135a073c29f853916da00cc4df82e9009201340a48bed08aa10644d283fc80670b5c16c804f067a00ca1e7c399091e12441888b6d13590dae2e787d282b70adc1cc815b092a0c4424884d10022153421083ad06b20b9408b808b097a0c145cb836506d6176c0b988e50aea0f3a1b5c2b706ca0dac3e9442197b62c321b5cb9708410ade40382b70922123c188836b02f22f8a1b5c0ef056e201c2478311182e2a44182836506d605cc601875c86d7201c15b848f0622305c54885da856f12f4077801106ca201c15b836b060a119c2658beb0b1e05cc3aec7d311ca18442e88b050fad163e2e784070b9e280c2ac86110ba22c1421d83cb0a5a1e4c2e582cb0eb9119e15b8011100e0dac1888c1b060a12f4075836509a2153458683ad08ce05cc3e9843b0796175430c8b2711c9119e00883111836153459385da86d712541b581cf02f20ba45f1811116521f1a1b5c58f031209d415e42b7900e12f41b282b9056e0b541b58305062212343e084cb1206064c49981730fbe280c5b486170fba17dc2818467093924ce16a80ef0b9e101c50185590c2217441518b051005240e0b48be28f830dac188830505aa004425e80eb06ca13442a68b0d075a1f040b987d308760f2c2ea861911cb28ac2ac47c185aa176e15482a30e5510861b282a905461ca21b5c2b705ae004440384bd01ce03bc0728365092a1f04265817917c60efc2a0854311ca25ec019833706d610840b985da88430b540778421080e0a8c2ac880308762922019c8e506ee0c0c0198a0891cb27641b8833d009d201e237846d17c51f0616a82d701ce03bc00884950312277c00389b30066013c3e084d106562dea2edc7d317922da430887d70bb6281a3e0cbf316a20dc21ccc53d08de26a21acc2bf04ea2f8a0b9c4070f71004600880ef06ca0d645d38457067e0e641ce85cd085e0c1418883ad0a6e14ec29f83c5001220c4161802916ba12ec25e8b9702e6022c3e182a30ff60f3c2ea861915ba201a2e6c38f067e0dc21accad5166505ce1b2801101de045c08d817314f210bc29f82e5057d05ce00880ef023600cc08b82e517da0b041a187c0818f0e5422b401186b200440b982d5018d05ce1888c171831031e1888c1714a90046228836506b220c420888e51802031c188848d120611f42e6828f172e0b540898c1b1266233c48a8011045e06cc0b940c7981a304c6088143018d23961ac8a7d11ca173618885cd152a2fc260bcb5d17c511664a988f908b22562472c35914fa0d941888c1105ca239429c82bf01d6305a472cbe300060f1c4724c1b805230665b682bc83e305a40f8804e982f29f460980c4982b))) (q (q (ReplayFast.packedGroup 6 0xbc42474a23892e12442368316895f12bc2a04a0981be076a4ffc429085e28dc099804e93f7153c25b47718a9e258c3b849bf876e0eec07e417d88de05f424849b596ba07fa4d2c12701f9264608e811900f602b24bdc27301f925263d3800890bf11bc42f491d801203ac5f8491b877e0c0a3afc5510ebd0ece2a383b29193099c54e48278abe156c41348238aba157c41148c786260ee41f048c58a9a2d2a106cb6703ed082609c82be8407080c48e88c9041223fa101c8c50406083446348c5918a081447e48e58ca6226a450c43b08bd12d62368311091d09de25a8277131908d611a81fa91370ef456c487384ee301a438c2350476139a437c23503ed21b609780c290d705640fe48698fde219e153867c90cb04bc04080c08cf304c407e46418c8219e2406c4071019218616382c50ea5217e0038b928c830aa415586408c530b14314485d847e07fa42dc0a707c2212629f8288906f0a843f3c135018510263f387150811201612181a89007031c217480185f2098c1fe47fd81fa045a3fdc34306e11fe61a78a588fcf099c56c47a7878a03b43d387cf84c610ba3d3c42b01da00223d2c04f089f113c074842a8f33070439b4789880e1f9a3a0c9730cba1d023b9c54f0ee3194c2a0475d85e219723acc0850a811d0604d82888e2b15445a5468795821242336c09b001119a620387708cbb09ac13680088ca709c413980088c8b101c20686748c1f044408980e286d710ec1b5460981d2050408b43c18aa20f0413985408bdf258c004809d07b9177620388348b9f00dc1ba45c781420a322d9c53f0541168e05d84108aab280c2ac454b803e0752279c68908921a12263c0e9085d070645081c3038206e444d407d80fa01fc2a0448584e60a8222ec7a9054a1c8220fc03102310fe627b8a408767151443443b1874620aa1b7c1ef08d613ac273839706ce0b5c16080e7009e093c10f811105d10b5e16b8a2286cf00c412b821e860f0b2c5f242778a9a12ca12fca2907f9097615187e4841703bc21741f1803e076a0adc585050d0046184882a800300440008873000200440f8826f04d2056a0f8c25d05aa2c2412e8a910052082c0f8854b08a22e5c0738bf50a9e14dc54882d51292028c0a483e1023a0ba411a8aab00ce0c3c1b7836d009e142c1fc839e84bb0974008800102b50976602820b80020044105843b10b5082e1058beb04b9082e00080110416097452a8b9701ca156c3cc886510da269427987f884bb0004008815b002200045448805054e1a32105c011000203bc5cb875d02b72eb43ed40cd8aa20592000c001019a056c1378b9a82b7033400082690fbd0336000826f04ba14fc12f80cd02b6082c4e3827707fe10341ee83db01160c14324817105962e444ff427784ee271c20f427788ca13bc2ad848508661e22105c15b019a0004137826904ba217423284ef0ab60b2c15185a3174615545f785c707621fea0adc25f02b6271c000826f04d22dca0adc00104d205cc066800104de09a412e84650ab61f5c3d487d3076215243048611098a2392066c25f000209bc066875104de09a456240cd8002097c552844d089e111c13780cd02b6081e20385ce82b703bc29f842f066e13bc2ad826f04d209dc0ad8149022e022c5d480ef0a7e10bc137825d02e20b2c15182830b6615b421d843d18121fc20adc7c70276052c103815b08ba10ec263415b8bca17e451d81df02b60b02103c4ef0ab60b2c564843b05460aac33440cd800209a43a9800104d205cc000826f04d21ea4000826904de0c1c5b982a501de052408b808b023214fc217833704d21f4c3908c090f9a00f453d8b2f06ce033412c83a3040e082c48d430788761f4a12fc00104de09a412e853f10920ecc12f885d08ca13bc2ad848508660c1c1518715080a1ff212fc3b3000214fc424826f04d2097442e846509de156c1658bef08662e8c2b785550b8e0ec412f43b3800209a429f88490c1e09bc232855b04ba1f5c3d287d507662dcc2f780a30292177432e460f800209bc134825d0cda11942ad87a50faa1f4c1d786090c2213142ac45df8a9a15042ecc473161507c60f885d88baf2f34004453381de0afa20dc30f07c10f9e18c80070315000629983e7081a101420d860f086600043438773138e194a1f3c3e70a67106c3078011000214cc4e38bfa8a67240c3ce84330aba0b2c15186250bbe21ac4fd8bdd1011131e32682a70eb1107e155864487cf106c299800107ce271c1558beb13690f9e000841b0c1e10cc1f380a30292045c07284c70f1e11241d98547083d131e21984c517450f9e20d860f12be13bc21982cb05462e8c26084c707ce200443488510e810f9e219855d0ade175c22483b30a8e0f9a20dc41b081a14cc00086638f76271c331465d937e27ea20dc60f0a66000432e81490146045c07289c70866106c3e782d5179e30043ea85430f4d1f3e5bc87a508661f543d3c3b3083d19762a58a090cb919e65b587208cbb14cc5b9460f8c1e07c400089c70cba103433c46878aae2e8a32ec65d0002183c4e381f10d0e183c5f5865d0c1e07c400889030f131e5440185490e2919763078beb0a66183c0f88001138e197415387a68c1f00042ec860f0a6600042ec801112061f5c3ca887110c205c42a38a07054613044018b9d10dd1c560b884c5140d) (ReplayFast.packedGroup 6 0x2c2a543c3ef12ca2a1a629c5390a7e300a3d7c2cd05921eba041c08317e525364a68951119e22cc1af8580979302640044bab89f62eaa169c12505a505561138154943b0d0c5e4420580aa081224fc545093d1e9e00187a686fb0df450e44b18a9a12c25a5c21716252cde06989a0802f014c00b4b018a9a2d2a0d9c397160105460d98150822b045461e49e3825e278a1fcc54507f127fe1de89fe8eb309cc3ac420f89fa083a191c43f166d08c61188322908f09ec4234a4d887a29325e6c27117990bee17882fb07c12cb627284eb07362cb24b3c21912cd31460a282e886db0bcc1b6831885a708cc1694c4f8572010c0228679041a01ec5f244e18482138451e43318a6a14f41984715887a0c242038714879f10ec1e78c36917f10f445f4c4d806201da618c4f7186105a60d28168900f0c144034bab88822eaa047c08f15652e3616784f90add28ee1298b8c8f4b090c4b082bc8b6314fc137827101ea28ea130c4810b620982020c053008116864ff834d0f4908461678027088a16841084c4b88e211d40ff4c4989fe2e9a623c4eb09ca09042894c4580f2097a141c1f502d1098613082c50505090e12181ae8b5b14fc1dc83bb12e630241eb828a8813099c204453189fa05c42f685ad0a621202503c405140d307e60b84b295a3101441d441d87b210720acc46b184230245688159042e307a621c2fd06592bce04d85d887fb157c1fe401980320df45794b6191a2254c49e802b116901fe03f8b608baf099c46485d69883292c0c38494987f01ec07b4c3d80ca00ea198c2fd066130ee1e283c312e52b8e2758221072e2b8a61cc00703ee07f41208594986f101c5204c3588f23082619c003031530c61d1851c985f02045cb4c2d876a0ee452a4c2b8cba0a2a258c473065212c24bdc26f12f530a6238846b0999049e093814e94d7103c52f44db84da026c535413389da136a063ca53041604cc0634c278272115a0f7c1ef09d53096568830f1847002423c81f518430d1c2754c1f8072011403489b103f1307600489630835306e1b8837700d200e260bc53d0a6a0a8260ac1831655065626281949823142c289839709d5303e23e84d2981b27d4174432186fa0c82604c46b0929301e1c88c04895f0afc0ff44ab895612ba602c07507512f061388bc11799084e0ac821303f1300e0b281fe97f7012c02183a897eb0e141744bf3826a03225f6c07114212fa6041875897cf0bdc004499d873a144202ec1370185006602e8018894726740cc44a1894612825f2c031023914361ee89c515090fc605589d487d30fc41f48540835b14340d6449f88c6127a286c50d03b919365a68682812319345f286a901221a825f2c08d011e1d32326c64d0c5e024c3214ba18252030a2c0c0530b012d365a68ba10d892f8e21d843f0d2d021e04380f497bf157c4094bdd876a2eea5edc185165525c621e8970917f0e8c22f48bb917e22ea591c5390a7a12c2460c1a303b5041608288c0914714e459148999132135c4514431877a10c25eac1810b8d2bf618a8afd14b52f2600283c316f310bc5bc842897672f1430d4bb1887e1c1a5d6c00901e62fc25d4c1ef0b220884033c0670075108e2118994974f0b3c21f85ca974712ec4c684e4973f0c2430d4b9d89761332342c2ab0d092e6e4b484be973303bc5cb4b9583de2a422e0ca9517ea25922dfc5c10b7d2e4e03180e28beb13bc2fa4b918292038a211c1ef03ea062a1f6c2bb08460fb25c7c25504452cf625d8b3d0526150259ec24315bd2c3e03e800895470a8409a875915b6030a46dc3b707ba23662178b0f08511c565378b3c8c0b0c541ed42098e2a0022099c133041108a61148604917b2e7c16142c183de0b0415e853d010e2a8c2754107873a2e2a080c107020222f22d9c5370b65235e12081fe91ab068c0eb48b991aa22e2316c5110c5a144a45dc8bb11ae040c46d48d591aa040c46c47438992131426187429717091c2884b8380fa02a2112c16503ed022609882b90111081610282250495005e005801696f702140644b79826603d25b8c29905d12dae003800504f20bda1c5c38b06ed21b6040886c88b70e241bf845a965711a459544c184a6087224fc4c1093d2da650b81d496cf01e40624b5d814a0a325a8c65d0012025c1444b4b88e60ca425b4b47898a13d4558cab10a4a148c5bf4b43814e2752131c53b085610bc1808262967f258c1ed4b33828a2cbe16e82e89657132c2484b29830a28b2586c34f08511cf60a482e887fb0b242e5438197e20204004431f89da13dc39e412d825a0e341fe42ef87020bbc18f416783f607dc0b384e4960313845804b0b88d6139a2ffc4f70bfd2c260778b8295b310f459542b384c20b141594ad78c220c145624ab39566156256acafd092922a601b83768de710ec379461b89de2b5a068c07901a1166e00388a8831b084c0c641e383c6186a0a8c29102a10c8e24d83230b360662564c257049e013a562c5ed090d2b060c08286957b032455bc26d051127c603989f08e3b06044ca43f989860fe232cc2230442093c0ff463b8c760aac156871c8c771964154863a955700c45a34aa18092012c2884a9b89ce25ac25d4a7f90e2096a53ec1850d0d1c56329871494f702d40044a558a9e068c598406380c600f2070c0e1023928ee340842e9453)) (q (ReplayFast.packedGroup 6 0x1dec61280250415009e41783a507460494119882f0272156c4228bdf05821b9c3bd8027007e21da119c55d107a04e45ef851d15ca29ca092c139074a20bc1d1887b1082157441e8159076e158c29185610aca10a44428337177204941ff84c5168e221c2ac84d30c22185c0d885bd0ae629346188521071208cc506420b898a157441e8159076e158c2b0852b0aca082c1ff8a7107b6022c182810d0b1211fa105c4c517be158c2918565168e15640b581710c221f0c2c38bbf14d1056609c855b108a157441e8bdf057211ac177834709d6082c0fa815906220f1400480f314b90bbe41783a507460bbc2ee888307de1042177c139074a20bc1d1887b05722214092882f0746156c422846b106a157441e8bdf0ac614b429185dd1106104420c8aa50dce0bbc1a78a77097a2acc05a83c885df0f94442846b0aba2794440843105760e0c1f4844b10fe17842e282ee857320d442082b90806111c2ab420b9612082a2abc8350aba20f45ef85630a5a148c2ee84c513a22dbc55987c30276022c0498aed0dcd100e2ad88450aba20f452b83bd1076157441e8bdf0ac61594262840313a22d1c3f087c30116024c0b886e714ce1dea1e4cbdf0116024c3e1897314d10ae64208835105e0e9418e887c8273156c422855d107a2f7c09c83ff0bba2b442068a710cfa02945ab87c317861d4209cc139148a1f0a09ccbdf0abe0f2409c883505aa155c43441398272111c5ef82690ab621142ae883d0ac614b42e989d10bce210456c846b105e0d1c4478c21073a0ae42f143c997be09a42ad88450aba20f41e48835076e2c445238a57170e0ae41a7882f074a28cc45e83a31106270c4b9899493872f7c2ae883d076e156c4228841134a13141f08887014a2f2c26643c997be157441e855b108a270c13483c913a221042358089105e0e941d1888316921fbc0b182a50e6d29165ef82a305aa1fba4e8c5630aca13145a387e102d6022c53449c381de0e5c529487d874621f2044c3471842022421649c1878a2c3400449a5863229740798c22932728cc2a0487d861221f2495c9a50239242618783da907f0ae407c480f80f2030a3f9cbe901851f86291852d15651e5e1d789d08e67061c343472d830e088a38ac2df05d11bae268848e8d3b029c4078a448bd706dc48a45898bd61622316c0a707c514ce27d87148a3b09a4299441f89da140c28e440f911e14ec52b43b18296107a1cbc53f078a07d4161419193820a3413685850322079626288408323264c20789d516ea270429f8b39051a31bc4e0853f083624ac4c983ff0aae05ac29e8539107e270c0c883970abe07921cbc6eb0ab22b5c63c41e58fc229020c8c7630f2d06360c689c104da20fc052828d0012231c0c8418d938209b441f80a500120bec0c641ab921206dc452418d814a0a340d5821903ca061c4e0853f0a7a264c63784d3031a09b441f80090836270c55484e711861a944ea87c107fe155c0b58c79060a155430885ed090e1bac1fe869c83cb02945d741ab938214fc29e8993014a0a340c38c6f09a606344ea87c1035609b441f800908360ffc2ab816b13860ec40a489f3038231e4182868109ca2de435281e511860e5a1d8c0a51326103c4e089d50107020c174418d964602944ea828d18de27044c9818709a609b441f8009081e0ffc4e1808303190e5e396873283cb2f5c37587f3074106363e081ab0a7e106c0b5853d0a721a94316850b00960e741cb818d148e0c0c27582e903ca0c145a5811b027615541d886110ace2b1437543b18aaa0ecc30c85e916de117c22483b09647270429f80a504da20fc004841b008a093c123824105d2087c0a4803a8f8314f429c853f096e1f045914a6b89a612da4c9c0a51382203e29f83dc901707245ce47e1858e0b24353476389ca13ac12082248e5b157c4c982c90d261b4e15286c8847f08fc6294557938214fc05283e1138602944ea855718de1cb415287e08aaf2704136883f0aae00244e183131021155e052828d13862704182816b04da14fc41f8009083629ac3b1880b12560ffc27e843d0da629c4167880f0aba155c4c94a6b9386029414689c10a7e05ac20d8763101610f449586d3059e2d1a495c0a513aa271c54a83648d8f1d5416786c6907f09ac4e045158a2a146c49546a5898a20fa2dfca6b0643036c174430d81a62752009c36100260bb419085bf0619071e0e381570d4a260c4f98b7092f725ec15e80fc98f704bc4648c3e96eb151c5ba4c7992c60f8263bc75f0411281e2a38a06837b06f45a848c98a820f161e283c3001106f617f88c8803b034c03c801d018501660de805898eb11ac62e8c4693170f5c4c54b5f83062cac2358b5e98e725840ea4c7188f207b42734c6f83020a324f3c96b13ce0a82224c44910752d5e23b8479179102564d8809514ad17ee5ab85fb02651a960108045034d05be16286a482db1c840b6816f0ea531b614c82428ecf0b3c3b3495592be1d4a28bc9550a2e2492635c0490086096a634c53f07720eec2c28a4498cf14e429e84b298cb00e41ba4c43988612ea631c6050a76296a630c4d11485317e1d185208c9b194c004847915b502365a6864d0df602343e94c5d8a1228e262dc17500112ad64d780ae80a7014c55a4c59887e1bea345c4f509da1a2a62bc5490fed31564b081af048a) (q (ReplayFast.packedGroup 6 0xc0ad471384322a4a34cc135163d0c8e34c873b06461c4a359c65d02b51a863a386a1058e1aca3b5c2a308891bf621d843f0ded1b6637a84010df919b603c80e2835b05ec3364105835a076a080c8b90202041447645458a8a1ffa356c6d90d5a0b243b546d9859e0b1c36c4755859e1dba3a2c755058e0b143a247558eaa0b2c3cf498b8d2a05dc33647f1887a10ec3f847518a7e09b412f46958cba0a1a336c65d0cda0a2216cc43f087a1a5215ec269132a28f415e41f9809207e416c8a3e8e8f0b3c16487468e6b156c40444c38ab61c220f2c4c303ca1d440ca8085097a1fac1528a7d0e691ffe2a385490ffd2476075891d05ca045a463ca8114451a7605388c70d3a0f741dd8972831b063421b4971804e1b9c5d3877a929306142e3492b862609ac2e948f78cba1eae2e98288899306140c641e58ea2079426487ab030a1cda478caa105bd1d463e180850ea10bbe17786a78d4e0b2c35a48bd859e0b2c359488f942e0772443c045034207c228ec269132a27340bb80970bb21472442c3290cb9220e18985ee8813099c2044881833e07c212ac255003607723f2caad0fc921fe03e80aa90fb13b43ef487b88d22ba41788b3090ef10ec21f86b88f270c4c3c948678a8e20ea237c89b08de25220bcc3bb02f1210e236848e90530b5417440858986210c04281e5097a153c0d18ae908d220a45148a5490c30f142144833945205e23a7c74f058e0b3c3d880010d8120ae16582c5059a1dac00086ac9053079404288290986210a414c4bd08d2068c58083c1105105e60bc8008905312f45de8008810b021458c482588da11bc2e9477780f2030c02481350eed2046022803a8fcb06a411b821c8f3715143cd418998d62cba042c1e5097a11a4247854f010a0bc417b829715d1021625e81e5031211a40be8009010a1dca104c311041110260bf8963073106260c4826708120794234854f145a05fc46483990fca0bdc4c589d4831310240f284690a9e12f43d589db03122cc2204c1e5102211a42048a2c90231eac0f2854f097a20445748189834a0622408c7ab13b6079423483f70ee51f960f2846917b11eae0f2846915751e4e23487708207233c478810311ed163e2e885cb07a2163a3bbc46f0352305a3baca2d13aa027c4b9474992e611b42044725892e0c44528471f937a0f02347c7dd05561a3a38bc6e311d1155e2af85568c7f1c7c155863e8e1b02ec418439596220e5437244e9828603a4569444f877a113a0b3c16709d11b7e36f82cb058a1c32385c267145a283c15046e5876e2362371c4f30556300236fc717058e1c2a364c0430f2519961db85408c73099c06180790511183e4b183dd07b60c3c5e445e784de0afe43682be8bc714ec1fb89fa831f0edc0c745e196aa2e5a27fc0bd07e1084627f82108ba7027c00445c584b20ba211cc54f047208ec60f458989ee25c22abc55b104914ce05980088a5706740bb81d88a4b161451644458d9211143f24443939a09a414381770e3a01fc28e85df15e611c404f80970885147603f8bba840f081c0b944c5877e177a221c269050e26b44e6843180f602aa212c431084a1b8a205c6e5059a1efa1b4c3a306d1023e205808e812b1fbc04a884109ea1fbc2a481e50022009c26286e7054a0a9c4ca87370cfa0604052877b106a0b3c2218c36898b004413487ef1512219a21acc6907b9100e22283fc87db271c33242b9869e1392008ca730fde0044052886682b3094c5b48b6282730fb401b840280230044539409585461f0a008c1e50bba004442084f5004e1fbc41a854908762902008c447002212f43528159058e02542628776812b2f540c0825303ba2aac00f40118022204c163809507fe19140a480a1023a045c307866901422f545f28020812b0b1c2b5856910821fbc41a877b0466152441785590c2218642f68a6f0bd204e418288450ad626c404a82b90a760e44447401183ca00442ee843480230044223c81305921b9a008c1e50022111c21ac7ef0a9221040138835107a156427a843513b9004600884478c8a0524050844680231fbc2a482a50ab218444208813058e00443878731086e2eac0a480a1151e1cba008c2c70ad615a428e88330eea29bc12981811502004228ec8350ba22ae40458c6f0ef512b62838509009d11fe0b281fc87d30fa443087aa8897028c0a4844793c6045a220c3050116299221cc41714e1064612c8251009d02960528191031910de21b82a7054a18e221bc665055a1c92218c439088a20aa212c4370dbd100e53883dd0776046e495811a87db0f741f183b906310fa61628a8c85f70bec45143c9887a1eda0a0c0e3028203221c4c1d91436075a1c1c53b18590c2629d853f188504ae098812a85df0b3416787488273186c57b830502d604e2160c3090ce50ae61a3866b136108ce262856b046509d62208233861214cc2928527158e2c1a105c471153505662628810827322344548a8100ea2df2092c30f1349009e5ef855d107a156c422813902b2009c092820b069e10945f8420b876e11ac10582c113ca296421781f503e60fb41ce80f30012144c25683130605082e0778829069e2fc2092c55d107a156c422813917be2e1c4e0827503ea0af2013c55d107a05641db81390ab621145ef8841004e0d1c52b8a5d1052039407982c10dce) (ReplayFast.packedGroup 6 0x6f463d89ad00560ba45b88c1b05b612ec3c1899d085a20bc22384490c1500ae0c284d10a9e05fc24580e3050a20c463d848d030e032c4fc805709ae08dc12d86c9119211244598951119e24ec081802a802f032c0f2827b10c6005c0a2814d1062104400681b1030200e4029857d0b6a0abc147866f027f0014064400d882220c445a814505ce24a40df800d18660324065827b051e283c5898710801b24a402d81bf040205ec3fd802d122e089c12585a90af6003406888ea805b069c026824516a611d200bc8630196079413d8017010605dc208813f106222d401688f8827f076c63682e8805b06c44fc81c504a22344109813f0e2223cc1478a94802f104433688630196079413d8831116a005c5898a0f123e245c0db8599051e0a445f98934802f07944318831116a032c13d817b002e0ba44948699037e0a3c5b882d505b607fc3884017840207944318831116a032c4fc88d1002e0c741ad8580802f20c446888b5002e24f42bc857f005a26ec4a9835b0749218e266808309a5216e63388a3064e1442426c04d047621ca41fc6db104b099c3bc47fb81a2275211cc7330a9e08e43fd825b15322c6a029c8b500a6234240fc18b04b6001c0ae8047153221ca00bc8310822234400b88b4903b1b6c31cc2670a9e0a8416e8638901b265414689970e2b0084036c045008601b438a401d803a2752145c28704d626545168b1f0f9e010c145803b0cb1201e143826b074a1ffe24b831116a1129e25387e68ff7099c3f3c2fd00111f3e6358b1e89af099c2a783a785c60a8202bc4d3030e015c0268c04835706ac1d341c383861a021d3c3a703721f3a0e1c2f302fe0c6a0d5c1c3036e06ac48c84d712211f8e0db8918848f091c4784449889220f23e7c89911390e9e45788a509ae22da03ac075074d1eae1ec87a7861e1b32359c6d707b60f74187809f0d65145636b8a630ed20f6a23ac51512b624a428c895288e714f4239847487e327541f8854f00f91e36026896e8ef3261c144450f8476143a052c0a516b91da6246892b050d1d5e4cc8b528eab288414647419496194c56d4725887a10cc42646af876e1abc179842e8e3b09bc50e86528df32a7437ac5d90ee516362a3840514810d761ae83611195148657e8a5b0132292a091c3a309ee30c445f8ad90a42116c11581230b190a2e0c3828b012e310415bc3110d290a2e0c3828b0dea14f415b46f5830e30aa0a3c14717c91bc630a8a0504451b6625a89730e491b3632e82888d5f0edc3e78b108d570c443fd4497912a125a334c85b062605020d6c1ad0d2916c604e8a4a8b43223434085ce8ad730540c1851c8a63140c618451d843a088c4b08b688a1b296c4128afc825b01340964239846e08e213ac40704e91326165853082630b1c45e40a58992029202cc131107d003e0078058883b00143d3423f856a08fa20dc3b908350f561ea841c879f101c1e744b195c6139a139c2730b61124e21d8c3686430ef42d042b1937e1432107c2cb041d05063a0869481070794158856b0aae1d540418a4f165228b44ea89d7017621440b5808b0daa1abc3558af70be617542008b1c81070ac42ab87550106050428e8321101a0b1c33441cd880e101437841418106155c3aa88308107155c33784730106153428e83290282252405085c7029207340e7880b05d2091c09582de839b05242e3851d0cde2c0425881a113362a8438a41418aae020c28e82b106421d5c5ed86aa8107155c33780050eaa124c54480a10b8e05242088141039a020a249c557056219bc23987550ad6079436c83210d9a1b542ac87570c221aac2e884cb0926201c53143218642155a36cc56b03ca09a438e8995139a058c366816b0116156430885d10db20e8437c82cf0ef11b662b586f50db21004167878c8eab2b0c05245578aae1d54516873b0f55155e3aa898b000a155c36d854d077e1d9e194875b8832097a2abc75504362d0c05387690aad1d5e23e80108dab1b5416487668dab1b5416386a88d9b151c2a4875b059e1b323aac7570562086c36ec6dd05921d5236ec6dd058e1ac236dcb67156e0312357c6af059e0b1c36d46a385921a8a357c76d05921aba3abc85104d2058c04a421b8e3a086a37fc4cb0ead1be637c84010dfd1eae2a7826703462754150809b0fcd0ac615887ab06432b04637871d0302094c10e823d047e0c840ea47ab856206044ca87aa8a6f00d45c744b7860614dc25b47ab8562086e129821a8f0f153429e87870cb9086e0c0821d047a2b040c081d5142e007c10d804518a50e56372835300962a141ca479f849a075a158cbdb05610f5e2a082f707ae0c5a3b4cc690836262a23ac4750f550ac648180950a9e099c0d182a105a21da44eb80bb145a2144052816b02ee20c415881bd014a27b460d86e88ed31da404a4787865212ea3b4c2670a9e068c15081350c7228b439dc267017a29242c2455790ca0d92294c43317610ac60f28b470aae29042948547103e1e341588862886b029c21a4711923e166448b466f8cba1cea047c1e50abe148c296855b0db62074047866e8daf14fc1dd83b902b51a5e34b82cf0e21145e12981dc8a2b145428b4647858a0aac32346ab8d561b5c16787688d570b1c16486aa8deb1e1c16786f48e8f157c2ad87e289d3010c2744739887610f439c473b96a2))))) (q (q (q (ReplayFast.packedGroup 6 0x70209bc00f001a005c0c2847107e20252007c039001a06043068177030a07440e38983002e10444188137074a0c74007866f069e1124228892712a2146c4ac400f874a003c0ca8953127a0d74417400f8036003c3374137803604dc0a2c375027f0d14337413787520e442ca866e801f11c425b8327001e3144596400f85ae003a055c31d06360bcc2ca800508ee13ac12080aa82072634199833109c902ae0fb80ab139900e641f800d007228b4143865d04d6005c09f81dd03aa040c0a68145026e3154266413f802e003401c828704da09ac4ca825310de015c516801080af302434089e480a71a042754039801a005c01c805703b610444188053020605340a2866f000a04dc0828961048a0b8209bc4ad034228e41a5804e80a70614460805280af015c208800d038a00e40c280e3050a0b8c4188137152a2c840084137830a2d6c029c19500a5036e1d28c070b2900e6006818102ee061400b81cf1852133401c8057828a034411c403985d2040c17f81bd001f26dc275400d801a008c0068017001e00e44f981c7004201bc364841110621164352817f16a200144e08737089206e448a400f801a134c0078039945a0a344ca80da801f0034010817f16a20c34021813e801b003c0068754801f00345168017050e0a34135803914861a940074039801a0a1c135826d002e134c2688c090d02296462e8507007205340a2804e8073005c00682870a7214fc269853d132a09ac146826d18121a043b1820109a229642838041100e032c516810300ce2b24208813710622364224894c801b00e400680d1139900e641f800d05fe005c4e6809714660a2c01c817f030e289c0e189e503e60a4413d80568423009c349870f04221cba17fc829020500e60068017084628fc5488038855f30442734291830e289c12d81c3008e311a009c8ab116222b40098890851720fc26884d3091605fc0068269002e2d4414881f3051605340a2804f0a0e0d2c272428b801a134c0bf848b09a209ec0c380578822015a13dc9cd04d2153c63d8b96801b003441f407180e229fa006c28b04f6005c0a28239012e0034399817f144e070c4f28a59048207da006c27b05161a94006427b907e0a2c13d810316e21e6213dc4110cda0a2c00b8aa904f611ac36c82fe84f72aa4071866d04f6015c507818b000e11e4157887118220b8213dcaa902f6093c13d832385c2284c608427b850a09ec37c801085ff29dc4f242e19466139a157c54f16610a2e41f828b0822134c0c3817f002e1344173814516a208e44188285052225ac14cc1a70e6d0a464f28b0b05fe1282145c83f002e0a2c17484d309a2040c0bf818705b606f40fb89e48517005c554841109a613444f2817f030e06f402b427b88e225fc17f84ea8473275455e422f931e15044e9846d031508161b081c1893620b20d3c1a7036a06dc45341a7913e06fc48540db81b61c52029c181019606c413d828f13aa0abc2da857d00a6160c4fc8b7103b500ae01582e882a30a943f64017802e211208aca0112b5020e30885d10c260f4436a856e805b079426e8212803b011400e402b8f1a2fec4f083a8802f005c41f401d8092053a00bc017003a00ac069828c8057032c0f2827b1306071c4188411122e24a40da802b03020c34337800517e60ba449a89970522273443587108057260c4f9802105d2011c0378b8b08e9007600b81e50ab6218c00e8a2d132a0a3404580db00da0084041866f0a8a0484374803b10622d3c53a85550f060c14308802d14810076431801703ca156c4c1848d091607444c08a19030e05fc30a89f309a20114021883105d200745a8837916ea0b7c00286e90f06156413489cd135a290430884a7011630fc2de85d118760c0c19b802b054a1a5c20083228057156c3fb876118921b4200bc017050e28b4135802b022a020c0ee81d904a206ba007c0d1001d045600b828d00560344143826b145a0794007c00f02070ba401cc4110d31003e4fb8831082222d447c8905122e1a6400789350aee164c0a8402b802e0a340458995145a07942ad8863007220c408180830cde15142aa86110c2e17442b981210dd2069c08a872d14ea1e0c182802b1481069e2ad824904a61e0c2e586ad0a06147a090c31114e9040e01c883110c6005c146808b132a28b40f2855b00821ba408a81030e5a29d43c1830516ea29042ac8af90da9040e173803880830a1c13587fe8073218c00b855b051a022c143826b0a7214fc4ca8a2d03ca20c42088b1f0d322a54024813705d210ac5a88c0316ea1bcc53a828b0ab20c1418884c10c22163c016c5d100570f4436a40178196079413d8017030a061c0bf8411005601040a68039106222d43fd8103126a0b9c49481bf00a600b42be89170b6a0a44157410391a20b844d589df1252247c0e0820513fa014a020c185030e015c33681e502fe032c13d8831116a23e40818953034e0ba449a89f90472048446883850a16245c4ad81b7045e0dfc02041a7851e26ac14c8917036e1c42081c6d9074900ae00b818703ca1234015814d007220c408181a706f21e0c5ba85590c22061c4b842138ab225c430841a7829a00e41d2838b16a5040e3fd802b8822005c0c381850056015e34c87cf05d100ae00b817f030a1344208866d01c60a1441884a7091612340c3855b0a9e) (ReplayFast.packedGroup 6 0x1f614682890a7e00342a6826d04d607e44fc899b02d6092426981870f0e2894021814d146a0844369888b036e0402033c00d012a11a4033828502fe0342033c00d050e22140e0800d031a153404a82870a7e0624510806704d62654234807d097629d4340823704ae196405c84ac846f08ec09b886f143d070610d8237038206fc142818502ee13340ed87a5002106fe14381d504d6090c0df42378436029c006844303ba132c008421b8e6e0a943f74219854a1e220fcc00d0832097c1948008805b134404a8a270e62101c01641f389a226543438010838327345318010837f285417440d7942a0a2429f853901ad00662a685d90975002e0058018837b285455b80c083430d540028356831308dc56f4137809a011c12d410382fe11a4068c8c5098a0022037cae1188d00e6195839e802f1344248400d8072005c00689d5051a0a244c1826d00de2fcc174406f8292282a01cc039002e0034050809b132e008c50b801f008a010c12c898b05d2001c08c86c900ba07440c280d105aa01bc07e89c10205034600b801f008a010c02e80a7830a025202eca2d132a0b7a00bc017007300e42084017801a005c0c4805d0622050202ec00d002e062405381bd0cee04dc18d800505ea0bcc0df89d50bae0654067886d00ba10bc2798958819f22d406780d111f1029e05387a6831304dc00b800d037a068434e8677135e119c0e08185030e1a0453081f303f2062406141f993aa0034087842f08a211240f2895883e7003400b81a10d3a06f4062c9af0189070600b800d03421a744d781bd0381068618e8627014e258c1ee4137802e068409b848d056d068600681bd002e068434e848d135e070651680c48343134c21a831c802f00340de8017034206fc4ea8b29091e11a43bb41bf801a06f436d41a1801a06f400b86db145a275459481870136134431c80d1018631ac5b84017801a005c4eb89cf0021005e0068137012a275404d8267010a068400b898b00de14ac1e1810308ee0d3c4e083930605005e006862d106204dc0e08095010a22d451680ff0e6e005c0df82ad125208645b041c1801a2fec0e089d702922c7a0e0c00d17f602544ea809b018504de0068137037b02845c84137899a134c03786da820706540de40178cee283c31c8743116a245c0db8736802709a44d481f9187d003e1d18672801b0034052800f003e010c01186d7082e0f7404f80c2801f003c0818013145a265452180108027004c081800d002e05dc0f981c103b604dc00780a50dae23dc23b821b03de221c11c8269095628e211cc90d09d5086e23b800513aa099c2cd8be705360ba44cc8c4683e70bcc47b41c1801a029436d801304a207140bb800f038200320f7c1db020a090c10241c1814a275431c809f03722aa419141b990da2e5a09bc1810a2d040e009800f001a005c6148103159a0a1c4ca828d0a7e14e4135892b0d0213343b18253147212940ea4103801a004c01c86d707ba005c009800d001e06140bb88f705e61b5c2668285094228e200bc013001a1b5c0814013801a004c143826b0a7a14e429f8995159a003c0dc8a43002e1a043b1828d07b20a1c09b8238802f004c00b41b9851a003426987691811004e00680a50db6003c00680a513aa06e400983d9038207bc189877483df1a941f3818b162630d40d041c1801a0f6404f80a5030e05ec3528681146607bc37281a08027003400781b9014a289c0e08a0f0c72029420b80128383099c4ea800f001a02940bd8039002611c42cd87708373099c26984d10b5a0e6203ac349009d01be0d18638801f00340078a2d014a1b6a00bc2870a7e040c006400f801a0294007806f002e06140ca84cd0379005e037800d014a003c268801303e613440e04013837205fc42188f6801f00340528557001a029400b800f03e601d2007c017043611a4247806f002e004c10d817f001a003c14280a5047e19dc14c423f88d212a44b18540843700340528075941e2072009c017001a11cc009807503e705fc18988f680eb134c0c58a0f000e213440f4013801a11cc03780a51506004c247821a802701bc006801713f2003c0f980a5150601d410d817f08fa0a1404f8499047e129c33b801308a211242f58736847f10244cd421b8d4a134c0d041f395060f6c1dc89b2802f0034052821b002e07cc11cca2d132a1344399801083e7003400b81f2826f14fc51683db09a604da0f9c28704d614e429f8995014a19640f9821d047e300c102c01d05d107ce143826b11ee14f451680a50436093c4fb806710b6296c2694017802e061c00680a50436133c03781c18e8606f633b850b022906e605287431506068633b844908a22562081c06f07b5005e00b8187001a029410d84d30206275414481378eba1f02081c17b030e029414280ab0f96153c36d40ab861e174a00bc17b002d01be0068039814a105a00bc00d014a105c59f400f90920f7a006c00d051a2c5401c400d8072003400b8983038e07440c2817703021834007801f141602ac0228043008e01bc17484150cee0de4081898d026e0654289891711a2254c49e8943040a256a09bc47107e209dc45182df09c20a2421882c2820700e4006800f003e01bc0c0860d002e06140bb80ab06f2074433b8415008e01140e3813702060654289891712a624f44a1895b06ba)) (q (ReplayFast.packedGroup 6 0x1fe58b8c7280db106c0368b7906922cea03ec43b0c6501b6002806c80f32874004407583ee0aba036c34f16f1019e128820480bb0d142754041900610aa016c34d146d00ae227807513fd00461738118801b13e427b84f50f01002e005800d07ca00441478a2d13aa099c2a88983038e265c17480bb05aa285c011801f134e25dc05e81b11652293c0bb804700a2056c5f389b718ee1cec31182fd0fa211dc0ca802b005a251c28c8922805b00b41be85c3140221142cf8921123224bc46981e302a900b64878937046224fa015c9571226252c11889408023002c0158011004618540a480a10239004601689cf12920042016c98b000a002c0068a171416007c022804304b20ba402e82df02320604000844301de313c51982ae8057002c00680950056008c052802d1306071c4f9802102fe01b45a88269139a001426280df1632134439b8219122e06d4494402d901a002a015c00b02c6061453185390a7a09ac58780d310fe0c4c24a401393120ba2005c02b04ce00340058b43145a004c0c3817b13aa026c4eb81ad18ee29240204013801600ac4ea809b001a28b43a4802b04ce00342a8800b1686275404d89d7145a019c385822f141e2c4c16d853b07ee004c4fd82af0059019e0158267001a002c5a189d5013628b44eb898b0e761d7c020c477005b142c32284190026065408a402b8016003401580950cd2061c26d8aeb12ea171c143869505e214e43ad402b812a002c01589cf04d2058c21b402b801600ac0a18149037900ae00580950282001401682e90056010408e812b022e0b7c33c80450d5600f2020c0a10c3900b6005809502820014006897500821b6401680a10b8e1c4c08e402d801619a4006802d086e09440c281008083002c04a800d00820a341448a63133613443c3823b12ce0472020c00b012a0504236800d12ea19a40508419005a13440e781630a721d443ae8494805b00142a687668027134c26684c51315002e009800d04ce00b40098a2d0082061c52784d302f6002c006855104ce275405283b515b6027c0558a3308e603045c4875706ee029c4fc88050f310106006801313aa28b4020855104ce02ec3bc83b5013e08ba020c041002600341338a2d00162ca40bb806700f215444f68c771712306a03cc00d0aa2099c59489ed183604fc27f40678082004c5948a2d02ee003413389d500162b6c04f8a33171211ec1878c1a8083004c1338a2d001a040c516800d00fa283c0c584d30bc62f32009c0130106002c02082f900f2019c144853d0eba01fc268848f012901fe6378c1a80f30be41c689790cd5019e03382f906e20bc40f3832f030e011c632406785f20034143826b0eba28845a883250cd60dc2020c013001a0ca4366800d0026010414281030129010600683290d29004e020801309a201e400589cd00ce0a2203cc04100261344005809500f21b62033c26d0db20042009c0830082002c0068067050e058c0bb84cd0ef219bc00981db020a1e94121804d143a035a009c00d00ce0a1c14481630ef219bc0bb8ac104a209644fc80110026036c0a24013857a004c32f82d680cf09a4006826d0a7214fc3ad866f01720a340df812104a213340804041801a1534041800b00ce010404b828900fe05fc0ae815714d5025e005808300ce0104006854d0a7e14f413682690f821d6c269848d12e6246c50e8345067a0344602809681a300342a680d1167a035e62882e908aa035a068c00d048e2a8417489ef01ad025e3e084d3091a27e41bc4041801a1534143853f04da1f043ad804109a501fe2a6828500fe177c04b84191889020e0528083086d03064c78be70a82274c18083708107002c05286b30f562bec04f8067010606140c081770b0a13340f789f901a22fec06040d186e60d141a180130021020e4ca850d002100b605d8778801700340168a2d13aa002c04180bb1049020e133855105fa0ed404f89d2801700b400680bb09fe00b40058a2d001a020c2a883b5131e003405d855104ce034400e81a905ca0a82068ca2d09a200342a88267014e180c1718798814f2fd41504083805a003405d84ff04ce11cc56d400b805a003405d802d165201f40ca84cd001a13fc1d2802d13aa293c01f8267001a2b6c04f80831332007428981b1001a0f942928a3305d62804469894712ae002c45b4083805a28b404181c516e1020e0168267001a154415082e303b501f6516873b001900b60e0802d04a201f404180a7050e04043ae8a750999020e03e81c1005a09440a880d100fa0704016825304a2003425e81cf099a2654146828712ea022c29c826d04d6089402b8783104e29d418285dd0dd2020c2aa40d180fa0704016825101a205460538101850e076413581ae81a3003405281cf099a265414682870a2a1da429e8c090cba246c54381a081730614008407d805a019e006844317b60042016c1c1031a019c016828d139a0a2429e826d155205ac59284d1049202540c381370dd6070c4f2850f042206ac0a8402d8382019c0c6800d03e60a140b58b2509a2092421b8097012a061c09b8a4b12ea15044be8543005a070c52c8b1900fa0842016c09509a2289c0168b1900fb28043f188b680cf06340e0800d0a9a019c1468289133614fc29e826d04d607e403e84b30f8208ec1cd80b917da038a05cc3f30019) (q (ReplayFast.packedGroup 6 0x6a43d440df805a1e2402480c702fe00b43f8812903ca061415481a9182a28ec12989610ad607540a482e9074a27d439a81b70a16045c52080df04fa241c47f8519120106a6154802d0e550616005802d0f5105fe01680c70092002c0f28c0908d60dbc18287a902fe30541298b630a3a29e40a482e90f1a311a0bfc2a90e4e1c8c39484f70abe0b141e7402d818e012400582a5054600b4390812b9476094c095856a805b0a8c005817300160a8c132802d0092031c15282a70a9203fc0f285590c2e18642b985e902fe305451d81df0fbe17ec3ee417f82461c6a016c2a3054a0a9c2a480c70092002c0f28c09060a00b433185590352305451d82530a3a04ae0a48c0d139100b60058c09060a0124063836f05460a942a481e50256156405a81a9182a00b423389af0aa609e41e28992818f012400581e5018e05fc0c281bf00021d143a384f10f520aac07f81bd087a06d433341bd8c0e18942b985e9037906160bf87890092031c000800b02fe1d143a387f109e218942f486070ae607940c282ab01fe06f609187f6830b1d143a384f10f4628ac249417f8092031c00581e5054e0a8c0c286630a920a8c153800101fe05fc21e81b50cad0616063800b0092000415182a70a9203fc0f2826502e605fe3d98575148215640c286170c3215cc2f48122818f012400580c7037a05fc0dfc7a10fd20aac1f641bd818e1e240bfc1e50016302418280c70f520aa40bf81b794062cac395417f836e1562063c04900160a9c15180c70cc6002c1518c090a920c140f2855902fe1f32063c2a30256031c00582a3054a1524604830503ca156407781a8818f002c02482a30a92302418281e50256156406380b4836f05fc3fb41b58146271c60941af83fe119c01941ad83420c4c0d681eb043a0b8c60c41ad8bde00241ec891c835706ac16282cb10561db4298876483571f7c0c285310e9d02d630885d102fe02d20d4c17f0e3503ae18985ef00120f64075836481df2cac2358c09135e119c03a804d0351031e23580ef013e2db41cb80c714a60fec2a041a98d0231d20d0c4950b622b520cdc6110ba205fc40b8b05102900b62278aab005a0c8456481e9043906163a582c70f5905fe30b85730c2216f40bf412b801605ca094c4ed09ee1fd2084c6190bd218442e883d10212302c22f410d8f5e1aea05ac7c5160a1f22024c0490bb60124005845c80ff13dc27c874a809301245b18a3b182a094c03f4083816a0b3416586a8809301240058207010502d63a682cf0d710126005812b0016020c1ff81e500921e0c177843d016a0edc5388a8301160c4c357839501ca03cc5b6810d05461cd43f488090b96177c30085310251043647787df0f76172c2b686070bbe18042c585fd0f7e1ad426c841f06be043209ac135059a0b2c31741358c860b3c318412b84ba1eda05ac43d001626e42ad800b0c0e17f405a833909b204a437f83050bfd04a63df82a30fd502d65f787bc810701243c1800b03ca04a40418c570ab1020e05a86110c261e0c04181350ed604aa094c00b03ca04a42aa85590dfe148c2a483050da20da43b04129887a184409486a70986172a094c611030a184c09441858b961cd415188ee826b23bc5da8b8d0e9504ae2e5855b10a902d636586b681070b3c166874a809302d452184cb0092020c60489af08ce11ac52184cb005a03163408c4681073024182800b03ca081c50185550c22184c2e886e9010604ac52081290df62c1438340838a5a0f2c04140b58092290c26580b5005a0314434813504a2096431041359486132c0d081d5026a188c00d8a9f16150316235896118aa066c15740b598120c4c024846b1486132c182800b03ca01bc02682af12c2009c43481850342092405a800903ea031422282a317f9031606480c5031b172c300818c834316fc0ea4185830a1e320c6c51f0a02296419b85ff105d062e5ff8b72830b07d453d41518556302a094c565171a0b343a940c989ee13e43c240c58d420a8c0a840499812290c265800b0aa603240248467156a26bc2088185018a04a40e98a31078a015c15a82bb18a20102062ca43099630242a980c9009203120c2cb6b062d01262358313076e19940c28087009208941574087810e0102064ca43099611ac604806f0096062c4d780c88317132c2a9846b0626062c0c2cb6d0309062e037804d055e012c2a98b7b0449019e21c80a9000607dc4db8066831307b463889e50a0e0d420c3c03b012e040a094c0e302520322095c56702aa13e4582812a830b1504332896300de07d402682ae82ff0d8c618833702fd00c60188181895a040a0bfc50114b105ee32c881103fd05de5858a5903ee0134570416383da12c20adc4711745055e20884d11251055627c84f70ef9005645a801511a1054636382c70d45051620684050c9d050620684050c7904fe219869a825715842b4879107f21dfa089c3c5068610bc21484c7022618ac1ba4115822a1252090c075009a01ba08dc19d033e01d208ac2f715fd041611585aa820728cc15c8008820313341c440db88c6127206bc39d188d034621d8c5881832ee446d40b98cfe09d434140ab85f2114c27240a78cea0b0433d40a587fe28bc33b40a186ca046c01e804301f9027e07783c3069e10ba04dc4771872017204bc045008e144a041c55d10b1) (ReplayFast.packedGroup 6 0x23e16a8c3d05d1020e2688a2280970b5442e403f80961ba4008802d0016079401f878300fe019641383b300ca04c4520407f84de0b545488029057e01de02181d4807f012c2088011005a079403384d102ae12445308905007e14d423f81bb04061c3a033c2d5179e14d400b404b802200b40258067043a088c11e8b1700e30754268817d02f5019e0f2800b005a0044374804b0f06019c047806f80ca01d409889dc80cf02ec01640658dba015e3cd8a4080970b545cb8beb044602ec1748065024d00c611e885d0541004e5b881d4802300b45218c0908d6004c189865315b600441ff86770096281401880571656153c3b883d7031201c40714057948630240258a05002600b423583130ca62b6c008867707fe015c0518b9080af00b4235801318120c4c329801107fe2b6c33b804b148600c40138249060a002c0f2842509a2094c06482ef031900c605b8030809700b4604801308d60c4c3298adb002219dc00587bb07fe2ccc01880270096153c3b8877307ae000c0b48189034a0a0c2d981df01920284168842505de187c2db86291025012e016846b00263024189865300220ffc56d8677166600c4521804b138a17bc05184d10776067414181630141012e016846b00263024189865300220ffc56d8677166600c4013800b0f763184037804d008e0abc01d81df16c60bbc02b811b03aa010c16880c9084a187c2db8629080a2082021c0d505d100c656d83b700620ac402040119812004c189802d0ca611ac02180110a9e1dc41eb800302d206240fa80a1002200b46048013165611ac18986530ee21dcc1e9816903ea069402181890006153c1eb800b007e03ec2d982e511761a7c15486c48023010c016846b00263024189865315b60794630806f00ee0134023804b04a60abc01e805700ce08340084077805a3184021846b00263024189865315b601fc041816300ed020e2358c0900de0134157804b008e020c106811b1396152a041c1f501d501fe016846b00263024189865315b60794630804300de011c01d8b6300cf0ecc2ac8611019225c202bc2d503ea0e02021c02d08d6004c60483130ca62b6c00583b700620e6402b804300fe13a408d80670082096417182e701da00f44ec822c80ff11ac189865315b628ec0f680778012220c059841680cf002c0168c0908d6004c189865300620edc1cc8057008619942a181e50ab22b6c274811b0082075407280ed00c62fe411682d10045010e33283b715b6010c4388253055e01dc05b80668087010c5b18b17187a075414d82e88087046c0ea807700862ccc00f407792ca010202bcc0900260c4c0168653076e0e6463040238c2216e43e182b31025004e01680491812008c4d78467005a2cac182846b148607940098057084201bc023804b00ee092412981cb024200f413782d5045a0a840a48543023a156404586110c2e1a042e8857314b20f4428081550a3d01de011846b005a004c5958c0900ae01bc02682af03be012c05589af060a002c0f2807716c6164453c831714b20bd44f78b49159e0ecc2ac80b500fe0b4439e80c280ff18442dc8629033501de6048023165600b4009846b00ae01bc02380ff074a119c0d8830500160794090803d05aa1cf420c8075016a0aac007892512622334114890080eb2b743474057981226bc2338b2b08d6015c5b18a790206035c4e04057973203ba009cc0900462cac2338305148600b400581e5156a015c0098a0504a611ac438807504de0b545cb889b057e039420883b301c6009c09d86e70ab21ba403b8083059a042203bc5590c22161c520810b02aa024c03f4057965611ac604805716c600ec023806e80af30244d7846708d601bc090804b00ed004e6048023135e119c5958013030e2d8a009cc09135e119c01680c500ae040c12081f705aa004a062c023005a30242358b2b018a002c18281e503aa009c3748297053e15041d983ad0ab218442e883cb02aa020c52040c5815626bc23383bd0d9e113406240f785520992074c4070c7501de07b8b968047008c01680498e1a1912018c2d5152207d45d64023981211ac521802d0016119c4d7802309a201241b78077006212c410a80df93c60042018caab05ce037c05687c7023a03a401840df816e060203bcaab1812088c53c8a59095a014e0a18b2e809300b4521800b004613442a78c090de22ad402482e71692038c3204049981200b41118c3d05d20a545184023981226bc233846b148600b4268854f004604dc029804915c20b5459384a514b1014e06f886f00a5008e0168a430016008c604807700920b5439e864080ef008c0168a430016134460489af08ce1904521846b01be04a439e4023981226bc233846b148600b40058ab5007e31842a783a500ee037c011887104b60b8c4378043161612942d982a1010e024605d864080ef26bc0248b97025e03da011c46b1812008c208841911362ccc1394023948611ac06f84d50256008c03b801d03ee2c2c10184a50122069c47188e711ba2384030815280ef2cbc1748077136e12b4585412b948611ac06f854f166604ac0a684ad09ca1fe410580bb069a0cb2095c2e9025326dc02b40df8a9e09bc16a8b97164e1504252842709c9031e2a883f4809311ac268846702ee141c2848ae103ee13aa016c00b0092031c06f812b005a)))) (q (q (ReplayFast.packedGroup 6 0x148c1d540818fa609d43e6407f855602e2038c00b0fa608cc3e6406f908e2ac2033c0b11482023443c4065938e2f4202ec5630fc1016623b805c80930ee448440459016134a01fc09d07a900ee2778a068073313c02c402d8c3612e443a402b860a31e2014c637080619c200fcb9f0f71004e34088608023196c1548140800300041ff8011005a004c014801f04a6125c02481ad062600ac10a85ef000600e200fc00107fe00a4016801f0091004e00083ff005a004c014803b043a06b40d083130bde00fc33b83b5019900fe59980a302920ac408b403b80020ffc016801f807619dc0528a5f0626007a01dc0a302922e4c5fc4029802600041ff802d001600a4049867680530004016802181762b4200bc3b7010e1992009c5dd000300840098011005a00a40008253035a125c1898017089600ac10a8039000617bc05e84168073292c0048491008a1342015c253049e088403884d11369005e24b8313083a0edc5258773002d0006010802900260044016800b03ca1e0c0008235104e00e412c82510056112c01d83e900ea184442785ca8077153c01f402b883a0edc01e8bf90056105c5e883131106194c040402b80561d0201cc0391526000406f4039826e13a401c8313092d00e6329846f010500a60098011001607940148253092e0c1401c882706d600ec03387c3058a204a01dc87d05520c7a01cc021005a0044009802904a6125c4d783a504de0b545cb80e717322b245f0803b08d2153c44b8115164e031c25280388077094c24b84670fca134460b84908053004c008802d0052153c01d803f8996068c37f806f10f500ee0108011001600ec00083e880770044010800106d61e0c0324029804200443c180130492002c0f2800107d20dac41380a08043004c008802d005200fc12b803b004201c61108469092a153c18980ab0ca608f41d34021807e00a423484950026095c01d8221182a0084127802d0022002c55a846703fe09bc16a8b9700e2179c44d8b5480e30b9c047403f805a00a42348013002200fc00580710f0609240f288270dde181c520857300fe01bc048407f8a8e317c425406f8a9e132c0d18bf704a22ba4195851080cb0794413800b00fd00a60098011005a00a41298257049e134401d849102fa08840ff8c2f149500a6008878300ca00a4016800b03ca1bbc062882700dd031613782d5179e06e429a8ada80cb002c016801103ca1e0c37780c501760192062c78305aa2f3c2a182128107115c1a98a468053004c0148253010500a6374800b005201c400982490022079441387830143290430388530ae6317a047c5a301c500a60098011005a2a4442f84de80270044016801308d2023c014821d092a02840d68313047a194c2a78665154602d659980a3029202cc3fe40a18a9e119c18b82f505e22e1411e88d7097500a6016801300c6125c01680130022023c050800108d21e4c01480448143004c449801300221e0c047802d08d2002c0f2830508ce00040fe882700c602840a58149007a106410180b500ce1b7c15682a90c8502d607b87388143153c59782e9014200f454c831705ea0bc459e40a1935e119c2a7811d02320f5c18b80fd0d020f1414982f10852041c25d408f805a004c2348011011e08741118495007602841898653015608f42a78047153212ec5ee832c815707ac3b840a188ce0c5c0bd82f51709023e016801300c6125c009808f01420c4c016801108d200fc2a7865313ce011429940a1805a018c0058640811f00b4009806300160044234803f00e21e0c0f288270dd201fe0338305092d01c63508131059a05ba033c6251482175429383cb16ca1f4a031c4cb11a9011613881688053153c01481fd03f625b423f804d17820fdc184403f8a9e09bc5488b970bc200a444d85c080270044016800b03ca00fc0338013043a06b4111823d008a13440ea8a17138e028c39e81490766045c168855901ca008a022c23d092205f442e8c1680270044033802d007e01c400984950a7611b41f08bd1003f02743a0401380260004189865300fe018c00f8045029607ec08e809d001202060ce8aa680ff0c4c32981d503ba067424485ef15b6105a009c0a302920474031801280e3019c01f84d10922292c04e808106c9019e008802d00ce088c58b821d00fe08f4038407f811e088a033c02d0022019c050800b03ca1e0c41386ef00dd019e16a8bcf00ce154403f40a180221e0c016800b03ca02ec050807f0dde0192050c0110f0600b400581e500ce01945da82a905b1024e52f80bd015100fe008802d007e024c10e88c704461344050873d05d2285c08881d5172e08f2050c2db05aa06ba049c03f0022002c0f280930f0600041d988270ab2184430b857301420dac2e540a1800206aa049c02d002200fc04980bb0832154400581e501421254019853b08da02f440080ab18da075403180ad05ca0472055c78300020ba460b814b033e209c03a89ff0c22185c21085730356172a050c093144600b4008803f000202ec0058467135e02b424481fd014202ac031801f02960472055c55103aa0a4c51840a185d20d940a5814312f6007c44d829703a9024e008802d074a134404980bb0a16104423a4093874a002c0f28419120a24a44a981bb001e0aac38c403f802200b401f821d04462c5c04181d5047a) (ReplayFast.packedGroup 6 0x18ac4f58959129e0cec2e485bb0ae20b4c02f893505ca23e2036c6fd0ade03ac3ee401589ea000c02280850766008c41885590c2217b42088253166606c40658201097e121c182806d01fe1cf401b88a9111a0b6c00a801b13d501b604285590c221bf404f80e6808b094c0118831010a10441d2804508ea052439e89e908b1008e05d8023010a0ecc129802f0c1e0ffc2ac86110bda094c017860f09ea01b406c81dc80db094c017860f02d61204243896308c20c141f080dd141202645e482e905360a4c3f380a48047094c05d83b3010a11f403681490e7a028c08b82d105aa039409c83ff00461562036c0bb008b00340b583b3010a2b442ac86110bda12fc006816b0dde102c5a3403f83462c041c4803b817a316a017c19d02ea075a015cc5b05f62f9a00fc19f049a076a00cc19f0f3d005e12585a7005d003e0b581750056038a001c003181d001e5f182a910ed000e001800b010a11f426681a310a202ec003807f02b205d405e80bf18b60efc19486cf003227bc056839d143a2a3c5a985a0800f000c05d847d099a068c129800f02ea001c00b8acb01be0fcc05e80190bb230740d9803e802f1334007800b017a316c054841a800f11f426680030176001c007c1a302b1001e0058003017613d41da847d099a2144129855102d605d400380bd0bb2316c19480450a02014c27a8085053a0ba40a584ad11ae087c2ce83e1060a121c2f6860116060544007400782d60ed405d847d099a21442a8800b010a02f405f85d918b602a4194806d008a27bc59a83ff0dde111c55840038006005c01b8007001611f420b825316c62b2c0ba80df01921334428885d0111005e003800b010a005c20b8677003e0aac040401f874a11f418e80a7001e24e200bc00304a6014c003841708fa1334428880f0271004e2ac8b410a8e1a12003c003000e002601b82530e7a05245b182d5151e04640ba80b30cf2044c00440078006002c042847d04a6014c39e83a5099a0b542a781a30166001c00b8aab03aa01dc461882701a620c4208836b002618442f685cb003e09f413f88dc803f1edc00f87de802f20c423e84cd0292094c0b581d1002618442f68af7108a313403b401390ce1562003c4cd0a9e1cf416a82db0292028c00389c9016a01dc4df8a6d063217645e68c0305e2004c10e899d0089001e05181468007002c042847d04a6001c00b84cd0a9e068c428815902d6000c044867708fa01f4038803b0d160aac3ec4071882a19dc238815b0a0e01c2044c1a30a9e0ba42428ba080e302c46138089011a1c5a001c1a302b2105c024854f0006068c62d8963090a0f7416e880e802f001c147800d0392074407b849910a2005c33b807080ef12b40ad4071801613d4006816b010a01f403840178016094c0d8820108fa005a02dc6c3020a0e8200bc677082e03043718451122a249c459822700b6128c125400784a611f400b80f710a202cc079808f000e05d405780790de5001e42882531666068c2a780b301ea14dc10e8077153e2174003831b02ca0f1c2e6833e815f20c407e408f8346153c0598b330016056c05b84ad029a02bc04740f3802e03dc059885101e62b442948253166603dc2a781a3016603ec428800b010a03f40ea80d9166e0f8c1828845176617d4082c547163903f6005808502d613d401d40fb82b612b429b805918b503de23e84cc802f021423e800d02d61334428801710621ba427a807180e22ac200bc00d039211f426680b310a2094c59980f50a9e002c04280f701f6098c00b40fb88fa230c006816b01f61bbc01dcab10d8600ec3d7870081f700340b587bb084a20e45c082cd080a1b8207bc54f001a05d41298b3302b6316c4b184ad153a053414a85c4816f006c05b84ac81e70edc50e86f480b301641878345042e0dda077c00b00ff01fc040407d90ee0aac21f807c80cf0ecc04286770ab218442fc85d10826019c07580e70fba05ac10e81df0fa604cc3ef8b95021a2d3420040eb84fa027a073c0850ab218442f68a8b155e0e8436082c90fbe2e543d8409f8ba217b45458481155e14bc166827f079a1bda038c00b013e2d14038409f839a10143d74003800609c40ce8836812b17b404f8a8b0e4a15bc5ac8b9515b20252071c4f5090d027e1ac8b951045026e04f809a81af035c27240c9806e03244c840df809217ba06ac56f0b5e2dfa066c44f0cbe0642064c14b0286094c56581e9009e0d0445485cf13e2165418d40c797362b72062c4070e7d01a61db8a5714ba0314079898500d23092062c3b7024a26c205cc41701520f72055c4b90fb9029635f8302814310fc09f40958dda0ff440c4029801629ca006c00d005228b4043c73705521f0a041c16d156100a610d800d80022104006800115a200a405d80948053103433e400d83ca003404382cd05962d143588ba90e120a8c155827d0da218dc1d0885101760eca006c00d010a000404a400d810e1bbc0068029178e13d4041855f0ab6206c5d4885481070a8c2c687f70176212a014c00d04a6080437780870052009c06584fb0362181c31285cb0ae617a40918083027a0282014c4fb001606c40c582ab0c6e020c09d813d05d2028416a8028812305c4558400d800200343778091010d02862f2860118be30c422d810481232e94558408780161f0a041c589117e)) (q (ReplayFast.packedGroup 6 0x1c0028003010a003400a8954801b0aac21d8682800f00140078655001e0044003800500060aac09a800d0c920aac042817107fe19dc344855d0032110406a4011800a000c007801100260014001895e8023003c0038011081a198a008c005010a0aac165817107fe19dc3448a5f0aba10cc00e400f800a000c4aa8007010a00143e182ab002a00362198688800f0014320800d07fe29c400289a1001a0ffc541830514e20014001808508fa2e640078007028a006c00f80110027103432140118556191c2fa8650801f0edc1ff804901be19dc472819d179a05740804007801a000c5cc83ff15060c145388005010a19dc1f48007003e17d441380190fbd0036002864100060034002808512aa1f0c1558015087e18da006c005000625540028b9900060edc00680130022154423f847d031e03343e180850556003c0b886710d22184423281e100ea098447e820f0346022c01280e103a9004e006800500060214009861112aa17b41db8085002e0edc042841717a2037c1828bcd0155007e04e855117320edc3268a33069e1d8a00dc01b055610f43a5401b887a192a006c0050006001c4aa8085002a1f0a003c3c9055610f433f4005801613d4002800d000e03141548172800f001400d800d000e007a006c4f501762b44006401d81160352006c0050036003400e801f80060214177801e803b028415486bc801b000c002830b076e000c05d800500360214177801f006a184400b8bd2800b13d400680050bb9003605d80050036000c042800d10a20bbc1d9801d004e290200ec87700561bf40b880c6801b001400d8003010a034401740058042000c05d801b010a00341778529003a1f5400287d6803b000c00d800d010a0bbc294802d10a2007400a855d00ad00b600d8003001a14a417780bb010a208c016858d0f1d00b600d8529010a0052006c47d0176021417780390faa1b1421f858d005a2ac4477816b001900e6042847d05de00e4358878f087e1634558855f0ab605ac3b7879d001b01a40064039876e021400b8611002a00d62ac8547087e1c0200fc06f0105006e05d800300360214011801e805f0fa4558802d002a0a043c7878b00ba1e5a016c7d50f6a157c2c6402b88761e2a011c43b1069006e00189c7010a006c00fcad10f8600543bd401d8f2a00543eb401b8ace006c219883c8037271c56881490146045c5fc808508fa2e64536860914e203b4182836d148e1b2422b83eb007a01341ce8c1d02ce2f041d98bc50059006627e8306802f17b42648bb715e9005627e82cb012100461da8a5d013603b4326400f8bda132457a808b060a2bec52f40058aba1632001c00b002a003c00a8003000a19044608a17007e022416e82db10a2153c10f8c4b0fe5001600a8005001f094c3204005802a19040028223002a000c4474005802a1904129800f01fe00540018201010a11f40d88175000a0d6c01b80110192264428580170e3e316c20c83bf0b4215440968b52802f19dc209892912b623441158055002d0046565817501be258c20b855100220ba454782d505b602744e9805903fd00460ba82e51416007c01d841b00b2043c5734005801e0214001801501de05d400880050036007417482d500460ec41b3809700310076029814b110215440428011000a05d44b1804f064a00741f783a503e20a5c0b089930a160e7a00ec96307b607c414b82f68037021400a800f01de004400280530185006601c810310b900460ba8c5b0bde027400d400f802a00441298015002205d423e800f003200ac00e8b2f05d20b5416d802f0a26013c01a8a9710ba165462d83c109c62afa017c03b08320c9419e83bf0aa22b3c1c7829505ee0dc200ec175003a00d4039837906ea02f4340401d93320074508402b802a01f427a80668033003c00a8003002205d40b580850032024c1ff80750c2217b401582e905aa008c01a8a9710ba016432683c108c2138c4998482805702f44d1841b18b500660078003002a00440ba81b1040202144b180b9000a006459782e905aa00ac0238051152e025c364833510ba103c37180f911f625744a2892d11ea0e1c115811f0b4900ae00a800300472dc40f8401982ea258c1ad8201010a00744cc8a11006a01ac33b841707ba234445a80cf0b01003e00a800f002305ac042847d133e006406383ff0022297c07440198c7e0ab41548660801f005404280ef002a13d404280190aa2003c2f8861700ea0ffc049400f82d612040078461170500660ba8963002a000c27a816b010a0ecc00c8b2f0cee01d430886190c2617b42f4800f015201ec02086e30742025200dc3ff001e25a403a4019803a266428983a50cee105c23a4015810e000c042828f0362094c599802f002a153c0d1885111aa2304021816b00360b6c00c80bb09320804418841100ee24a448b81ff044e247c0cc81970b2e0e8457b85a90a8e17cc125805f10ae17a403088a08033094c00180151182068c00d88d502d6153c0598851005e2ccc0428383017601dc0118ad100b600645a380790a51008e051802b00c9006602d86ef168d005605d8003008a008c1ad8085076620c42ac86170bee18442f68613082222241298929166606c4100828f09ea00540b582550032075c10e8a81009e064c0ef837b00da12e42fd849f01b60bb4280850508ea) (q (ReplayFast.packedGroup 4 0x2ec0ac4005947606740cf8009000a07fc525826f11361782006c00301760032004c46b04122d7a001c83b002200540c18001001e008c0088003002a003c41880850a8e156430885d1002620d41d783cb060a0022009cb5f060a2bc441a40098306125423685350a7a00cc51d8009009600c45d685e0801f000c0088015030614840004005947630bc0ff4003802200340028011001a000c003c037169d000e0088003001a00160c180008007003c33b80110826094c1008003030628ec60a853702b2057c0cf8007078a1c74002804b03fe12bc17480f1029d001e05886e308a20234474400588d60012001c6770162104c0d88003051e18d400388e30932068c04488df05ba089c0cc85970b52092c02f805115dd003e0068417001d0036001800c8023021c00887c3055602ec33e4011802a0214013801107662b443e1877b0ab213e41658611092629045d38835086610f4009882e802b000c420400d801a1f6a009c00f062a105c019896318f22f445e48c1b096a0cdc1a2834309961c145bb87028023153c265846917ee068c4fd839b002209440c88511017e21ec5134011834611a42a784cb0eb227ec4198062801f012463181790c090036155868c800f191420c8195099a23aa002ca57068e035a001c00b09ea001c00286450f86) (ReplayFast.packedGroup 0 0x14800b010e004400681830002001c0088003001a060c0008183000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19906 : (runProg 6 (evenMask 217) (s19906,get4 s19906 0) p19906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h63 h64 h66 h75 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u48 := (R (R (R (R (R Z5692 u36 36) u63 63) u100 100) u112 112) u127 127)
  have u56 := (R (R (R (R (R Z5706 u36 36) u63 63) u100 100) u120 120) u127 127)
  have u60 := (R (R (R (R (R Z5707 u36 36) u63 63) u100 100) u124 124) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s19906 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5480 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1076,(R u48 Z2243 48),Z3827⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z6655,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R u28 Z1302 28),(R Z2582 u58 58),Z4862⟩,⟨⟨Z653,Z7557,Z653,Z653⟩,(R u65 Z1704 65),Z2825,(R (R Z5028 u63 63) u127 127)⟩,⟨Z901,(R u7 Z1990 7),Z3375,Z5262⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z5558 u63 63) u127 127),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R (R Z1127 u94 94) u118 118),Z2320,Z3874⟩,⟨⟨Z478,Z6816,Z478,Z478⟩,(R Z1389 u92 92),Z2640,Z4921⟩,⟨⟨(R u7 Z713 7),Z7687,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1788 u3 3) u36 36),(R (R u56 Z2904 56) u64 64),(R (R Z5087 u63 63) u127 127)⟩,⟨Z950,Z2030,Z3531,(R (R Z5315 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z5697 u36 36) u63 63) u100 100) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1171 71),(R u62 Z2365 62),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z6933,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,(R (R Z1497 u94 94) u125 125),(R u60 Z2668 60),Z4947⟩,⟨⟨Z785,Z7825,Z785,Z785⟩,Z1900,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5164 u63 63) u127 127)⟩,⟨(R u28 Z988 28),(R u121 Z2125 121),Z3642,(R (R Z5359 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5795 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1242 57),Z2507,Z4794⟩,⟨⟨Z590,Z7114,Z590,Z590⟩,(R u96 Z1640 96),Z2761,(R (R Z4993 u36 36) u100 100)⟩,⟨(R u65 Z851 65),Z1937,(R u62 Z3181 62),(R (R Z5221 u63 63) u127 127)⟩,⟨Z1032,(R (R Z2187 u110 110) u122 122),Z3753,(R (R Z5419 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5505 u63 63) u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1082,(R u48 Z2255 48),Z3835⟩,⟨⟨(R u65 Z431 65),Z6695,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2589,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z664,Z7576,Z664,Z664⟩,Z1729,Z2864,(R (R Z5053 u63 63) u127 127)⟩,⟨(R Z911 u66 66),(R u7 Z1997 7),Z3454,Z5273⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5653 u36 36) u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u7 Z1137 7),(R (R Z2342 u110 110) u125 125),Z3878⟩,⟨⟨(R Z487 u66 66),Z6837,(R Z487 u66 66),(R Z487 u66 66)⟩,(R u60 (R u28 Z1409 28) 60),Z2648,Z4927⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z7728,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,Z1805,(R u57 Z2941 57),Z5092⟩,⟨(R Z966 u67 67),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3547,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5713,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u48 Z2402 48),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z6988,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,(R u62 Z1510 62),(R u60 (R u56 Z2684 56) 60),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u96 Z796 96),Z7833,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1908,(R u60 (R u57 Z3022 57) 60),(R (R Z5196 u36 36) u100 100)⟩,⟨Z1000,Z2136,Z3668,Z5365⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5810 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1268 121),(R u121 Z2535 121),Z4803⟩,⟨⟨Z629,Z7167,Z629,Z629⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z2769 u118 118) u125 125),Z5002⟩,⟨Z859,Z1950,(R u62 Z3192 62),Z5229⟩,⟨Z1053,Z2217,Z3762,(R (R Z5445 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5526 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1102,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3859⟩,⟨⟨Z456,Z6727,Z456,Z456⟩,(R u28 Z1346 28),(R (R Z2608 u118 118) u122 122),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z680,Z7621,Z680,Z680⟩,Z1744,(R (R Z2875 u120 120) u127 127),Z5063⟩,⟨(R Z916 u66 66),(R u71 Z2013 71),Z3489,Z5287⟩⟩,⟨⟨⟨Z287,(R (R Z5663 u36 36) u100 100),Z287,Z287⟩,(R u7 Z1148 7),(R Z2347 u125 125),Z4735⟩,⟨⟨(R Z492 u66 66),Z6874,(R Z492 u66 66),(R Z492 u66 66)⟩,Z1469,Z2660,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),Z7787,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z2946 57),(R (R Z5128 u36 36) u100 100)⟩,⟨Z970,(R u57 Z2089 57),Z3568,Z5335⟩⟩,⟨⟨⟨Z334,Z5739,Z334,Z334⟩,(R u96 Z1213 96),(R (R Z2448 u112 112) u127 127),Z4780⟩,⟨⟨(R u75 Z573 75),Z7032,(R u75 Z573 75),(R u75 Z573 75)⟩,Z1553,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7843,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1919 u69 69),(R u121 Z3060 121),Z5204⟩,⟨Z1012,(R Z2162 u58 58),Z3708,Z5376⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5834 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),(R u121 Z2544 121),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z641,Z7392,Z641,Z641⟩,(R u65 Z1689 65),(R u62 Z2780 62),Z5012⟩,⟨Z882,(R (R Z1971 u110 110) u118 118),Z3326,(R (R Z5248 u36 36) u100 100)⟩,⟨Z1060,Z2223,Z3780,Z5454⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z5537,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1114,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3863⟩,⟨⟨Z470,Z6806,Z470,Z470⟩,(R u75 Z1384 75),Z2613,Z4912⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7632,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z1761 u66 66) u100 100),(R u56 Z2888 56),(R (R Z5076 u36 36) u100 100)⟩,⟨(R Z942 u3 3),(R u71 Z2021 71),Z3503,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5676 u36 36) u100 100),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u71 Z1163 71),(R u62 Z2358 62),(R (R Z4756 u36 36) u100 100)⟩,⟨⟨(R u75 Z526 75),Z6888,(R u75 Z526 75),(R u75 Z526 75)⟩,Z1487,Z2664,Z4942⟩,⟨⟨(R u71 Z751 71),Z7808,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1879,(R u121 Z2957 121),Z5138⟩,⟨(R u28 Z979 28),(R u121 Z2117 121),Z3591,(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5767 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1225 96),(R u48 Z2463 48),Z4789⟩,⟨⟨(R u75 Z581 75),Z7069,(R u75 Z581 75),(R u75 Z581 75)⟩,(R u96 Z1582 96),Z2740,Z4974⟩,⟨⟨(R u65 Z843 65),Z7849,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1923 u69 69),(R (R u60 (R Z3092 u58 58) 60) u64 64),Z5212⟩,⟨(R Z1020 u92 92),Z2177,Z3733,Z5404⟩⟩,⟨⟨⟨(R u75 (R u65 Z415 65) 75),Z6155,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,Z1282,(R u121 Z2551 121),(R (R Z4841 u36 36) u100 100)⟩,⟨⟨(R Z649 u69 69),Z7484,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1698 65),(R u62 (R u56 Z2787 56) 62),Z5017⟩,⟨Z894,(R (R Z1976 u110 110) u118 118),Z3352,(R (R Z5254 u36 36) u100 100)⟩,⟨(R Z1072 u69 69),(R u75 Z2233 75),Z3803,Z5465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5487 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,(R u60 Z2245 60),Z3829⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z6675,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,(R Z1313 u58 58),(R Z2584 u58 58),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z654,Z7561,Z654,Z654⟩,Z1706,(R u56 Z2826 56),Z5031⟩,⟨Z903,(R u7 Z1992 7),Z3382,Z5264⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z5565 u63 63) u127 127),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R (R Z1128 u94 94) u118 118),Z2334,Z3875⟩,⟨⟨Z479,Z6817,Z479,Z479⟩,(R u60 (R u28 Z1398 28) 60),Z2644,Z4922⟩,⟨⟨(R u7 Z714 7),Z7716,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1791 u3 3),(R u57 Z2938 57),Z5088⟩,⟨Z952,(R u56 (R u48 Z2044 48) 56),Z3534,Z5317⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u62 Z2367 62),Z4768⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z6942,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,(R (R Z1498 u94 94) u125 125),(R u60 (R u56 Z2671 56) 60),Z4948⟩,⟨⟨(R u96 Z787 96),Z7828,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1902,Z3018,Z5178⟩,⟨(R u28 Z990 28),(R u121 Z2126 121),Z3644,(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5803,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1250 57),(R u57 Z2509 57),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R Z598 u92 92),Z7124,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u128 (R u96 Z1641 96) 128),Z2764,(R (R Z4994 u36 36) u100 100)⟩,⟨(R u65 Z853 65),Z1945,(R u62 Z3182 62),(R (R Z5223 u36 36) u100 100)⟩,⟨Z1038,(R (R Z2188 u110 110) u122 122),Z3756,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5521 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1087,(R u60 Z2258 60),Z3837⟩,⟨⟨Z440,Z6713,Z440,Z440⟩,(R (R Z1339 u94 94) u122 122),Z2590,Z4890⟩,⟨⟨Z675,Z7584,Z675,Z675⟩,Z1732,(R (R Z2872 u120 120) u127 127),Z5057⟩,⟨(R Z913 u66 66),(R u71 Z2007 71),Z3458,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5655 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),(R (R Z2344 u110 110) u125 125),Z3879⟩,⟨⟨(R Z488 u66 66),Z6859,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u60 (R u28 Z1410 28) 60),Z2652,Z4931⟩,⟨⟨(R u71 Z739 71),Z7729,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1808,(R u57 Z2942 57),(R (R Z5101 u63 63) u127 127)⟩,⟨(R Z967 u67 67),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3550,(R (R Z5328 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5724 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1203 u32 32),(R Z2427 u63 63),Z4773⟩,⟨⟨Z546,Z7023,Z546,Z546⟩,(R u62 Z1518 62),Z2696,Z4955⟩,⟨⟨(R u96 Z798 96),Z7835,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1909,(R u57 Z3034 57),Z5197⟩,⟨Z1003,(R Z2157 u58 58),Z3672,Z5369⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5813 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1270 121),(R u121 Z2538 121),Z4809⟩,⟨⟨Z631,Z7168,Z631,Z631⟩,Z1659,(R (R Z2770 u118 118) u125 125),Z5006⟩,⟨Z864,Z1954,(R u62 Z3193 62),Z5230⟩,⟨Z1054,Z2220,Z3763,(R (R Z5449 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1103,(R (R Z2291 u112 112) u124 124),Z3860⟩,⟨⟨Z459,Z6732,Z459,Z459⟩,Z1378,(R Z2610 u122 122),(R (R Z4909 u36 36) u100 100)⟩,⟨⟨Z683,Z7625,Z683,Z683⟩,Z1746,(R (R Z2876 u120 120) u127 127),Z5064⟩,⟨Z917,(R u71 Z2016 71),Z3498,Z5288⟩⟩,⟨⟨⟨Z288,(R (R Z5664 u36 36) u100 100),Z288,Z288⟩,(R u7 Z1149 7),(R u62 (R u48 Z2351 48) 62),Z4741⟩,⟨⟨(R u75 Z522 75),Z6878,(R u75 Z522 75),(R u75 Z522 75)⟩,Z1470,Z2661,Z4938⟩,⟨⟨(R u71 Z746 71),Z7791,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1816 u67 67) u100 100),(R (R u57 Z2948 57) u58 58),(R (R Z5132 u36 36) u100 100)⟩,⟨(R u28 Z972 28),(R u57 Z2095 57),Z3570,Z5336⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5746 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1219 96),(R (R Z2450 u112 112) u127 127),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u75 Z574 75),Z7036,(R u75 Z574 75),(R u75 Z574 75)⟩,(R (R Z1578 u32 32) u63 63),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨(R u1 Z817 1),Z7844,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1920 u69 69),(R (R Z3069 u124 124) u127 127),(R (R Z5207 u63 63) u127 127)⟩,⟨Z1015,Z2164,Z3710,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z5859 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1277 121),(R u121 Z2547 121),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z644,Z7393,Z644,Z644⟩,(R u65 Z1692 65),(R u62 Z2781 62),Z5013⟩,⟨Z888,(R Z1973 u118 118),Z3335,(R (R Z5249 u36 36) u100 100)⟩,⟨Z1064,(R u75 Z2224 75),Z3782,Z5456⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z5541 u63 63) u127 127),Z184,Z184⟩,(R Z1123 u94 94),Z2295,Z3866⟩,⟨⟨Z472,Z6807,Z472,Z472⟩,Z1385,Z2632,Z4913⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7638,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1762 u66 66) u100 100),(R u56 Z2897 56),Z5077⟩,⟨Z944,(R u71 Z2022 71),Z3505,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1165 71),(R u62 (R u48 Z2360 48) 62),Z4758⟩,⟨⟨(R u75 Z529 75),Z6897,(R u75 Z529 75),(R u75 Z529 75)⟩,Z1490,Z2665,Z4943⟩,⟨⟨Z758,Z7812,Z758,Z758⟩,(R Z1894 u5 5),(R u121 Z2961 121),Z5139⟩,⟨(R u28 Z981 28),(R u121 Z2119 121),Z3611,(R (R Z5354 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5778 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1231 u120 120),(R (R u48 Z2475 48) u64 64),Z4790⟩,⟨⟨Z583,Z7078,Z583,Z583⟩,(R u96 Z1584 96),Z2741,Z4975⟩,⟨⟨(R u65 Z845 65),Z7851,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1924,(R u62 (R u57 Z3129 57) 62),Z5213⟩,⟨(R Z1021 u92 92),(R (R Z2183 u110 110) u122 122),Z3735,(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6583,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1288,Z2556,(R (R Z4843 u36 36) u100 100)⟩,⟨⟨(R Z650 u69 69),Z7486,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1700 65),(R u62 Z2789 62),(R (R Z5020 u63 63) u127 127)⟩,⟨Z895,Z1977,Z3353,(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R Z1073 u69 69),(R u75 Z2234 75),Z3805,(R (R Z5472 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5498 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,(R u60 (R u48 Z2248 48) 60),Z3830⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z6679,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,Z1322,(R Z2585 u58 58),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z657,Z7562,Z657,Z657⟩,Z1712,(R u56 Z2832 56),Z5032⟩,⟨Z905,(R u7 Z1993 7),Z3417,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5573,Z247,Z247⟩,(R u7 Z1132 7),Z2336,Z3876⟩,⟨⟨Z482,Z6827,Z482,Z482⟩,(R u60 (R u28 Z1403 28) 60),Z2646,Z4923⟩,⟨⟨(R u7 Z725 7),Z7723,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1802,(R u57 Z2939 57),(R (R Z5090 u36 36) u100 100)⟩,⟨Z958,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3545,Z5318⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u62 Z2368 62),Z4769⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z6955,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,(R u62 Z1507 62),(R u60 (R u56 Z2677 56) 60),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u96 Z790 96),Z7830,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1903,(R u60 (R u57 Z3020 57) 60),Z5193⟩,⟨Z997,(R u121 Z2128 121),Z3645,Z5363⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5806 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1251 57),(R u57 Z2512 57),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z599,Z7158,Z599,Z599⟩,(R u128 (R u96 Z1642 96) 128),(R (R Z2766 u118 118) u125 125),(R (R Z4997 u36 36) u100 100)⟩,⟨(R u65 Z854 65),Z1948,(R u62 Z3183 62),Z5224⟩,⟨(R Z1044 u5 5),Z2189,Z3759,(R (R Z5443 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5522 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1088,(R u60 (R u48 Z2261 48) 60),Z3854⟩,⟨⟨Z452,Z6715,Z452,Z452⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2602,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z677,Z7586,Z677,Z677⟩,(R Z1735 u36 36),(R (R Z2873 u120 120) u127 127),Z5059⟩,⟨(R Z914 u66 66),(R u71 Z2010 71),Z3469,Z5279⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5658 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1141 7),(R (R Z2345 u110 110) u125 125),Z3881⟩,⟨⟨(R Z490 u66 66),Z6865,(R Z490 u66 66),(R Z490 u66 66)⟩,(R u60 (R u28 Z1414 28) 60),Z2656,Z4932⟩,⟨⟨(R u71 Z740 71),Z7730,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1813 u67 67) u100 100),(R u57 Z2943 57),(R (R Z5103 u36 36) u100 100)⟩,⟨(R Z968 u67 67),Z2083,Z3564,Z5329⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5727,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,Z2438,Z4774⟩,⟨⟨(R u28 Z560 28),Z7027,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u62 Z1519 62),(R (R (R Z2713 u100 100) u120 120) u124 124),Z4957⟩,⟨⟨(R u96 Z801 96),Z7837,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1911,(R u121 Z3058 121),Z5198⟩,⟨Z1008,(R Z2159 u58 58),Z3675,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5827 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),(R u121 Z2541 121),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z632,Z7294,Z632,Z632⟩,(R u1 Z1663 1),(R u62 (R u56 Z2774 56) 62),Z5007⟩,⟨Z877,Z1957,(R (R u62 (R Z3194 u58 58) 62) u64 64),Z5231⟩,⟨Z1056,Z2221,Z3776,(R (R Z5450 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5532,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1105,(R (R Z2292 u100 100) u124 124),Z3861⟩,⟨⟨Z461,Z6733,Z461,Z461⟩,(R u75 Z1379 75),(R (R Z2611 u118 118) u122 122),Z4910⟩,⟨⟨Z689,Z7627,Z689,Z689⟩,Z1755,(R u56 Z2884 56),(R (R Z5072 u63 63) u127 127)⟩,⟨(R Z938 u3 3),(R u71 Z2018 71),Z3500,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),Z289,Z289⟩,(R u71 Z1158 71),(R u62 Z2354 62),Z4745⟩,⟨⟨(R u75 Z523 75),Z6879,(R u75 Z523 75),(R u75 Z523 75)⟩,Z1484,Z2662,(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z7792,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R Z1817 u67 67),(R u121 Z2955 121),(R (R Z5133 u36 36) u100 100)⟩,⟨(R u28 Z975 28),(R u121 Z2112 121),Z3585,(R (R Z5339 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5749 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1220,(R (R Z2451 u112 112) u127 127),(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u75 Z577 75),Z7055,(R u75 Z577 75),(R u75 Z577 75)⟩,(R u96 Z1580 96),Z2719,Z4969⟩,⟨⟨(R u1 Z823 1),Z7845,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1921 u69 69),(R u60 (R u28 Z3080 28) 60),Z5208⟩,⟨(R Z1017 u92 92),Z2166,Z3713,(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5865 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),(R u121 Z2548 121),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z646 u69 69),Z7395,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1694 65),(R u62 (R u56 Z2783 56) 62),Z5015⟩,⟨Z891,(R (R Z1974 u110 110) u118 118),Z3337,(R (R Z5250 u36 36) u100 100)⟩,⟨Z1067,(R u75 Z2228 75),Z3783,Z5460⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5547,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z1124 u94 94) u118 118),Z2316,Z3868⟩,⟨⟨Z473,Z6812,Z473,Z473⟩,(R u75 Z1386 75),Z2635,Z4915⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7639,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1764 u66 66) u100 100),(R (R u56 Z2899 56) u64 64),Z5078⟩,⟨Z945,(R u71 Z2023 71),Z3517,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1167 71),(R u62 (R u48 Z2362 48) 62),Z4759⟩,⟨⟨(R u75 Z535 75),Z6919,(R u75 Z535 75),(R u75 Z535 75)⟩,(R (R Z1495 u94 94) u125 125),Z2666,Z4944⟩,⟨⟨(R u48 Z762 48),Z7813,(R u48 Z762 48),(R u48 Z762 48)⟩,Z1898,(R u121 Z2962 121),Z5144⟩,⟨(R u28 Z984 28),(R u121 Z2121 121),Z3620,(R (R Z5355 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5782 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1235,(R (R u48 Z2477 48) u64 64),Z4791⟩,⟨⟨Z585,Z7091,Z585,Z585⟩,(R u96 Z1585 96),Z2744,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z7852,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1925,(R u62 (R u57 Z3130 57) 62),Z5214⟩,⟨(R Z1022 u92 92),(R (R Z2185 u110 110) u122 122),Z3737,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6611,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u28 Z1299 28),Z2560,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨(R Z651 u69 69),Z7508,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1701 65),(R u62 Z2790 62),Z5023⟩,⟨Z897,(R u7 Z1984 7),Z3355,Z5258⟩,⟨(R Z1074 u69 69),Z2236,Z3806,Z5473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5502 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1081,(R u60 (R u48 Z2254 48) 60),Z3833⟩,⟨⟨(R u65 Z430 65),Z6683,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2586 u58 58),Z4879⟩,⟨⟨Z663,Z7563,Z663,Z663⟩,Z1720,Z2863,(R (R Z5035 u63 63) u127 127)⟩,⟨Z908,(R u7 Z1996 7),Z3452,Z5271⟩⟩,⟨⟨⟨Z267,(R (R Z5583 u63 63) u127 127),Z267,Z267⟩,(R u7 Z1135 7),Z2339,Z3877⟩,⟨⟨Z485,Z6835,Z485,Z485⟩,(R u60 (R u28 Z1404 28) 60),Z2647,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),Z7727,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1803,(R u57 Z2940 57),Z5091⟩,⟨(R Z964 u67 67),(R (R Z2079 u100 100) u120 120),Z3546,Z5319⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5709,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2401,Z4770⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z6978,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,(R u62 Z1509 62),(R u60 Z2681 60),Z4952⟩,⟨⟨Z795,Z7832,Z795,Z795⟩,Z1905,(R u60 (R u57 Z3021 57) 60),Z5194⟩,⟨Z999,Z2131,Z3649,Z5364⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5807,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1265 121),(R u57 Z2518 57),Z4802⟩,⟨⟨Z628,Z7163,Z628,Z628⟩,(R u128 (R u96 Z1652 96) 128),(R (R Z2767 u118 118) u125 125),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u65 Z856 65),Z1949,(R u62 Z3191 62),Z5225⟩,⟨(R Z1046 u5 5),(R Z2212 u11 11),Z3760,(R (R Z5444 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5524 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1101,Z2272,Z3858⟩,⟨⟨Z453,Z6716,Z453,Z453⟩,Z1341,(R (R Z2607 u118 118) u122 122),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z679,Z7610,Z679,Z679⟩,Z1743,(R Z2874 u120 120),(R (R Z5061 u36 36) u100 100)⟩,⟨(R Z915 u66 66),(R u71 Z2012 71),Z3471,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1146 7),(R (R Z2346 u110 110) u125 125),Z4734⟩,⟨⟨(R Z491 u66 66),Z6872,(R Z491 u66 66),(R Z491 u66 66)⟩,(R (R u28 Z1415 28) u32 32),Z2657,Z4933⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z7732,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2945 57),(R (R Z5127 u36 36) u100 100)⟩,⟨(R Z969 u67 67),(R u57 Z2086 57),Z3566,Z5331⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5731 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u96 Z1210 96),Z2440,Z4775⟩,⟨⟨(R u28 Z563 28),Z7031,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u62 Z1520 62),(R (R Z2715 u100 100) u120 120),Z4960⟩,⟨⟨(R Z806 u112 112),Z7838,(R Z806 u112 112),(R Z806 u112 112)⟩,Z1914,(R u121 Z3059 121),Z5203⟩,⟨Z1009,(R Z2160 u58 58),Z3677,Z5373⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z5831 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),(R u121 Z2542 121),Z4822⟩,⟨⟨Z635,Z7303,Z635,Z635⟩,(R u1 Z1672 1),(R u62 Z2777 62),(R (R Z5011 u63 63) u127 127)⟩,⟨Z879,Z1963,Z3323,(R (R Z5234 u63 63) u127 127)⟩,⟨Z1058,(R u75 Z2222 75),Z3778,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5534,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z1108,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3862⟩,⟨⟨Z469,Z6764,Z469,Z469⟩,(R u75 Z1381 75),(R (R Z2612 u118 118) u122 122),Z4911⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7628,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1760 u66 66) u100 100),(R u56 Z2885 56),Z5074⟩,⟨(R Z940 u3 3),(R u71 Z2019 71),Z3501,Z5299⟩⟩,⟨⟨⟨Z293,(R (R Z5672 u36 36) u100 100),Z293,Z293⟩,(R u71 Z1161 71),(R u62 Z2356 62),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u75 Z525 75),Z6883,(R u75 Z525 75),(R u75 Z525 75)⟩,Z1485,Z2663,Z4941⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z7806,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,Z1871,(R u121 Z2956 121),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127)⟩,⟨(R u28 Z978 28),(R u121 Z2115 121),Z3589,(R (R Z5352 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5760 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 Z1222 96),(R (R Z2452 u112 112) u127 127),Z4788⟩,⟨⟨(R u75 Z579 75),Z7064,(R u75 Z579 75),(R u75 Z579 75)⟩,(R u96 Z1581 96),Z2735,Z4973⟩,⟨⟨(R u65 Z840 65),Z7848,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1922 u69 69),(R u60 (R u28 Z3091 28) 60),Z5211⟩,⟨(R Z1018 u92 92),Z2171,Z3719,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨Z386,Z6083,Z386,Z386⟩,(R u121 Z1280 121),(R u121 Z2550 121),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R Z647 u69 69),Z7483,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1695 65),(R u62 (R u56 Z2786 56) 62),Z5016⟩,⟨Z892,(R (R Z1975 u110 110) u118 118),Z3351,(R (R Z5252 u36 36) u100 100)⟩,⟨(R Z1070 u69 69),(R u75 Z2230 75),Z3789,(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5553,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R (R Z1126 u94 94) u118 118),Z2318,Z3873⟩,⟨⟨Z476,Z6814,Z476,Z476⟩,(R u75 Z1387 75),Z2637,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),Z7683,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1787 u3 3) u36 36),(R (R u56 Z2900 56) u64 64),Z5083⟩,⟨Z948,Z2024,Z3519,Z5313⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5693 u36 36) u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1169 71),(R u62 (R u48 Z2364 48) 62),Z4763⟩,⟨⟨(R u75 Z538 75),Z6928,(R u75 Z538 75),(R u75 Z538 75)⟩,(R (R Z1496 u94 94) u125 125),(R u56 Z2667 56),Z4946⟩,⟨⟨(R Z779 u32 32),Z7817,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1899,(R u121 Z2963 121),(R (R Z5156 u63 63) u127 127)⟩,⟨(R u28 Z987 28),(R u121 Z2123 121),Z3632,(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5785 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1239 57),(R (R u48 Z2480 48) u64 64),Z4793⟩,⟨⟨Z587,Z7103,Z587,Z587⟩,(R Z1605 u127 127),Z2758,(R (R Z4991 u36 36) u100 100)⟩,⟨(R u65 Z849 65),Z1928,(R u62 (R u57 Z3131 57) 62),Z5218⟩,⟨Z1023,(R Z2186 u122 122),Z3739,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6635,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1300 28),(R Z2581 u58 58),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z652,Z7518,Z652,Z652⟩,(R u65 Z1703 65),(R u62 Z2792 62),Z5025⟩,⟨Z899,(R u7 Z1987 7),Z3373,Z5260⟩,⟨(R Z1075 u69 69),Z2242,Z3823,Z5476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19906 ok19906)
