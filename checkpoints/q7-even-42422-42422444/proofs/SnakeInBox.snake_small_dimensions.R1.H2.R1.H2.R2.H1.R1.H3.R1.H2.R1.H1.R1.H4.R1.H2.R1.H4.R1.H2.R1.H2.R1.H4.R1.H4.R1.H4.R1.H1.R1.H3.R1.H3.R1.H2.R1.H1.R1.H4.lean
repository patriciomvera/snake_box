import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s42065 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 891794095449096212) (lf 90117)) (node (lf 999903581552459926) (lf 963872580610506763) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548475) (lf 8486457131592242069548) (lf 1548475) (lf 1548475)) (node (lf 121510733439131) (lf 1103489669972656136) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 13490004101) (lf 3326257) (lf 891797393983979546) (lf 13490004101)) (node (lf 22542605918217) (lf 1080983764853276683) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 8855464075059188760628) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 630578721601978376) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3440987) (lf 7010591501604692099110) (lf 11879456909)) (node (lf 7449485359) (lf 7527172387765978988572) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 9150593969139103825978) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960171) (lf 828737103596027912) (lf 16040960171) (lf 16040960171))) (node (node (lf 12416376969) (lf 85770362912779) (lf 122052770775120) (lf 12416376969)) (node (lf 34638441930791) (lf 1080973869248479272) (lf 34638441930791) (lf 34638441930791)) (node (lf 186922681647172) (lf 8486529211176512684116) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597573) (lf 3178773) (lf 792716004769005590) (lf 1597573)) (node (lf 15235063971) (lf 1008916274136809483) (lf 15235063971) (lf 15235063971)) (node (lf 12819325111) (lf 9150620983040286703660) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 134700510019610) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3440955) (lf 107757508788256) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 123153758814219) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217821732469624815622) (lf 9150485880549023481910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 675614716265152520) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 3457383) (lf 91266445082662) (lf 12013756563)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097464460) (lf 8486457146985404858440) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177957) (lf 909801898499457032) (lf 16175177957) (lf 16175177957))) (node (node (lf 102815008792731) (lf 131948911853579) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 1117010363385823272) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672278) (lf 8486511197877514797142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523800679) (lf 7453340366678639755276) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 855768595756744730) (lf 1409392645)) (node (lf 99517413499013) (lf 1026932874287022156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 8855274923874838855732) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 134701315129382) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 647185) (lf 3293511) (lf 6494019616045590200356) (lf 647185)) (node (lf 26941055131685) (lf 1117024658312331376) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 8412697182392592056374) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 999873890375434248) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537312389) (lf 3449251) (lf 7305793459875714990136) (lf 10537312389)) (node (lf 3691421747) (lf 1008900880973791272) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 8855464086054305038408) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 666609716033650700) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944730714125) (lf 94567329153068) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119913) (lf 1117019159478976552) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 8486529214475047567450) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130745) (lf 6051225691885624573972) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1105927) (lf 3408169) (lf 8191102050933888303130) (lf 1105927)) (node (lf 56628540203047) (lf 116557293273172) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734143692867) (lf 8265105214304626065460) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843297) (lf 134703731048522) (lf 1843297) (lf 1843297))) (node (node (lf 1433759) (lf 3244369) (lf 855774096133701668) (lf 1433759)) (node (lf 97318390243469) (lf 85770363011100) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514207752328) (lf 1080963974583681078) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454243881) (lf 747672310303211528) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10256777044238822162438) (lf 85771235426332) (lf 104460584615998) (lf 10256777044238822162438)) (node (lf 1387139475112869924) (lf 963870381587218472) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 693631313797922828) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214846491) (lf 98964502642699) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 9150404810258172526636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040021) (lf 1117015861346893920) (lf 2040021) (lf 2040021)) (node (lf 1040481) (lf 81369229426708) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 81370840432660) (lf 548871)) (node (lf 10625756950164884652048) (lf 1116994971229945914) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1548469) (lf 8265105209906579554348) (lf 1548469) (lf 1548469)) (node (lf 122610245001371) (lf 1103463281961631756) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 106507) (lf 3473717) (lf 765702099425329184) (lf 106507)) (node (lf 57727649128487) (lf 119855223881739) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 9150620987438333214772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3244383) (lf 828753596270444582) (lf 1543675923)) (node (lf 4228243495) (lf 8486403079600620503068) (lf 4228243495) (lf 4228243495)) (node (lf 1495237412451287052) (lf 9150611983537613340730) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040878251) (lf 7305766411889671651336) (lf 16040878251) (lf 16040878251))) (node (node (lf 1220745) (lf 100059182333963) (lf 1220745) (lf 1220745)) (node (lf 30239992635415) (lf 1008918473160097832) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 9150621005030519259220) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 747674510937079820) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 3162391) (lf 7305793441184017317910) (lf 1204363)) (node (lf 12013887651) (lf 1080973869248479243) (lf 12013887651) (lf 12013887651)) (node (lf 12819292319) (lf 1116987274044571692) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1103473179177041956) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479126669) (lf 3162431) (lf 108858631045152) (lf 112710479126669)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 918834387998048310) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 7010456377123196321800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 29139004465171) (lf 3244399) (lf 828755796904312874) (lf 29139004465171)) (node (lf 91882494582086001678942224) (lf 8486529180390187106332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073885339) (lf 9060728872) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322647) (lf 1117012562409111592) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134471) (lf 9150611998930776129622) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 882782499758440460) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3211553) (lf 6125057707475405668378) (lf 4630683653)) (node (lf 810742502000967812) (lf 1117004866834595916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6644342851) (lf 7822320306140008218676) (lf 6644342851) (lf 6644342851)) (node (lf 123710025195727) (lf 1103489672657010736) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647215) (lf 3490121) (lf 765702103586127908) (lf 647215)) (node (lf 11068262641749675245580) (lf 136348502573176) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535120453641) (lf 981884782781349942) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 6789140484234552836104) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295408773) (lf 3187075) (lf 7453376419664914595896) (lf 14295408773)) (node (lf 12282405043) (lf 94566456066088) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770998051014) (lf 1035937873914544200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192058031) (lf 5682272791614206427148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86322065875085) (lf 918833289358835764) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058262892584) (lf 136347898544168) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16711868629) (lf 8855473103149164445786) (lf 16711868629) (lf 16711868629)) (node (lf 2007229) (lf 7010456383720266088468) (lf 2007229) (lf 2007229)))) (node (node (node (lf 581639) (lf 3244331) (lf 7453250302382673575962) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1008923970718318603) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 8265123228703135580212) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 134705073422430) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187857) (lf 3375445) (lf 891802891542118436) (lf 1187857)) (node (lf 103915460010125) (lf 774704906270769180) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256455500821782538) (lf 7822338323837052616762) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642341) (lf 7010528434717234380808) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12282159251) (lf 837755301926486044) (lf 909834882237677636) (lf 12282159251)) (node (lf 1387139475112755220) (lf 1080963973643681832) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839151123) (lf 1035940072937799756) (lf 5839151123) (lf 5839151123)) (node (lf 16175186096) (lf 828739301008474124) (lf 16175186096) (lf 16175186096))) (node (node (lf 2080595991) (lf 1008906381149601846) (lf 2080595991) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 8264979109117012951084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2040009) (lf 9150666049822886068324) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 8191048005539336503318) (lf 286739)) (node (lf 2617548835) (lf 102263037575179) (lf 2617548835) (lf 2617548835)) (node (lf 12685058205) (lf 9150566939844758159404) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 1103478675124649996) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1155211) (lf 3408183) (lf 91264834125856) (lf 1155211)) (node (lf 31339370061861) (lf 1035951066443415563) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167501956) (lf 1116991672091082804) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134550210374361710628) (lf 7305577260705321746440) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1812127763) (lf 3514795) (lf 8191210143922015158310) (lf 1812127763)) (node (lf 11879702695) (lf 8486457122796149047324) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 1116994970625966138) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248810) (lf 882780299124572168) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1269787) (lf 116557292929064) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 963886874261880872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1117009264277127252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040053) (lf 765688909446594572) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597587) (lf 3293463) (lf 8191246163922941165590) (lf 1597587)) (node (lf 29140078370853) (lf 109960223506504) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819341489) (lf 8043600170231632674868) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112711552966797) (lf 3350935) (lf 6494001601647080685604) (lf 112711552966797)) (node (lf 102815948431523) (lf 125353654730852) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023044291) (lf 9150539923744552026166) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 693629116385280008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 855780693203468336) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 9150620974244193681436) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 6124985642184786214924) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6862900449933387776138) (lf 918828887084204043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925142) (lf 1080987063388209192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038103) (lf 9150666042126304673878) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 891789699013197836) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 7010501423015074758682) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 112159515197516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 1103503966845255736) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 3260747) (lf 792723701350400036) (lf 1302673)) (node (lf 1351106279510409228) (lf 810733698323644444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729259970569) (lf 1008906380545622070) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 738665111048454152) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136348821) (lf 3383707) (lf 8781541992974418231352) (lf 117110136348821)) (node (lf 12550856883) (lf 1008905279020367912) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418185) (lf 8486457149184428113996) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 6125012663782550487052) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 981883684142137396) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515703) (lf 8043591158634331406380) (lf 1515703) (lf 1515703)) (node (lf 1843415) (lf 1080983765792981082) (lf 1843415) (lf 1843415)) (node (lf 134156258083004) (lf 693635713455046676) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1630343) (lf 3440941) (lf 7010591495007622332442) (lf 1630343)) (node (lf 127005875364007) (lf 1035945571099918422) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 9150566944242804670516) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 630578716770140168) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3490133) (lf 999889284209819684) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 810733703289798684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410282221763) (lf 8855392020763685584954) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738601) (lf 7305703361494888349704) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429905047) (lf 1008892087498440732) (lf 909835981749305414) (lf 14429905047)) (node (lf 101716973625493) (lf 1008908577555300392) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 76971182915596) (lf 974899) (lf 974899))) (node (node (lf 6375596055) (lf 1116992772206690358) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 8486403088396713525292) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 1080990362862747750) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 7231889370199221420052) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 6789149499130388987926) (lf 1106053)) (node (lf 6644097059) (lf 963880277192015879) (lf 6644097059) (lf 6644097059)) (node (lf 69823216705591) (lf 1008900882987483180) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 1103475377126588436) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3277113) (lf 882806686598234144) (lf 1155085)) (node (lf 57728185999397) (lf 1117015861950873696) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 6272568599774962565128) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161191059) (lf 3457381) (lf 882796793409601574) (lf 14161191059)) (node (lf 12819226795) (lf 963856090620674076) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 8486421118188385828936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974509) (lf 891787498379329544) (lf 1974509) (lf 1974509))) (node (node (lf 85232590831888008332066826) (lf 125353654517800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 1117009263874179112) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 8855419057754612645974) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 7010591487311040937996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 872488965) (lf 3244315) (lf 738675003700281370) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 963882479503720524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12752224440) (lf 8855256909476329340980) (lf 12752224440) (lf 12752224440)) (node (lf 69825364451415) (lf 134701181108260) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7527046286980976582794) (lf 3162439) (lf 7305658340891777351716) (lf 7527046286980976582794)) (node (lf 12550791339) (lf 126452293746699) (lf 12550791339) (lf 12550791339)) (node (lf 8486466154191170060422) (lf 8855401025763917086774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118569510) (lf 828737101985218568) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12147925139) (lf 3506547) (lf 96764003221552) (lf 12147925139)) (node (lf 132503030833297) (lf 1116978477951549468) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 8855446071655795523656) (lf 7449731143) (lf 7449731143)) (node (lf 13503584177088541540430) (lf 7010429357724455305228) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 8043618172539877081226) (lf 1116987273641295883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 1080989262411497512) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8486511200076538052698) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 999876089399083020) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 738675008263716890) (lf 13221601413)) (node (lf 30239724216359) (lf 1080980466318344203) (lf 30239724216359) (lf 30239724216359)) (node (lf 15235342531) (lf 8412670159695316156468) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708973726) (lf 134703328395332) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1433739) (lf 3490125) (lf 8191183121224739258404) (lf 1433739)) (node (lf 103915460059301) (lf 1008892084880736284) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512069) (lf 8855473083357955145782) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 6789149491433807593480) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47830836371475) (lf 123154362793995) (lf 882809985938522174) (lf 47830836371475)) (node (lf 12550824083) (lf 98964502642728) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 8265123241897275113548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161873) (lf 7010456379322219577356) (lf 7584161873) (lf 7584161873))) (node (node (lf 990895282651873428) (lf 1116991672695062580) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16711622837) (lf 810742499382820908) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 9150621011627589025888) (lf 16711950549) (lf 16711950549)) (node (lf 69826438225983) (lf 828743699054985236) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 7305793443383040573466) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 117657073336406) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 8855446060660679245876) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 6789032397843495747592) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3424599) (lf 6789194543922755797030) (lf 3288604689)) (node (lf 1433647) (lf 819740902544556060) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 8855401027962940342330) (lf 14698504387) (lf 14698504387)) (node (lf 62129453998121) (lf 7010591485112017682440) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551422750854) (lf 1116978478555529244) (lf 1071965570347958342) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 954873077803057192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 8486511196778003169364) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 738667310071709708) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966579355) (lf 100064887291958) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 9150503889449974857772) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765570287405265141786) (lf 1103472077786349576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 7305739396888977145876) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 891794097059708948) (lf 155653)) (node (lf 1297054836638056464) (lf 1008908580441292858) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12685107381) (lf 8855392013067104190508) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1103490769484300296) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 13490069641) (lf 3375413) (lf 8191246166121964421146) (lf 13490069641)) (node (lf 57727112241189) (lf 1117012562409111563) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840311429) (lf 9150611980239078457396) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3490139) (lf 7231952430489609371686) (lf 11879456905)) (node (lf 3154468903) (lf 7822320292945868685340) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1008908579568877626) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906660523) (lf 8191183105831576469512) (lf 15906660523) (lf 15906660523))) (node (node (lf 1237129) (lf 85771236130844) (lf 130849266532432) (lf 1237129)) (node (lf 34638441930775) (lf 1117002666804314152) (lf 34638441930775) (lf 34638441930775)) (node (lf 186922681647124) (lf 9150611997831264501844) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023651) (lf 7305658327697637818380) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204359) (lf 3195157) (lf 828744801788035094) (lf 1204359)) (node (lf 11476983971) (lf 1026930675263766600) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1035922480751755308) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 134701180551200) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 3473723) (lf 107759119400992) (lf 86321394720901)) (node (lf 57728185999369) (lf 123154631475296) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821735768226848774) (lf 900819989488533558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820014244) (lf 675614717875765256) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161240211) (lf 3178857) (lf 1071947978161913894) (lf 14161240211)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9150539933640156676168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 999873890375827464) (lf 16175177933) (lf 16175177933))) (node (node (lf 120407194837147) (lf 136348502523944) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617327796375) (lf 117656200593448) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419007622332438) (lf 8855446079352376918102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 855760901994168332) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 882790193923620890) (lf 2483134469)) (node (lf 125906229502117) (lf 1026932871938015243) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 9150422829054728552500) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 134701315325990) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 385035) (lf 3342663) (lf 7010528450110397169700) (lf 385035)) (node (lf 26941055131661) (lf 131950456062064) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 8486484158687564480566) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 74773770272776) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147990677) (lf 3473785) (lf 882806687403638840) (lf 12147990677)) (node (lf 3959857203) (lf 1026915279751708712) (lf 3959857203) (lf 3959857203)) (node (lf 14966972615) (lf 9150611991234194735176) (lf 14966972615) (lf 14966972615)) (node (lf 16175194319) (lf 8191020978444014092300) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 819754097556504628) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405154423445291048) (lf 126452293746728) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076798001593970114710) (lf 8855464095949909688410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 6125012668180596998164) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 73735) (lf 3457321) (lf 747682207518474266) (lf 73735)) (node (lf 88858040197222780681601030) (lf 116556688949259) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 8412679166894570913844) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 134703731245130) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695903) (lf 3260753) (lf 7305793448880598712356) (lf 1695903)) (node (lf 130304007577765) (lf 6641602571436743295004) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1116992771602710582) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 8191102041038283653128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10256777044239291965446) (lf 774704906874748956) (lf 891820483728162884) (lf 10256777044239291965446)) (node (lf 1387139475112869908) (lf 1008906378532012072) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839167571) (lf 9150611993433217990732) (lf 5839167571) (lf 5839167571)) (node (lf 16175186156) (lf 738667307118886924) (lf 16175186156) (lf 16175186156))) (node (node (lf 2214846487) (lf 837769595577647158) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 819749698637578284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711950537) (lf 8855473108646722584676) (lf 16711950537) (lf 16711950537)) (node (lf 991345) (lf 6125057704176870785044) (lf 991345) (lf 991345))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 999880488116797460) (lf 155659)) (node (lf 1297089471455674384) (lf 1116994970222805003) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1548461) (lf 8412679162496524402732) (lf 1548461) (lf 1548461)) (node (lf 120410684874907) (lf 1103472078054785036) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 221195) (lf 3506485) (lf 828752495148040224) (lf 221195)) (node (lf 31338833174537) (lf 119856096591962) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 1035926878798266420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 6493920521460625080328) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 3277151) (lf 8191183122324250886182) (lf 1812111379)) (node (lf 7449468967) (lf 9150485866255372320796) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920055308) (lf 9150620990736868098106) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040681643) (lf 855758701360300040) (lf 16040681643) (lf 16040681643))) (node (node (lf 1515669) (lf 100064886702120) (lf 1515669) (lf 1515669)) (node (lf 34638307581975) (lf 1026932871938015272) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1035944470984310868) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7305676342096147333132) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 3211543) (lf 882787995705966614) (lf 1335435)) (node (lf 15235113123) (lf 1117002667811340360) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309471) (lf 7379517383576880857140) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265136760400524181660) (lf 1103475378200330276) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 112711552868493) (lf 3244351) (lf 111057654333472) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1117018059967332363) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 8043735279319965663286) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616103) (lf 7305604282303086018568) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 29139004465157) (lf 3285391) (lf 891806190077001770) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 9150611967044938924060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 9150548940839411433544) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301))) (node (node (lf 102815008776339) (lf 8456044555) (lf 102815008776339) (lf 102815008776339)) (node (lf 135801968320663) (lf 119855223881768) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 1026938371241181270) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 7453376395475658784780) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3244321) (lf 6272631660065350516762) (lf 4630814725)) (node (lf 1026919682631049378) (lf 1117004865827602443) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5033746499) (lf 8265042163909842763828) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 134701986218032) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81605370723245044590002182) (lf 3162443) (lf 6789194542823244169252) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 136347898544139) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729259986953) (lf 8486511180285328752694) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 7010501413119470108680) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295670933) (lf 3219847) (lf 891813886658396216) (lf 14295670933)) (node (lf 12550840499) (lf 900818886352863272) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412361) (lf 9150666034429723279432) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 6789077436038792790028) (lf 16040911055) (lf 16040911055))) (node (node (lf 103914386186389) (lf 954862082686615563) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 6862999537914772619308) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 9150621008329054142554) (lf 1761493) (lf 1761493)) (node (lf 1941725) (lf 7231817312605183361044) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1122439) (lf 3260715) (lf 765696606027989018) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1008923973604081750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 8412697181293080428596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 134706147213416) (lf 15101321437) (lf 15101321437))) (node (node (lf 1140957193) (lf 3391829) (lf 891802893152731172) (lf 1140957193)) (node (lf 130303739076749) (lf 8412526031313100505116) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175256455500754599946) (lf 7896125300132025040954) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454227529) (lf 7305676339897124077576) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429642899) (lf 954848891969896476) (lf 999906875724660804) (lf 14429642899)) (node (lf 101716973740197) (lf 1116992771199516712) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 9150666036628746534988) (lf 14430150867) (lf 14430150867)) (node (lf 16175169712) (lf 855760899175350284) (lf 16175169712) (lf 16175169712))) (node (node (lf 4228112411) (lf 1008906378532012043) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 8412553061706957799468) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867253227720) (lf 1080989263351119972) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 6272631657866327261206) (lf 548883)) (node (lf 2885984291) (lf 102263910547514) (lf 2885984291) (lf 2885984291)) (node (lf 12684992669) (lf 981879285223211052) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 134699570298892) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1269899) (lf 3424567) (lf 91266444738592) (lf 1269899)) (node (lf 26940786647049) (lf 1080987064931844192) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 666607517010395144) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10134659219) (lf 3375461) (lf 855775195645329446) (lf 10134659219)) (node (lf 12819243183) (lf 8855392004271011168284) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 8043699260418551283784) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723052202) (lf 8191237149027105013768) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 50031738724379) (lf 117656804573224) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 1008922871206674472) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 7305703363693911605260) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597603) (lf 3326231) (lf 891795196571336726) (lf 1597603)) (node (lf 55528357437477) (lf 109959619084299) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819308721) (lf 8264961099116549947444) (lf 12819308721) (lf 12819308721)) (node (lf 53332690001999) (lf 1103490771363348516) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 6789149506826970382372) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 1117019159478976523) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 954863185017077814) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 747672307484590088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182981046450943836164) (lf 3359091) (lf 7305793455477668479024) (lf 10182981046450943836164)) (node (lf 16174686383) (lf 1035913684658733084) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 981894678385999944) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043492070650799079562) (lf 1008900880973791243) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 1117015860944044072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 1080981566769725526) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8781541968785162420236) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 7305649328194964455450) (lf 13221568645)) (node (lf 1026919682631049348) (lf 963886874261880843) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15235326147) (lf 918833288486420532) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 134702523285560) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433745) (lf 3342667) (lf 7010591500505180471332) (lf 1433745)) (node (lf 97318390292645) (lf 819740897712603164) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 8486529194683838267446) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 738665112659066888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283269) (lf 9060024331) (lf 101162049732664) (lf 117110136283269)) (node (lf 12282388643) (lf 1026919677798285352) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 6272586616372495335436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572181645) (lf 1026919680415924276) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622839) (lf 8264952087519248678956) (lf 16711622839) (lf 16711622839)) (node (lf 1761481) (lf 1117012562812010586) (lf 1761481) (lf 1761481)) (node (lf 8523735135) (lf 738671705165398036) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1122313) (lf 3457325) (lf 7305739400187512029210) (lf 1122313)) (node (lf 819750800901554310) (lf 1080981567373705302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289283) (lf 981883683269722164) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 6124949611188743929864) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 3539285) (lf 1071946878650482724) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 8264961085922410414108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 9150539925943575281722) (lf 13758980291) (lf 13758980291)) (node (lf 57731139051561) (lf 7453277314084833198088) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 100615985488019) (lf 1008892084880637963) (lf 8191264204709729747014) (lf 100615985488019)) (node (lf 103915996881045) (lf 1116994970222805032) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 6272631652368769122316) (lf 811091) (lf 811091))) (node (node (lf 6375858207) (lf 1116992771199516683) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 9150485875051465343020) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1117019159881777254) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 7231916391796985692180) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 7305658333195195957270) (lf 1138821)) (node (lf 11208532131) (lf 963880280480464968) (lf 11208532131) (lf 11208532131)) (node (lf 11732412989545260630046) (lf 8855464070661142249516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853197) (lf 134700241584150) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3309881) (lf 891813885987192864) (lf 42334217805837)) (node (lf 57727112224777) (lf 1117015860944044043) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 7527172402059630149686) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 6789077433839769534472) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403111059) (lf 3506533) (lf 891803991053746214) (lf 10403111059)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097464516) (lf 9150503904843137646664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 8191246156226359771144) (lf 1941733) (lf 1941733))) (node (node (lf 85232590957989897477251082) (lf 126452897726504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107859607) (lf 116556688949288) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907479) (lf 9150566962934502342742) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147495) (lf 7231952416195958210572) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 747682203089240090) (lf 1409359877)) (node (lf 99517413499043) (lf 963882476215304203) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752224432) (lf 9150404814656219037748) (lf 12752224432) (lf 12752224432)) (node (lf 69825364418639) (lf 1103478676869480486) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 747687703466000420) (lf 7527046286980775231620)) (node (lf 12550758563) (lf 126453166358630) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 9150548930943806783542) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 891787497707929608) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295408787) (lf 3539315) (lf 999895881279586352) (lf 14295408787)) (node (lf 16174686353) (lf 837764092583575592) (lf 16174686353) (lf 16174686353)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7231790286609372577804) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1286173) (lf 1116987274916986924) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 1117018059967332392) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 8855446081551400173658) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 76972793921548) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 6272640667264605274138) (lf 11074183301)) (node (lf 56628003282983) (lf 1117009264881107028) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161633475) (lf 9150539922645040398388) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 134703328591940) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1695883) (lf 3539277) (lf 828752498369429540) (lf 1695883)) (node (lf 95119232770189) (lf 1026906483658653724) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 9150620988537844842550) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 7010510420318724866056) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 47832447049751) (lf 131950455947275) (lf 882809987549134910) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 837769590141796392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 9150566957436944203852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161841) (lf 7231817308207136849932) (lf 7584161841) (lf 7584161841))) (node (node (lf 990895282651873420) (lf 1116991671687872523) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2039993) (lf 7379517379178834346028) (lf 2039993) (lf 2039993)) (node (lf 1843413) (lf 1035951068054077536) (lf 1843413) (lf 1843413)) (node (lf 14093884494345342271550) (lf 855765297221861396) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 882790194729222170) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 1008926172358901850) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 9150593965840568942644) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436088337) (lf 3490135) (lf 7305703377987562766374) (lf 5436088337)) (node (lf 3288719403) (lf 8855274910680699322396) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 9150566947541339553850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500509225) (lf 7231952413996934955016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659209) (lf 1116978477548142603) (lf 999907975907491910) (lf 10134659209)) (node (lf 9002857884217955877012) (lf 1008916274136809512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 8855446078252865290324) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 738667311682322444) (lf 2023669) (lf 2023669))) (node (node (lf 12819095703) (lf 900822184887795723) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 918828890439909420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350219) (lf 1103473177297993736) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326211) (lf 828743700665794580) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 909808493958610964) (lf 286725)) (node (lf 10625756950164884652048) (lf 1080966172666970123) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 134699301863432) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 900799099506311300) (lf 3391797) (lf 891797395594592282) (lf 900799099506311300)) (node (lf 31339370061863) (lf 1117012563684425818) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377182341) (lf 1026919679543509044) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859779) (lf 666607513789169672) (lf 1859779) (lf 1859779))) (node (node (lf 96766755176584) (lf 3539291) (lf 7305739406784581795878) (lf 96766755176584)) (node (lf 4228243499) (lf 8265042150715703230492) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 828737105206640648) (lf 15906463915) (lf 15906463915))) (node (node (lf 1515671) (lf 98965375057960) (lf 1515671) (lf 1515671)) (node (lf 31339772698647) (lf 109959619084328) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531270608053633044) (lf 1026937271729553492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 7453232280287582666764) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335431) (lf 3227925) (lf 8191210135125922136086) (lf 1335431)) (node (lf 12013854883) (lf 1026930672914726923) (lf 12013854883) (lf 12013854883)) (node (lf 12819325087) (lf 9150666019036560490540) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 134702522892320) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 3506491) (lf 108857020432416) (lf 112709673787525)) (node (lf 89464347826477860678582308) (lf 1035953267949748324) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217821735768159698950) (lf 8265060179407863906358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 693629111553441800) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 999890383721447462) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 9150593952646429409308) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062970472097415308) (lf 954873080621727816) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177901) (lf 74773770665992) (lf 16175177901) (lf 16175177901))) (node (node (lf 102814874558611) (lf 136347495235595) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 1008926169741606952) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 9150593984532266614870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 7305793435686459179020) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 891797393312579610) (lf 4630618117)) (node (lf 125905692565637) (lf 1080976069815566412) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 837768495193604148) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 1103478677137915946) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 385055) (lf 3408201) (lf 7453250307880231714852) (lf 385055)) (node (lf 24741897609229) (lf 131949851967499) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 8855419040162426601526) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 6125057697579801018376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295474325) (lf 3506553) (lf 8191237175415384080440) (lf 14295474325)) (node (lf 3959873587) (lf 1080958476085461032) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 1026930674659786824) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 666609717644263436) (lf 16175194287) (lf 16175194287))) (node (node (lf 1279039888305635340) (lf 837768496066019380) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1405189058262908980) (lf 1117024657037197352) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101255893) (lf 9150612001129799385178) (lf 15101255893) (lf 15101255893)) (node (lf 2007277) (lf 6272586620770541846548) (lf 2007277) (lf 2007277)))) (node (node (node (lf 188423) (lf 3162411) (lf 6789167515727921758234) (lf 188423)) (node (lf 88859811084653856798556166) (lf 981902375571374166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 9150548929844295155764) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 16442523728) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695919) (lf 3293521) (lf 882795692287361060) (lf 1695919)) (node (lf 103915728511117) (lf 8412490002516081475612) (lf 103915728511117) (lf 103915728511117)) (node (lf 99739700883462732043010058) (lf 9150485882748046737466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 747672311913824264) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84023517546408279781031942) (lf 810733704162213916) (lf 8191246189211708604484) (lf 84023517546408279781031942)) (node (lf 11363446580124630417428) (lf 1026920777309929512) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107603027) (lf 1026932873683042380) (lf 6107603027) (lf 6107603027)) (node (lf 132507124990128) (lf 747674506507845644) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4228128799) (lf 963870384875814966) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 7822257251347178405932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843401) (lf 9150621013826612281444) (lf 1843401) (lf 1843401)) (node (lf 991329) (lf 6493992585651732906004) (lf 991329) (lf 991329))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 6051225692985136201750) (lf 286731)) (node (lf 1297089471455658000) (lf 1116994971498381370) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1548445) (lf 8855401020266358947884) (lf 1548445) (lf 1548445)) (node (lf 999920078253867210) (lf 1103473177566429196) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 352267) (lf 3522869) (lf 90166933094432) (lf 352267)) (node (lf 57728185999399) (lf 1026943867054456843) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 9150666023434607001652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339076) (lf 6789068426640514777096) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 3422724115) (lf 3318163) (lf 828753597881057318) (lf 3422724115)) (node (lf 7449600047) (lf 900805695837372444) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 9150666026733141884986) (lf 121509793849541) (lf 121509793849541)) (node (lf 15235375275) (lf 855758702970912776) (lf 15235375275) (lf 15235375275))) (node (node (lf 1515657) (lf 102263909990440) (lf 1515657) (lf 1515657)) (node (lf 65424633159703) (lf 1117004865827602472) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 9150666041026793046100) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 7453250294686092181516) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 3227927) (lf 882787997316579350) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1117002666804314123) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860289795624386718) (lf 7822239241346715402292) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 3277119) (lf 6979977248) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 1117018061242564708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 118211393151171) (lf 8265096208204882935862) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 7453178234893030866952) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46731190509573) (lf 3309935) (lf 828759095439196208) (lf 46731190509573)) (node (lf 11216124826914795094032) (lf 1026906485403975708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6376005711) (lf 963880279876485192) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 666609712812425228) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 9329164328) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 1026943867054456872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 9150621006130030886998) (lf 14967038151) (lf 14967038151)) (node (lf 16712130791) (lf 891789697402585100) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 3277089) (lf 6493992588950267789338) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1117004867103031372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13356277955) (lf 9150485879449511854132) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 134701986414640) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1187979) (lf 3195211) (lf 7010555471708161441828) (lf 1187979)) (node (lf 11068262641749675245580) (lf 136348771008632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57729796874309) (lf 8855446061760190873654) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 7231862342004387381256) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339626117) (lf 3416479) (lf 8191246182614638837816) (lf 99516339626117)) (node (lf 12148170915) (lf 963869282075574312) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434569) (lf 1080973870188331080) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 675616916899020812) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386186381) (lf 963869285364187188) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416639157) (lf 7379508371979579588652) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 1035947769519194202) (lf 15101255881) (lf 15101255881)) (node (lf 1941693) (lf 7305604288900155785236) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1237127) (lf 3375405) (lf 7305703371390492999706) (lf 1237127)) (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 8486484157588052852788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313244) (lf 5460866824533992112136) (lf 15101313244) (lf 15101313244))) (node (node (lf 2214731789) (lf 3424597) (lf 8781559996377811468324) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 8486313007608072929308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 8855355991966666555450) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227497) (lf 765686710423339016) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12282224791) (lf 963856091224653852) (lf 107759119499332) (lf 12282224791)) (node (lf 99517816152213) (lf 100064014286888) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 1080976069211586636) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 882782497342226444) (lf 974947) (lf 974947))) (node (node (lf 6375596059) (lf 1008906381418037302) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 9150422824656682041388) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 1117018060370149476) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 7231862349700968775702) (lf 548899)) (node (lf 2886000675) (lf 918844284206678088) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 134699570495500) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1400971) (lf 3178809) (lf 96764002959392) (lf 1400971)) (node (lf 57727649128485) (lf 1080987063388209163) (lf 57727649128485) (lf 57727649128485)) (node (lf 47833655337027) (lf 8412553067204515938358) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603338648727093284) (lf 666607518621007880) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10403094675) (lf 3391845) (lf 7305793449980110340134) (lf 10403094675)) (node (lf 16040468655) (lf 8043744272225569259548) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 8265060189303468556360) (lf 130305886871693) (lf 130305886871693)) (node (lf 129757540335786) (lf 882780300735184904) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 50031738740763) (lf 119856096297000) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 1026937269984591912) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 8412697199984778100822) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007253) (lf 792710505600253964) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 909809595080851478) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 109960491941960) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685090993) (lf 8412535051706494795828) (lf 12685090993) (lf 12685090993)) (node (lf 69825498701911) (lf 134701180911652) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7526974222789667537028) (lf 3195205) (lf 7010510435711887654948) (lf 7526974222789667537028)) (node (lf 12550774955) (lf 1117019160754192486) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 8043744286519220420662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 765686706262507528) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981059645083369476) (lf 3391859) (lf 891809488611885104) (lf 10182981059645083369476)) (node (lf 11879686289) (lf 9150666010240467468316) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 6493920523659648335884) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539944263818) (lf 1080958476085461003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651826838) (lf 123153758814248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 1117010363788755030) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 909804097522712588) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 7453223280784909303834) (lf 10000375941)) (node (lf 1368103) (lf 1008922871206674443) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 8043735278220454035508) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 134702925938750) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695889) (lf 3440973) (lf 7231952429390097743908) (lf 1695889)) (node (lf 97318390292621) (lf 900805692213231644) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077023300) (lf 9150611981338590085174) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243941) (lf 6272640657369000624136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822230220957683957892) (lf 112159246352395) (lf 999900279326097464) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 1080962874132037672) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 954875279644983372) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 6493947545257412608012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 846763051944411276) (lf 1080962874132037643) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622839) (lf 8486313016404165951532) (lf 16711622839) (lf 16711622839)) (node (lf 2040023) (lf 9150612004428334268512) (lf 2040023) (lf 2040023)) (node (lf 8523735103) (lf 747678904554356756) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 9740061023700435124228) (lf 3506477) (lf 8191183115727181119514) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 1117010364392734806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 8412724202890844700724) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 6272523563778688778248) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 3359063) (lf 6789167522324991524902) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 8486322014807327686684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 954865384040333370) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 792708306576998408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782145171) (lf 1008892087766876188) (lf 909835983359918150) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 102263037575208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 981901275455766612) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 6789140486433576091660) (lf 811059) (lf 811059))) (node (node (lf 10671579287) (lf 1116992772475125814) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 900814491930394668) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 1117024657439916144) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 792714905257377812) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 747680008495218710) (lf 1204357)) (node (lf 11476967587) (lf 981894678989979720) (lf 11476967587) (lf 11476967587)) (node (lf 11732696719070832541726) (lf 9150611975841031946284) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14832853149) (lf 1103472078994309146) (lf 14832853149) (lf 14832853149))) (node (node (lf 80999653353768227677749252) (lf 3359035) (lf 101162049536032) (lf 80999653353768227677749252)) (node (lf 31339370061833) (lf 1117015862219309152) (lf 31339370061833) (lf 31339370061833)) (node (lf 98530627489893313900199942) (lf 8043681236124437119030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 7231799291609604079624) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 12013723795) (lf 3539301) (lf 8191246172719034187814) (lf 12013723795)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 918844283602698312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941709) (lf 891787499989942280) (lf 1941709) (lf 1941709))) (node (node (lf 85232590957989897410068490) (lf 126453166161960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 1008923970718318632) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 981902374967394390) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 828739304229896204) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2483101701) (lf 3326235) (lf 765696601867157530) (lf 2483101701)) (node (lf 125905692565667) (lf 1008918475777507404) (lf 125905692565667) (lf 125905692565667)) (node (lf 12752191664) (lf 819754096684089396) (lf 12752191664) (lf 12752191664)) (node (lf 69825364418591) (lf 1103483074916057126) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 253969) (lf 3227975) (lf 8191102056431446442020) (lf 253969)) (node (lf 6862972516324592599178) (lf 1117024658043895920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 963870384271835190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 909801896485847048) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516339626131) (lf 3252619) (lf 8191210153817619808312) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 900814488306286632) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 13893198023) (lf 1008916276150272072) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 7305577262904345001996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888236565) (lf 94567060717612) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279136309) (lf 125352782102568) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 9150593986731289870426) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 1071933684510949388) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 6789149501329412243482) (lf 13221666949)) (node (lf 56628540153895) (lf 1117009263874179083) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235375299) (lf 954862085505450036) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 134703462613062) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1302663) (lf 3178833) (lf 7453340379872779288612) (lf 1302663)) (node (lf 103915460059277) (lf 1035913683047612444) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512009) (lf 1035927978309894198) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642343) (lf 7231871349203642138632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10256632915856606773254) (lf 136348502523915) (lf 891817185193279550) (lf 10256632915856606773254)) (node (lf 1482805) (lf 900819985864507432) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487312) (lf 9150593979034708475980) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 7305604284502109274124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282651824268) (lf 1116991672963498036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1531963) (lf 8264961094718503436332) (lf 1531963) (lf 1531963)) (node (lf 16711852233) (lf 9150666047623862812768) (lf 16711852233) (lf 16711852233)) (node (lf 1040505) (lf 882786895388737556) (lf 1040505) (lf 1040505)))) (node (node (node (lf 9740205152083120300038) (lf 3244337) (lf 882790196339834906) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 1008926169741606923) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 1008905281033994292) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 630578719991365640) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436219409) (lf 3359067) (lf 8191147093527231856678) (lf 5436219409)) (node (lf 3288719399) (lf 9150422815860589019164) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 981886981804605498) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 7305739390291907379208) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12416376981) (lf 1116978478823964700) (lf 999910174259544138) (lf 12416376981)) (node (lf 9002857885867424645268) (lf 1026930672914726952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 6272640659568023879692) (lf 2007267) (lf 2007267))) (node (node (lf 14966579351) (lf 918836587893719098) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 8265096202707324796972) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 1103478674856214536) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 828743702276407316) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 909808495569223700) (lf 548869)) (node (lf 1297089471455674396) (lf 1080966174479351866) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12685107357) (lf 954857687458938924) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 134699302060040) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1138699) (lf 3424565) (lf 84669375315994) (lf 1138699)) (node (lf 26940786663433) (lf 119855828156506) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 8855473082258443518004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859747) (lf 6051198663690790535176) (lf 1859747) (lf 1859747))) (node (node (lf 1204243) (lf 3162463) (lf 7453313359374526644262) (lf 1204243)) (node (lf 7449468971) (lf 8412616103305648078876) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104460) (lf 8855464078357723643962) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040878283) (lf 8781478916191355863048) (lf 16040878283) (lf 16040878283))) (node (node (lf 12416360585) (lf 100064618266664) (lf 12416360585) (lf 12416360585)) (node (lf 34638307680279) (lf 954875276826345512) (lf 34638307680279) (lf 34638307680279)) (node (lf 186922681532436) (lf 8855473099850629562452) (lf 186922681532436) (lf 186922681532436)) (node (lf 2023603) (lf 747674509326467084) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597575) (lf 3293461) (lf 855766399552307222) (lf 1597575)) (node (lf 15235080355) (lf 1026930675532202056) (lf 15235080355) (lf 15235080355)) (node (lf 12819292335) (lf 1080958477025542188) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 16442523680) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 3522875) (lf 999907975236206624) (lf 95118293082253)) (node (lf 89464347826477860678565896) (lf 1080989262411497483) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127007083520195) (lf 9150503894947532996662) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273482311) (lf 6789095448238279049224) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1220629) (lf 3162479) (lf 7305703380186586021930) (lf 1220629)) (node (lf 11215841098488869093392) (lf 1008892086894460956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 8043744296414825070664) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 999873891047030792) (lf 15906676941) (lf 15906676941))) (node (node (lf 120407060603027) (lf 136348770959400) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322663) (lf 1026940568519524392) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038163) (lf 1008923972731666518) (lf 14967038163) (lf 14967038163)) (node (lf 7986798679) (lf 882782498147827724) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 3178785) (lf 84667764310042) (lf 2483200005)) (node (lf 125906229436549) (lf 1080976068271767563) (lf 125906229436549) (lf 125906229436549)) (node (lf 5570601027) (lf 7527172400960118521908) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195735) (lf 134701583761450) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647199) (lf 3457353) (lf 8191120070829955956772) (lf 647199)) (node (lf 26941055082509) (lf 131950724497520) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 9150566945342316298294) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 6493992579054663139336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147925125) (lf 3539321) (lf 882806689014251576) (lf 12147925125)) (node (lf 3691405347) (lf 1116987273641295912) (lf 3691405347) (lf 3691405347)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1279038238836817932) (lf 900818886352863243) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1405189058262908968) (lf 131949851967528) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 14430150857) (lf 1026940570264436826) (lf 14430150857) (lf 14430150857)) (node (lf 2007261) (lf 6789095454835348815892) (lf 2007261) (lf 2007261)))) (node (node (node (lf 319495) (lf 3195179) (lf 7305676349792728727578) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1008923973335646294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 963869284760207412) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 134706147213392) (lf 6510338081) (lf 6510338081))) (node (node (lf 7600842271574581133446) (lf 3342673) (lf 882795693897973796) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 9150359765465805717532) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175202411205714526218) (lf 900822188511789114) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273269289) (lf 6494019600652427411464) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10671546515) (lf 819740903416971292) (lf 891820485338775620) (lf 10671546515)) (node (lf 1387137825643986964) (lf 1035927976698888232) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 9150621000632472748108) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 765688905285763084) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6375612447) (lf 981884783653765174) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 8043618180232095678508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040033) (lf 1035953267077333092) (lf 2040033) (lf 2040033)) (node (lf 925793) (lf 6789140490831622602772) (lf 925793) (lf 925793))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 7305604289999667413014) (lf 548875)) (node (lf 1335331) (lf 102263642112058) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 963864886713696300) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 1103475376589717516) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 614411) (lf 3359031) (lf 828753594659684384) (lf 614411)) (node (lf 57727112241161) (lf 1035951068658057312) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1080962875072053300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 7231790284410349322248) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5570207763) (lf 3342687) (lf 8781478932684030279718) (lf 5570207763)) (node (lf 11879702699) (lf 918820094346887196) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 1080966173606936634) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857723248842) (lf 7305793433487435923464) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 101165137297544) (lf 112159514787880) (lf 101165137297544) (lf 101165137297544)) (node (lf 93696104730989123407855654) (lf 112158642372648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295802005) (lf 1080980467258097748) (lf 14295802005) (lf 14295802005)) (node (lf 1108019663920054450) (lf 8191120057635816423436) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1335443) (lf 3277079) (lf 891795194960723990) (lf 1335443)) (node (lf 1351717) (lf 1117002668079775816) (lf 1351717) (lf 1351717)) (node (lf 12819341497) (lf 7896026217641687826484) (lf 12819341497) (lf 12819341497)) (node (lf 53332690034775) (lf 1103483074781839396) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112710479093893) (lf 3309887) (lf 6272640672762163413028) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 125352782102539) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127007486173379) (lf 8855392018564662329398) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808365639) (lf 693629114774667272) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801187861) (lf 3342703) (lf 7305766433879904206896) (lf 46732801187861)) (node (lf 11879702701) (lf 8855473069064303984668) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 8265123239698251857992) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 6051198665889813790732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073868947) (lf 837764098019508268) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 1035951066443415592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 1035945570495938646) (lf 16577716439) (lf 16577716439)) (node (lf 16712130775) (lf 8191246158425383026700) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10000343173) (lf 3326241) (lf 6789140494130157486106) (lf 10000343173)) (node (lf 1026919682161262724) (lf 112159246762060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13624713411) (lf 900818889976905780) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 134702523088952) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1187975) (lf 3244363) (lf 7305703376888051138596) (lf 1187975)) (node (lf 1351104630041640972) (lf 774704900767809564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535120437257) (lf 9150593966940080570422) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 7305649318299359805448) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108525670533) (lf 3359103) (lf 891813888269008952) (lf 117108525670533)) (node (lf 12148170899) (lf 981883680853491752) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1117002667207360584) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317645164718) (lf 6051225687487578062860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 121506572230797) (lf 963869282075574283) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614297269) (lf 7896017206044386557996) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950551) (lf 9150666044325327929434) (lf 16711950551) (lf 16711950551)) (node (lf 1810621) (lf 693635711844433940) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1368199) (lf 3391789) (lf 792718203792261146) (lf 1368199)) (node (lf 127005875298467) (lf 1026938369496236043) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 8855419039062914973748) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3473749) (lf 90166933454884) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 9150395794262824747036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 918836587021303866) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 6789194527430081380360) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429708439) (lf 963856087935844363) (lf 999906876395864132) (lf 14429708439)) (node (lf 103916265447589) (lf 963872580610506792) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 1117004866230616140) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 891789696731185164) (lf 974931) (lf 974931))) (node (node (lf 4228112407) (lf 1026920779927552054) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 837764097147093036) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 747678908983590932) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 738672809240461334) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 954873077803057163) (lf 3422871587) (lf 3422871587)) (node (lf 34638576148527) (lf 9150593961442522431532) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 1103472078591655956) (lf 15101305051) (lf 15101305051))) (node (node (lf 1663115) (lf 3227961) (lf 855785088431357984) (lf 1663115)) (node (lf 31338833158153) (lf 1117015860944044039) (lf 31338833158153) (lf 31338833158153)) (node (lf 56629748359235) (lf 8855274924974350483510) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 6124994647185017716744) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 3424613) (lf 882796791798988838) (lf 12013707411)) (node (lf 11745452199) (lf 8265105201110486532124) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 8412634141893413404744) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857051963562) (lf 7453376393276635529224) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85231410240267290920763402) (lf 123154362794024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 1035944469373550632) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907527) (lf 8486484176279750525014) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007221) (lf 792710507210866700) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1089541) (lf 3195163) (lf 82470352060438) (lf 1089541)) (node (lf 55528894341157) (lf 954875280248963148) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466222612656) (lf 8486322028001467220020) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701855) (lf 1103503965503078436) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 7231871364596804927524) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 126452897923174) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 8265105215404137693238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 792708304429383688) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10537312403) (lf 3424627) (lf 891809490222497840) (lf 10537312403)) (node (lf 16174686381) (lf 1080949680932519964) (lf 16174686381) (lf 16174686381)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291535) (lf 6789068428839538032652) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8043618171440365453450) (lf 1116987274648551468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 1035953265466703912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8412724223781565628506) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 8781559983183671934988) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 8191093043734633545754) (lf 11074117765)) (node (lf 30239321546787) (lf 1026937272333533268) (lf 30239321546787) (lf 30239321546787)) (node (lf 14161600707) (lf 8265096207105371308084) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 1103490773510832196) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1302667) (lf 3457357) (lf 828752496758816804) (lf 1302667)) (node (lf 130304007577771) (lf 963856087935942684) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532526851584983048) (lf 1026920779055136822) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500755045) (lf 6494001586253917896712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 117656804573195) (lf 7305793463174249873470) (lf 1237015)) (node (lf 12550824099) (lf 1116991671687872552) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 8855401037858544992332) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 6789095450437302304780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990878240020267148) (lf 1116991671687872519) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515701) (lf 9150395803058917769260) (lf 1515701) (lf 1515701)) (node (lf 15101239497) (lf 1026943868799320160) (lf 15101239497) (lf 15101239497)) (node (lf 8523604031) (lf 765693303332274196) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 9740205138888510980100) (lf 3522861) (lf 828747000811290650) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 117656804900950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182403) (lf 8486511179185817124916) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3408215) (lf 765703203097755686) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 9150404801462079504412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 8412679170193105797178) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 792708308187611144) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782210711) (lf 1080949679992307723) (lf 108858631127110) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 918844280247222312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8412724220483030745172) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 7305649320498383061004) (lf 679987) (lf 679987))) (node (node (lf 12819095707) (lf 100064618856502) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 8265060173910305767468) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558295504352788506) (lf 1103458883646619656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 7305703369191469744150) (lf 1335429)) (node (lf 12013838499) (lf 1008916276754251848) (lf 12013838499) (lf 12013838499)) (node (lf 11732696719070564040734) (lf 1026915281496997932) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305045) (lf 1103490770692259866) (lf 15101305045) (lf 15101305045))) (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 891820483057057824) (lf 81000833945388945089052676)) (node (lf 57728186064937) (lf 123154363039840) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 8265042165009354391606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 7305586267904576503816) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161207443) (lf 3359079) (lf 891803992664358950) (lf 14161207443)) (node (lf 16040452263) (lf 981870489130188828) (lf 16040452263) (lf 16040452263)) (node (lf 1062962225558880396) (lf 8265096218100487585864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941677) (lf 909801896888844296) (lf 1941677) (lf 1941677))) (node (node (lf 87421711769747) (lf 131948911853575) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 1026938369496236072) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856248672326) (lf 8412724221582542372950) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 7231979437793722482700) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 828746997589868570) (lf 4630585349)) (node (lf 125906229436579) (lf 1008918473160097803) (lf 125906229436579) (lf 125906229436579)) (node (lf 12617973936) (lf 8264979113515059462196) (lf 12617973936) (lf 12617973936)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385041) (lf 3260743) (lf 747687705076613156) (lf 385041)) (node (lf 1417261) (lf 1117024657037197323) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8265123229802647207990) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 74772159660040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283283) (lf 3408249) (lf 855785091249979448) (lf 117110136283283)) (node (lf 1466419) (lf 981879282806915112) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 13503584176538181550126) (lf 7453151215494289850380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888236557) (lf 94566456066059) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136297) (lf 1080990361923141672) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068439) (lf 1008926171754922074) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264484920) (lf 7305586274501646270484) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 7305658335394219212826) (lf 13221798021)) (node (lf 30239724199971) (lf 1117009265149542484) (lf 30239724199971) (lf 30239724199971)) (node (lf 1613893) (lf 8043744285419708792884) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 134703462809670) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695879) (lf 3211601) (lf 855774094523088932) (lf 1695879)) (node (lf 103915728511141) (lf 1116978477548240924) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 9150666024534118629430) (lf 13490495625) (lf 13490495625)) (node (lf 62129454243913) (lf 7305658325498614562824) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10256777031044682629126) (lf 85770966990876) (lf 891817186803892286) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 954863182198259752) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298454544) (lf 1008918475173527628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7583965233) (lf 7453178237092054122508) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302559) (lf 98965107228724) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745097) (lf 1080987064327864416) (lf 1745097) (lf 1745097)) (node (lf 1040497) (lf 891794094777696276) (lf 1040497) (lf 1040497)))) (node (node (node (lf 9731907717) (lf 3309873) (lf 7453376403172240179226) (lf 9731907717)) (node (lf 31338833174565) (lf 1008926172627337306) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 8486529193584326639668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 8190984947447971807240) (lf 1892579) (lf 1892579))) (node (node (lf 9731940489) (lf 3391835) (lf 792724800862027814) (lf 9731940489)) (node (lf 4228259887) (lf 837755301054070812) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 8486511182484352008250) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 7453313342881852227592) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237141) (lf 85770967695388) (lf 111057654382666) (lf 1237141)) (node (lf 1499191) (lf 1035937872303685672) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1008922873220038740) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 6789149493632830849036) (lf 2007251) (lf 2007251))) (node (node (lf 14966841503) (lf 954865381221548043) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 8412670155297269645356) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439179) (lf 1103483072902791176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p42065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a92ac7e31ba120b692e80a09033018c0658063103224f44169254a6171d5c2ad5309811a4a12983c8b90ffd1ff6031808f0ffa4b6a982c83711754c0e2c9865ea603198c2af52ffa542082a97ec44b09d501f6031807ca4c3498406552fb860648a297cc66504154bde45d88cd9296233297ac095061e039a40ac063019620544a487ff00f2001412952f38672039a322c7d90c894bbe03192eea5e30f441d752638196498c0af52ef80ee001c24e52ed80de0c4407352eb899e1562974d28704154b8e0f5808b25c54b9e330855ea5cb0e2c42d52e382220e2c94252e18072028296fc80310d14b6e294806308964b6a96ec06325b7132424f52d7a5ae032a96cc8dd0ab54b5e40c880300f1207e40f80caa5ab198410552d3908e082a968c06302bd46a633291a8a59f200c47047f380c61fca966c8150195094e1298264926b253449a8778a597018c140803d00e94b261ef841aa58f200c43e52c5a44601f2961c6610ca94b06031803f09a201da95fc6650abd48e60ef92be90b7018c936890d10b6098c0088005247149b60318807106249b2930d26104d14afe3ec841e915b24ac456523f819648fc10552bda4ca20e2922c017019649143f648b7927a22da95dc21d05e5230e45888c2a40f481c94a525da4ba032a95cc05705b64ade10e8248902f205c065524787be032c9238196a353032c2af91a910294ad618a8762904700ec03180f3037a01dc4118130a5674a1c10152578436495a958c7dd1bd54abe03180eb013a01dc956c803101d4aae088815c85570f7c15552a98fca34f2953c62f1bad486e037921aa54b02341554885929a221244fc94d113d4a8e03180f303c6080c0ae92a1a4ca212a435c92b10d54a7e47388b1102549ee048810105c249ea3fcc7f911cd4906188827290c724c44314209a482082294ec17d0871486e188921aa5070d0c1189282a5370c8c21d48ff929a23fa40ec81d019523ae4a688eaa5330d0c1b1529786860f8a94ac34306c14a4e0fb842ca5230d1420c83e29047208c4a58800a51f151c32d485381fe214a946c34325054a2e1eb824890cf032c922886690cb25244325289927a215a943c84b100724f4401525180ce0a1c928528580ca032c9318164a5070d848fe83e2913b254444e528181c610b2935c86724d60ca2442c88506c120364a5880ca4ff4894194527d8d1e48b63bc922d122549ee02b80b2a4f3252c4335261a4c2215a938c06724e149de0f081bf0196027c92ec8151292202a429c091009a02ca3fec8c30ff3032c3fe881e8fd7214c42d87eb0ff21ffc460925c917b206406547f38196205440c87eb0fe61ffc45e925da4ba01e293ac93d117949ce29f865ea4e30854132526f8896166425247f780ca1fda936c07500060572935c94b10f549a6032815ca4cf498c06547f78fee032a932c93d1059498e4169261927a20623fbc7f71035497e0658757103a0cac43fc7f910fd4976003849e90532524414525b80ca00f4079925980ea488e06592230ffd495e18e806f072e09ca417c92b10751fde3fb882f02b94956139837f02b948d691a8852a4a707a40ae5251807601d2927c94910a549361e8843e906f252c41b47ef901a1fbc925c849040522e64a488b8a493032c923c837248b252c40b48d1907624ac468524384064906065923fa446211a0dac093036948f62168313087d48ee417892b10b148e60ae8075246f20a491ac9490ffd48ce101813124632124917c94b104548b64a88932a4571fe442d425390b6032c3fc881c8497092c00f82528373024c0dc5229842a098a0dcc11b0371489e1939225819621e4911c949102948865a387dd1691487e06880d308594876037831d2437086c139521980de0c7410d8274a42f040c21f52158042484e0198248a42330a43ef8c24a41f040c19e520d812606e28fed1fd1139482e11282270f1d48260b883b2a40f24fc902c94d110948063cb9200a4071e9c24d859ea4030d241bb51ffa38600d2447c951111d47f64a88882a3f715942c14937926e1de28fcc84111db250447648fd91fa254441f51f78f9a1d9a8fac4330ed147ce47491f192a223f28f7c7791202250449b51ed8b3e23a447ac95111e9221e4a08886a3d71f7460f51e987b610e28f3c33b0666039a8f2c77d2331478e20687d0a3c30c6415e51df8e3a186c27a851aa3bb158c2c051db803a00c424451d9843e08741fe42d9843a0b6415e51d78b7a16dc092465988aa19628eac853129221e28e9c40507f9474606880d50cb522a64a488a8a39f102c3e851cd80e212dc3d984b4a39722fc8e4c92b105d471e201834b06e9471606d80df0069470e10f82210f1d4706038853d096946fe3d78654a37b1d8c3b583152377151c07351b9823215f28dbc6210a4146d6018845108a605541b6878e920f252448351b38c4214928d8c72b0fa146be0358103010946b62ac91ab917246a64a488dca34f04e411d8034a34b0c543a74659812e14f427d46558cb2038c32a51a38aea15dc3c6877f06ea4686123823f0069467e395877f233b18a420987d0a3371dfc8ccc40d232f18a43e8519584460af248ac94d1229464e31087d0a3231e343c281f503ee0ec28c7c6c52315253e4a8894ea31b15bc2b88034a317088c18b827aa31318bc8c3c5670be146162a885551ab9) (q (ReplayFast.packedGroup 6 0x19fc38753c38c4607729e0c03f098a127c9dfd30700ed4ef630b86210366007405a53bb809a02d2328c6510ae618329dcc1f5023606c29dbc0d50cfe4d029dac7530d521cea9d9c38324d14ec6090834b03614ebe0f7838b24d14eb62b986170c8e18329d5c5b102f14ea61258411274f092c126834d06ed4d5e07880450a0a0282993c71b26ad49ae0d881b5024618328bec2c1042649aa8b9c687264d45c68b9852d0a6e45c28b9d17d0a5645ca9d2c031022e046425e93a38d761b043c753a18f9a1d8a9cfc6270fa14e7631480b6a737116422b878ea48f02341829246a73310441ba4867811a0c141ef8866a72f48d41325395a57e12229c9c5650be14e4610892cb246a098a9c7c34906e94e362068438a717150c25e53898a5a24429c3c06d03f6039a9c2c4350fa14e0e01c84cf0a0a01dc9c0d2ad013d4dfe38e8714a6fb19e434d524ba45e492a9bdc30711794bf693d82eb25f94de61ef8305106a21940cb8011055d065e1ef81eb032d4dde21280e6a6eb1fbc04e5373809a0c4c081927b05c20cf405b84310e46465a9b8c1ff23754dbe3a7936d8cfe1c529b5c44309394da63a180e6a6cf044c0bc536580be12229b1c205013e20344245361a57e12329afc039037e4caa9aec38524a54c5e2a39340826304c498b809ca6b70ea41d0878ea6b30bf435587550e7546ee19091baa6af19e438a5355813a04c49a9c825101d4d4633f86cea4770e14929923b04d14d3e38c8714a69b0d0c1f04fb58a0a027a7d5cfab0d5a3ed29a5c03900e94d260af923b04d51fd68e487f4a68f113424453458f221f429a1c59902c94b6648892d8a6830c843a752bd82be4af40cc533f889a12f299ec2bf016d49de9449276a677164c35284bca67318943e85337900601e299ac545089a12da999c443093d0bc62a280e685db0bc43e682eca4d70bec93582aca65b23742ac52fd83a2074c3e852eb8b3e4b8e47d8932a5c34acc03b52dd900601f2968c44d09194b3638f82f2864f201c43f8326a57f114c228878e85d7015c1758519016d4abe175932ca4ef07b429688bca4df01d491b9252a4c30d841c7925b911e220a1dac80300e90eb61d68787076920660378818905b0224416425380ce094a8dac06724c1469e076927692a301748da47fd8a621ff23f5c0690fd525360f1925a9297051c8d3483b860a20ea155c08d0555252607b92ea928314b495f493d85fe0cb249dc08f25f9191629d864492730c2497149378a6649ba411c10b104524c604492ae82bb078c0ae492f83c64b42496c52b25b924ae04492e080f3018c03c407580c601d203dc06300f501de0318076832f022c0cb426380ce098a050c08901410ab604682ac8333022c0cc419d81160672250c0690941127e034849e813b022404e44e7811e139a24ec0690939129603484a4894701a4251419b8116066a133c06704cd09ae033826a84cb019c132426980ce09a20b2c06502c9057e032815e82c301940b0416380ca058a272c08f09c913a604784e8813f022404f42af811a0aba275c08f09d5249e4a0893691f3250447c48939282224a48bc941122d21be4a6886e8fe324f43f84897927a225a412c93d104924464a492cc8fd325243f448cb9292249a459c9491195229e45988a6911b22cc4464877916621da422c8b31089240e488890291f7244447d48f1922223c246cc91111b1232648888c89087244442149219262248246bc93111ad231e49888c6923324c448c47fb92a21fea48fc951123d22c6458892e921f22c448748e79162239a486c90d1259249648689249137243444d4851921a2142485c92b121522664958898909b24ac42647ed92961fb245ac94b11691de649d8778926724e43bc47fb92661de200bc7fb002d1fd63fa80168fe31fc400b47ed8fda005a3f4c7e9002d4cae079806326554cc61ef81eb060a106a97dc06725f5494e088806524a54ca60f09328a48301bc92051e1812a478216cc09505b113ee04b84fa8177024405d40b7812202da34ec7930d390de63cb837886f71e5c1bd518f80de463a139c06f04e509ee037827a84ef01bc13b427580de09d213cc06f04f10af604a82bca32b02548ca44b780e212da0bcc06d02f102d604880b48167024405940b9812202e234dc7930d351a8e3c986a28d3f1e4c34f46a18f261a822c8c7950b210216035808486ef1e5c1bb437d8f2e0df21bac79706e91f0e3c887c28367024c0d941b1812606c20dbc093036d12e603884b8897701c425d44b580e212d28e3c797238d470622a91c0a65f01448d7518b80de462a996c2e90fa14cae9598074a62f0afc98b53298116042c0de8196a64f1a1401a53258e3a1f42991c88910e724c4439525181ea4942990c7190ed5075e20582ee83ab075c3e781d4a63f060421e531d85fe03e4193483b811a07ac1ef883b032d4a869508202a6371cac28d52ab83d6019c1c592aaa6331f9c105531786ba092225ec071097920ee41d82aea5931f8c662486b8ae6184a41dc86b107548a693688af921a22ba42bc30900ce07ac964885724514c563e78436915707a442dc38510b5215e42b893d1155234e45888d2a627202c41ac94910690576084815ca62300c42474ca7994e1f74654530f8a8e4bb2986c21b0499219e43382aea4bb01ac02880849037150c36940cb9036) (ReplayFast.packedGroup 6 0x1a3a449c097012618644e2439182fa28341c8889312fa064c5428f6b0c2e425a7b5ca0d02fa0e44449897d03262a144fa80d901ae025c04880930c2615b4824842d159a10647b550498052006c1eb81549127224c3119096a07b160c806c3631d5322344794abb812202540498f4f20960b0c82649c58ada184a449c40d0122024c0ed439191260e441dc89a707ae4a0c4ee4893872227d406c802b0126224c13989a710d608c41eb89dc91270afc00d802b25150e464fa89bb15760e42435d049071640321c8c40b0772024404a83d7134e2774946822f046a0bd43948aac82fb036406b89c5298e21ac81e842d0052035c0bc8157012605f42ea897d13ea0d1483893ad07c622844498fdb02f63aa4a6883910516269aa68c7a515994eb601480d702f2025c0c98a85275a425e54e87e1159941c60488093212e41c20bec3db12fa05f47ed503d90d6271401480d702f2175481e529d8e4a0bca81ec9f515771064566486b90d64a74a688abb2079533e48c868ca07b105406c80cd067a537255dc9c5298e21ac94e94cf0f96025c04a903d15761c4a81ec0d7005205e404b80930326535255dc0d9005609cc04994c9083226b481e87411575537e119944ea9bb1f3c21d503d8dca09748314fc5812202540498f53207a070c7e254d190d65344a6dc7e3158f1f7456354d5a9a615cc2d88614a9a72a2c20c89e6a7ab14c49ea54cfa99e259a94ed4c7253a4102a68c7cf0f96024404a833705e54a7643580d701b210b494e54c181b2033419e529d9fb63f263e7929c93870f5c21c49759ed63f22435c02901ae05e42e894c712ea271406b817f030a21ac06c842d0326536c21c840929a2534c4e1486b8052035c0bc85d110d653527edc09129ba3daea608fdb03823daaa6ec09101263f22820c7dd13053f267e49040a9b70244049903f1eae070c7e354d9a65e10faa08c7972821535e4788582a9ab1f9453f54d38782262aa68c3bd077e2612a67c419130525d63f2897490d7025c049886aa99b00e403b92ad1255532e04880930c46076aa64c7dd13f127164e28969298f0244049817f03a93d860e181bd1ec1271606b80d9085a2712a61c7cf087d281e3f18a06938b530c4e294c5881210e24e2d4c301ae00a40bc85d5141a278c4c683bf298a2712501c7e5140527164e2898d003600ac21c840b135e0924118908aa98b2634048801b0056024c21c8409081627144d7824904623dd40df904ea987284c1ed8a0c94271f745094fc99f92070c7ac54c1837a06fc79c50979f3206fc84b54bf862e088c13a54bda58252ee91b9268a9730c44a594b8780b202da5bccb95170e11945bc54b7845208ac3c754b5811a0bec40e54b3843609d2a58c5310896129497b84eaa95f019c10887e8a95b044493154ab811e14cc48854a98542524c88654a7861207cc45e54a581de03e473854a380aa528608082d5016d527e0fb83f3036152762a284baa9371c643875499861e0b4ca4bc21d0579524ea498ef7051643faa4acf9d00823ff2a49c29f050a0a7477254918fba1f8c6f84a418fc6288e3ee8d4c942b288c50a84671481288e23484631445523e28084ff1e754efe9df849ca91b1c5c38e84faa7a314ac26493d10945522e01c8501013d522626484a2a90f17bc27254858d8a09eaa41c82f1022027aa40c0950632039aa3fc71d0e2151f608481111e5551ee9578248a8f31fb4400526380ca498a96fd2df254951de10a92a4a8eb017c01a54738d0251c63da878ea8df0cd4205872b01560bcaa36c5390d52127aa35c0e501aa09d400f8084a8d31d5c196546783ea046c0bc54658b5a518e2a184baa87314f4a1c526783c6499c0b15461869210441bb545f87e64782a2ec3110679516e08080b6a8b310841a883f6a8af18a405881dca8ab5154a2b8b570dda320aa2bc6f70dd22d4aa2acc8d16aa1bc46405453862610b2a28c5472349513e338868ea89b158c2c1544b923e244aa24c9150d1d49f6338927ca88f050c1bb54458296510e1eb8376a883187c3e853e78f621f0a55cc5730c1d2ace08a81b095232ae454893e70bce2acaa1fc31b05b150f638c87d0a877151c3a7543988aa12da548c7e1152150de39487d0a86b1c7c3e854338eea1a4aa18c7210ed5124633e823d0d39121e2438021092150be02c8511285b113c244542b911a0d82a14c78b0d41509e27a93aca84b0d2c1fe542391d6245434694218ee61602a0fc6390bf150762b68590a8370f5c1be541982e2505e3db85c2a82b1edc1d854138f121a7434d805f08a21222a08c4090fa1503e2048376a81b11fc350540ba3fa4a62a04c7b702e20ec2a03c2b523a5501633c870ea807186c27a860ca80319f401a53ff920223b42c152f38cfa19ec01a433186624bca9fec4050fa14fee43988a2a7f304bc0e353f7866e10ea9fac2b50e214fce0c581d8a7e319e434e53ef856a0fda9f6c3370ecd4fae1a183e6a7d3023c04485530a0d4f9e3ee8ab8a7cb15942fb529386320fcc94953e380ce230493a922b27c322f40068264a7bf023c29a8910a7bb007412453db8c36184a9ecc44d09b212d29ebc05901693e5607b80eb01ea3e529eac44b09964f4e24f93d1a60e01e29e7c0650b3224dc8e58164a79b20a440553cb85fe106a9e4c7970f26093a9e3c03f01ea0a842688078a78b))) (q (ReplayFast.packedGroup 6 0x43eaa15c9af289d48b61a082350ce2513c3d4922ca853037c06e87af0cb94eb645a846a93d327a4547825d132d44769f3911d13d21f844fb511d81ba037c2ea865d223a1f0c3d693cb2852126c9d654298bd24e5a9e5ca770fc2299a9d6cab70fc22a3a9cbca310fc2287a88ec07100de01b48a69031070a447277bc27d1ded4db62099456a6bf100421d53378c3a1f42989cea9253142ee037806b26264cdc85d828f1da14cde037806b05060a6c770531380de01ac7929121050243ba988c2870502432a977c72904864af6a148374a53b01bc036834907654a2e038806f0dce126c88f528380e201bc921c6770d9d465e30184faa27b201445f84c925dd4446385870d0d9143360f293ca8fd71fac13250c38f121e3411650c1880a0fe2828c0f103da07042f78fb52626414285bc61d03b942d6108830b04c942be99b88e0916f22dc46750898a8a12da83ac74b0cfe1b22830c51120b7113c27d505983ca490a828c10b03820662303c607241941369058272a09302cc05b9041880e465a812c5ef033940560f4811102c9404e0f781092765404622e878e9fb7182432c4fd9860609aa7ebc05d0b1e123a7e3c11f0b7205e27e2c1c915653e8e0f48111037a4af27cfc0ff01093e6e242805b0d413e660e58ab29ee7104c0ed93c31ed704549064f67880251627acc06f04ea00ac0734f5588021f427a5c56b1e931edc3c74ee98ede1dc481e4ee78c4619b276ac3cd28c13ad623394229d33076c0ec8055016d39d633c9327287e1c3a551c6770d352a2e46c891a949b1a7434d805f2859283631885f0940f104c39580b105e5280e238847d006927f600e931093db016405d49e3812e02549b649afa85624724c6c091012a260e394824305e90e464c189bb141a0e445034969a72e01e21c8c983137628345018983137628344f1898d077e03640158273072226bc0be80d7012225844d6896913fa026c7a58f7f071610b47cc49bb872227043e149839306179c4dd49c181b6036404b80950f061eb44f749bb930625844f689c1072226ec4be8a4d14bf188475a4a4d82fa036406b8097012202540498a4d01364c9c52f8a8b1509297e5568a4d01b2035c048802d0036224c52f848f085a2b3423484191f3d2a2e0c98f491eae0e0c2168f5894ff10241ba49839382260c84b4a79846629aa4c1c5d5130529ae86a9015070a42da4fcc2330d29260e4c18a6b0fc229e24c1c9f9130529460f0935e93f310341c880d901ae10b421c49f58f5a1f0a4c1c59313da0e440be80db01b2035c015809313ea195c52887ad04f610b44fc8a7f15161064a69819313052a2e89e9025070a444253fd07520220e148304a5187221f0a4fcc9f914fe18e455149f98c5e18d454549f58722164c3e180db01ae025c04987850cba18524f6c9f513da1f844fc49f59382179c4fa49c1938253224d6c621135927064e090b51cea41041c8817d01b2035c04b809501262944309842d0f1210e43e6871494a31f7475a8a8b14a2064c06c80910056024c04d82731d313ad604b80910e3a148273ac9c10fca42d482686210c2e39d274ccf571e920e147a84e758fba260c3ee8e7503262a2a73ac7dd02fa036406b80910056024c139842d14a2026c7734ac788d23e6a499c93311e2160255dc8f112652a9639087d0942718a429049ef8e2a1c5c38c874e93931d043b244359fb23f1c0df8f3687230f6c1c8843513912746a6b888a939326744e0c7dd138126b63919088933b1f8c4b38ac6932b1a3c4c7c9191111259e2058091012a0cdc94e496586820d8a21ac3db072210d45094961881a532a435cfd3037e3cba21ac3db072205f40488095012642d421a886b12ca25847b39049112618944ca898f0326026c7a9496580560afc00d928b12ca03640158273012a42bc4b390c1051243224b3c093012a412c06c802b04e610cc4e4496581b200ac1398095046226744b289671daa0a6c87b49678122025414089d11d3239d42198ee91d6a0e2c0df896692cb061c1eb8f6712c9267604a809320b60a0c835498b8fba26b2435c4350f9605f41ed839101b200ac15f80cd012e024400d8095157610cc19e93270e2609343a0886b07be262c4f789990dae26724f7c6e50de22a924c5cfa3058a4382435c2bf0056006c12680d904e60244049886b131627bc378823320b121ae77382c510d64142773cf491ea20e2c7ac4abb886a1f3c06c80d71f892746140827d1dcd27267b58f7312cd26169029294886b05f41ed8391216a03640158273057e006c7eb8409085e10d4124898512ce25844b2818d2025261615f801b00563f5c2048249086a10bc3e6817d07b60e4485a8097012a27244e88f671fb60f7c99389851575274615f801b005610241248435085e03641399049030e224c4f38995202627424e4c2bf003600ac1248f5503262aec84489c8930b26141188237133126164c2823313a527264c782311391422604b80910a413f5e86182bf01b2035c0668719067a3f16216843a9ecf02547e28f67037e07047eb4f679f8a024404a8f33037a3d9a7b9c091012a3dcc0df9088a187025c04a87d10efa1c527aac091012a024c0c9809b15763d541608f52a16b1034a6590718fca41363ee8aa2a02702541188abb1ed60f7c85a8ecb050e43327b5d0c320260e2c85749c58dda) (q (ReplayFast.packedGroup 6 0x8c00c81bb037a492c059503183864d8a7ffc019004a0dbca3d4fbf897e009c00c84891d1d3a160768e8491931a6c2cdc7890b210f5603580711dfa3aec25f802700323c647df86650b361f042f083d51d1e1234941928a8b3701ac0388f1900da3a7c75d8fbf0cca166c54c88c908be3a3a464c8c90df6265a7dfc07100d6164c06f80dd1ffd23263df88c909ad3a3e038806b1d1e3c3c78c84cd1e393a3e7498f1509823c920e5d50d039601c40358e8f1dfa3bec2608f009d1f072ca86818b1d1d3a76036806b1d3a13047504e93898e4d4a50ac4bf14293a3e0358e8f1d253a6e1bf816281430b1c0504a7b8c7e243c41941cb8396062c74d8a7b214e01ac7494e9b94f601ac26484c71d291fe63fc855c94f701c453d900100e201aca7f8e9094f7062c0e546d181ba008c90684070365190e479888d06d1072e038806b0396163c7468ff909923fea0e5c06b1f7e072c8188f0083971b447df84bf14f601ac31684c91d1a3ae4332866d00d601b474d859903e214dca858a3714ce1f440e585d51d4e2a64088815f0fba20cc48786429f7f01c48a5806b00e23efc77e4eff8fba1f8c5614a7b897e28dc3688071004e00643e5858d0912188430d850d29ea3bfca8b914b229241cc2f78a7b0cca426a77fc06b0f96009c00c858d091228dc30d94f50a1a18847808eff1d4e17bc53d86651d71545e2649030aa2b03d414382fd1222498c3ff800300e9544e95692ca9caf39742678e56aa230854129550f86d254264c78694a4e30c0c938539185024e42a83c323050e42e2a76c6210911492e75591a7880a06c252bc7250fa128de01380190f2a1e4c24646d1aa1a492c03586d103163c0a368d24b2a0e5434a8486d1097e01bc035866b146e13040c585db1db237fc77d8eb92a161f4452b830905fa3be42188eee94af13040358efb097e009c00c848909fa53b407d806d1d36078c2958061247d28de925950d234d285650a8a3708ca295aa84d50d2a12492aa86d24b00e2062c7df903122953efe03884c91f7d542e0138019091a1c9c244550980e201ac0c58efcaa0f1b44a82d11d1532540e3ee8a9eaa030e2c8ae524b80e201ac9258e91200253fe2699002a497492c26490a6a9e70a1c4cb54ef909a082aa75c5db0911492e03594eb1d25085e10c82170ff51b46035866112aa1b449258e92a9a722fc93a91c9117a002c0af524b8cc2492a9a9c4c31e21492e4aa86d1234f062c0358f00a2cb19dc34e4ef79dee3b92464c8c9128944ce04591a6a1c70c249724f998fc22b22368cf990316255436890a789964022368c95500e24002366c6d10f061b32841c72b239d41160f18f289f3325547cc90318996454a7ccc0712295072e06e80230032072c7cc840302a92556038806b29a6255477e8fbf89a6453a7d7c5930bd52916036806b024e063a4aad4d300e201b40c589551f7e29148184955a9a625540c584d300e2400c87184bf223a155c2a794d312aa17ac2bf84cf01ba033c0388023003200ec0848a45214e45940f185890b1a3a147d79045037606f405a90830a2218340d950458076492c0994e8583864d4a522d0e3097e44742aa854f29a6062c2f5879501be037432b856d0c3216447428a4522661f42522c027003229142454e859d0a1f945244e858f9a15b430c8591019e0064a7790450a2202cc2028e84a08b01c4290860929e63d767ae904503823dba7aec1c3037a3d72a77c7cd080e3a14304851103a950fe4149268948b1e4c3e887270e422912899c72329dd438e2c98955099e534c2a78557097e01c4037806d004e0064012818b0b9650fc2468e8f20524454084909f125e20ac8e4880d100a4b2c92890e3226653fc126543fa87e133c269807122cd53fe15f82e112563e92a1fc7930b26134c038806f00da0064012943f223e40cc80185af0b4e0424854892f1056472440688052596494487591370d2e1e3c1b58249057e0b844958fb0a9fb13d4387495b87160c2493349558aaa153ca69806b00e23c6c4aa854b0aae037c06e818b1d223aec4ad94f98b2619724adc06b00e201b474f81e3021201bc76f926306120bf478484331de1255603580711c06023c045895512b63c5c75587230c1253d2a69c4c9098e152c2a780df01ba01aca1f8f0529a6164ca7c865aa9f7009c00c87230e42122aa7cc4c7099201ac0c58e9529d250fca7381e30bda04247d1815f1d6220ac30488cd1e4253de22584e4a95b07a4a5654f581ba008c0d9904124193a960aa818e9d0b186c06e802327b614840e681b09d0739bc7428e6d037e3a0a737ce6f1ce207047524e6f838606f473754f38fca25e2a78c2370d2953be3f28abca6a7027c9a98132a9db01ac044808f12aa39e42888efe92af498c2e58956a9d701c40358e95098e3a429e9c015000a4f4aa74c07100da01ac75184c71d3d539e038806b1d86131c75d528b932e27a654789e9251544761ed911ca9cb0e144c354e38e421a6aa70c6710d1953762b19202a9af102ca6ac337087d534e06f80dd0cb95346036806b031d532630d94109fff197478d4e8f80e23a3c26484cf1ffd3a3e038806b1d22130474754c78ab21f9c2ad54598f62515e1e987c2a87f01c403593c122f6134c78d53c18992131c793529d8f620f3c94e50fb88864f0285cc07100de01ac76f90b90526) (ReplayFast.packedGroup 6 0x95c415880d245e04c212bc1e301e600ec084815d125e096412b84950932491224bc0f30996132401d810900de01844c39121092e43ba4c3c0f30992037c06e806f1f0e3de496587ff105218cc49794f91f7125c62bf85ea92db070c0f180f32565125e044849692d7132426590ac892f084424b92cb092a51e224bc2110502022407592cb0ffe20a492794af02be125c062826492c7072c10c83ed12b2132c26490ad0432132c26481cb021212fc4b1858d104a25ac319892f223a3eba4b5c0270032122427e803b105620341ea8fba92c7086426584c912bb13148b649598992131425f80df01ba009c01189590c2e18841c486230cd606cc27d90a122d641ec8b485990bde3e8a4acc5db097e131426484cb12b2257c4ae913892bf28dc72c495da70a542c8b649598ba2198426584c900760424037806101ea256403a87ff100a0f44426898712a6264c0ad84950932082c3f4891104be42424acc06f050e44824a2c57d0f1d23ee3c2878d076d209e27e84888fe30104044810903c60f54076880f101649943f8891104be49a2194c0cf004e006424580b706521a2415f882710a208e2412c0270032145c412463383e216640af4329819e009c00c80b5091206ec31942e985d2133c268917685d3458c2699166858b15fc244421984320b1403890a500e2134c85442c583960864038806f00da03cc162832905d2078c80d902f203e15349288805109a0832174c219039612fc038806f00da23ec88d902f226a494414382fd12a60ba247dc219039603cc038806f09a61534102884b100623ec928911e91f701c489b46338afe04ca194c3ed08660ca22a6c6610a990ca610c863309a60ca40e5894502120b1447d494580e201b481948fb80e24a8c1c5915e8c670b1410c81cb00e201bc036914b223640bc08484332a024a8a194c07100de447a174c1e3021203cc01d80610ffe20044028829122248bc426892f026608142c9857f0cc218cc88e85ea858b08640e580f301ba033c038806f00da008c00c81bb038606f4162911b205e3eb484081e3016606c415f83dd05d249ec16a90e922564b2c108830325bd0ba601180dd03620f740368071205e01bc88d91350652494414392e50ffe4574432949f28ee44aa162c1cb0376086426784d305d2070c03882c51f6123de01380190c3620962c684888da3186c29042c5858a086436880cf003202d4059872b01ba008c0d9861b00e2144472b87d08da3033c00c80b501661cac06e80230366186c25f851b146e1f42194c07100460bf41848303225e527c89342e9837a06ec0798071019e01bc03680610032387c7ae905f20e6403c83c80b503c6145c288851920fe4e14047852920da494417e9222858b08640e58071097e033c037806d00321f343e487cf058a19b447b8329037606f447d84cf0da23d7482f9079016a02cc28882dd05d241fc839938520ce414c0478529201e2094181894c91f701c47d6893521010ca616287cf0cda18b419446d18f9a01c401380190da224d43048fa5236e53aa47bc7cf058a19b431681cb03860ca620682190bb617442f3896b12da25e42b1879d0b3e23dc47d88eb128a1efc26891dc858b08640e5812707da0b144b18099038607544ac854d00de01c488d895f12ba0a1c19482df2269258e1f682c50396049c038896303aa3d747d6854d12e1258e16287cf0f921f3410c81cb1ffe25742a68997270a20924aec03b00e201bc036911b205e420487481e3037a0a0499542c5843201c40378935058a3eb47c1854d12ba53cc7c9495d8f9e1f243e6938487db29140e542c58396070c3e680dd00e2008c4ac854d081a06c420283ed12c60b148954959881a25c249ac0dd019e008c00c81cd234e02ca162c2c3058a1f3c3e4807106524e148674825aa0e01c485c8281219d0ca600c802506de092210cc07100d6072c77e82191d760ca478c866100d601c40368e9f03c604240af92651096380c06e80cf003203ec102909b0376070c0de8e7b1d5602d405993bd23610ca6035807100da3a7c0e582191d76078c084815f24ca212c78c80fb0a9a08140dd81c3065239ea2a6c66512a90ca607d806b00e201b474f81e30212057c418887f239201bc76f80cf00c2006405982bf104a3bac19482d50aaa1534778895905fa032a412c0fb00d601c40368e9f03c604240af9265109620ac93c806f1dbe0374011808d0606085493192a50a960f7410281b1037a3aaa194c0cf003202cc15f806f00e201ac76f882505aa3b3c778827d05fa03e419443d583860f52412c0cf00320b6c059446180820f56076809e871b04cc41288388713009c00c861f29d9086603580711e320f540e584bf01be03740678027004600642ed85e7043219ac30b86210c463c6c0d9848909f602d47558f0f1e2e39ec02490508433072c03580711dfa0f543308ebb1e3203ec84d8fbf1c0612fc06780190cda1f44316950b1e1e08640dd81c31cf602d439580b28433072c024806b00e23c6407d806d1d3e078c1ea8661021201bc76f8061040a212c4129265026605742b1846107120e342cf88f7126a086477f895d0fe1426e035807100da3a7c0f1810900de3b7c84d8205109649949d7842f1e11426e038806b21353efe03580711c063efc3108723270a1daa84dc1c31cf60374067807100d6)))) (q (q (ReplayFast.packedGroup 6 0xb3c43888871de21dd4338836115221f8c1dc89f51d813bc60468089046e0b3c4388917110e271434786d50dd22a4476087ad0f860ee41b0834128b22622760c71d149526c638e89b09d7f1f8c4dc49c5846a27124eac71913aa1f7c4f04ebd88060fda75bc6db29bd3ab618882789d3b00bc00e824e9d0b0e5413b4e7f843609da73ed3d304cd39de3c586ce9ce719e438d869c9ce352343884e6f8f1a0eca72bc34b08060fe23f5d3d30fd5387e108827f04c50cae47087570602156c27e933d0655380e2a381ff0cb52bae10a8fd895cb016c0aa4ae38f4e1e743d18df28deb1bac37a4ad189920ba2567c7b50cee1b22549c7b70b7a0eca547c6f51a861bdc5be46f58df21bd45dd4a7388d2119c5bb4a579b1211a46b346078246181a522c06b01fe46ea4aac111037e03b44aa4a3d81fe4eea51bc21d049926462b6860e930f07e455949718d0600d24b6c44509fe13924b5c42d08020ff24afc309070246d24acc0f300e9255e02584cd0d1611b24aac1e325424eca49ac53f0c12196a412c40f25dd1fc638e868509e61c3a2abc5570fe22b8c11a8ae48fe308c41198aea8aaf2b3c56d823715a1143e311841314ad0eae36686c907561ecc0bc4499843609ea24ac2b505dd0fb6188827487d701640594389804212d212fc0cf00324e7405942198c52077200bc06d002e01ac10c94e91d41086610c801700da1324265903684af01b474e84c5099240aa0e5c6250b2104c63bf877b0b8504b62b2858080c30104818401783960fb410c813112b20fac12b8017098e01bc035806129ce3b9479085010fe1005e10c81cb07da04c44ac83eb04ae131c037806b1dca072c10c83ed026225641f5825729ce12fc4ac8027003212642ed848909fa072c10c83ed02620fac12b950b071214843308a3700d6005c096825f011e022c75689350fa1097e07d81e30a5601843af87f8825b072c10c83ed026225641f5825701f6078c25f8a3702120184096808f12be082a096c06b270a3bca00bc219039604241f6813112b20fac12b852b093217442f384bf004e00642ed848909fa143c24a80fb03c6198403080c30aae20cc427815d040a096412f8017025a26422abc21901f613f4330852b11ce15742a6c7e30fbe2b22287c0fb03c6198453a850f02bd126610c81cb07da04c44ac83eb04ae14ac08484bf004e006424c85930b96175424484fd29ce078c07d854d02be2a64287c83311ce1f8c2ae44998432072c1f6813112b20fac12b852b097e28dc084806b09323af4738808f104a143c4aa85550aae07c42cc8a7324c653ec17e93851d6d143e098821900d6037c06e8a670b32143a24cc1cb04320fb4098895907d6095c2a68a670b32072c10c83ed026225641f582570a9a541212bc4bf146e01ac013801904ae1234245858d0bb6172c27e896d12e23c7c75f8e7d0a32126407c895689330424035849912af4e1477a449983c6112c298808f01be0374035806105fa25ac24c8599119a3c8c4ab84e492e301bc0358ee092db006425f8027091613f4246857f021201bc035804112da3a14759496d803212fc013848b09fa01ac03087f11d7d143e32e8ec084af042425f806f00d6018401380190a1e02240208f1f1dc23afc298844b03c6070c07687f109fa12242bf85db0bc204cc12b882110521fa412f815c8fe30104044810903c603b43f883d492af17b432b450f897e0424037806b1e3e3b8475f8e7d0a62112c0f189571dea143c0af8833118612943568f248a1f01ac2c985991e46143c4128a370bb6542c9c24957897e078c0358f1f0a62023c0378ee10212018407c82fd12d6257c2c985991e464b54287c825146e037c06e80cf0032195c88e85eb0b1211fc30980b7126a50da1f5c9590262072c0848219024e12fc06f80cf00de01ac013801907d6122427d857f0b1a176c2e589711dc23afc0f1896d1dea143c17e80f91cfa02dc05a841303b2182479185370b32255a4b8c21912e228f451c859912a925c6038806f12e125b600c84bf12b2009c1f5848b0e3612242c6896c92e3153c2a88a671526126c54787410d99143e02085ed02123afc0f181c30266208441488350c66066479186091d5d0fae25f8959146e0fb4286850f270a0faa3f8c80f101a499424c815f019212543f8496d897e256451b938507d90fae4ac85110262086403583eb011239f42638e8087d704c403583eb29ce3afa1f5c9590a2213f409881cb0212086406e806f00d6018401181e307d639f47398e770a5603ec2a682fd12d6257c2cc82051cfe06ec73784618c1206ca1f5c1e30262072c084821900de01ac0308041038603b42309031101a153424c8ee105fa3bd216cc3eb05b125ae0f180f924c5258e12486a0893320ac24c881684af042493189110b26208412b495f9096211c9328911093312640af495982623a3a24bc1c3065303b49ba425792e204ca098c219099613240e583ed00de25644b1896b0262448412b80f309961324262803b021212fc030916d217643bc03a82110ffe200419488290a2224bc8bf8495011e1fb212bc06104ae12fc26284c912be132c067916d05d64e1489c425783c603cc0849251050e0bf43ff88031052493c497849b09324f82098c4c90996125c7dd84cb099201bc89081c3011203cc01d810900c20064012896d00ea) (q (ReplayFast.packedGroup 6 0x2bc2a86cd4f2a0f1f8469d5353a7a24d4aa82c469284554063bd877d0d9153fe2cc8f42a01b40342c354fb924a23029c1d383123553e611a8b48a9eb007c92054f38f5a53b61ed87c2a9d7314c3ee8c5093a3158c4e854e986821ea43fd54e784ba42faa6fcc830db23222a00c6a30d3a120ca0054af86820d82a54c98f06d14ad695a876aa94f1ed41d9548d93a225929b1cfa126c552163de868ea8f70aa47b345098a122a2c34954778e5a1d9aa2ec3b90f85511e02b80baa88b0d041de8360a83f1f74577501188b64042a02cc290fc2305a9fbd1650d9a1da4567921a968308d45a053f183c6498a9f4c7911ea94f863da86c892c700cc0108962a7a7026c28453d18fca3e7a9e7c7dd19094ef61918766a77708dc04d82ce9f431f947d053b59aba1f846b753b39bda1f846ea53ab88020d4421083f892c711742278962a74b015c05a525b871e496c4b2539d9236247444688f106ce1ddc2c2538391e2161a7d1cfa326eb1f843f28d90a6c72ce43f08b24a6a732443f08c7aa0cf4814833533d8d3a1c1c3b15311846a513a977c46923b94b7e3d986c8a5670c843b352a188164fda47ec8fd27c9325694c836306823252945c6fb0dc62eda933c7b30da52da61de83c116d1494631c85f09b2b18d46ca524ba4961f7c3ee8d8ca497363c3f18d909aff35fc3ef87e11af535fe6c787e71afd49169229247a48e1f7c3ee8ddca48f49146ef87e31bc149163f087e70fca37d28fed1fd18f2488e3ef8c7ca3fb1f843f38c8ea3e7008412751bb805e48328d8c12706c5469e2ba8034a32b188433651698b0a458e478891aa2931174227869aa27b11e45515139876244de0fa811b036544d649f920511d60d8c3bb8582a25f19dc3d686c8941b15945065127806a0d64876c5770f1d43762b290dd27c9190e3218584a1bb47cc2c050cf8c723682863c0fd25b14316443890091fb23f49fc50bb866e1daa85cc5410ecd429e19a82f6a1374fac8fe9294a0ff04bca26506d88ce4772834c05f0a49419e1de8964a0bf120c561c2450d412af659a812f1b1915362a68ac30fba2af282ac7dd0fc6323a829c7df191941467db904b8fbe1f8c64850319a061f7468050258f22473a80fc06524cd406e1e883aca01f137c0c74fff8c86161a7ecc7e118b93efe62e87dd18b53ee659a87dd166d3ede64787dd19193ed608a81549f5f389c73486651cc93e8e6be87dd1afd3e863ee8b269f3f1f7463e4f938f321e7c61e4f8f8daa50aa7b9c6231ee53e3603994a89f0f07f49d54f8383d6491a433c1eb10cd22ae14588aa80c303b40304f7981ee44f242dc28b10b53d7e07e94689e97019ca534eff81ee4f4277ac1f1279d3bce29c93b49de315149d247fd81ee1ff2522c0911489125638f84948143010c0504ed585164c42749c4cb1d2539d63e68e749d8307b48124ebf8f2a3d2a75ec0f11f693a162b3941e954f1c8c3b54a8181e24e0a155c3050555250607d8940927b03e449e4a6f8a6224ea322c1f30c8924de0348936926300e44984a598c3a29ba52ac2251d0925b6294896c926b07e449a4a2983f21182502c411288d0f5602083d493ab040ca2e49b5881251124d9c6d5289d26c618f9484931b1c849f8415d80ca0572495c0eb125525de1a58ebc91b31c6ca02460783f2181a16cc31905b11f56207898c8e03050c76a45e3809a3e7a283c317232907164ea808b011e022404685e30e321c7c38d89b5154e08dc167886d113a291c5028507038a3e347af870107e63edc3ea8fa0838b141c38c85e30e362a9c4ea89b10112023c046871f136a08dc167887511b214242328a2908d22964436889d148e28148f884fd011625dc83490c5038a015c31680bb0bea06a454049778a0e1c642f1871b154e2754044808f011a1c7c4da8237059e21b444e8a47140a022c38082bb12ee43b482a83f321ba1f563ea8ac48a0f1c642f1871b154e27544d88089011e023438f89b5046e0b3c43a88d90a121194514846914b2141c43691f101161c1452a8f53136618b430485f5150126ce044808d0bae3e3c33189b294ab1c1438c85e30e362a9c4ea89b10112023c046871f136a08dc167887511b214242328a2908d22964436889d148e28148f887cd0116071431685f51502182482591d912ef015c12841c5811e02244d8808d136a0b3c43a88d90a0e21b444e8a47140a210c8f884fd0116175c4d981c514aa2a0433185f4838b022c044808d12ee02ec0e280570cca431a54ac6b10fd526fe4df8a9494df06a43084a558f9a1f2c0d4860f0f1a0ff2523c08b011a4faa516c547144b0c6c0734a178a8616b49ec49bf8fc22b1246dc50910ee236a2f1c71b0e3e27542f188db10ee1f7c4df45e393aa26c438d8089011e14249f489b30a0e154451285e30bca285a512c9b127d228b44d945e388d2178a4dfc089011a26fc55788d5846e0b3a2f1c08f0112178c512855108c6141c46a88ed23ba174453745e38bc6291a516c9b1011e02242eb85d90e36291c38f8ebf145a1544232850711aa245c52a4a2d8fc628b275fc6eb0dd228b252ac695046e3afa523c7e3155526ce4d8808f0112023438f871b13662a3411b82cf10ea2364284846508d228842ef8a549487086c13949b18e3626c438e8a42936326c438e8719148d26c6760871f13613b06044808d046e) (ReplayFast.packedGroup 6 0xdda12fd65b2cda187412f9661081a28140a183d7069e075421c966f83ee4832b30c6290c3a2634b378141256e5982b37c61d0c5259b44c6840d04be07549ee920d03ee10eca4c9660a7bb00bc9ee566dacb6565c33c86290c3a26343909661256e59ae02f869aacd3113c01a5667972609746bc566580162442b31c10902bd598633c87210e221c543a1896309f5562e19b82f684bf5984ac596630486015c20687210f261f4420680910c52097c05b80d301a2035408095d108760f2c2165663ab161034b2b81d328355986acb958aa2e314cc8b8558b8f261c84206939f2b15597e5ac87dd16ad562e390958b2cae18a4abb80592cbb122433d869cab17595c30e86292b16596e39090baacb30c849f6558b80ae1c84124867d2b15595e2068aa4aca3116c27d558ba572015c12480332ca21c52a8ec7932a3a1e4cb1a958aabb70344aed413d882204f2a0ac17124125054b2ac31d04e95596ab28612aca71664a565651816e035427d564f8cf21c8446c8715043a58c2a8ec3491e9135c66b8951d1ae559360d1860eac971f845bd413da34258ac09e56498f6a591eb14878e827b04f41bb5645807601dab21cd490dca2e12b20c44d2c553b56390963111b12a7e54f8ec91daa42cab1fc231252958f61d9963b823e1e3a9e0d629075d46068bd93c1230158e626384d31df958de2d385af238558d63db90ecac671a743c58374ac631c543a282bcac5f04f401a562d8cf21c5495b869c839b07343e8562b869a0d3c01a562986a658a2777cc19182618bc6074a9f953e3bbab14c3550069589e75185991e39545618f82748edf019ca8a45818ede16026cdc6351b352a7e149827d1db12a1e54f8a870c5e29dab12cf05225a0a1c88656238f6e15dc1aa878eac4305bc100561f83120752904c7b72411284e0588a12ac3b05c41d6561b82860df2a0cc78d075d505ea0c85ea9ddf43e476a8eee82ef05dca0b5493a9260a8c14f828d1dad586608b81190f1d577e3cc95deab7356e487c828f1ddd585e30e860cac2b0d0c1a08c9290cf08544335613976609746ec5611814e076ab07c57b0c1d58363cd8daeac171f7468755b985120a8476c55438c461f42941c71f2c1a582c3c982b50cf21c7c38a87110a82581caa18787012e417c50384f32b72554494191a4ac1b1e4c30e8f54ac170ad433c871f0e2a1c442a080970f2613ec01382b508261c7cb03937707f60684073832f05e6073c3e8537788464ddab04c71f0c46473aaa1c0970826474c1fb81a10352108c07380272a8613eab03c413014e0cd41794b458de22d12b02c7b30d955426a848360ac07239c2ad56018f321e746d955ff8f321e7c67055fd8352184aafdc7570ff157e66108237191157de11b8235168d57d622684b8abe71bbc37886e9170157c600b8a2aabdf24fc3df55ed8c5a3b9aaf5c7b50d95576623495d8abd31f7c62755e7984a08dc64655e59a9e1f7c6a555e39ba657863ef8dceabbf1e8c3d28cbaabbb0f6421c55db81aa197aaecc4671a35575623395d4abaf1194aeac6f313f135c62b285671ae1574e3ee8dd6aba3479c21f55cf8eba49fa4d7c9af0d1d57363d9878f12e31a044b855cb87a210e2a9bd5370069302631c8c08ab931bc45da447388e61642ae3c033049957163788b48ab870c8c16555c18e461492adfc57528e556f694f8558ab771b5c3788baeab731c8c82055b799a256d63ef8cccab673aa42c25583ab06220aa7cc23729f156c623484671a292aee55d85849217032c485863eab5f02bc10c4b3f846a2cfaad6c19103b153e6a7c8bd8ab5718a4ad554578f5a515a6ccc6310c6a3662ad5c723268956a611b94f1059e569e43b891cab4b097435a55a38a7e195a178c07105e15686019857cab3f08dca57559da73612f2acdc469025a56668b18694ab2f0d2c50255959b7e1f74a9c55938f0e53b281ec3410aca40f2ac8c31f2099563e34d805f0491563606a865cab0f561c165558b8aea4682ac4c5470cad561e1548976940b0f5c50255858aea1e3aac1d1f10be5545e1a082312a2d5606501869aaaff118c8ee557d8cee1a7aabdc3d128114b7e25592deaaf31c848b255778e421a8aabac8d711dd55ce1e88421080e10e2ab8c01f00661222a38c7930cee51c2ab7c2a901320b3aab6c4750d4155ae19282caaad30d043cf838eaacf0ef45b155658a7e1972ab1d55107ed558625a86ccaabf1e643cf879b19b95576aae8c730c5e319aaaec6350c62317aaadc30f2ab3040419e555787f20fec04a9550aaab024c04a83faaaa7035432b555186ae0d6401a554f81ca035419e5231826648c41024aa58f262a92aa6c33f06c1552e0a281dca36315843bb91b10b2155261188360aa8f1b3c36595458a8a12d289ec7272279550e3c98727208155068e18248a4a3159c92849af8ee226baa9fc05501654ff639293fcaa7b263ca27553b99a218bc65e4d958c6236525a0c237168154e66de87e11ba554de3da86830f1d54d602a8101016554ce31c86311b4954c61de83c116c954be3ca87230c4a3d52a96c627028a164259fc237167d367e31c8d9eaa571e2c1fb55298fba2bc2a93c721154554963d9878e92c71c844b155238e421d8aa90c42507ed547e1188b94a7db1c949f6551d8ac6366aa8dc1cf05e954663f28dd6aa2f0eec1b0541fa83e))) (q (ReplayFast.packedGroup 6 0x3db4896827d2219410e8218295050643e2821d0cb051242ca7eacfd5053e0a6414690b09fab3db413f829121fd3db686890bf050a436a7adcf5b038206f47b64f5b9eb6070c8214fc39f863cf27b4cf691e613f369a8874e9f873f7c0df8fcc9ed33f0c0df8fd49eaf3da40de8f568dbb1b74b9a8bbb178a1b545e04b4797762d5c11b8b46ae6f08c41198c828dbb5cdcb9c8bb90dba2edab9cc6d70dd22efab9bc6e50de21bdc6f1554180a25502b9ad7351bd21b846f257358db61bb46f757338de637a21b8c40906e210fab8ac03d2e295cc6150807cae5f00f403b572d84f209d41ce920aae571f743f18b36ae5304440af42b78e9a0adc3885727881a076aa5bd4b705795c9629f860920b55c8e0fb83f324d55c8629f905aae3f078c50a571d8bda06cab8dc7dd17455c66a5b91e0a50f4a1c03a571785fe48fab8ac29300e95c4e2258531093d5c4601c8076ae1f0d141f1570d83f206c2b85c05f006a11dcb755709874a0e6c21e5707811a022c7a95225860248947af570583c64bfc934570385f60cb2b80c051049e0924b7fc7290d355bf6111831704e55bee29e845509795be6125930d06920f2c204805b06ed4f8e9f1849f001e005412954298e3650a2b7bc53b0e7d075e39281d6adeb1f343b556f389ea4f6ab78c31f04f15bbe0978964935f1db44d74bf797ee2fe2b44d6892c524822b76c5290ab55bae02f8250add309bc1244bf7add2179c5fb56e98fc22feab73d62b006a04e41bb56e588060dea1e7c3cf27cd5b8e3e6869c97f35b8c5fc56898d0212c43675461879a0d24b4496ca82a30544a3056e38fba2feab70c53f09f55a1e3cb9686adbf1c749a256dd884e10dab6dc67f0d955b6685c87430e1d5b5e3a18710adab10a421e56cf88125b3ab69c4f90c195b461e8843cad9f0f2c9c756cd80be59a2b65c3cd28295b2620383f90f025b1e38e9040a61703f498552d780c64b5ab60c24929a64782b49c03b021606f407981992d2601daacec4ff12ad542e52a84bd2b3a00cc1ce8276826b404c084882b245e04d2a81c53108961272a68c10b03c20662115c2bd04561c3aa3cc11b14514d0e0f89342a85319e438849918c322642462c8eb11894f2e4e89298a5c327444b24f9981ea01e27c7c2351f1d037e4cb87e501bd2b264028076941f19fc9fa40dfa796265cb608f990316049c06f80dd0cba17744cb80230032264c31a8ac913be17a42f08a1b14c2055400b944d0c3a23a444e8a0f13ca0eec4d44a0f80de01b41d683b3082a1e341a8860f141e064494b4f99932e53441dc80171f3244742f48a1a8b4318740d4840727e515a608485690b41406e0d48a87880e0fe22eec9970fca1772532c06f00da406a4e6c5630b3d1776a3c89970bba27644e6911d0c6a277a50ac0f325c117762ee945d28f24474a1485e913261dec3c2899700e201ac50d8a150c1e540ca858e8f05d22b44749895c942b1e0c038806b0f9623dc30d869b1d1e28541748ad11d2645b24c9c997150e18d43188a648bbb51e44cb8993002e517488e85dd1437286c31a8a30ad8b189c8f14993a8f2265c4c996c0ad8711eca71499395921ec44f283bb132618d44d44ac9959218d453a56c1a23a3e62a81c0dd00463d543e8840d036127964f2863513ed51e63d78a99953251767cc899695331f944cb4a6780de01b43c587830765287ea2586b693d351e403c4997932e540c54c89e9002e17a450f49e9aa062a64b6085e90baa287c533945d0f5a27a2a2ed50328ba2a62b60c3b92a064f9c54c56bf8b3224ba9f7c40527dd5af63d69350ad774fd415a952aa7eb1c7c9fa56b98e4211ec55156b78d8a5452b5ac24f049a103cb41c349079a0dda7afc3011ebd45c63169170acf71c64b3d561b8822586aafec61d2bf9417e395905ea81b1c9ca064a4583fe291224ac4050929028607780a0acb7185cb4141a78c3a069a248c7290921534e201965a865721f41955239861a48e24adc06712b5147e03294d28a3b147c3e5851cad67078cb3153bf899e00fc03b4f7990b2201403a800504c924be7bc84c9239224bc0098003277d52b604594acad6301448ff56af866a0cbc07356ad825e4a62b55c40f0fa15aa602e8488a14f029c85356a78e22141c36945238122025c29156a58126025c30956a38a6617bca7b56a1ac5258d2b4fc16907655a763c2878702495a6e07f80b6ad3319ec23b869aad2f59a430956178c3a585ab2ed65d0d455a563c5878307615a4e41b8800ad231b0c3c7568f881a4f0a4c6c7210cf229344c65617ac2e184c32881f901cd5a363da86ceac8f1ed48c696468ae315b42b8920ca82f505c3c694149b3754cc6cd8dbcad1719f4b3b560d806a0694aab55858f6e5612571cae32c1904f6123813cad13086c9045687869251cab42c7452ce21d9ab41c64715715a062039542acff126c6da567d911a251c3df567b8e821c42876c7b321d92636b27898cacf3024c04a83fcacef1c8434e51bba3760af2b34c0972cd159d60ff83f8ace758a47a4560f8d9a58148e046e38df61b8c5e141a7834e583a7a4c5731e915586b029560ace30c3c18a8710acdb19e439091650e8252643885661949a2362b16c6790d3a59acb1649c98e422722909c05f2426122275ec0451d79097e20687210f26097c3e8558f8f16087cac7565b8696) (q (ReplayFast.packedGroup 6 0x3c6475d84cd1e1e011c2f380fb0cb6195470181fd03f2164c2e48f091d3e3aac12b81111dbe0ed41c58529202a3c5c415870b20c220dc7758e7b037e065a023c7190ed61d8c95a87430e823c6475d819b268a17b446888211dbe52e412b8ecf0afe17242c7865d1d22077c0fe81f9008e3a7c7558111037a0e340cc48d18e321d8c3a1876b003217643258331237a040446888f789ea1c1c2ee48d1a36e121c7398e75080658b2410c7190ed61d8c95a87430e823c6400c8ebb03361e44410860903f20cc48de865d02021ebc2e4852110771f0c24386792ea258b2410ceab0b1a13d4383870b1dd608542ee85c90b1e197474881ff021606f441d8f088bbb2934243458d8c26114e3c294ec833703ec2c6866b08a6095c78b8edf0a520ed42f6861d0c3617f42438eab1ce64c9c0f0805f24f652642448e7b07ba11040df84eb11a2066a1dac65b0caa380c0fe81f90b263c2474f89391d550b7638c87630e864ad43b587410f220ba426990a501e60b743e8858d0cd6095c88d828f076a196c70181df03fa4574871902e876b114c07985ed0c3a186c2fe8487210239cc99381e124f652647d683dd007206fc0cd83b51071114e28685fb2e410b7638c87630e86134c85282e90f9e179c16e857f0b92163c2c4865d0caa40040fe81ff03f200ec817915d0c264204084870b037a44ac099937910410b763e787190ec64ad43b590a50e82095c88d85dd090e13f447b90e913761234229844f0a4200cc9bf82dd132526ee079805d00b240047d6951307a9264e24387190f221234229844f0a4258c4080904891ef1c6402f82df091a00cc229844f2dd6100cb1845dd8e321dac3c88e7300be0b7c2ee87190ed639cc16f87cf282209222eece73047e55c4b1b962d09ea195212bd4b91ce6095c13d801f0066123212bc7910f621f0c13a8a55003e4d8200cc5e700e2009c00c8719132e447450e87ad0f5e17744dd8a1b132623dc2458e8f05d228e42cc8256947329c451c854f14da119436c916c91ef4df447b9410943b4474316899700e201b43e183b9002e28c450d86310b8615cc50e49bba23a18b43c287af2806264a4c5d7b313762ac4378898a95632ac44dd43ff812e02549a743fb812e025404983fb07fe1f3c3c686128a471c9c312847f0a455f6e04a95930f1640fc4f757d9803600ac1274ab18fba2ac251ac7dd14695f5e3918762af9b0c143fb5593880259e27e1c9671f85278e38f89e2a33b1cac8ce50398f0e1e2c364450b8136142a7e9d36f0e253f0626582e8937726ecbe6486b90d63f027b1cf63207207047e9489381b6035c44985d90b92195a4ddd4591376035c06c9459012a024cbe2959312d55f5614782a1053642c2be6c9a7012a5eccbe68aac9ecb07047b257d387a253127e1cac10fbe2b327aecf5d1f8539de3c38e76afa33cbc3458f3aaf9f197430b8612af9b1b6c3768ab5207e2b024f7c0db01b2025c04a89eeaf9706fc10257c98b1e1232be3d275093d5f1604a8093284b10041fd5305812a024c2019424926f24dc9828ec0af8715cc30a54018e4e5002be0d4390a415efe393869a8b37189423f859b28195ef6018857927b65c3430657bb880a0b5418983fd03ee039abdcc035035e555abdbc4ed0c921832bdac72b2d5e13b48db57b3812a025c9934ac38e52121456157b1856a101424a82f52f5f040405a57ada38e534c02d9754af571f2c3b157a98f9210fa943d28704195e9e2f1818eaf0b1e4c3cb9784af4b1f7462757999c0e5e6473257a385a2569c34957a18a824d02628cc5118b55dde26484cf2eed5e7e277870ea58f4b1c7af579d92ce0e42bcdc7dd191d5ddebbb8e5eaf33132472f5797821207c40af579584365ada628c46918a15e4eb7e9604af230f041df8c32af1f03dc07a8e4aaf1b1f746c2578b965a08d457057898a7e151c387578796a231d41198bd2982b319c3ee8c6496832d0460a823117592a2e2858a8b0d295e16170824aaf071f8467157818eea0d82448cccf0fba3342442c88511215dfe0798076aefb070c2ab577b8f224912bbcc31d086d5dde72d805f2ecd5dd6108977385fa0992bb8c511091d53a633894e8aedf203404f576d81ee4efabb5c12f16155da6592812f1af95d9e3c9879525a15d9607187c523795d8e2a386c8aec31f7c6f6575f825e2b62baec7490ec9489607e9224aeb71ed41db57598e3e5d5e33f8710aeab0ad415d824caea71894b6f55a58f525692ba8c69b0d3a0dac02f823f0f1e4afc2bd8034ae9f5bc47568764ae9b4434811838b227d4e7e3ca8413273d5d2e2d691c0ae93015405d5747869a0dd2ba2c7290d395a86b50803494b313d452c57438a8e14fc9e2567583f259d287fc5732ca13bde87f8ef71da543fe87f82870502434287fd0bf052643faba0c48f0bae122ab9fc06301ea0bec065573d806600ac012801f080e558ab4dd71505260c9a590c7e1164148c63ca86190fa12fae08481e3246122de425820488db111427388b708d92f2e026969a96772fac5e58235167559ee8ee91ed8ac647b2a0cc419068a0f8281fc67f2cf53d5ea0c8f57038240fab9dc7270d455ce63a093c4ae6b1f243e381d8a833070c7ab5351838606f47a8512d861209a2865c785283141ae046808b20d5410e18e8272952b14e454a4fd581d601e27b6cfd52086) (ReplayFast.packedGroup 6 0x43a60478529102942be03e8e6ca15b05e47e3811d274542a69728f28a13f3cac843c1e11e594216b7e8f32a0f723047a25079a97e3cca824c9411e59230618080fd0a5601a426390491ebe0a7c14482951e6e3cc479792571e5a3ce40f288c128da003c40f88b11de5230618088c1121a3bca824c30110f2232c7795037a06e060c736503789923d02819c4331e7140be7a2828d205b060479b50298b6a12d2804c7531e814016a059296a007104c05381dc9fe73e8c7abd353025e4d8a21acf5708693fc67f48ff105823fca800c5b30b521e3a2ddc5b70b76482a705ce351c6214147054fbba80a1f747d3c7e518310ce620283389e1717043c74f098c3a5932281cf09200a140c7a04f098a0a13fc79f4ef787be0aba775c0f7215e24e2764c599173d3a3e2a28e8e9d231e4c3cb821b049d3a3eb5b86c5006612f2558c021096d29c604697cc855749e41554a6da49e1ffc9654a5580be123a51cc0eb2999287602a8154932701643c98795132526ee02e81549327113cbb849558d5a38a249cc4ff2dd923de3ec8d1c91a30c2c1478814916f0244bec82f491574b3c03b485fa53e156a41dc53b1299208602c97668f631d04b6d458da4c6147c1dac01309390de61bc90db221a0a04782437986f20a3c1418ec886f342cc14d8ed886df3ab4b7e903e86bf0d7c85f82a31d890d7e14b82991dc90ce68e981f707ed0a9ea4995b92c49095eac7824a842f1e2c384896a833715949ff85f082bb1f845704135824206c2025cef7026a5f540258ef7026a5f5476341359dee0a5414d82831dad012e1448ec4808f1c64b4240198bce1c6400c937d008e1d8c3a087430baa197432a81ff23be17840258d251a9234b468e8d450f4e158c2348671126651648f4840119460d14673404b8fc234dc68f8d291a6a012c3d385630ce224cca2c91e9080258542048c4a809756c469a40198e321d8c3a192b50ed600643c88379009607e41da80e70662040409a89350cba196c36887af107504d602581f906f21c643b187430b9e19ac410865e80971c643b187430bce175432e81ff00961f3c8f4404b8e321d8c0cb85e111ee1632023c7190ed6012c1c685e10e321d8c3a09465008e04d40ae84c70996066c0fc8eaf03fe3c2c95a876b0096095c77086ad061253b43e08f01051a48ea0cdc7190ec61d04a328047026a057426384cb0ed6012c1bc8743256a00643c883b501ce0cc412b81011dc21ab40cd85930f5e173c3e1836f0cb6017c2f68e732962121c27a8f1e83371c6495a87630e86012c1bc8019033504d610b87190ec61d04a328047026a132c2638ea0826b085c38c87630e825194023813509923a8a10bc7190ec6012c1bc8743256a00640fe85b1033722ac073415d80321c643b1876b0e825194023804b06f204d4264815d1e1a0cec9b8415d8e321d8c3a09465008e04d4264804b0ed64ad40ae838b07063b941af8f0482bb1c643b187430e825194023813509923b0c0f180fb0a5605743e187b10f5e066c0fc8eb1011604443fb830506123bb48c58ee48337179c32e415d8e321dac3b1874128ca011c3e083b900321d0c95a804b06f204d42648ec303c603ec295806906461e441af8ee50612066c75881f9076a039c19881011d020dbc044805d117a3a54932815c83370c24034808b127222f424d85950b3a4a248da826b0422085c42f82a6826b006438c87630ed61d0402583790f223c94856819b067246f49b881fd03f2458481b9087116e23447dd80590269234608881bf254522de1bf838b2e9e448219cc7190ed61d8c3a0819b0f8200643a192b500960de485680f30f22034419c8101076a0d7c7dd836f224200e402f805d1ce643bc80484870502070c27e938100e9066e38c876300960de43a180190f861e143d7819b01a222aeaed865d0cd62086468934483371c643b190ad22a603cc8de937103fa07e48b09037210e066c1c1811125465c140dd866127ae5bcc32a404b8e321d8c3a09465008e012c74982e922da131479242e98992130478a404b8e321dac3b1874128ca011c00c8103031a02143b581030ec6006c02691bd26e207f40fc804b03361304816914722b63ea4851895520f9066e843916122a640dc85689551f75012e26184c72286456481590a120f625547d340478e321d8c3a08743256a1dac3c8804722ee012c78e82e901ee179c2f085d504ae197488f81fd03fe07e4819915f210a0c241c588ab2722453c875805f03350ed62ec85c90cb90dbe1da8e730cf22084244836f049258b4b1b889389ea576a1b7c36f2ea21f44335928e90434afc1b59214876b121c246844f236e1b4432d4379803600b4bd9889309190d7e3c882570b125cb20cdc0f703be457c854811101160c241c5819b25561fdc7d892650a9606fc45b419b81a204d638c92a1270a145c05b404b808e1c643b187430ed64cbc739810300960b748b3404ba1d6012c0c185e70baa06340c490330cba1f0c8a7900303fe1e1c3d8835f22be0de409a838308ce30d2023c7190ec61d0c95a876b0032262c023810301ce4dc40fe81f9071a178c0cd438d82060b76029808483370b740c6819b099a45048ab8fa52052255484f419ba14a066c8ae42dda102133483c419ba05e3eb44aa914a832f179c2ea8654808f1c643b18743256a1dac4c5874105ba))))) (q (q (q (ReplayFast.packedGroup 6 0x40c1888f4513160dfc03782750d4a1ed49808085097e0f4480784dd1e763d0479e84430a56127c45f91c924a6058c9348f2b0b32041c7a1803503f21a04bb197dca6033d1402880532afa0f440298f3b00a25f447978f37053202045be84cd1e813bfe2079200919714ac01e84d3299a202447387ff119622e407b93011e8e1d4c354855f1dfe4b6c79f853f1e8618d439c53018a5600f426994cd1012239c07b85471e861d64980489b8a525f7a41fc7531e89130eb12820a883b23043a98f350206107480782dc883b3cec22184c2878f0bb410882672ffe2162101cf4104060f0e14c8f44840701a479681e30a5603ecbfe8f310706124cbff88bf261e20c493288af1136212cb6d83c70786080c7998223083a022c065830d1e8e545436186a522223d1479f84c70896127a20ec1c7107e22749f587dd08394c3e79681e300d2058c9348599001651f47a180cb012607e417f830d1e6a3d1c081930eafff3cb407d81e3109a19a410557fd8706084413f830904c6216494491c9117a002c93457fb9e5e0a6479b57f98eba24e2bfbc4bf09a212dc2268f3aafeb1a94bf8cf4122b30c5c799808d06223cd418f8f4700ca0be407e852f0eae456a258cf470eae14bc07e86a505f203942c984ab09623ca403281ef26923cc418b8f3322b252d29a4c1ef00ca0e2c81488bd250a4a24008826aa053002c0069348896312c481450c78eae431ab42d23b1e8d58960f181e524ff3ca41d28f38842702343628f3d00d23d1407480d501a2034c06682131cda5f747a08f2d1e6a14ac3ae82fb05820a54b12927e84271b1479e8f4501d200f4265829b00f2084c3ff563b8eba3d02109cf41042614ac2978f3d0d8a3d1a109cf2d1e8203a406a80d1007a1a940468e0904263cf42648eff299a164c402884d2d0a031418283071e723d1c35e86c32c763ca42cc8f4325aa1972b1dc3a502f20474b1d568580c625344888f2903c207947958f39074a519a109cf2d1e8203a406a803d00c602343628f471e8a0c1c269894d1222533479481e72fd21a9411787ff100e493c49282131e621b147a38f450536134c3a986fd27b25f42109c21306060a0413250ad820639b401e8f4101d2034470480c90a5214ac296852f1e7e3cf47a18f4708aa16f4aa296fb097e42b4362837f2d0a3cc41319235a46a01e2973c1031cda3cb47a080e901a65fc479892e72fe609d2973c0e9020639b479697f11e62034c9738f3d2fea09d2973cf2d020639b40f1808d00c63d0407480d501a2132449785992e5e164c7a187ff1012200c48888e72db60c1c79c8f47262e1d44973865cafeb03a40818e6d1e5a5fc47988225044e00cc06a8e09200212f2bf9ce090a5214ac2968f3f1e7a3d0c2dd96faafe3078c181828110b6438cbf7d0331e6d5fb618e8e09005e0484bf6878f2c6a1ecc13d57ed805e0c7435e8274afd7020c08257e98b7a3d0a8d4c52d23515f9e0ff870b2fcb5f3c32f57e390b65f862198f36afbf111427357dd80d6040c07357d5a8f218249e1840703715f3604580c300023cac20d8a1507ba06ec0d855338fba54cabb8c0e9019e01f4b97807705163cbc01b8f31043659a2bb3c0730772063c9e0817101d20354ba893d91e7a112c9988f44aea33d0479680e901aa034479d948f277e133c3ff88091166239c4b685590bda198433286571e855cb60f282ff12214cc626582a3093e4c1c03e5059874a3ce418f93c102d205b4036837f012e150407380e91e5a41643858f32a0b3079404683050196416445681bb2662106c79583dd03615b6e046830511794f069e08e6d01820324293817106fe061479b8f410a5614a42978f3d1e7e3d1c9ec96fb1e761a9436293bf1e621ffc145924f04d14f067a0818102e201b429585290a5e3cf479f8f47012e1154b7d91c12db61ed4362808127815bb61478f44add7098c91a807cadb7149c04b852b0a5a14bc79e8f431e8e115425a808326e15a1614b82811e6e0e6c7985475a57e51d2b26c0fd0982238449c875d1e8958960f195b983063ca2a89c3a51e615446a7788e2a9ff034c06a874ea8db131c7a252a5893e0bb63568f448557088c10d82ed0056040c7a0852b00d2007c04284bf06220afc7998f2f041e00bc0378f4509223cb407d85e9066e102c36e82f50d4a09bc3e581dd055610cc79b8299085a0f7495283071e8e4dc47a185e50cca2ec45d986e917594a96034808d254a21a493c9275102e128c0f1859302f23ca2155c2231e660234112820f005e3ce41fb946d060a06c440b82ab1e5553ee704801f0066089c11294f589ba400425a80d5010953b69b894fea99b03dc03c416186fe0582a58c0fd0eba157aa36c1e51e59130e3548f3b2fa2130ca3694fb0df95196a7a8084a7ff494c79553918896111479e8f3b26b3136c16e534580ce207c12988d3002a13aa972c08d2a214b2e83d8f40952b03f4185828709922a5295ac0f903ce4582955c52b1e814a8e07e8f40a2bf4a8c799915f24e14a8e2a181ff00d6382418c948107e6181c79681e31e5216f40dc93b928ce17f41d49003296d4a7e355828924e221744589359247714bc7a051618eaa1aac14482fd22bb4574006826522bf2174458873aa2bb0bf4033915b903a4566486873a91a31aac4b488d0a2af3d0c895c1e71e5925a6000800d12d1) (q (ReplayFast.packedGroup 6 0xe5479c939b0f1e24f443c88a927be107c79f87d91e8616dca768605096a1c1432a865909b646ca20ecf4509420dfc796807b1e8e3ca40ef8539083a4c3c79a80f90602462c77b8f39072e080a20ec07b1e8e0f0c10d818d083a3d0203dc3c300f63ca41e180d1003e089c10d8159010a06342e984df04063d1434f97d1173d056679681591e51084e29692d682b339b41e180f302b23d1c03d821b1e5e00f403a87ff105221940ef81f7042651f40af41599cda03cc1e181df247605643ad8001000600f43fb8f2f06020c1c4328f3508563cca3adc3c302b203cc0ef875b00ea002ca5d475b80c60f0c0ef80f302b249bc92c8f2b061a07dc79c4389807a3cba101c4a102ae3cdc2c983c301c20e2479e85991e8607fc79c969504063cbc10d94b300f64f821c4c0e301a213741c4808489430f0c06880e104f209cc521801f29f6021479e8183031a3ca47978f37201e080c2e98f391e8a55f40ff97d11d923d0a1e1c0e10eb63ca4250922914863cbc0c083c31e6d48a63ad816d1e511d6e914875b094148a607082730942086c7978f450532463a3adc75b04de055c7a2930f1e6a0a7c8c7c18d1e6d1d6e07094b304f23cbc7a2829907a23cda250c4a11e8916ee19e8f34894339b4070829b05463cbc79b8a4307360e5c79485bb1e5901eeb5b8f3d1e8a0384139837f02da3ca403d85991e8607fc0fc8f391e563cb492985bb10624c3c43f875b1e6901ee070827302da3ca47a2837f04ea1a940ef8163106647244618805231e39b4265807b000e12828c7c0e104e605b4987818d2da91d6e3ad893c8757166425141598e5a0dfc06880e104e65bf413c821b1e663cbc0468307231e0eac0ac8e6ca31f3ce41c18f37031a21928c5c1df061a14e477b85991e8607e4795947d219b022c3fb4ef78a3e407c04688af801e3ccc25286a5297d21967a285bb9cda03cc07085bb1e8e22bc432829b1e5e290ca5c979506fe1a9479e84cb29ea3d0c0fc8f2b24a620cc8e488c3100a01dc003892d1e81219645785bb1e8e39b40798f3903be038403190cd06fe486c797803d2de209ccb7e80750d8a083c79987ff10063cf418296db10ca14dc7a181f91dee3caa866c5bb1e8e39b407981df01c64334797803d24de01d479587ff100207e441488b51e86058c93485930b32004c79e86c527b25bec79d8f3f2b3a3d02866c5bb1e8e39b407997951e7a132ca7a807d1e861ffc0fc882927fd22be2dd8f471cda03cc79c81df01c6038479a82ff0542462c1bf926d115e21fc866931d065a0f7415f87510a0e1d3c79986c507be3cf479594f503f23d0a8c5ce6d05423ce417f80f314863cbc01e969b05823ccc8c7918b1e7a1a9438593d51e7d16ee73680f31e72077c070929f0b763cac0fc8f430fb248e479a8755054248a449e837f10fa290c40197151e5d48e673680f30b763cac0fc8f430a764a7c0ef80e101ba035c0318e0924720a6c1518f2f1e6e086c52194f529720dfc1ce83951e7a1afc3c7812328ea3cec96094bd2cca1ffa91ccf430a7648e41bf921b1e5e25364a697ffadfa023479952399e723d0c07981df24da22bc91c522981e60a84914841ea9eb03cc2cc8537125e3d023f9c2d3067916ee94f81df1cda022c2dd8f3d0d5214e426587f329ea0a6c10d8f2e8b77055c0c8820101164a7c071872d1cda3824bff8033044e086c11185bb1e5e12f414d86c7129a482c29a94ed1e7d5ffe94f8e6d247653d6088808b03be038440c529f81c239b405f8307061a0c047998f391e6a088c0fd81f71e523cac2158f2f007a0a6c937883b86fe09ca215d21b0856526239ec0711316039ca40831d06263ccc798929f1e6918de185828f0a4e150c29e873d1e863d0479f84d301ee43a431b855e875707fc796883b1e85056611286830066007c704815929ea3cf20acc01f010a12fc1118f331e8e0c1c046826f04360c74341802f0d4a124c29c815909465ffc79481fb07555ffe79681e30a3e03ec7a04159805e164c9988f2902b216640ff8f42a9db181473841599e5e3ca42cc8f43041e00ac01280e70a7e3d0479f81591cda063479b83c3083a3d120acc44b00d200f496d87fd117605643f6421384463ccc10d8f2f00560094bff86c5042653b479e57ff84463ccc10d8f2f0b2600cc01580252ec63cf42cc8f4326e24b9c08257fd84463ccc10d8f2f0b2600cc0158025060e3d1c9d793711e86166479e86c52ec7151425e53af860e3d1c17d8f3504264b9a998c1fb02f129c61cb93311e6d056e1bf807300d214ac07b8a710ffe200c45c924f02b6061479493af1e620e5ca5f8f392ec63cca9d7c4cb051e1ab473e4a71899203dcb98807d2e5e3cd41478f2f1e62086c90d839b14e23ca20adc52b1cda03dc35290fb1e761324034892d25b6128c007800700263cfc2c980770ffe20244148835249e239cbff81851e521664bfe8f4302b614fc48893af0ab6157c27e86612e4217b4304865d1e5607fc0ce84171e714ebe3ae8f3508663ce49d78305210a3cc2bffc37f2ffa3ca41cd83991e623ce4147912caffb49a4befc1e31e5929c607b8311098e262c037852b06fe0e5c1ce8395079a09d479c86a503de43ec79d8a711e5e5cbc3ff88b9105224b4009926894e307bc704947500be092408382d314e23ccabb1c1ef2db54c3e7948f2d2c4a) (ReplayFast.packedGroup 6 0x8c00e955111620c2c7a3802f0022382438488391e862ddc2bb91270b7e04925bbd7e70af6197a41ccf3106063ccc1858f470e163cfc1848f3914da0fcc79583dd05fa3cd4008802905f222c4bee8e6d1e5a3d0406480c5020e00c433285ef1d8220e441e880311a6243c275863f000e112c2c98f3d2a8a12fcbbf4a6d9e620bf479a801100520be445883091e72008c07383031e6600bc19a91e091633cc47a083031e660bf479a83091e720c2c7a380bf05f2041c0088e090a8e3d0c458842d06fe0d5479684330e121994b1e83a92e0a3ca2458c30b1e8e150479f85451e7a112c2a38f431e820c0c79983091e72032408383dd07e63cac760883924ea51b4952485d83ce46a231bc6ab06160a3c132885d11ce22c431b495b8d061cb4019802f002238244ad8f2902f23f1c25987b30956482cab0495b8a5e05bc35280652fbe256c79882231e663d1404683070ea6456a4add7df02de083c01580110616256c046808f1e663cfc187821d0a7a3cbcbee8e6d050229b4132495b86160194297816f041e22f4944826b125b0e141c597ee82af019403395131e51002e0f7880300ca05bcb6d8f330ffe22e40ab800b0026244418482ff1e623cd44ad8e6d297e1a94362892d1e79256e111930f2df9058e0f7806502de1d6c46887ff100622e4414816324d2164c00580130d3e3d1c7478f3d0a5624b4b6d86a520f123460b7886581ba01da3adc1ef00ca05bc0008007000600f49348f2f10664994a5c88c30d4a24b479e86c51e8e1a7e297830d1179152e1438f988a3f0a5c797441d9e7a10743548f44883b3cf4221852b097e127c93a88e1107e25021e3cf3b1e7a110c2958069012e12fc0b780110a7e0f1c7a38f2d09c201ac08197dd25da4bd41898f311e663ce435881e52f8e5b6a1e3c53f00220c54bee84e0850752c47a242678a8a004418a97dd13163d12130c51f0939084e7a2821308aa113479d80211e82147428184cd031a3cdc8d78f35053e2dda109c5430b5a12d2061c01105f20c04bee8f3480f70a0c1448f2f265e3cd2008c1df00f63cc47a0816f01863cb40088f4303fa07fc0fc8f291e723caca3e83090716022c3fb854b2e0900467a08f2d0cca14b40b7807b1e62019c0ef80111e5207ec0fa8f391e560c24045923e80233d0429682131cda3cb406184bf02de0f1c79e807b1e62038c13081f71e720c241c580110d4a12eca1c85931e7e023c80f4261842639b48c7807b1e62030c25f82131cda098417e8f35265e3cbc1088f2b1e823cb4332852d078e3cf40ef80e3070a4d7413f8831106648ac48782670d4a12eca1c85931e7e17bc31f42619e56022ca3e8f410a5a084c736816f00f63cc40ef841f0fed084e0618f4101bb134c7a240c39e8205bc03d8f31018614b47a180dd1cda5bb410940dd9e82030c2948f3f0a5a3d0c1e38f3d09ba5d2a061cf4102de3cb41308e6d01863ce40fd8f2903fe3d0c33281f728fa01ec798818d1e6e0e14b8240c39e8205bc06e82611cda030c796807b1e62019c0ef8309019621340088f2903fa4be47a1401180f63cc40338f4102de030c0ef8309117a4a241c5826b00221fda061cf4102de0f1c79e807b1e62038c047808b01863cfc795845503ea07dc7948f392692164c26e84b484c33cb47a0816f00f63cc40ef8f45051e084c7a1866504b74ba403e420391ce15620b7c0fb1e59037635283c71e7a037473684dd1e5a0f1c79e8f4100f63cc407184b7097650e422684570b263cfc28e808f291e05bc794895b1e7207dc0ff8f2b0c2a3d0c2f78d1281bb1a941e38f3d01c6037434f84b7089a080c79d40dd80f63cc4184826104b63ce420e80dc84073d0403d8f3100ce077c01f93bf04061ffc12e88291222022c0058f2b24d207d4794469f878e3cf403d8f3103be13647a28f3b051e0f0c01f8f4725ae16de046808f1e661c2c79f43c780f63cc41e38f2903f63ce41848f411e5a03ec2db8e6d099214ac3ad86b10d3e3d1a3add6ed0fd51a7e7a083c71e523cb407d81f51e56022c0ef807b1e62019c0fd8f39061207f47a185b71cda13248d4875101c60384352874e8b6f0f1cadc44a189824daa1e3cf410a5601ec79881df1e5a03ec1e385991e8607fc0fc8f391e5651f4184838b21990f1e7a08f2d01f614ac2508f3903ee3caca5685b71e823cb42508f3903fe3d0c332852b01f624bc736807b1e620c2c18182fd1e8e3ccc79a83c7097e137c2518f3b24ea23842ac870b0a050f1e7a08f2d0a5603ec4978e6d00f63cc4997818d1e5e3cdc13f8385078d16de03d82ed1e6112867a08f2d0a5603ec03d8f3106120bb49a4442b9096082a20fc385231d107691b807c840701ec798806703be49640458f2b03ea07dc10143c3851e0c2c468421380f63cc40ef81fd03fe3ca48718f38840742a479c415989a6084a06ec1fb03ee4ffc794407b80f60374736816d0941037606e807b1e5a03cc03181fd1e8607ec79c83c303be01d440181592dfa3cccb6d81738a5a3d020acc16d00f5037603d80e101ba035c704803d007e3cbc79d821b04ea09cc3da83a302e651d203dc15900f6107479e407b9e8a12841bf8f2d00f63d1c79480650786077c07094fb04ea4c3c3da86bf1e6a03e41808755083e080c0b1832d10fe20c220fcf4706023cb407c837f0786077c0718e09072e))) (q (ReplayFast.packedGroup 6 0x3d022dfd2a322c23d12274c11b213d005679685bf1e8e48ec08d8f2b03c21cec2df8f470052008c00884e901ce03a43638f3100ce022c05f881d121a005439f473b8b7e3d1c3638d131e61005608d8f2b03c2022c05f80290046004427480e701d21b1c7988067103e239c43d8f3d002a3cfc2df8f47023a00c439d86a50e5e5bec25b91d7097e3d0c4a08f408e771b1c798806702363cac04580bf0052008c00884e901ce03a440e890d0b7e3d1c39d90091e8921ee2df8f471f8e00a4011801109d2039c07486c71e62046c79580bf0d6214e481b40158b7e3d1c29a80290046004427480e701d2005479c86c71e62019c08d8f2b0116047405f810710f63cf45bb817523ae10b47a183dd03da49247604b7790f63cf42df8f470a6a138c7e380290046004427480e701d2005479c86c71e62046c795811f017e041c01884bd0d4a4334bf28f4290f716fc7a386c71e621ac484345bf9f8e00a4011801109d2039c07480151e721b1c798806702363cac045811f023a02fc0188e09224e3cfc8ad85bf1d1e1e3c38482171e660dfc0ba821525f621549449279119a22f4157819520f116fe274915b0e9e1d4470480110236047408f80151e72449c79f8fc70052008c07380e91e5602fc08383a91dee10b41ee91e71e6a0cb443d88371d823d0c2df8b76a2b73824008811b023a047c00a8f39224e3cfc35293a3210e3cf2893c7070e163bdc3c750879f8e00a4011801109d2039c07486c71e62046c79580bf0a6240de843903727c54336033808b03da46d4065837f105e10b41ee8ec0a0f319fc275976308963cf27e3c02909d21b1c7988f0b90ce3d1277bc3a912d53bce3ef8640927739b414582871e6e17062198f3489d305ac08d8f2b210e149c3638f3100ce046c795808b017e207440f890d11a617047a384e90a7a3cf47a08ef31e8913a608d8f2b011602fc29386c71e62019c40f88d30b823cfc7a38527011602fc033881f11a622f44019275103a243446c84e90bde3d0c2a18f3d1e821ac4225873b093e154427344e98a4e00c400e84eb09d2112c22284fd1e7a3cec24584bf09b639b47a28839851e01f22e0c5270a8a151c2a08f3d1e8620e479f40158d8e3cc4033811b1e56022c05f81eb002a05ac2e085270a8a151c2a0881f1e7a3d0c79f88d3107317bc49d45c1802a05ac08d8f2b03d61b1c798808b023e047405f8029002238242e086a527463cf47a288671dee3ccc41c870b1e863cfc29b85ef26893bde05f821507be49c477ac8551d9349e4157486780220a241478f352fba39b241cc7090e161e3c3d997cf1071170600a816b02363cac3638f31023e04740188e8f0b823b2479f45c1806200542e0895f1e7a05ac08d8f2b011602fc0f586c71e62019c08e811f1d1e207c469844b00ce004470484eb0bda20e43c7870910cd20e62df865e8b8300540b5811b1e56022c05f81eb0d8e3cc40338031023a047c747881f11a620e441781071c123d0c77a8f3f0bde3b041ef8f330e121e3c275844b1e7a1704bb14ef59e563b26033870b10cf219c7994e8f9c123a3c7a185370a663cf479f97630e0e3c2a747c95f1c3f4aac79e495f8b7a5d8a41cc01502d6046c79581eb0d8e3cc4033808b023e047405f8e09019605cc7a18f410a5614a479e8f3f0b7a4e8cb7d4015802a05ae0b78f40802b3d1c41c816b02363cac04580bf03d61b1c79880671362207448680151e86257c689c6ab1e89257e3ec80bf2ded00563638f3100ce046c795808b017e07ac4d888bd24ea2074915803127163cf435881851e6e0e044af826b1c3e4b2c14580151e5e3cd4736849f097e4cba4d8c11d023614ec29c85351e863cf479f91d72df520e67a386c71e62019c08d88390f061ecc91d86a51e8e3cac0f58415011602fc018801d004600bc40e80cb121a213439f87d91e8626c429f97430e2e1f3438f9557057926c60f580110cba19841058f2c9073047c08e8e090cfe1e3a363c1691a25094635f86c70f1d02fe17c802f107209cc1288f47017e3cf441c80c9020e0044704837f06aa26c435286bd0e9622c47a29635023e15ec794865f1e864d0c41988c30756131c7a049b190720be441fc02f04e9094641c82f9005e1cb418683071e723ccc128827304ea4f1438f84210579094641c82f9005e09cc1838f330e1a0c3479c872d017e20e417c802f074e1b2413a40bf907238241288f3f07123d1c18680bf1e710e26018802f13621b143838355071102fe17c8839005e09cc7a082511e7e14f41838f330e1a20e406480c5017e041c0188e0906fe0d541d283a72c6a1e3c79484b50af649a425f8659106620fc27e960284a320e417c802f09c63a3c1aa8ec91e720e941288ef51e8e0c1c79991e10e3e4f1413a4ef580621b14bb185772fda0492764c355107200c4704830d060a3d1c79986c50e120e26b1a976284a30f74747837f1072031408383a51e5209447369269105620dc1c485450a863d1c7a183071d823ccc1f98f2a871320e417c8031004600a400880e70186020c7a386c5096d09467a080c51d1e20e41d28f2906fe041c1cb926923922014a6984e3005e0944b5b8f4684a30074017872d060e236479982b511a209441c44e8f90720be4689c02f04e529b677a8f2891631af4b4848399e620c0c79983091e7229b41f980310052) (q (ReplayFast.packedGroup 6 0x5f7c40c441f81823cf426482131e86059479580310022023c0008f3f00ee14fc30484fb1012195c27e88e70cc21562109c02f04263cc420f831d1076084c798841f063a005479481f101823cf42cc81651e56048c09080bf020e00bc70493431066230c0b59285011a023c0078f331e7e1294352827b0e1a0e9c3c7441f9e72030479e8107002a3ca420f93431066230c93282131e6207c42cc8065017e05ac94296db115d107e1098f3106fe005479481f1005e09dcbfa82728427005479482130716107c79c421381823cf41098f470d62005479481f10b3202fc083816b20524a1220fc41f1e6a005479483852fc1084e00a8f2903e2030479e8599017e041c0b58212883f005479481f101823cf42cc80bf020e4a8c0ce8f47042716dc931419d81824b2c79e416581823cf400a8f29017e022c20f8f35254605947a185372ca505960608f3d2556059479c8029083e3cd440a802300224a8c41880e7002a3ca40f4808b0322019405f81070062007440b883704260dfc21683dd2aa2067409285ed0aed084e20f8f352546084a274c18d1cd9059620f8f3502ca3cc400a8f290716207220fc41f1e8e059479880151e5207a404580c11e7a02fc083802900220c540b588312fba39b47a0885b0a563cdc27487f69063107c7a380151e5207a404580c11e7a019405f85270a82151c40f8f3f1e863d04461844b0b3251b424e481da546084c0608e1e902b4a8c20f8f4702ca3cc400a8f2901823cf41908f3907164aac109441f82d6030479e841f0d8f4b2c79a441f802a3ca40b28f31125a107a274c38b2065107e060841f1e790596017816509d24a8c1f68f3489d306440b286c7005e13a410946c781823cf400a8023005200bc00885270a7214dc7a38f43063e09ec0738355024a15ec2bbc5772bb516fe1bf87f6883f14e4109c0151e52022c0f48175820e02fc3fb416581823cf49558015018206440b2831f02d61af479481e901163cf403280bf020e00c400e8023005200bc0088e09019647242df9343202a3d0c2c985470cbe15ecb24827282cb5a7481c86c90f120492060c0151e525f7c00a8f2902ca084c79883851e6e0e2c79c85c1002a3ca40ba8e6d0182207435280bf020e00c49518287083e15147bc91c902be164c25a84bf12d2205220fc0bf0182207435281751cda0a1c7a3841f0d8e3d1a20fd2a322b9084e0ba8e6d018220740b2837f002a3ca4032802f0d8a4904b7e82731e8e3d1479a8f33063a1d5495182a11e7207bca5a887f2e0505d640e86a502ca0dfc00a8f29005e3cb40f181751e720e2c79897f104e505d60ba80151e523cb40f180c1103a008c01480110952020c7a08f4501ce05bc1908313063a3d1c79a91611e6105d60b2837f002a3ca400e802f010a034c139841f1e6103060ba80c11e7105d640e8165002a3ca41c58174818303047368527004600a4008821301ce0c84b4242138106084c1c4cf410a5a3d0a060c0c10a4e05941bf8029005e00441c480d31e8a0a841478f3525da3cc21c4c273106103061c480c1018e149c40e86a5002a3ca405f8107006201f425f84b50b26057c8e48f7902eb05d4798438980e6149c0b280151e521ffc9278f410a523cfc1c48f311e8a0e2c1c2828f10f63ce479b8433020921ee40e86a502ca0054794802300220e2c9388f3929023cca40ec81d1e8120c6b768f30903b00c440e84bd106205bc018881d096e005479481f10a5a21ec26e8e6c90f700c440e84b7097e12f42c980151e5202fc083815f24c647240008ac8903b005479480bf020e149c2a1853d1e863cfc7a081f1011e05bc9318f4102de005479480650a4e150c7a181f1017e14f479f808f12221ffc01885930972136426e8f3b277e39b20b2c1650a863d0c00a8f290a4e07c47a0816f020e02fc29e8f3f011e1fda0b2cf410062059425a881d106316b47a1481d82de00c40b284b70d4a12d42bb8593002a3ca405f81071c1207c42969285011640a47958f31024209420b2c4bf10f6472440284dd1cda20c479881651e6a4a8cb988f448713382429783891e8d0596017816506222072418c4dd1cda21ec8e48805106248ac25f80bf1362243479a80c102c9243625f80bf2dda243403c49b1850e152c486c00504c521ee00a8f292fbe0054794810724d1219614789692369059600a8f2900ca02fc083803110ca0c44189830f1e623ce479981ef011a05940b588bc90cb005479480bf020e008c014801101ce5f740748f411cda3cb40f192690fee4724000880510c9207691d8f470d8a09d22dfc02f10750596932928902ca4cec57544e986fe09da0bac6c52d09005600a81751e8e0c5479a831f1e6216fc1908f3906363ccc27492fb0e770e040c28f368b7f0a1c142902d1cd913a600a81751e8e0c7c798811b1e560c8479c831b1e660f7c10a80bf1de905d600a81751e6a0c3c1888f331e6216fc42a84e90d4a49c481796ed1cd913a600a81751e6a0c44798806709d2046c795808b017e16fc4d8816b102d16fe08d8f2b002a05d479a83131e720c3c79983df06223cc410a80bf1d9105d600a80e5023e0474018802f1c1216fc798873b1e7a094425e817504ed1cee08d8f2b09d2022c39d8e6d00c614e439f92251e811cfe1508f448e7700542df8f31063a0c8c98f45bfa47613a42df46c78eae) (ReplayFast.packedGroup 6 0x24e20c0c07b1e8e099c79a8f450d8a3cc414482fd1e821d742c4415780f63d1c1338f350a8a3d144c58f2d00d6004407382f9063e0c6c1908f311e663ce4144821502ae1a94132928910fa58ec49e41579e5a01ec7a383211e72079418d8f33011a099c79a8f45063e3cc4144806705f24a8c7a0875d127a21f443c928912224bec294852d07163cfc7a18f2908aa257a03dcf4500f61aa479e86ab1e621a940ab80d329f609d20abcf4500f61a943548f3d0d563cc426e808528d62ac203dc07b1e81030e18088bc80f701ec79e8f451182131c79a80c302ae063499797fb16fd055e03d8f3d1e8a230479a84c70ea605bc79684df1e7612f420e92751e8623841e38156818701ec79e872d0d9a030c0c084df1e75060603d8f3d0e5a1b340618f45131600444608f3502064bb4263875302de3cb425e841d24ea3d0c470853f02af24e479f40c39e8a230479a8103010a4c04a32407b9e8a030c06a853d1e823cfc0ab8f3500f612a499782dd1e761474a47957d2fa2133468b407b8e5a030c7a28f410ea6055c79a818109ba01eca358f3083033cb42a18f431e8219940c08bbf175e5eac33641818a7a3cfc7a080d51e8a12a499782dd2fa21474a47957d1715055e061853d1e7e023c79685431e86079c7a086651e8a1d4c0b7852701aa1cb419183010ed2055c5df899f09521fe416e948e82af0c8c7a080d501ca3d1414482951e623cbc13d84a924b9030e7a2898b00d60054704815701863cd41448295053e3cc47978f3700a2086c01a844d08ae1164b80836b04a21e3c13b87b72a15030e0ab8f451316030c796806b0022040c97a97dd25da3ccc1898f31011a08548178f3900ce3ca40f2838b1e8209ac0b792890d3d055e7a2898b0022060479881571e6a040c976415783023cc4a7d8f2d02ae3ce40f28f410a5e3d143aa83230e5a3d043b489a1133e48920abcf450eaa0c8c3968f2d063a09cc7a087692c4a055c29789a1244906067a2898b01863cb40c08f4303ce16dc79c85351e6a4a8c3aa841b127914d60c08f431e5a079c29d8f451316030c035801102064bd429a8f328b6f14ec7a2898b1e5a004495a8f3506265f720c0cf451316030c7968181018e07940f08f391e5640248af41819e8a060479a92a32476458220dc0671e8a262c035801510fa21e494493df04ca42d479f820f1e5e1154028803483033d144c580c300d6004408192f52fba3ccc1898f3908360e041c58f3703023ca220dd27110b222b442a88cd0206106a29ac16b25c9106e00a801110ae106c79583dd241a17b43048f3f0a6a4e442754589a5460cb22bbc541062a5f72274cf2d0022079c0f08f431e5614fcbea86090cad12f629584c126650a0e796852b0a8e3d0ca3686650505129679e8f3105fa05bc293907b1e8e151c7a1946d22560bb49f1427b9e6a1d7495182750436088c7978f33052a45f2129c2131e8605bc70494b91e5e00f412985450a7a3d1c79f8f4509a60a6c3a980791dd61ffc79d8829089a136425c85930b6a16a42d98f29241607c474d827a84a705940088f588427150c50b80dd0b5a3cec25e96fb007e00b479f8f45033a3cd4150875d1dd50676008816525d905d61518f4482cb3ab4a5c8f2f007a3cb47a0806301d2034cb1281611e6e0a5c03a880304ea52fcbf98f332db64b9c93f416186fe0e6c1cb8f2902c63ce2083c28725464b72060cf2903de42a205fc31104e602fc79e827508861a947a28f4102de14ac53840bf862209cc1d28f29072e3cdc1cf82750f6a0dfc352806f002a3824b5b939b04a23d1c7a2930f2476262c8048e6d006a0a8c7a0803702de134c468926f100e2024795892511ce1bf42ad868909fa02fc79d85030a7a182c27d40bf89b21624243402383ce52aa00ac0c11e7a4aac79681611e8e16dc0b58023002a3ca405f810727e105861098f4302c205ac01180c11e7a005479480bf020e00a4008819d1e6a3d0479681e3125e39b4bee853f1e7e023c93141618046058479880c11e7a005479480bf02d605947a386b126923ce418986c682cb008c0b08f31002a3ca405f810706420c6c79c8f3303de0e2c984402382d6005479497df01823cf42528f3900460c4c1908f3525963d1a011c5930046005479481611e6205d41c28f37094a3ce40608f3d05da05942e0828709d105960b08f3102ca3cac00a8f2900ca02fc01792e504a63ccc10883f328be3cbca4c82bf244e3cd20bac59302e9129600a8f290b260584798838b02eb05d400a8f29017e041c3fb802384263d0c0b28f2b004600a4008808f1e7e14fc30495db01cd05d61098f4302ca3cac00880e502ea023c79f841f8c12197a0bac01502ea3ca20b0cf2d02c2084c7a183171e66023405f83111e6a4a8c00a8f2900ca0c7479c81ef103e234c20f8911108e0394083801124c607bc2c992d50cad107e0b28f2b01823cf42f6860914de3cfa0b0c1651e56048c09080151e5202fc083802f1c1205ac20f81611e8e22c42db827b06fe5f7c9424161883e3d040608f3d002a3ca4083802f094a39b4264883f0d4a128c45f91c902c209ca20fcf4102d6059479581230242005479480bf020e00bc704841f1cda3cb40f184a51e8e22c42db85bf04f512960608f3d002a00bc1398f45261e230479a441f802a3ca42c98f4102d602fc083802f083e)))) (q (q (ReplayFast.packedGroup 6 0x55c0ac8f3105fa01ec73682872546004454a84a5099214ac7a381951e66025418d80e700da3ca4bef895304f506560ac8f3100f639b40ab828705fa14ac2648a951e8e124c252821504d63ce419082ab2fbe3ca49c38093012e3cac79f844b020e21a446782af032a13aa155c1591e620234295807b1cda13240ab82fd050e4a8c13dc063258909ae0ac8f31042a0234295807b1cda13240ab82fd050e4a8c03192c500f639b4264815702b23cc417e828725465bac0f78f2902b21cec798415982b209ec18f8f4702ae3d043ab832300f639b47a287690542134c5c0415984f60c7c7a381571e821d5c29783171e66023418e8f3905f2036403792a300f639b400a8011097e0aac797821b058241ec79e8f4502b23d0c10986a5095609c40bc8f2903de45620acc07b1cda018c00a81f302b2244401b88dd04d50b0603d8e6d0e7e055a155c03d05260b0403cc32700f109ee7a0806f02ae0c8c0088f451316039c13d807b1cda3d1426981570eba0a8419182ab1e7a1b14254876917010aae352807b1cda134c0ab92a311823d1c2a08f3f25b6230c404973082af3cd40ab8f4484cf00fc2678eea84a70c3c3f94251adfa486c17a423989925332108c4cf0a061114a66819d8ffe060645984e682d70a04108803d299a08e4428880682af01ec736898b02ae1a94128819d02ae262c00886ab0d5a3d1c79e815b862a0bc20abc07b1cda055c0378f31051e266c0ab815b02d505be01e923482b71ed4038806f1cee01b41d98f3d00f639b40ad8f4082d7055c037807b1cda3cc4147806d1e5205aca728f3682d7055c219807b1cda01bc798828f00da05ac79c83090181055e4c5807b1cda00540088e0902ae05bc147829b054609447988f2f1e6e4bb490d821b073a495c293839502d651d479d84d1030243ec79e41819e763ce47a385430a7a12a47a1851d0a0623da0b7c1571e8e262c03d8e6d002205bc1298f310d9a060497a80e71e6605ac189808d24e23ce4944924f0ffe01f403d8e6d09a23cec50b923b1e963d0a129c16f02ae3d1c4c5801125da094c79e90391e8201ec73684cb1316005470482671e5e486c10d87b528ea3cec25e803f11862024a664253802a150c2578f411e86094c01b91c504de256a129c07b1cda3d042698753299a2024473904882df262c03d8e6d02de0676798819d062252e479782671e7a094c7a04283a41609d2133c07b1cda232c7a0416f82ae3d1c03d8e6d00220c2c0c092f51e6605ac938924f0ffe099c79e853902dd099e03d8e6d2fee01ec8574181861601ec736852702d605bc79e85430a7a3d047a18f3f0ea6134c874863703da07cc10a8f2b1e723ccc1f9949904223cba0b7c4cb0fd5055e4c5807b1cda004418a8f4101ce05bc26985450a823cf479f92db118620240c0825127aa00f479794b902ae3cc2128c07b1cda0a3c14d8f3129723cba0c0c98b1e8201ec73685411e7e151479e92db118620242a38f4309a605bc0ab8f310d8601dc03d8e6d002a3824001803f007a3cec797921b043651d41bf83a314d9055e03d88391cd901ee0c086a504ce01ec1288f3480f73d0413381810d4a055c79e807b1e8e3d144c5806b002214ac263875d05560c7c073854105063cfc470844b2f8d099e0c086a502ae3cf403d8f471e8a262c03580151c12034c0818f351e8214ac26382671e621b0c20d8295053e3cbc79b80511486086c1ca8035116251d4220845b1e76127c79f92752c99106eadc82671e623d140818f351e821d740ab8f3d098e14ac07481810d4a01a4796806b002a078c20d94b111c2239446e927510fe127c25e84a3127a003c2258f3b1e72244479f80532ffa59a220dc18100f63d1c1338f310d7a3d040818f3501d2035435281571e7a3d1479680111c1219843328f4308360bec17f8f331e725bf4701839f1e92197220dc1e3098e14ac034841b11722444007849e88371d7426389230fca1bfa133c1571e7a3d147a084c70a56040c79a80e901aa034c0c086a513163cb443382fd083506060ab8f3d1e8a262c79681811e621ab413380d301aa03a408188671e6a3d0417e852b098e106e0c1904527c5099e0ab8f3d1e8a060479886ad00f63d1c4c58f2d00d6004413382ab1e6a0c542bb8f4101ce3cfc29584c70a8e112c7a1849f23562502155cf3102ae3d144c5806b00220a2415580e7094a3d02155cf450512055c79e86ad00f63d1c796831b06423ccc79c927123aa24f2133c1571e7a3d140c08f310d5a0944b1d8f3484a3055c79e807b1e8e3d144c58f2d00d6004418a85771e82039c79f816f0a56131c2a3844b1e86127c0f3866529de22fa0c0c1571e7a01ec7a38f4513163cb40358011063e5bc4a5f951529665894799801f1e5e06040738085097e3d0415582510ea21d742dd42519e5a01ec7a38f410a8e3d0c332816f0a4e54442af4181811a055c79e80691e8a03a40818f351e820bec16082950a56573a0abc07b1e8e06040ab8f3129f654520abcf4500f63d1c1338f351e821d7417e828902ae239443f858882af06047a2807b1e8e099c79a81571e821d74951854504a2020c25b43c7afd23ca20c0cf4500f63d1c1338f351e821d74951898b00d6005435286c51e620bf4144818110fa220494488e704ca083c1088f2f00a209ae01a8251889a115479d8f3f099a) (q (ReplayFast.packedGroup 6 0x4411180c71e5649bc01b803d1e5e495c16996c0801703047a080bf1e6200340ab8f2900f639b400280c9018a03a4186875b1e8e01d43ff800b287d031e1f9949f28be483430e9002817f001400a801105fa0c241818f351e723ccc05f8f2b07e6527c906861d0862077205fc1571e5202fc79b80c11e82003403d8e6d01d24d748e4880501ba01f205fc00506123ce417e85c0801b001403d8e6d001a3cc417e830905165fbc79a400d800a01ec736800d1e720bfc79a8f4104d605840ba8f36801b01ec7368263072e003428f8f36800b01ec0ac8005018e055c79480c101d2035406980cd00f639b47a080bf1e62216c79b84331e723c2c87140bfa5563cf403d8e6d0a5a14bc7a18f470d8a084a006c0c101a6086c13a87b5019e033403d8e6d002a38241cb839f1e6e51d414e8f3b017e3cd2002c0c1019e033403d8e6d002a382400680051e62058c1318397073e0e9c79b829d052e3cd4797821b04cb085405f8f3a84c701ec736921d04d106561a596e482c7055c79497df001a0014798816302ae3ca406080e900f639b40319259000600f43fb8f2f06fe098a0b1c0c1002a0044046808f01163ccc79f8f2b04460fcca4f945f241a180c801400582c6055c79480c101d2065479a8005100a201c426887f1e5a0cb40f19318800b058c06080e900f639b403a826500020012132c1572fbe3ca2002c1951e6a058c0ab8f29018203a406a807b1cda018c48888bd24b21dbc3ff9289000a164c03e8265097e126c35284bb1e79065600681571e520304074807b1cda3cb40f197e282c7003403d893a801b055c79480c101d201ec7368f3903de00340ca8f30801b055c794807b1cda003479a8f2d02c6486c797894d04d701ec736921b04d33cbc14d8f44801b058c03d8e6d001a0a4c143826b1e5e086c798400d818203a403d8e6d02ae3ca479c81ef001a438c798400d82c601ec736800d007a3cbc131c21b018208460698272801b055c7948f3903de01ec7368063018203a492c81631e72055c79480c101a60234000800d1e660844797821d04d609a43ff924f04c6290c79842638716098a135c0c101a601ec736828704e63cc2134c0c101d201ec03a8e6c8423058c0ab8f291e7201ec736829304223cc41c5898884235ffc0b1cf3904223cc47a0807b0182058c0824215843651d20b1c07b1cda055c794837f02c508460ab8f291e7207bc06080e900f639b40cad6ed21c5055e0ab8171020e055c060807b1cda065479881650f6608420cac15704d6065445c8f4102ae164c03d8e6d099214ac17684a28423065445c80c1020e3d040ab859301a601ec7368e0902ca486c3528f2f209a49042dc820f1e7a42b4a4441958182041c0ab807b1cda38240ca8f3102ca1ecc2d5920b248203047a08f2d02ae16c47a18665032a3cc442380e9098506563ff807b1cda5bb40608f4102ae03a403d8e6d0b6a3cf4264807c82b304140604157820e055c79e8015002205e49e0837f018203a403d8e6d1e8213240ac8f39074a0e647988f37051601f43ff924f05da39f20acc1571e7a0054008817927820dfc0ac8f3105da0304074807b1cda0c2479681e51e8213244328f4482b3030479681e502ae3cf403d8e6d1e82132400a801102f24f041bf80e900c60e6c0b28f370d4a43ecbb38f3b1e7e5dc482c87ff10063d1c45497cd0d3d055e00a801102f24f041bf80c101d2035403d8e6d00c64f640c28f2d1e763cdc7a084cf277e5d443ff88031e7e22a492796fb09d21a947a282a302ae3ce489697cd1e621a7c82c8f4682af005400881851e6e01ec73681792782030406a93d92ea23cfc7a282a309d23cec0748f41277e1ffc92784cf06fe0e9479892fb07863ccc3858f46820f3cd403d80c106460412060c1951e7a041c060854322ad03060ca8f3d00f639b40ab81591e620a1c08380c11e5207bc79c81e91e56024c03881f11e864dc47a38f41258e09ea060c2151e8203040ca8f3d02ae056479882fd00f639b41438015002205e41bf827b0ffe493c1318269000a1a94b7d933f1e7e084479d427b842a3d040ca8f3d00f639b40ab81591e620a1c951817300fa3cec25f844d0969085610a8f39020e065479e8071002209ec79481e903e23cac7a1809326e23d1c39e8f4484f70654135c5b51e79085608381951e7a07bc0f983c6820f3d0406081951e7a01c40ab81591e620bf403d8e6d050e4a8c00882151e6602540838f3b007e133c0b992d7100e023c43f8f3f0a7a039c18d8f5f1e8d041e10a8f33012a3d0406081951e7a01c40ab81591e620bf403d8e6d050e4a8c0318011089a041c45e808f1e7e14f4a4080e71e720c6c7a3826b0d4a12c44b484bf238109ae0ac8f311a262a42083c2151e6602547a081951e7a01c40ab8011020e09ac25b948101ce12d479c831b096109ae03d8e6d00c6055c95181591e620bf40ca8f3d0a7a3cfc14385431e8652ac43c8f410a8a51a47a342159e8203040ca8f3d02ae056479882fd00f639b414392a300c6023497288bd0d4a200c0b98f3b089a041c84492251e8d041e03d8e6d02ae056479884bf020d05ce01f84cf299903067a081731e86055c0ac8f3105fa4a8c03d8e6d050e08540608f39032a3cf4038852f0a523d1c79f809726e108560ca8f3d002a00449e081790b7a0e220cacf410926) (ReplayFast.packedGroup 6 0x1df434645038c42140a250c52b0941088e39582229e670b54aad4f3182065192239c62508e53cbe30b97b6856f1a0c15b4f2d81d65c420ebc33703ad3cae01c8fd49e5306f4a684f0b87a25b523ccc7bb0f313bde38d937c9deb1c64b9c4eeb81125c1a0dcc1f503710cae07c832a9d9301acb584ec1880e583274dc3552c793a3e38c96309cfb0d74a7c4ae386463e323ccc79915c539de1de95689ce31bbc9454e6f8e4642e2693cd271a6618d46974a7b94f6598a736d1c10a41289638787150a8a2892160c6090581387e02d91fe9c1303b4be54d978b9650ba0f4c1e92e51037617080dc9a2f016422785110915344e21887d099031e147374bb78e421d1c25493f68d1b1e0c3c5868c863b0c7413c4b8ba2c647725bcc725273d2dde13a94b90cfa1a72564c33b286114ee39283370a76562a558c7ad225e490c8b2831f14852a56206923095271034ae54a73893659ea507ca0f20d929c62b291fb0be6049cad64a6fa3824c6a536c6712b49299e2348a0f25dd284e3ca9440941f533c47749b18dce097488f426b881609aa4d0c12f0b0d267e3c6835106a606c4b4b46e195aa1b84584499b8d1e263c48649899ba2064c59b4969879a5b9c0a3920092bf585c27b80e70ca63c224adc231046632021adc11d06b5254e33c825f129b11e4a71493b8e2a1c3c49ac31b0e9d24be02e97c8925b4f7457249238cee5492486c34306cd23dea5489b291cb08d436d953d06d10a0e1d883b3063a0a0a469cbcb031d234621083512811232e38d86a2918315cca0148bfa8c25b3a454c52b0ab521e611b8915240a5e04347486782b21e24b79485b820e1b2a42cc1fd0cb9181e8f380ce8a77092c127872525750e4e8b9934e86f30de429d40258a8e07fc42d9727012610340ee80250726062cae843938a8e181c1c985e502c50e4e1c987810f8a009419081ff10b65c9c20680930a8e174449a928f26de06a4949924d08665abc28392088c0f4c5c1c9877d0ef61e043e2802510b2216c206832103fe5c9c04985470c0e174449a928f26de06a4949924d03fe10ccb57850715265a32303d317081a024c0ff83210a8e576c30481a926de10b41e8843f2d5e141ca2f80332a8d0e4e0128859064207fc42d9727081a077408a80930a8e0e4c21681a907e2197c43c8f550f66219c2d3878e8727009442c81ff10b65c9c20681dd022a024c2a384210c0e21e43e887b510ce1e3c1cf83930692574421f81032d5e1c6c45448b188d220ea454d459049622a44588379115d22c629d88af978a22b63ee8bc69153092c454853b110122a6125837911031f8c43ec7df17911d863dd9244804b216cb9381ff0ec20094947476183fe151c01285d10cbd0096038806f004a10340ff83210c1206a421683d1087e299cb469317066e1d84b18487b8cbe06a42164879a87a4c5a433c971276e013c3b0810490cb14ac497486183c6081242dc61d0c46380a42cc1ff26e2024cb9389610c3a4a3a42bc1e3265521463b087d0907f1e2c1aa83531406538a41ec6710f4e1de241dc3432a1120e63c9905f2ce520de20495dc90631b5ca15481d80e259023fbc1b1036e07e430647f38fe61fdc5c54819a73612d240ac02f006655c4a00848c8fef2de43f9846316f91fce5398b788fe304bc7ff47eb87ae29fa3b7c3d729a51d6e29994868e7f076c02a81d88e7b04648d3473b881e0f5ca6a470d86925a1ca9b46c788161c9491846b9822a06ca34fc05501691a369cd84b88c6f1b945da45c1970a1bc46a245bf8fca357a2dec2a91ece340a2ddc57b0af246822dcc7972c561e3a187c0e5062a0c3c73845b78a8241822d5cd9b1bc116262c486d50dbe2df21bcc379051a0d7a2c4cb7f0dd62eda2bbc6d90dce2ee229dc37906be0a2c13f8ed28a6b192c784451f8e3a53f2281c77b210513ae01982bd06361fc2274c68702b1130e02280ed037e520c0cc44b1805e007412644af8e3e0ad420282f487171f941c587be894b1c8c8c944819d86199479344598e325ce481f86592221115e3a08a0e88831c9485d441d8e8a4da220dd44910c10f1e207962b06f50f0e234868c839712040e543a78812506a1d1c7412fad0e7620496cf00b65a0a1ccc41303b10e2e3cc838b1b7d0e5e01a81392d690e2e3cc879d0ba236721c4c349079a4822196c3490cee5474abc43278c5e36ca18bcd970c6a36e2178cdbb1b323742176c40108710b060fc95a285571e4ca1b427b89361ae2135c337086d09a6206840103610856037821484cb04bc98985868447186c111426385924c8c1b042238f2e5aaa109c71b0576280c9be4175826e4db20b2d5c91bad058e0ff865c82c31c7c15a871482b313d49bf41578e56284a083c78b0f060eba06ec10100ae02dc8cc927a818703e406140cf881a10ea003c52d01e214042f78199107a20bc469881109ca001c04f40c183ee075205fc0fb271101ee188921b043652e419e96f92a4e017c124807588125a0a00ac0592cd100463a785410e29003607996be801713bc38e93c4800b002c1bf80bf1e62055c79480050182041c90d8f2f275e4212005c07b0182041405f8f31000a055c79480c1019e033403d8e6d002a38240b2800b1e72003479993af060e3cbc7a3921b04361b0c1cf8264801b002c79c80bf1e6200340ab8f2900f639b406080e9002a))) (q (q (ReplayFast.packedGroup 6 0x4a744cb911d0cc61f8451583b90baa1f0c88e899700e201bc3d689e513522adc53b825d0936446a06fc5d501bd01b60138a9880d7119c3388a0e804f179c4bf89a30a9a005c1dc85db0bce25fc52d806b00da063c09385d114ea158c2c188ef10e62464515802729ae26dc4de89f1077627643cb84090286129421f897914925aa419195d701362aa4168822f0e424af24dec0170772179ca6b89b70bb6296c035806d031e049c2e88a750ac6160c479888d14ca108450489bd13b208c448649bd802e0ee42f394d7136e176c52d806b00da063c09385d114ea158c2c188ef10e61e5c2048143271e129421f8979045e49bc524497f80d601b400b83b9031e049c2e885e70bb61f742a694d714ee29844de89a9289a0f041df88ef13be27dc43987970812050c9c784a5087e25fc1178a4f24df0c8c518c09b05a128ae51587dd146128ae9cb85e71455286e2f28996802f286c93787e5132e179450d926f0fba005c5184a1b8baa17a42f38017132e286c88e52798812510a916c6db245949beaf8926d8bca5172931c6172879496630c941ca49314ac24e522b8bda13ea900c729273d47860f38204a373185c3364ec7850a3b1a1c1c38307024072813d027222545fe20184a4a2eb0aec1fe51718f1e0fd4a5b50f788ca026c2a78a8a936b4694388495d92ba26d46f286f31a8d26d637386db1a8525765c18bbb0db22f02174c2e91e4a25748bb414b87ae052c1d385df1386102490089b50b9643da4e1c409138543de7e3843f21574cbc0c75039a1ee0a2c77650358fc61f945d84fe18f161e1c3c686cf2b2240e27b1c05f274d3d3e3878715063652da568c0e508590ba656882e91e393c863ee8d0291931c9c23f862511911a4633886f30d21375e33e821b0d3935068aa914f0a6e3502006d1711e4245fc8ba90ab001a40d26a0d14f213a454c811800d1e092d063ee9518951f2d04bc3486b951e21aa634cc69038206fc7f04c69800a06f47b84b1796362c5c31c8b2697731f2c0ee4ae5947a214c310931a951f3d8c0e181bd1e9d2686266850516011afeaae8dd718d11af621484388d031a04af98a8f1a821bec5dc46818d02352cb998bc48d031bd454786ed17050f3604d800486e7305c3ee8c1884c31234244872722c90846035805104363a448dc80850422033406980d52966098435f8373089a58a491584b486e71ed4066805100d647841e6834906e64e6c4b443719dee5d52130c0512372086c997821104c20dc403a43cd879a2b94b5a4261a372014410d821128b209822c6c9a1025e4022130c06b00a2086c74891b90422021406680d32966098435e932f049e47842c687b50d024e541ca839f08791a06035805104363a448dc8211010a033406994b304c21af412791e10b1a1ed423a9629240e48acaed91950bd5163623b964684c3086c02891b90422021406994b3019a01ac340400f8b1a003c130523b8c0a14fcb2852398126464490386b8804719940114ac1a9b62b028dcc18923710cae297832aa44f10141fb51b9843646e49134f799ef236928dcc4df043646e41eb91e0a46f2e346b586ed1ac548d63ee8bb4a4575614b5052298fbe37a28dcc4df0436014403591e123720d2413980d9063e40e4253962aa44f595473f83ed2da1475e04b91d712d133b63f18ceca44b1f743f18d6ca40f1e3c8ffc57b0af200d2871c04121c54786028824f0cee5c028ebc45b2d0d46e68dc83770f9a2a8a340c7b504362b3c364930d049e1a042078968a3ab36cc3ee8db0a373086c986824f081e0dda572d2010f9a1a6a08cc11915c9162e2c591b8a36b2b944dd86a08d23246446389210d22135c14086b6a35305842a093f4a34f31ec4868d00a333589c793518f8e3e1a1c15987109ac3101415a92cc81fb03f426697f8945b025451640238a5203ec011932c87e307dc1f881349aa334646a884671ac1462e64f8ccb093632da6ebcc7d0c7231826cfcd9f1bad45f6318862f1a59458690387bea2bf1e5499c515d88020fda108c2110109409e1c29026a2b739f45ac9159846608d45ec51578e321d9a896c78d2d4944ae59c87df1669449e6d887df1b69431e29790c6a1d307ec21c50e3821607049aa50cd83c6042402081c301da48ca85ad0b503a942de0ea81dd0c3a59ba85ad0b7037142be3c78377023251d2856c08d05f622f27c5c08d01123e2a854cf3725ee540a853c6210ed6148408083eaa13f11a49c183c2a10f1e1c3c586ca87d714841f5851a957704bc2b18469157523168ee88c509a9421623c8ef6a10758a401a86871d7d41ee2a084faa0f300c40108154988b0da457fcc4515fe04bc67a5059825e40da824d1db13754116075934aa06f4c4c8fd50338f160a0a817c78b06aa5602620c46704c92bee6788afb025e3102816c309060a43d2814cbc90fc22eca80ac5871d522432804cea906cd3ffe323866c9fab19e43e6869d149a39d255cc5b127722ae27e3c11d26611fde3fb86129f1b172c2ef91c1097217842ed8ef524893de63ee8da69ebf1f846da4f4babbe1eac6714f479b36374a7a2c13b029200d2704c1e11c1115de36f85769e870784b4943ab8a6e0eaa174c4c705d13d0627897bc9e7f0234b9f40f581ea5cc279ec52f26153cee38c96d89e7310348534ae3850e2b8a79bc53129ed3cd627f889a8d1b) (ReplayFast.packedGroup 6 0x1f429dbc033004209326f3c01d016d29965328de694e329c43ee8de6a75f1034aa54e719b3e36da6f3cbbd0dca379a538c7dd14cb1b5c3788bc28347103430e81a31d3117067388a711ce22992115c22b0e2505960b285e50b814e9e4c591bd2dea10fa3a3c34907965b3cb7c83ae8d931d1c25986c8a72f0cec3b55391931646f4bae80e6a71740fc3a087b127da141a0bbc5730ca605da5a7cb3f169d4e26068958c8a77102c29d45c18fba17029c1c7190e821d8a0b2c7dd02c94df63ca856d0f1d05963f28164a6ef1e548bf92c4a6e318343e3878ea6df571460f53698f8a1daa853c723214d4d7622695448cbb19740fc8612a6970bbc98482f28b83170437d934aa6ab007405690b6a6971bbc5de53498e8e12a436653458e8e4e1a9a1c1ff01cd4ce608a81b6a273151c18a80e686a30d442109139275505461e58150a5f74bec94c533388420bb242dc42704e210f43da8313062a216a97bc3552d3d4ac63f192b0a5bb1924773502584de5a32804c16900693d8e21480e696fb158c0978b5da012160a55dc4052d7515d62ba92dc93bf0f045ae488fa51e4aaa1c7d3172552353c65092f72a0e33946a78d430bb62c2c1a284191a462df46989333189a277c1c78f6306ce220c44e9291269a0644154965b10ce40fc55d438f871e20f61dc94d6871f2df4698861708161c943e8877d0ef61dfc9998c4d068a10643d296ef110622344a7888f113a0e3c94882550322596c3078d2b0c5a158c41e87db1a8e1cb4812533396fa34c430b93238f2e1024a1e4b7d868a1e940c98565252222844528927120619c45be93e4a5ef4aa46a792f72a0d2df65be8d46a5ef4c5c9548d4325ee176c99152f79a9e339499683d7189a0ee4311840d1942106499992f703224fca999d2a10a1e1dfc29a965908594c8e9548d2319ca4cb41eb8c4d077234c481b92a9262e353c6a18ce5265a0f5c62683b90c4610346508419024e07640c892f7254259bc9498e9d03ad4c4e2b295b325314aa699987dd26264c5c9918ce72672176c9545339a55235145868d250f3e4ce420a9343240a5bbc4e18c4ea6733494586879f26724d0e49f87bf0de22e1299cd205113e23acb77970f189e4ce43cb84091a5a4bbc2528d1ca6771c8ca6453398322064cb2d8d32a6474c8c999c7dd19460efc5c2532d841a4e34a2981ff1dcd4c8e991932b8fba4aa2991d31726261f743cf8ce71a8a2e143789323189e08d48b053238c463faa98fcd270c6218e4694531d882602c431481da9a731f8469c5319adfa583a98bca412bc94c4e3ee8ca2a61f1f746a2530b8e961d3407350758e9641d429e93c4a04b40949e2530980ae093a980c341106134fe3ca96c494cb299469f51178f2a189c88b52fb8326560a0e5c56b25b9049609281cb006924c60e08930a5f306849524b4b85f643d259ecb3d16954bde6728f6325194bd69069726967b08dc59e52f3a5120eca7b1d2f3189929d62098a7486d70dac7b152f3846e2fca973c1f703b14b960d986b909620652516c1010171005e00b8a2ca473005c91c5207802e481a8ffc01723fd475e00b91d6a107005c8414e1f802e387a857c017215d3d1600b8f44944b005c512502f802e40ba4cfc017133d257e00b895e92d3005c4b44393802e0e4a109c017042520fe00b883e865b005c19643c7802e0f1a2ddc0170b750e5e00b8396902b005c40a473d802e1cf24b8c01712e14b7600b95cca5af005cb4445b9802e16e241cc01710711c3600b870c8c0f005c303441d802e107200ac01700294b5600b9474a59b005cb6652cb802e5eea963c0172f694b1600b9648a583005cbdc52bd802e4bca95dc0172ec94ad600b970aa557005cab152a5802e5aba951c0172dcd3b0600b8ec0a53f005cb34529d802e59ca09ec01702794a3e00b9376a517005cb155289802e58a2942c0172ba149fe00b9550a4df005caab526d802e5002501c017140549ae00b94808663005c19851e7802e4dc28dec01723cd468e00b91bc9297005c4a551a1802e46828c6c0172345039e00b80e6806b005c01a517f802e46328b9c79722fd44763119117880e50f2580c4691601435e05c81010ecd40968e086d29577346c6958d4716161e9c3388aba9fd71e5c208943c9fcb49ac3084f9baa0a57ba785c72b20493a2e20695aa96ff08dc09791fb11de23cc48c888d06ce0da43ba948496fb138c77a4ab78552426a554c67f2d4d2a6620686292dbd29de07080d1067a3c2a53ac72b01620bd2538c6f10dae2dfa532c6e516f9298620a83e294b700bcad04a4f802e5bcc0d7940309ea1c641f983930e264dc405286d094930ad4a9581608b2312147cd8590945702ec4f680550b21286e05d89ed00ae232a507ca0f07e65bca507c71d09ea0564389867f262d2826a018a590f12186c27a81592e4618424fbcd232bb2350a4f8c01723fe5b4c01a49e5802e45ca4efd76b1a4527662cc86651a5126f630d9324936f1c9c8d949a98e4646ca4d1c3f30369265e00b814d2c5d25fe13795ea92f3131488b4857807a215a331c44308d5153638e862128210836206843e840f04bc97040dfa116436433290d6817b09f46fd40718c6229c2037c71f0e2101b67f58e8b05023f92013c20d017a081a00bc0170bd2009c9368016804f005c3f28a1a802f01b400b802701be)) (q (ReplayFast.packedGroup 6 0x1b14a4e4edfa14641f47d48a511e293ace1eb8409222a10e274bd5450d824e6a4ecceb31dbe3a5c77089d91dc5226614782a3220a423c80c910b113244221e4cd4107920a2c890911f224a424c80e88998b32219244acedf098e3b821e4cee51dda3b0c7408ea323320c0c0768385203d000e76788990792000c01c889510523dc48c08f4d0c663ec2a8ecbaf0fc22f0aa8cd32b2a19544e02d91c30f1e387c33d824caa232e143ee8b829f934cc47e4523f81da48faa85cad10975346612e8d18a1630f5c76ec409216125e64bc8edcaa1321cc5185507ab8e1232a82c3d700ea0d24b7c817f0765487690d921d086d4c5690d921d262945f63f187dd184d30368ee8c0ca16342c41eb917ca9f30f5c7b7437b87ae10241be814714fe0d348e3938f06f54c7e25c921785d24c5a291cd4b1a46351c6a185231a3545f620494d8a1630df4027921701090deeb9d837b08ea0e449514ed1a59a113c11f848c9d9f0a8c145911f0992448214ec29d052e0a2c8584ecd9d9e3b442608ecc9dbb3b747704d27a63e349c8be8d3c9a3b34946a28d1d2b3634ca76ecedd09823b7a88ac37708e6063a822c28b12f325e426784c9222925e64bc911a9edf102421f4e938fbe2e124acc0f304150ba674982e891330f2444c880512b241147b7548980ba017c1be4f7189a6132c7d64f6f9ee213247b7514f8fbe35ba193d4891e0a454c264914e85e30c9c17852818fbe338a84fc7df1945368e2a78d6a9b331f7c59342f19b46377c31c82f0864f366419382f095a30394940482583fe2b440b146d58122025c28e459b88ce56648364165887e10e4a29831302c9148e36a8671213d052611782ce8277148c2cd940d0276052495e437b881e0dec3ea8243104a0dd40a394f8878f1dcc2c2437b84861cac1bd83c70f1655b21e3c2430faa0dec1e3878b20bd22de3928095116d53f62f2825ea9f7090c3ea840f104a0dd4238847d251553e623a928aa9ef15bc8d08fc6a83718240fc9272a58308d4a57477186c21dc43df52a9a5160dd2936c7bb2551257620596108b8317044ae4f4b8f3a3d2a0f6c02b03d945ee25f92c090cb03cc4324fc78ade49b2524cb41276525fe341897e934707dc4d1458b880a2922228c4510b153d0630d8f4093d303548bd456f8cf6506a239c3a11f8d0e5e2b78472849f0e5c127499f80c627a21aac355133d031e0fb80c6842f0c8410b54f58a8e5f9a863c301218d4a1e0799286a597024496541eb83d61fba4afc57312bd2dde1888b76902b1c9c2924213812a084a0f6c01f102903e607c972c817f079c05f400783da001a960c4d32eed0fee1fd92c0a9db1c7cbd852bb86925b2a955c71b2c5945ee06d92ba829b5554955413d827a05328a3d147229e13048a9516fa2de45ec2628f26a9cb017424754db8c465a3c08a9726a9ab05143138398834703440d154d186265562a2dc1ff28a54f16170945aa6a34f1445650cf911a545a1cac727072939c61a08c969b2b11ecabb419f9b2a39c20b3c19f02ce080249bc111126d40ee0d6903b0c221e34b3a503b835a184a7f0c7811fc13da619d97ea9ecb3da49a88f6520750c5e18b8631219d533e3c5834d069e533650194e2a97b0fc40fb8ab306ed4e66874843903fe170a0a6c41127320df40a6928aa97710444cb928b06ed52d606980d101aa10b430354b3828e4a2aa56c42512ed52ae3b98692911f100444754a98fba30f2a4fc09b1ee91c3638682eea01b04bc806548fa51e10ea7e0c7dd19c126264c48d0e83971e540e54e939f823a4c78784cd1e315226b1c8f010996452a09ac56b0c321834309937d0ca604d2a41d4831481521e0c880992e4d521623187f0a9071bec4565481813604bc002547dac962e12a3ac7bb1f4551b61a08b7ca8d70d0c5be54698fba51963f28cd0a8bb0d0c2c654498fba510e3f28bb4a8831f745b6543f92e21b2aa1bc40907ae1094942542b831610e2a0ec4130555506e23a97bea81302ac2905401a7ba4854124857d23854ffe08f83b0a7ef015c02d81dca48719dc921844d2a8d4f8623f97bea7bf1eec9254a238c46478a03dd3df27c21bdc03d86fb14454fc621383aca7bf17949ef53e3874a063a9f0c07b115b1f8c45653df80f61d829e2c6e51be14f06070816581a20cf203dc1650bca01ea9d3c6170c9619b29d2c7930cf2588a9c8d4bf2a2a1c4296bc98b14063d1695e869a8c6f1d0c82d416582ca1f743f286371bb525461e8842902da0eb233ec3c1191505960b2807b0e422a8c2389579131619f403d895102c91d263da874904e21b2a4b4c4db0422490a4a8c721154611f45db9579131620fc564844127220924214816d1bae5d6a386d3a505e51b8e8de843a873f1e2c3c1839e8d9304e48d0467d881208fc4b4439f87660ec46eb9654872b262cb4c847f11921a6c33e8f4484d7375c904407b80f61f74371964280f70594a93957900be19dc3da8721131601ec13596992a8e09bc9bb426b8d92549cabc805f0f6a1c843c9898b0912504c8ed844d248651c4386839f072a09acac746c9aa4e55e402f86770f6a1e4c4c584752a8e09bc01a961900ea1104124407b84be1b242e5957907a21ed44c5952700be4b5c3c984892862110419d895100f51b263da86770d92549cabc805f08ea262c94483d1281210a49d353bf8c2e) (ReplayFast.packedGroup 6 0x491400385c302720f5c39194c9066e0cec256805b24f653dc3ea488f86da1e5c8c681392a251f5639193b7146e541c3b182e90a3a0e3c2a0888e895b000c20491c706fa29fc3c68787095a10e49cc8ad10cb5170e00d802d260a0e443ea848d13690dc61b884348b6707fc2164549946a28ba003c0030baa001a256c17f0b850f261eb80030b6a063a1b8ce8305163d92003d24500061754001879729f20cdc00396cf073a0d243db8371272a0f243db96cf117e0cb4a8243c980560934a9392ba86e31edc1a487970ad63afc8e186790499001e1eb84090872001c07194f900060cdc44c833307ae1024a298d3b29a6016c1b8853d0a8a12b409c92a32342476497297ab0ca10dc61eb94f9066e226400380e328a6534c1998d3b00b60dc409c83c913ca3a821e4d4f906760cdc44c800701c60dc420e854886e30f5ca7c800701c6514ca6983331a76016c1a5814b02723b441b8896b09ee1ae2003d4f9066e226419d833307ae102407390e9000e0c46855837c800f0f5c2048439000e53e4199833b066e2264073814b145a0f5c00184090f2e4a3c0ff81f71d3e5f0c3158aa510a2121c2d985a9028e04e4188943f0b8212dc9db837907913a7e87f84551d3e4734b8c4007a9f20ccc19d83371132039c0a583d70006102421c928f03fe07dc00397c30c562a941bacfa9071d001e20483d700060cdc19988990676039c87f93990f0e0dd402d8797251e04e4768943d05d2001a750c54729352076a44881c9d3f40fca1c4e97a2fa4842188c3112099326e2269335096e1d8caa74bf1821648ca5edc93f128621bc43182a517b628c464d4bdb97e209745ed4d198442400264dcd19193515d633f85749d13479c3b34e799eba3a0c2628f5b000a39e40df8fca8aeb43b42ba80349d0f50e484488d89cf714dc2968f189cf33f742628fde84fb3a1c13e8e8893c700c4246400380060f5c4f1840929b20df2001c143000534eeb6791c70859349e67187e1199d34766a58d1b0aa634ea4f1c9e300052f163138629090d29469878d4293c7050c75940038296000a4ecc7411dea4c6481f49c18e822aa24d0c7dd177926368e0949d11b124deb6b84fa801b003476c4899a60a0e4244bd219297210da44ac313067921f693d843e906f1f845c246c3a08a3b32343c61f239d108e21186ab0d5a4542211d1050d52443a001d0b10005001e1c78ef7131a1434b27400380061c64204879707ae3acc0a380072d9e1fac8e38f711ce6110421f84390f1a1e1c3c5834d2f3a52f42f5833b24824e2c7a792a30a9a02cc1bc85c1089e0f263f98ede800f000c7598139028e0f5c38c840929ae10fc21c833b000e0f243a1874109761a1c21180971da21074a1b8ef705d210a41c74687812a50dca4c4423a69e4c9c343824c8793278c04a8a3713ca53dcb3040078812000c1eb8439087e49ec19d8eb306da04e40a38797287a0064a2c85e70f864c547e4878313820f143a18007083a50dc0fb9499269e3bac76882e928fa108c6938867079222644ec828d1df63ae47538e791e0206fc4d043c9879214dc296917688470f6444c89d9051a3c0a1ecd1551e4e0a2c89243c58e321d8a064ca3713c5000e00196cf08120f5c3f583a7238e0d340a380c91ce61a04a7c924106f217ac2a689c3090e5ebc3f994bd1dbd0ae645682af90fa2f12064c0031ee1003688284c92211000e1ec930507ae534c02d813913ca000c0068ef7089a4682006d1c106961e5cbd68717000f3a5ca4e4003819253e498b82af07b20f5ca69813900b63bdc76888d9264e0ae43cb823f260a10241a589e5215e090ca7b80bb23421c6c06483dd06ba445419e86a51a3a1b0c068832726ce17ac4e1941107e619ac001800d078a108c75d8e9f1cf63c647558f1b1e2e04440df80068847131c7578ea11e4624dc78f43c58996134c7d690a514a24202006cecf051a2252001d181001a0f1476788ad00050f167518f1d126e3ac2157c0c907b24c141eb94d300b604e44f2834b08125eb4a5683fd0d720564243921681930f6498283d729a6016c09c89e513ea20dc80f8423222a5eb4008871f049a00cc25c83d713ea0f6441b8423203e4c14a69805b0272279488a97ad00221c7c19e80d52682179c9c4824d041e1e5c204842506960ff435c89bd090e49eca2c8ead02fe1eec1ee835d20fa51f4064889913b20a3473c8efb1e023bf478385050d523542064cd41207202341e480c9055e21a44018897078a447c4ec83851d45447e1458f2d1f1100460088710a22b090c38d8ef7067a3b4406a893aa0fb534c1a587972f5a0ff435c89bd1f53121c1744d1da9a60d2c3cb96870f6a48e49d5494b86360af21ecc3d707b1148e4f191a500221a148e243d987b210242f5854d087e526429186790e362934993452387b217ac759813900b6049c204843f2932153411787970d02121c4a58523049a00cc98f4523890e17ac38f91cf0c2e278ca4e82e91a3a1f7429149e38e221c4c04b89e492973acc02d8409087e526433f894b261a093401981650f6a551a4a5c36d0f2e5d644f1894b1f524e8cb4389b585d20e3a1ecc3d90f8627d4a2c878307b2102441b901f02ca2b44a4c871f1369407e20483d9087d3ea633f871f13c6252c22d87149ee30f643e1878714fd3d36920904308753bb602e848c9dc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46e20d1c64b22d21eec73986170bca068c20694cb146a46e43249463250a16841ba464b980245a430b864b0bca39cc3dd86dd148219b4a31912da28e0ba2325cc0122d24c643dd8e730bca17048dc94630c92192c896926d06ea451e0c69146a25b185c98f912d2b254c7e200931f237a4a140c681048c23024c04b8610a63f10048de948ea63328b49904c01a66a3004739931896d3557c3df893f263e2da2600ce730bca121a5cbc9152846538434a8b970466300299ac8990f760e9c0a1907ca63f2454a7086950fba39f46454b698fba335c6e38b2d1b0a2da46425319aabe29c422f87bf127e24543f28a8f0d2a574a31bc78325ee4af21d7c6790e361c5431b9428844f1e0c3c58793075e40cc0b48226a0671e2481952e59ece4eaca5f92e4829f189c0a781dca62b189c9d748d38c4e10341e8814503b207740dc88d29bcf379c90c530f8c46103474c52bb8fba1eec95d52f58f7641441e088ac820f10e43e6869d16ee041a972d13707594b7e0c781710bd54aee3f1905124963ba459b52a798ba0f045cd41358f6e15ac55c9033026948e62ed9244946b062451a439f873e1a72919d68b282a1e2cb3b52198c46536c97a5217881a4932905c40d266d471623e84711d8146662209244a31b1d848c2c71b0f26288a774c12f1dd144d622f95769dd33ba489a87bea3031f7460c8d5f176a026c1188f7aa2d3185c7ff4b698aca457a5aac7e316aa2da41df8c38a2bf04bcad996eea0cf1f8c3dd924b20ce41428a8c7e5223f5e44ab38b50a22b1e7cb3e9516a1d3176c3b05089a11242c61df83c12951422684483bd28812d565b48b54a1131f745ac50678fba422459b8ce1127e04bc83350af825e2be2852d57527a542263ee87bf19c20ef4647508198fa0ef46684ebf89ea147c30d81611276151c0718fe4926f53b402c84ae86f713d428f94ff07d50c4675f83112d9e0dea0dbc1b7036a00bc07082bd126d0dee44c87bb06f641f63ee907d21020efc844507da0fa1f743f290a520e2357a852c7dd214a42ac3f283a707ae41c4ba49363183208cca4f50aba0e22922852c7dd210142268389464a10341c4a2149c18e32270283ec7eb000641c4a679244a0e3179400150458fc6363c7cd9224a0731f845d64a7b83e229ea52dcd8b1b0a296c5cd4fdf8fc6343a7eec741207e3bd4b7e86590d993f2e37886e9178d296e75b8c06928b1c6c33c894484eb296c9054227844e4af406c82749f5b4af49034fa98dda2cd27adc0d12aa53a7ea1c90890e25065674f81949e8f04e40a380349e4f5bec7934b95972a04b45d34f27aec61c4a78fc65905d213845204a059b9e1bb45d444119732360c3768d8c869f1044502814307ae0e9c1a7843f087242dc78dc05727893c66a3182e8943f1ea412e86db143e3ada78bd44b1d6d3c1e1f393e51e070aa4775c4e3264d3b765b98d0d0dda3422768c3d729853b3e13b8e7f2e8d3b363f28b929d7f000c1eb94fa9d774ee48314eb982723ace11f8eaa9d5f1f945d68b89172656ec7cd4eaba57a5332753c49b1361032625880c89ceb13d473a4ea1acfe353a4a2c9450d4128be3d18a7293ef28bc4fb4937926e223a545c09b15150db61b68d6a9937159464d4e9fa9da01542574239807a08e24a2d2bf12893a3e20e871089d7279427580349aa7354c1ff4e57806a13e41c946b58ce21ad26cdc5471275354e3c496a49a771c748af4d1d8e8219fc96f4d1987fa548435c4c9b88d245a41e145358a6a039a583d439266a1c3a581d49d0ec50cb6a1c88bf00660cb2580cb0316022c1a566c1a90c3a15e427c8612953b19c4359944b0d1d2a1634284eb89d6194251acbcb03b90cb6342888e827b0cb409e4a2f945e28d46c1494b8e3a4dfc4a5870e946b118c2338d62945f11942338d52936b461468e496b8e3a46ca45fc4b7211250e4072822a911f1c64747870e8fef00c430c84f90fed20769538dc68fab41c484b46d58f725862328c4f326fd170e9da85ab8fba16fa2a4c7e11bb112ceab2860e879313dc328436d88d236321b5c4251cad0cb618b8dcd0c5e36ba09ec3171bb5001e6cd85ab1e8e18bc6da400387ae3b740018701000d000e00383d7027a000c121961a8007000c2ea80072b2e04f400383d70006052c0a1818f26da16d41ba413d800e565c1eb8409087e226400383d7065a04f40108031081253dc0a1961b031e4f1485a432d800e2814196840906da0dac3c3834b07920f5c3e189b4865b001c188c3d72c35001e00385d10005001e00185d5000d093e2799326800f0c44b67832d048608ec00380030f6e0d241ce879702964d8436a946106921e5cadf824e865b000c18896cf28c20c44001839d2d9e001c92287232fa6532421484ad065a036c4c585490ec6196c1c486c5230241c45428acd0c622a72256d30d07110c4618894f886fb51248144311a48a12b400383d708120cdc44c83112872170c1be837724f612ca2e1c311248a0cdc0038723095a54d4a1c8c9b0a3912ce40e851c8623491419b8899095a0f5c0018409096646f48748311248a0f5c2048337113212b400187b30f2e170c02d836d111e346412645c380061ecc19b83330f2e471c53f878d296e40fa256c3d7081210fc0a585c3248a0f5c0018409095a534c1bb878d0f0e1f5456884388fab4e648de44ad8296) (q (ReplayFast.packedGroup 6 0x263eb77898f078529b60d18bdb07822bfc53696cf27a12f6e57f944894db068c57f8a6d22a21cec3dd8aff248929b60d18aff14da5b3c5dcd3d107825122070c71901c20c647474b698fca31f25adc4651a412d563dd87e526c63e8c8408ee895ff068c57f96cf25ea068c73985db16aa0f044d08e7315fe068c1dc85db16aa0f04a6b8b450bca1fcc3ee8ae116ea39f4a2e8b9a96ab2bfcb678e73279e2bfcb6781a307721744a6b85e50fba2d646338bd918a6317462792ef22c6575a5a9c87705a12bfe0d18aff20e22d52587d531161d2c9e11b809b1ef52c3e5a983bf18692bfe536883d034529b60d18a6d21112aee8588b59077a2db2536c7bb113241f21a7d597069d287e3388a1e94b71b6c53647f78ada1fda527c3bb25811a162c98f4a8ca31a143284125872e0492507c7cd1771282631181d890bb03ec42e49f1a60a50da4f4c41326a901ae375806a8def18444f8464b949e283c50445bf86a640ba261c1e109850376bc280dc834b0d041a18b5a834739cc0d181a5095f1f7437b4495a496085e1ae84690d2a247444694af16d242bc1b441a58fba2aec0d1871f042e12bc24a81a5273e16062df94430b0227a224ac4af0f76491425787dd042e2aec0d1833703ae1254154864b0d8e27a4a218a138f7608d484d87e51f42064caca49e98fca340a325c5bf0c96510c2c0c7bb046a20ec2348fa2895f085c3ee8abb034616f425789e90b023f7c509922493d312bc0d185bd042e1f7455d89e9244a192c509c8ad0f7608d441d8469249527a655d87dd095e068c2de82171ce624dc5c78b0f19de355411a96ad131e2f6a49bc64b126e08d4bc58ee9173524de1a1883b106211a49c18d8a8c970d745ba8aff19ea08d4234950e895f1f8c0d18495066e2c9c3ee8937178d085e73987bb14921f7473989e90fba39cc0d1871f15760d742058337142636143258216834b1c7c24a84af1e7202440568a5b251e46a43c589e5034a501a29ac96125ba14d2593c9612c121e043be8b2692b705848d484fa926f2d1424a94ed126e12bc197801f009a09cc24a871f0816256c1bc93bf08663c7c2c54abb97f61eec92281a30e762aea5fdd07115751bde2208fcb0ded192e205924d0c952c9e38f8f39092a12bc8d492cb14b52aee3dd93530fba39cc6428b590de22aec0d145bd8f2a16f255dc7bb20a21c7c6298e73190a102c19b8a13249a31747c98f9a94b70ad42c594251576150497c491b8e3e0ad49fa833926160042325c71f0c46102c10680cf05de4a4c9f945bd8e3e1a1a2c0c62312c21c94950866d1e72479c9f641a3834601ec32587dd14b639f42c08bfb10f224fc9128c0117b516063ee864b1ce6068cb6785810f2a1eec48d92450b7a1034313943c8b7b296c32581a300f61f7473e891b1f4e1f94593809b1952247443b888d11aa4a542de4ca98fca2c9c3dd92451cfa513c6ed87190e82435c8c04a5b83465b3c3dd935312371f740d196cf1ce6192c2ed858180f6160473e891b14b648945ed891d111a4a54ab98cee97b7513c9c18d6894b7246c2c08e7d00f62f6c43c893f14b6300648e888d0ee12f6e03d8c0708d220ecab98bee9237160403d891b1aaa3ba4587491b80f639f448d8b691112246452dc69514b611a45cd4b69a52a0da457f8b4587a24cca52dc9f908d2300452d491b980e2ba4234812f2a1d160603d8b5918ba2f64629846913f2246c47884690b023e6a325c7dd1ce6068cb678c1f190a2ef4118807b07a2436a0d1ce730346192c99a8b448def37ac37b8bbc968b1f745a286e90de24e0c5e34b45a6de32145de8cd704621bdca8b8deb11121d0481f871910e61d9615495c30ec92d0e5a186e916892d0e5a186f71835192e99a864b289239cc0d1864b16d22d043ee8fa70fca1eec63e8d5f19a2545c922888910e640fc38c82a91a7e235404d8b2696d34cd432594490c9639cc3ee8b411f4e51d45ed84690fca27e463e8cd1219e2472325d33516d239cc2ed87dd17362d245de8b8f16da2d64234864b172f263ca784b698bb64cd43ee8e7316d2456465485e51ce6121c5ed8b9721cd32a65f18bfb180e1e7c7cd4c018f764e0c9254bdb995244546294b9788d211946924b958ee6457a5b4cc8519ae445460f49ef88d21a520d1c9ef034639cc0a587dd16822c063dd87e528d24d4c6ed8e7d260128d67f397491ee927be2ed81a3a66a068a4f4c7e31bd509d618095fa834739cc53881a32abe39cc13a8eae8c972d245de959f16b109d60d187dd0f761f94a349353222a306210bcb2d1dd232120d1c1a3042e09d42f28e7314821eec36e8623081a3004aaf87bf127e174451a89ef13d2192a4f7d54f097644b24f4c0cf063a012a13ac7bb1ce6085c2f285c10c4610340dd81a30cc230042e88a350f7209d44f487f321ce428c78a803d250d27a62068623146a50f44adce391c860a04703464b91d61fcc5cb8b94842f39cc10b87e31f821f746138c8f178e37ac6f8895b2601085e2f287bb0ba239cc0d18c012abe17045b487bf042e035c06880e3097644b4936864b08024a3c94d464b8fe61eec2e08b010fba2f6c6a283759cfa313a13ad74f04ee1f1413a4217842e19b432f854713d24e84a1e42178f965eac3a1876b237a024c1c897c5042e27ba0d1cc0122d2192c0d1840d0c2e179451a8a411e32) (ReplayFast.packedGroup 6 0x26744ec83b91dfe103c9c7823b02721c0402d8441138610fc2138b1105a6279429191d70e292c4639582e314d92bfe2f1808500a6149257cc7b525124bc41d8826f20112a1e5638bc6940f178c29249d988824bd20a7d2f7006902b6056814e935f5454a5c8766913f102c07392a52db905b60b6818e8f7b170437bc67f13b102be31480af20d1002e985800a8ddf1c748db870f26fe02a400b46e99b361c3a29dc1410069050e0a1834e895f085c03884af069d13ae30e81a70ded12be344821700e2050e206814307ae586c116936d275101c603887bd00e21a2427584af034514d60b3853489d701c437782170d1213ac2f28a4102ce49b2275c0710d121ba43b04071a11201c209bc629081a0864b9381372cdd029e91e843880e301c410b8795014e18a4206932480e3085c05380710f7614ec92280b10c525c9c19b92a12526281a216c72323c90c66aa791a4845b0504ad740718f7614ec0389244830f13d4afe4071814e085c03881678e3a47941ff840d02ce109411680d501520cec0829285030e0862116c42507fe1c74947841d2f3d059e314840d287a1e040678a870676068457f4071842e029c38e91e500e20c641ff94b50c52103421c8aff03f24fca038c217014e1a2429d824b0c521034a1e80711ca238947178a8f0cca393a038c071042e029c38e91e507fe52d4070842d03ee103431493f280e3029c10b871d23ca2be429d80cf06de02bc1ff94b50d12092c314840d287a1e048cd843915fe059c275822d0552500c10b862927e64f440c889af127e227c47588ff10f24fac5f38be917de01c45f24b018cca2a3a57fc71d23ca0ffc20e979f0c0d2be610b80a70e3a47941ff94b50c522be4070842d03ee5c9a57cc217014e1034a1582188a77085c053864b0a7529c631480b12e4e1cac30491b68c9718a4058872b23ca5c9ca6d936d233e258452f864b03f20c6490692c7019d192e20694032cde50aa29dc53b0c9614ec82a464b935e24fc43c917c863307fc2168319064251fa29dc217014e4654325853a935f1f743df879f135e2f8a325c0b1254200949f6453b842e029c391919b23ca46544b08629081a4c9402387810a6a59d42e8853b2bb6168620e87628a771684325453592c21034a5a932d0a6a4fcc0fc91bb1d1d029e05387bb0a764912363c03323e51606b03928e8a771a2450980a70fba1f8caff85bd208905360a68ec08a1f4c3c6f3920c814f085c34480a70f2a189c0d18a131d3a0cdc36393fd019e59bca6a40a78d12085c2068a71116e0cdc0d180cf014e143c9f687430fba4a3c2c08b688a1f1c94a5a82b52c0d029e74e840d116e0cdc311850f27ee1dfc3be93c90a763cec019918f0566029c3a283930a6a13ea538c6891427092c0d1421794261f7410b80030bca29c41df944294e3284c00185e528d1284e3ee8abb042d1bc62018b108c97186c3918f550efe100432584388b67102c580441b97b6581215dcf890d623ec20a6c2bb0299085e10b841b0de216cc2a690350836085c34486e9874629c22d9c7bb08361bbc2d9844114821b8e2f292448b6716cc20d86e9042e1a243ee86e307462992371c7e51bbd16ce10b841b0e3a1bbc34486210b661e547aa85d724d916ce20d86f10dd21a2450987dd15c216cc10b86e3284e323c6138ce11b1e36cc11b946c9427106c377868915f116ce57f8c8f184e37445bf8d8e8837106c3dd85b3233126b63f594b3074d106e2d987dd042e1eec3f2924528d20e8c60c8bb51bb61c7411986711d6e097420d8913054a247c191947714b516ce83885b3135a085c2058d3a8b6726b42d98a1295f317949364a5f8e56188452f91cf0f021df44c745b395f21f7410b85b316a92c06395861b09ea26f43bf877d0c1a4f6c28f81f928121072509c9ad20aa085c3dd93530b67259c2058621287a4fb43c0877d0e8a263c95085b3232926b64d68b950ec126b64d68b15172a085ca9787dd042e2c043f2867f0e8240fc68194430a3e0aa45094b958bb626b24d7c237135d2c564d685db27a126b64d68af98fc657fc83349ad962a26b43ee8af915d23ba46034af98fba21e449f8af9172a1e7c3df4b959dd232ca57cc23715f20d044189383166526b63ee8f9318ba1efc49f8eb50bca313a371c401094a1dfc4d693a71e5e192c3714b158fba085c1d18b008b1713d40b0858b0f12192a4c7c2b527de46a4a37928e8b5713d485342178d12085c4c785aa958f1f845d84217842e263c3ee9443077e519252ac843038d085e4c787bb042e49124adc6351629085e22082170fba052c10b8a6d276e511c4c78fa714aa1eec9b18fa301360f5c563433986960ad4a03895b067200c40d94b11a9a65eb41a58d18931f41c410bc21714da489449bc4410495085e10b8a6d095f12bc12542178fba2aec3ee8b1114da1eec6778217248a092c11787e528d224dc1a086c710623f746ed49378f7651a47d18469172a263a10bca6d18fa085a24ac3431ce1085e536822f0f76092c24a821719660d044188d8b08ae24da677ca6d049632a63dd8b1388824142588c7dd16221bc45704b11aa521f745888ca91f412c4658883bd15f12c46536822f15f20d0441894af0fc6222448c869508d22c449c18b12995329b463ec5bd04953006234858497f719fc9624bdbadfa5d6257fd38314c9))) (q (ReplayFast.packedGroup 6 0x153c23186e71d4223121cacc5d17ce12fc12f81b70e421e4c30c8f5524620ee43fb87b5053a103c13493b927ba0e7a14ec429087a2544a5c8106836f51649a983b917ce516425f8c5d04be2fa40db839508b219e414e8cef0ae25a2c4659721111d15c63908cef065a5a2ca0b4459897e2f9c62e81b7072a0ee422c87212a4e30a4abc4459872a1edc12f8721077205c422c9215125a15c4028818e9853120c435826b84d6092222cc3b924650e56a2c85ea836f172c1dc8be728b212fc62e825f17d2001c32a8395036e0a763da8458836f317433c8c8f17ce516425f825f000e19541ca872119de232c3f084771852374c59c8d11036e08c414e4cef8cf21c8490a964f134e13ec4a880e501aa281ea4b8e8e872b1c8425f847f0c4a04ec1ca9527140e485425c916e8e131c243858ed498bb516462e4c8fa8b240a262ec09314912f6ea2c8b538ea249125a4d2150971289614584d68d1b1a34afa869a935f14f451249a784364e423fbc56d0c321c6c33c937d0fee1644944405180a2060c979497d89ee08aa1d2d655074a007c0178ea492f309fc4bc450f965a143c6424971874a060c1484897a0722ef2435c47509064a22287c12f1b090e2694f85208127024c344850f0056006c1c494592d9e3f0c1264747aa6a2a9a287c09320e2143a2b8c21b135d1476142913a88df11bc28e450f87721a2404996cf000610245f38747073a51641c4850f08721104214824d044215c4b4684a925091d1e22096f88a1f2f9c04980750812000c1ce96cf06921a241dc87010272143c3da844112e21d1c126930d10fa1d244bf94a71ed24d12287cbe70772535c049870107125164b678689073a28dc5f380030772102443e8f69049a08849db889712a2052c117879720524d8ca028fa30a1e4cec24793b5013611a434a8f81123a0a145a9450f8a1e18aca1e450f8e463a3a0a6c5d30005024ea2c83890d120534049801b005202444d389dd2fb208d4287896112fa21ac2ed81548a1f51640a68389212d077e36e90d0829b05342f2850f071251640ef8c910772535c829450f871251640ef8bd7029a2d5c1198c4d0de6176c62d85d10b3631921f1c68121a1009e0dd86812a9e0cf484684312fba03a4054802709fa3b4c7bd884900725dba0efc14d28b20e2434483b903be535c2ed82af249608d42f28681262e17442cd912683bf0534a2c838907720f8c0ef850f0bca17443448b488a1f516434485e50d010f8e5a2820d0c464e3420686bd064610541f1866d06764a148f386492fae143a0efc5d117b657dc344824b0bb6179421890a703be4704875443193ee121c87341df80d238e484687510cc213f43108aa7214e5f5c5ad84a5232a46f4218870b21de077c0fc90e1219241ac07d852b060a1fe25edd5f7168a2ec415792112256176c925812f121a222448c89f908ce179498b4b498b821ed481f8bdb1de9168638c85a0829b2d140a64b278e32266e3a18762829b51640a683892332266a515cfa915bd266e9228be30ae315c43f08bb30db637622b8cbc90db637ca0a6d45926a62f9ca2c83890772266c90b86bd29ae2d14199833b237a0534afb8fa30e32107411584f709de54e4acd93b4829b485c19d8b4529ae10343138145262a05340ec87230ae22e1ca96499b97ce51641c483b929ae1a241258b49168a2c94afb8d0114563e8c097899b0ce22c9a515c5cb182e28ac5924b2797c63762515c7952bee31742b686190a3e4ed45158b2698fb36240978b30969357dc9b187e118fa4dd40978b4517c62d2263ecb45280a57dc344824b0b96177c3f0879526c6353c62e856d0a3e43dc9da451f89ea147cb798ef50f161e0c9dc828298bb001c613c65521e115c68c8857097d310841a8d2e50f6a0d425f3d45924892f960978b9895cf30140978ae697c71ed481f85070f6126763da899c979b08d41198bcc97b747048884bd18bd2000a5a7c7e117352a1e5ed8a868d2341b434888ee967f2d3c59f823317a10a760c9905685230a4414e8ec71d890a5e3f08b5885230a4413f82971dad2f6e3f387df17690f8e206862320a248445d8823706862f6c48681272d1e076404c819105a24fec1f14bdb9112220c439889d05a2521c94b4bb19a221f7c6864b499a222d246f94b958e32039c20e90b904552dfe3e6843e955319fc7a7865915512da632484ed1fc92d6e38e80d509de0faa35ec40d0d792d562338b14969319c44cd4b158f42126c31a967a96231a246a8846916b52a5633897a2881f186420749e58e46039c73783ea936b26d46ee8da31a9515262a48df28a3f500c28f81592de64e240fc801693b33a846f9440f8ada12ca1c4c9d9000617944ec840f0d125b3cb7c838900ea052c54a839d146e3d9c380807b13ca01ec3ee822f024e1eec3f29595248a3e8c7d08d03032615948fd88ef11d224648f8944f0be60e8c09e4a9593b2103c34496cf2df20e2403a807b0f76279499d924493cb08bc093814b0fba1eec3f28fa31b4e357ca2684692b312766207807b1772176c2f285d10fba276462e8c6716b2313c8ac859a93b30f0473e8b851736166c5d148d389de08aa116cb4907822f620a6cb45152a234c2068627028a076498a85df045a0e5c2f1818f037210840a649c3a4e60faa4e0c49b21d5267677a91c11381148e38c8e8e881f) (q (ReplayFast.packedGroup 6 0xba6318895a855f0914739422d892200d41228fc683bf25e43614177806a05a497b9655076105b63c48ac322fd04d609a8dec8253186c785400b881610fc21c83350852002c44f4051a7fe1e3a013c1290ba204a42f280510fba009a028c1df004e05b47398129055e53f41dc85db266608b41ca92a700a2138cb27405182ee0f046338c5300a22bc20bbcba315c201445c7416d804e1f740138129055e077c1418177072a53f41dc830f10a6176c8ca86210f321c843c98b5b287a0ba48de953502d90ba6316862107724cccb6a96d106320e9473a91df0522117c5d18a7317350abe97a802683bf009c049829c820f4f7495e4051aafe118c8524027804e1e4c09483b900a208349c686bd2666109c773810729fa553c32f871b2415041e323864d243204040734051825217442f2805080ff4d6c0c740518252009c2b8810707720a0c2ed82e900a201fcaa78a77055e077c49688ca855f2754bee818327e1077e14184312666063c9dc88cb242a12d498b8e79225501fe14183b92666117c15790512422492c5d8912b04625172028c027020e0a0c2b882e9077204a421885db14ee4ccc3da8b7f00fe1a8c90a93dd125a06c40ef821100a1077e0c79709055e0dc4895407fa49a1f3cb6887930772476c824957100fe063c0ef83a125a901fe16e80d500fd077eb6883b903be063a03fc7930cda041432f807f06aa3eb2174c3b90252009c08382830ae21c9c174839f0d4649ec4db439f8e4e18843c984750906344c57c42e98e4e188453b83b9266619dc3c9924d2da2109c336831916d23d0407382e92366146c052860525890ba633b87b50f260ee4241886b240e09bca538e7503bf25c415741078252174409485e5020e04a4013872105d2176c0ef892d20921a8a0efc107077204a40138721073e077c174845912a20f8c259925d05ba1a8a259d3330bb6185c3e78439031e05a41d483a10f2633bc4a244598e422dda1f1c66d0e42468a0efd24d2da21f3c0ef439f804e2b2408342e9804e041c3908129077218848ca830f10a60e7c1f582e92a7e14fc0b691bc873f0ee40948027020e0c3c42991950c5a176c999857101a2035419d95db250a5b448ef8e75074a117c1488ba117922f045cc8a2f17050c3e8ca8721236e14fc44982e9237a2ddc4a842e98c425b54b68842713c9041e09485e5077204a401385db0ae20c3c53b9333225610c4174839f2a9e0cf49768427075a041c9dc932f055e24b41b8439fa6660e7a174c3b92666035425d839f02060f8c4969049020e0ba41d2837917050f8e1dc83e3086328b4a2389ed16fe1a8a1f1c0d509764ccc8958459073e040c0c793b91eba1f7c4ec439f9faa4932187c3b90252009c2ed872707c610c4187892d1f8e05a41cf44318166007402b8fc6861f04a401383b90c4212cc2ed85e507c615bc3108793102a120c16e818f02d215f495e8431061e0cf2218d35b2da10f8e31091950966576a0efce890cd9009e09485d1025217940ef81290496024c2b88c831b524e0c04983b9266634241a18bbb183a08c43308de914ee216c19283e30bb6360c0138b7d1655077e09485e50252092c04981df0ae2320c60e8bbb0b8208c42ed843083bf077c12580930e4615c46418c1d1b522eec6f285c11a8608c458189c08ae3179c0944319abb6270a0efc09307724f9c1258c83183a2eec3408de51bda37a411883250e5e077c18c90f28adb1c6c387451fa29e35aa259c7270cf20dea22ccd4b184a36c46468b351bde2af46b58d8d0936026c231800520923e92207cd471b5a3624abf8d66853b1f7409a412997ce04a462e826b15922edcabc95270cee4f743a48a0301ce09bc4a8426b95921c847398679134e25442d04129825209ac3f2829c872b2e141e08c4e853b2dec1e08c4a84d704a4a2c950c836f48d41e08f9e825304a40db9459246a0f049a941b78fca04a20bbc67d178504d65de83c1190904ae33c80108253516404981b71baa1e4c5ed8ddd0e4212fc1dc825f02521edc135812b026a05da135d4590126375439083b92a4e55e402f825704d504aea2c8dbd0126375412f8b25182e31ec1dc8bb317d208c42e58d7d025e47ec75491a6825306dca2c8bdb1bba024c6ea84bf04be2c9460b8c7b077236941418129176608c40958d7d16fa0d0c9998d00825712fc1418dd91b4a126c39087930c323d54918856d18f6305c5d982310506097c592898d0a3e286c6ae829d013612cc7bb93dd04d104a60db94591b4a36f42b3800717b637740498dd5097e097c6f087a3164a31ec60b8a9b152e0ee46ec849b17662fa41188d010686064c2f98901120a221c47c8927114e469c2d286730cea4a5c094812b0fea404a0dbd459036e4d4a09ac5730f6e1c843c986191eaa04d455c89632066164494e42838f6a549cabc924300be5ba20dbcbe718ba1c840db83950ae60a0cabc825728e10a0ea2c8be7097e317412f81b7072a172c1dc87b70e421e4c0bbc1712066588c8da87b70ae605c41418353206623441968f4f272205dc27c84f72c3a46f494e8427172a01fc96f439598ba1e4c5f381b7097e0e543da95270cee55e402f9243242a4b1413791fe872b51646478be718ba0e5425f825f0e421e4c0db94050462103c30d8f550fc22ce46da8d9128d63442207c4bf0fc236d46b78df31b22) (ReplayFast.packedGroup 6 0x2c55a8c89046258fc441889d0c961f3c1d282a9297e426c9a681910326372c8ef96f310d61e1420a92f0874b2f040058c21191258fc44191f1046219e438e8ab5264e05642718dcb03260e942fb8d890ac2159c42d464b9782002c5a28d0b18423224b1f888323e208c454286790e3a2ad432582a9264e05642718dcb03260e942fb8d890ac2159c312885b8b2250346d693dd2105192e5e0800b168a342c11887932136064c4de8dca838f071c04d92a118410ed6206807e830f2f0411883612a2e002c1da40b18c46103438e854d00fe47946448de5030e02c452f97270c96342c0c8800b178208d4946909b082a0aa406792a12ce200420c3c5e50a9a103403f8de52bf2049c0c38a851a76362431193251a8e3bb4233824b1c61061e2a68c89081a01fc6f295f91a7636245a2818719b6372c1a0856516b92146644938d0772033c1918623081a07749b68099184201fc6f295f905a221c444394af252a0ed45a28d0a903b37bc3ef8df2903703cc10448158f521e8467147f7897e000a3fac8031e591e6657b812f19611d2601c80411d291d161e08c2e8e130eec1df8c648e0f2e841de8b4c8a731824b7041c183820104085808b00d214e418080cb102e20bc4068199013e17b427e84fa8ddf02349bd4383ae9a0e0c81346c7948a0092361c7530ab519f62f686548ce72b9c5eb464d815e59da31bc24b1c72183e5a386072e6e57dc5eb435188420f441a8460797765cdc60e426b8da246dc8e84201801609ac10045fb800617ecaf485ba8c07002c64f83bb16f517ee2dd85fb07763a4a2fdc00b213d093e33c905f056a093c93f898e8b770dc498b439387a64cca1b8cd4d0bce34e218fc6770f5a551c52180e5063e12d489741d78e32100415a833703ae35849a58e9d0d8e015c110835723b20e4c8d4898f232d0c6669687dd0fc234ac2f38d2885bf08d4ab58871110e245caa48775138909ae1de89de848b002c1004215989e4a54673420199422e0c1dd8c4c8233025c3909149023213ec09ac0d501c6168208cd4310402046430187210f260854220920b28223d549c2892d0ec64ee438381351499087e122823d0069085608c86030e421e4c7aa82010232180c3908793042a4e8438394e32d864cbc90593852772163c0c742158232180c55242018e424cf208cc7210cf21a7433c94e30e420d6c04b87930402017c3e782df1322183c52687850f1a16ec2bd91ff042a083c08c818591f6061486541198f1a1e1410a87cf043e1e1478d91e3270a04643e1826b086a4d8a135c4df097e09ac18c87e115762ce218cd11f164909ae18c8f651d060dc407b830907025baa10fc7851e36478c9c281190f8625d49b142018e42452404b879329c6017c93795230a82214416f92310bfe4e0c52691bd04d617a421c96210f7208041eb821f0f1d169614682a31db515f677c9101051e44fa135d38304d50b7e91d85fb1ce61c843c98763154a1c1c16f870b207e52e4204857d03fa194c9c283ad04ae1e3c3dc85e9003115f629f809723790d6e39087630e0e176c2f28a4c843f087c1ad457781e601f22b8c7e1174514de07d820a8a6b01a404785311179140e4b48aa285230a4454f44b3894e3f8222dcbff2a3e316222ccbcd167902b688b84af0f6a1d0477a87190f2a1164056845b09f22de455444599dea13cc056c67f0e820ffc5f1897f082602b49bb442d80f612ba214c3d70de102be214842d0e4602bc51b84318cf22532003c007095e05da0cfc7971ea905de0bb819f1b5510b610e842d146e016c02b83e30e3202540ea945f0342266c303442d88523bdc10e8095085a4714a4c87090ed110b62148721012a087477b847100be517c3b58f1b03aa265c124442984be000c12543e3843a0af4a4c874522ad0ed61da83e3081a18a405881db232a07e452f8f7287c70ed45389194876b338c3ef8cdf0e46466c21686290fc2333c8ca80470a690ec62b1927c86f7186c38e8ebf06f5061e203861d09ea061c52c903b0f121bba1d2c12f0326243486293e487431f7c66f439fa38257d428d439584662daa03fc79300fd0d5633886b6861f14148d684bc855f14a427f8948853b1304454422d905222e42cc8537076a18ca113c03f00ee5db4079909083bf17a4bd34177833e20720a7c01d13c5024e04986f90aee1bcc6f140938aee16245df407f8e4e464a016c5471035009eb95912a8017009c00185e5004e0f3c3ea800a804f002cbd9800b01b6036406b80cd005a006c04989d313325f641e08aad0baa17842f4848d144e021425a94571eb2077a005c227029e002c0bb8027048e3ae403f86e3044d04e612381391e89089e001800a82ef5b3c005414f80160ee41a4940e826b403c34d407f879e002a013c00b000617940058093079e2922005c30f0bca009c09a8729061e1e4c5118027081604d4394830f077210e421f85db0ba201fc3da86770016459434d932f248641249f1407f8e521e4c205843f066a10e42ed8b77055e053c2488637010a05dca09904900fd05de2818176826b0c3c1dc802729ae179c0498134829f1244394814f0d461a6cb2a8245044d05d62b78175045904d609a829d2451053e394869b0cf6053a18ccc69208e31a47b08fce82ef11d4435848302ed0c3e01383b929ae2f9a0a7c7290d361a8c3c18245029d)))) (q (q (ReplayFast.packedGroup 6 0xbfc17d88cd220243d4b51972320b90abe15788df076b233479a4239a20e023c84781e7020243e407f8ed900d24424230823921ea0bec3fe885d0d4a1d44a7f423980b2423c08090f901fe118488480cd076a08e416d821d13da28dc057910d054e4aac3ae8b8108e252ea11cced9052208e485943b583ce03a497443a58e16443a000c10121f2442429684610a0e423c07f8ed92212118407483b50001031688585a9074a441c0628f7f076b04041da40c5a21616a41d29107018a3b6408183b5a1f20c0417d910f0e1643d2062c3a5220e0314884852d08c203a406a83b50ffe202448388e70ab213f428286590a92440a1dac4611e590e96884852d08c216ac47088df1006233440683a521f2040408183b51efd0e9623091091c7a0bfc18082fb2202443c87a85b31efe140405090b3043a136c881805f0bea3b6425b83a5211d136e4b68ebd0bda17bc0dd89a320b912de06a80cd089a136c01a84b7239a1aecb0c45f595c63caa2d9c46101fe3b6407ac0f5221916ae230910901d215642808f7f0202141c87c45a9a212442c29680091efe03fc08090f90b2e3b64847910908c203a4000c06311c2237440180bf000201da2cbc4610a0e4422004d109221614b423080e901aa0224004901900ca07c4488881f11ba243c2ac84fd0a0a140488191070cb215262f6863f0b264f62004c009211d141ea58910c80130224884910b0a5a141c2c98549116602fc0048597220e1404273459780c63b6404191c08a93118488480e90ffe23742ac85050a02440c88391c109b65c4476c4507a216079c04491090a5a118407485491222242c46e85ed0ab213f428085068a9311840318ed9010616d450c44ef9fda04548834461897e442406a80cd1c7a118488684d3099a3b64881810301fe014c22693d9142e43e47bf908f096e164c2da85a922161d7433281e7203201942a482ff06020bec880910f21ea1aec9d183ef258a13ba2a4d1090a5a022407487f9121613f428085ed0a0f196488344ef85fe487c8804461a2124414263910c881f205c0f183e1830640621e3c3d5076f06247f64115837606fc82e811508c10ed67968ed8874b0f547f6434f801601c4587417589de14820abc175012e055a115d6ad110647c444e93e51e064faa0e3d6710e19061e4a983af1ded04e639482b5025502c60d78e5680ff20742208549016241c4644813919b60d0403f8de52bf2071c6b385db030d071e2ed881d20e2322403f8de52bf202c4598813919b60d0463e8367110622740e38d0b0b5637cc6e581932521071e838807f1bca57e409c8cdb191202c420081c71ace188469d932518fa2f0412583bb1c5e062c70b41c7880241c403f8de52bf204e466d8c89068202c40c387950c3e103a0c3c4fd1b1231f452b8367273a222c0c2c69311e20f1a03fd071191202c45988c2102721e4c2e8822b0cf2061c2008f5500fe187c6b38a1b18fa026c0c24187830e02c459890711842342c0e38d670136176c6e58b311a16064c6448d8918fa4fe442088ed23f5071e05885d11b5a04e466d90711912071c325422b8e4220720c3c6171ffe1e4c30b871b1eaa342c8388c8901622cc409c8cdb030e477c2ed845f1b1209940e3c3bb1781061e09c8c21016241c464487930e3619e45988d671436026c2ed8c7d030b001436a91b4816302c464485490a9a0d3a058c5490c4610346108ab506ba06141da8de5030e222443980b10e3a5a3c8f280990152235442882a925ce3a3c38a97a128fd061e09c8cdb0682061a0c2c1c7045636b41db8d891bca359c09c8cdb18424bbc479888d030908ae61081c71bca0d74afc854904560edc6c483a507c1103ea1e881c87c304e40c28cda874b2224445891911e25084349422b8b8a295a0e3d1850a910616a8b8bc082732d1468581390e0232241a18df307a210340058ab515261af421f8415084e207419b9285067630845e082312a924a34441819123e21c6420e8d3f11a625f41158d89261e372c2718a0d1bb104e640e8b451a162cc409c8d67030a32241a183e1074a220c44e888b1086071c0c98dcb032223c46f987e11bb2596c2f285db081d0f860c28c8918fa0ede6f987e10bb637621d2c3a518422d14685818519120d0c005954917810e96205881d066e49320e3ca61038d06166f987e120e2376209cc1390a9a152209ccb451a162cc40c28dcb0326322409c8de500160e9484d82a90ca20eda0c2c18508162ad42d9837b0efa26f20c2cb451a1632241a181391bca2cc40058a852bf24a54441889d076e0aa4283909b07c206440c984151b960614b7943b78e3a2d14685800b0b2e372c274886702b213d40c893b90f161e0c389928d082a54541db4597968a342c0059295110647c438e8b3103264a342cb871509c617d43eb8df28b2f002c5a28d0b1662064c9468415252a220c8f8888d06861c74337878b07a255ecb4a8dad1e4e4ee42b390730be6165c3bc43a5846a2f0209ccb31168a342c0058ab50f2619e409c8c89074a192c6d696230f0a232c8ef822f043e372c3288193156d1e160058ab508be11fc23a8d8918fa20e49898dca8c972cc4325845f08fe09946c4464b9662232c8ef822f1b964a540c985671106426c8f8856185523bac2fb41398e3a000c03a96cf08f204e21d2cb45150a30845e08b311a16) (q (ReplayFast.packedGroup 6 0x212c4018124804b00042308045211e03e40129103018a3b6401f8a15008a576c0658f7f211e045482e81bd1fda01540008117004a440c062810508c23b6411387ff1166047488480cd0bda25b4883845525163e3450e4115804a440c23080c51db2089c3ff88b3023a000488480d1024206cc5148114819700948818461018a3b6411387ff116604748478001221203440df80cb20ba441c09081b3037317b44b640c5a11e03fc7bf80c503860eda08ec0252206118488481bb023a040c07f90f91efe141475e881311ce3cf488786c7087904760dd802522060004022908f01f21184063ced9007e2852062c02522060004022908f01f2442407480ff1efe1fbc75e40258002011484780f9221203a40638ed9020603fc02990f91efe022450b910500d214ac08e81b903123fb40ea8041018a02744058267122244041808025221d06e684780c71db2014c07f8f7f023a137c50b80010f161e1c230910d0d9e2b543708b090dca16ec00c8b0a823b000406881bb037e070c82e8fed2762163c7da40f983ca078c88084732031032e0e180ca818f423c08e901903c601cc0318001221203a450b91050a5608e408090f90372200c85690f50452031c047808b220e41740908014818f0004039908f142e441411c810121f2018c08e901903c6442429580e90372200c85690f5045201143c680d101f24404061910f07de53d40908fc5018d06e6039812481f301cc8478a17220a08e408090f9221214ac08e901903c6018c02280f9108e06e44ac411d80e6018c84780450002118488480e901a211cc08e817922020d4c0bf8fed0076285c03b91050ffe14ac11c8101002a43e4883808f01f104562f682fa818b00043c587870f1a034c71e82bf05860702022d1090b26045488180451db25db43ff88b90942031217dc96d220d011602280c58b5a4412022c115220603fc7bf8045221214142c984a11176233440680c4822b442408a852b142e44120e0d17121e9049676c84611e5a15dc7bf8101054d04562c99109022a16b42d89019024a4414000878708c203a406a80d3020643e484781e3001e0c0417d910f21ea08a41f782bd08823f3208ad08f022a3b64081843c822b045488441259db2423c08ac5ad09b6441207ac529220d032e08a8fec818b03fc7bf908f07aa3fb407480d1013e13940dd81bf0bda02a635c905c80030004062910501ea3dfc27780a922064424282908f020643e423080cb221e0ecc79e40cb80d244242958505024a440423080e90196380caed86610b2615648d584a0824b423c08190f9011203e440583c68197442428284610bda032c82e8609220e42a42c9854881974424282908f0986042c1db40a989de423c08190f901ea3dfc0449109018a44142958069000203a406a805309be02a427e8501220e113cb908539091217b482e858f03c23fb479481c1105e443c065870b169502a6277810321f203d47bf9109018a4414295846101d2049485980a11026239c054855a824b13bc07a8f7f018a4414000846101aa03440668e3d024a152684791090a56118407493890cc215641d9c8df101a0f1a092c4df00a616bc2d885a72c6e4afc1d98ec90f1e1a5c9b0848b125e171409285c90cb606bc1c744ef8002031488280f5211e08e67bf8ed9221214ac23080e90472212c47084b7220613bc2ac8e0909fa1404283d05d2e4a441a277c6692211139607480d107aa027c79b84ee896f14ac28294c681eb118407f81011db243e407a91090002031488280ff1db2423c26d810121f214ac23080e901aa201c404887f11ce12dc2af8661054e24f40b1910089b7164c2d88865203112de08090f9085b02a48844267882a10f2082c0ff1db2441422f810121f244242958461221a138415393c71012239c41b94b0818b00042309109142e16b4881910d018a3dfc07f81011db20a9c87c93c70eba201c1338925220e5bec35286fd085a1bfa062c0d50002443450b91030b5a118488480e90a0a031487c81031db212dc187910f020a5bec88389390ea24692187c52f0d85041688191090a0a0264000846101d238f49d18105220e14a42ac81b98cc24e22082c605247625ac7ad40c58002442404c8e3d01aa44342d6846106461d7406284dd02090316a3188190b761b043b44001a212442c00080238cca423a000d10b018a44140008f7f211e022403491090a5a118407481e70046217445e82391db2040c87c80a98eba4432011c023221214b423080a91db2040c87c82ff05f6440487a859711c2237c93a88cd0e16441c22585012a061d6c272859920ba17b480c83f3037102a60f391090a5a118407480d50472238448485590abe13f42808505220e440c82d85ed1de5008e884852d08c203a4887802321f2040c76c80a9220e140425b85588153443c01190f902063b64847806908c24424054830f128212de11c88e0861f008c87c908f03ce040c76c91090a5a118407480d50e661cd418791030472238448485590c8213f42f6905a847311843fa40a99db2423c044910908c202fc3ff8f2c80470224034910908c20c043ab885d211d0006062910500d2442c2309109020243e48478001220e023c011910f06021d5c42e4023a20e423c08090f901fe3b640349109221614b423080e9055e440c11c84fd0152145c2ac802311be) (ReplayFast.packedGroup 6 0x3ac881805d0b1e113409092d12d52045c31087271cda5f0433b90ec81d7442407f810503123b64075852d0a52442cba5910680ab4424004800101961a7c310953f020a01542eb85c50b1e29ba02ac0090002032c34f86212a7e04140c48ed900aa440c98d80eb0a5a442c2f2974a80ab051402a8105089a1364246826102490516004800101961a7c310953f1c7a4aba082c00903123b64330910501fe4424006852b01ee03ac881858f020a13f42ac81f311c10416075910301ee032c004866100024f5cb548f7f089e3cb488388090a02080a07fc5e5001103ae06580090cc20414bb692cf1291032e00486610376032c7bf81c9211e41740f080eb2206442407d82051096200cbb680fe81d703fc0658f7f211e072482e81e1001219840dd910901f60814425880303a2000471e80eb2e5e42cc175954281eb13f428880f50ab103ae03981450011032e00481bb0cc2032c88181891db2423c8848145018b03ac79680c5100a442c42691e0828b3b9c50b800c823b16d400640cb831206ec76c8a812211031e79680eb2701004e45c8829093a004c0af40c581f600e47968801100a2034426809f2916382427e8506807f079c06288e28013442406384bf0002174c0c4817f211e3b6480c80cb220a1364881910d2eda262c3ff8807100622cc43f81452216047482e803f21f20a9c3ae8009127a3dfc88080550656479c8874145aeda20244738805109a03ec332852d10c225240dd8104823b150c16081f9220e06e432b403faeda200445a87ff1052262c01f910503c6018c07d80011c7a022c08881e924a61eac08e80bf1222442c2978529221e441c8f38ef108aa44041c381450fda083c01a805b028242cc0828956828b111c22492ea823b5db4402884d007e078c00082f9023a440429b86652216150c9a1411d800240b4b8f81bb037e3dfc16a953e8197423c0bf901903c6062476c8063221203ec06385d3097e14ac43285992216047402e910d1316051482e808b03e6212c45e80c321f2032c7bf86691c11030e00080c305fe443c8f391008197062476c908f02fe40640f1910901f6031c2e988650b32442c08e805d028a417404584bf0222443422f85950b3a17a406580011c7a07042bb87ff117220a492992fd216600f411c91070a22113c7398fd68473112cb89899f0d4e0d1c4998ecd173107ce76c800110063cb403e8f7f054e07061bc82eb01b905168868ed900c6031c25f82c103f2441c0a288031e5a01f47bf82a706f2072493d4145931614ac00088e10a6a0be40738547221e0c3c377830109fa140487a90f929423dfa08ec189092613840634105800213f4282869f1efd031e84780c7028a175400081891db204748819109020a5db43ff81c12a7e1a7c0f991070a263c2a0f9c8b31e69070688191092eda202447387ff116603cc7bf84b7220a470479a9106818f062476c811d220606ec88480c715023dfa063c1050376072482e81e10312031a0a2d519023a440c0829108823b062476c80cb028a423c0bf90190bd604748829109001a21942cc910b00320dc4886875d0ea643e488796bd28a1051608e91050b26062476c817f211e40644329108823b01740658e3d25a204740908117024a19dc87696190f5a17aa092c44d1d0d048600189ba823b032c02e92d1089a122439386291c7a478a08ac47b1ded032e2ef811509fa172c0654115a212163c88181050afe172c0c48ed9007e5db440088b50cc611ac88284452382441a082c4cf01ff062476c40cd909a19a410240cb8b1e440c884857f019a44140c491c11db2441c267803f2eda13fc22280ca819b163c88191090afe00042608443028a062434f8ed91efe00fcbb6850501974eb440040a9a20a540c25191070b6e108a012c0f110be027a004c505101e233c470892b1e7a0b0c88790f50e16226c883400180123dfc07f8ed9020243e4012910b211e079c884866508c203a405490f500020b6c148825a8153079c332852d29de3cfa000c0091efe03fc76c8063020243e4012910b211e079c88486650a5a00043c587870f1a03a40698e3d04520af48b883ef20ba4404045971680130094885908f03ce4424332852d08c203a4065855911c6213410280cd1fda423c00480d1037606fc05440cba21214140659102819b4424012910b211e1994296846101d201040e181152206032cade809e8197002488480d509fa140482d9106808b4ab49ab40098bda0114004905d01963dfc0df908e81970094000878d0bda00244c8861520ba01140dd80cd211e06f47f6811700aa287427c928a801301140dd9109004a442c296800101a204841f881b122020fd40f990f500123dfc07f81011db243e48478f3f0cca031642689588013000402281bb07e24404012910b03e64424074908f0cca00241054045a11e01147bf9109004a442c296800108c203a433281e7020a44040659019022a440c0628025221603542c9859927b2441208ac5052b7a3af2082c0252216079c8848665008a3dfc07482050013009488581e722121994044852d08c203a4423884f120e239c32085590fb2140488791070e1640b4004891100d24412022d109004a442c296800101d204048478665008a10f4065c1e708e6164c062c63f121e213c1024045a2120094885908f0cca03fc074901910c2))) (q (ReplayFast.packedGroup 6 0x440418683a52059042e260852b00d203ec96c87e70411003e02685150a2638f40e680f10002025c06281f901ce0be43049109002a440c260852b211e03eca3c901903c64c0c00740c5809a442400a9103098214ac84780fb09fa442c332855911c200fc93a80c51db103c60269109002a440c260852b211e03ec27e80091fda14fc276910b018e079c33282050ab206ec0de88dd20ba08b489b9018809b423c00a910300123fb4000910901f6013407185270a7a14fc2a091052216031c88784c103ce199410281bb037a28f405a905d1db20074bb690fb007e06cc3ff89410bda241c3978640809b44248478015220600247f680f1009a164c2d685b1220a406429584c126d604168e596b2809b03c4884908f00123fb4054804d220a19648e08fdb0bda137482e8f431db101360788e3d020a3b6451e8bcb082601343359434809b041476c8bcb057e28f40dd804d221214ac03480f1211e03ec0048fed058241741cc808b0216078430e865703fe44047c190f50e16528488790f9061a497a082d1090a560054881844300d202a4078862d211e03ec0048fed0092138cbb690fb0ffe22e441a84a10f4e041433082c120ba022c08581e1037a208c0cc93290fd2461c2b383430cea47ba082d109002a440cbb68805109a14ac03480f1211e03ec04b80091fda000406580e705f2041420f905c820b022c0f081bd103503c6847910901f6442c0f386650416031e00a91031096211c40180652eda3b64063910509ba4702063c0152206212c401976d1db249d488580c5822e1282054c015220612fc26091c12209027e27e94a080cb164c00a9103117220a425091050b5a04148854023898214ac31985991066230c9b5401580123fb400a80651efd0056227851100b2031400a85df091d005602c80010a2202d45c38491002a008c830861d013d008e06380c5097e442401180a9028a441476c80f703e624a4295910d00b2000428880b50a7e150488581a7221e108c3668753062e1ce204fc0010a222e1c02c809f0169031e02c80010a2202d45c3844f0c465074ba040c580b2000428880b5170e113c24492011a2d008e02c8022813f104c71e943480cb0104847406180123fb4020c1c3002500962a1865909fa00247f691c1097e197c06581f903fe211c427905d211e440447381bd26f2442487a870b0ab214bc88740238002137c0424013a21200247f6804100463b6400991070a020474063401380463b640128013028a00348479109004a19a40624023804a442407880091fda014c26f908f0306406409291050a5604cc883844f00c2004c011406183c601040308beb09fa0b12011c0970046442407886610cca442c29f82c120ba01942a785530b75019603280091fda0104000809f226607ac17c9343220104ce29580f100821404225809f0302202a092c025211e060c80c81e3221200247f68a170266442c0a28665220e14040304025a21203c48818a811d7a3b64408884d0306423c80c866910c1008e3a8910901e200247f68041024a008c2c98133220a00948818013211e060c88390190a025acc9e6809e804b14ac012413381e200247f6804109ba16b42da910b20320414084882b101a48bc75e809f0266440c27e857f00a64d1a011c1250ea2442407880091fda01040ad910509ba470488385010a52027c40588131166239c2ae815f142e008a0afc66109ba47048839109220625b42f686550047008c885415b8ea244240048fed008214ac0ad9103004b1414260802482b7049400084df05b904963a8910901e200247f680411db22a0488181251e5a031c3ff880909fa140441a88e7220e004c0a291050a56157c330815b22160b04b90905d0bda3ca4847415b9282423a0a2c4d9238104968848ed9023b134c886410580123fb42c985b52f2e4062054c097000214445c393d700b202a426c94392e96196438f84eb056e257a054cd97220a0164288800127ae2e1c227859300123fb425f84df0b8e3b64884910d091e00ec07b852b092201dc00a87ff1172049405490190b62069a009c593002612fc26c84df220a3b640a291088027113c2c980091fda004c082974b0b6a442c80c81f12cc620ac8e4880d100a3cb476c8053211e172c41383d48027442408e8ed90b96004a08ec11d220a164c0a2c125203216c4885908f00123fb40e1866501890496432908e802750bc7bf811d089e4414295859300a6122427e80091fda060c847901907aa078c009880a823b113c2c980091fda12fc00680531b2e172c2448f7f211e060c27e83d52032203c93296b2820b049488584bf2382041432c85ed2212164c0048fed0a5a16d480c802314f5041625f91c10b26000427e85111efe041480c82dd023904160048fed03e2598c415880d0209049625f974a824340640848632822f16641f040eba8624cbcb3b405d800201749ac805d089a198488480091fda3b6401d80f709b212d40718527221a134c45580ea820b0f5484740ff89fa140424480591efd03ae4c580010abe52c43a990f902b6443a065c0091fda07f40fc9019211e41740de886080bb440c3309109211e017476c82af220e17948e0405d89ba47041f091032212441c27f80fb0cc200247f681e300c23dfc57281bb10c20ed442440558a86107a004c0cb001238f4082805501fe) (q (ReplayFast.packedGroup 6 0xb6c36840f1866e1e0420288b70e460bcc91380ab1d11033607784050e46186c30484ed01e21f442028781066e59d486083fd24d602ac06640f181de13c42768609012e1014391802f003a0d641fd967507fa49ac19880ab05ee186c55282231d3903be30d86110b150336202872305e60bdcae082b12599031e00580c71875032e0058d26818f002c67187e120e2333a062c7e719c102fe00583b92482410c21b40a983fe21ea04fc0ed01de4252038c90111423c1a034c00b00e101963f08b6280bb3e8ca2c8b9300ba2ff42058069013e35dc0548c57046a02fc19b806481875d3c85f40bf972632b40548c5707760d040348d79013e35dc7c78d7a81532f447d1409f80ba2ff47d1809f18ae090c7b8409f995a2e4c1dd8cad00d2599c02e8bfd1f460f6c000849104ed024655191651562017c9a3407789b22ac2034d4f31f4501966bc8fa3203e10ec21f8c57082a0ee41e98cad0f52599c1a0926080bb35fc7d1805d28b232b202ec05d1aee2e4c2f48d1f0de62f4462b823306fe545c44489190dee513c6bc405d9f4601745e88c5680bb0d747d182bf00ba2e4c7d19459195a0eec39096672e9e01861ed800080bb516439087930f5a19dcabc805d1562485412b9001063d017639095792a4e19dc23e84d90d9e2ac46eb83cf049101665a68233179d0156310862314d901365158b2a80934b1482640418f9a2dfc44a8438807f31ec5d983bb199d00ee3cd8814802b44848c186b122ed004e89186ad22f1003e9458f4724f100360188029005e4a2c7a3940e8013102c1554001a11e00247f680010026079c884806101f619947bf803f220600ec27e93d7037608144259265001e44140068120801f44240308f7f007e440c000803b09fa4f5c02c80b7082600540079107089a03fc2458627055500ee0308f7f002a00ec03180488077004c884866501f6003c88381e7011e00ec05f92d2807700fc881801500824064026800d00ba443c180805521f10036882803b0306003201dc00f220e112c4019275221203ec0048fed249200ecb228ed880bb11342da9544809b004c884866501f6079c21540418026442433280fb03ce013487c8055221e4bfc0048fed021200fc88180150082004a02ac0611efe00fc88180591c7a0c34183910121ea528428c85171a2501360048fed021200fc88180150026442433280fb001e441c29981e7011e09d4887842d0aba23849328041ad6618cc2c9935d220900fe00a80611efe004c8848665001e441c1578048802b004c8848665001e441c01f9105002a440c15784dd1db100fe25f803f002a440a01fc00f220e112c00991090cca03ec29984ff055e156476c88e1007649d49244015897e01847bf80132212199407d81e70002137c0f9884b11c20054102403b822e004a00ac1bb01ea4f5a009d10b002a004c01d8061001a178c7bf403b80123fb4885804d1db200ec07980771012239c3ff88351052200c01f800f220e0054882853100d2023c88480611efe016402090190212078c934891100aa07e40ff905d2202105c9944041a21600fc0308f7f00b20244884801300820c6400a9105001e441c298844b00123fb40268ed9007603cc03b87ff1172127c3d3880911ce200c034808f000238f40fe805503c203e40f2905d2202046ca3391e70752443c95f86af006a083c3f4810d021e4b8c2b440558122003c8838531089622e424f8069011e000448882f90186039c87c8547221e1bbc39990f5013e156a026c03f0026000416e40498bc63b6201fc00f220e0054882853108960104881804d007e237c4008049093e01a40479109044e03ec49c8ed9081e1d4435282f90e6650ec887404da206003c8838015220a14c40048fed0cc2442407d84ff055e156476c88df11c6203442683d51efe2b940dd818310c24062024c041001e441c00a91050a6222ec93a88e1007e198488480fb09fe156201fc00f220e4424466803e80830054882800f220e00240248fec80270054882800f220e00247f684bf0082179400980498b2616c4a8181052031010625f800f220e0054882844b0a6201a40048fed0002137c8848ed9221a03ec01d8077131607cc3ff884b1172127c21191e722020794b6d90f5002e19a40654013802a004a01fc67d12d9004e881800f220e442427f80fb097e4414886801320ba07e401f829d11c2237c93a88cd097a25b421185ed2b1100fe4c580010eba1d4c87c9139221d004e0079107221213fc07d80091fda012429881bd00263dfc020803f21661a2c2364041837a078407d80cd11c500fe007910709fe000414e80fd061e1d4487c910f062a0b8419e4015801e441c50b9103088a442429484ff002a137476c819d2ed900562d6805d0b5a150c25a80210029009632e8654802b0024000808510b2063a007c0091fda423c00780411efd003e84780252216079c0269109004a14542898015220638f406281bb001e01943ff976d1db2473c429400f809a4424847802522161994296800f220a03ec27e80a92382156426e803f1db100960079105211e442407d80091fda5d2c2d68055097e137482e8ed91e8617b49618024818b423c07d910b018e199410240558b5a07e402a400f80123fb4847800f20ba06f40f0808b018a03c4026910909fa005488180970002042c17c80e703fe) (ReplayFast.packedGroup 6 0x186c1e781530fc2298a0a9c08b011204bc9fc884111da161ca2685e9021b17540868a3a808f2f4402381a7008e1e440a981c5241606f41e781cc837b022c0448a47114a210c9fc87df1301054e0de87e7008f26fc2f487910e32482c220945900320ccc18d89f50f860ea454882230f06011c13c83d515221c64044808d02a60f847be870b0ec50c6e00c833328b21e4438c920b0116022404687c10dee5d3c548822326320f540a983e11ea23df4305831a82a72a441ea8089011a3e44385815287c3022435586ad1f661c2c7c543d5811e02247d58f848667114ca01431ba96e0ccc18d43a9945a0ea405c43cf8fc227821dbc7df1595054656587e1153504ae22f808f0112023446a8aab27a611fc52540ad815a041600584ae815b041425783b702a21eec056812b26a50ede1db8fa0878f49fc1fe40ad8fba04143dd87e5248a02b46ed412b8f7608dc41887e506820d0c0958b4502bd04163ee84af168a0f1c1e784af00f6002c3dd87e526a63c846d3823702090f3e25783b70e023e821e3c2bf0d1212bc1e396cf073a12b21e3c4af00f6002c3dd8b45078e1f749e882370fca3e8c79088b11abd0f1e3ee84af168a002c3dd93d1046e1f949228f21068620c41d18dda876f1f943ee8bb50376085c03d800b076e376c3cd8eb71232250c3df43b78f76048492281bb042e0afc5f143b580f6002c3df87710eda26521d9c4af16810ea690f843c874b109c7b143998c425b7a035c06b19790b9617281cc81b3025404b80d901b63f4a1c3c7e119210dc6388907b0e290d861b081cc86370c6c8ab436babbe1a146da436584364c2213ec593162e18d413e435ba51e0fe21a9c231046a2cec9e58bfe868f1e9c3d58b6686632e5cacf432d8ae22e720c2c23508d20d94444888b1232061202cc2eb00b2318a175c23505d50cae20691e880d701ac65943279b5e33746c58bc30ac60eeca46431f966604bc6c543178fc23682187c31d1d5a10da183c7e116450c06233869085ff1f840e642fb8fc2017217cc7e31f6d0bce1e894d685d708c460542e5a532057a13ec62f163d01b6036827d05260a1c7f142ddaf5a5262158c7e71971071e12e82b0825712bc667406f8cf201bc09594ff038d0b1620987cb2a350b0e7ca94a48583002c3a28cba85770d0492d402b800612fc50a401b8056006c12442b78ce2293c11a86db13290ac6767800085571eb43e0868d064d0a963ef820a812319e49f040778e42549c03b8090853b082c10cc5e904310a469c2832684331f84390945900062db45ac834107b617843e1844117361e0ca719677021608bc90a8b7d09123a2c57041df8c52076410c81df0baa519a105cbc704162b1a077d59301dd09d6281916484030d741004093897e024a135c00b1575038606c80e084cf0ffc29142618f2a1a1a12dc1131f9100361eb800c84731a0c812422d87a22342115c089247d089e1238eb284471c64196420b8bce22ba0e0d5110bce51f20c0c7bd0d01024639081c12a4e060423b8090841315f42d28f0d0516444a102ca4101f64caa101c0fb2a3107f600585fb01f607f41dd86030fc2328a0fec5fb01f651f20f9c0fb2a1907c65288d450fc2179c69a41eb8fbe16ea0f4d613199d0746774805c839b488c63c844100c10706abc856f063d01868fe81d11ce64f4463d8679008e0734a2c8499186631dc5a881c100c107469e88c7b28b22d440e68c771866097438c8c75151e092c36d80c2839b07349e889f518f507369e883db18f507060058c3307724f4463d8bd316a227d463b85d50bd23184625849b143e31d4390974f0d1a26c20dec5e100b906e6379859a80c3097403041b388e22a8a072c6790e36593c4b184fb01ca03540718a06835b1c643c986790c9a482c0c341aba006257409381912009069e3f3815e833b1f7466b419980160eec66f415f82be40c20c0c31f22c9057e5b883db02be17a40018c3f13ea33fca2c8c93063a05d61dd825d0001057e1ed89f528b22dc42f48003187e324c1dd83db19fe09740008ead0879056e756831d0879054e15d8fbc828b10ec21c832307720a92066c0cd17c104fe2059434826704fc0a98eb31b29049633c96c282432d14257411d94b6512ca7041178cee45940859400821f002c844410d88c60c62085d66b0d3904263cc8c3a820b1e748b040ff8cf61a8207dc0ff0cf203ec3c98621264a1c8408282e501ba04048f186a1090602ca082c0ff01f61e4c31093250e4210049c280f516ee03ec8ca87210c4205d4bd98679008e041407381fd03fe193c29084f5135211d4241847f01fe25341c6879300320eb44a993830f72063c22896190b7246d2082c33b01ff2a9c07dc0fb286103f60c9822a81f70d6cbd988d90e8646f473987210cf21a6c02f871505a65264bd992ab06d6000c0d58eb281f310949af40f5acda2722032c06516d903ce3c98922814b456c5de8c1f0462321200bc017014903c63078e2e81df4a3c8ae40b18c1e436a052c7230c3613d46a9886709d24dfc38980b1035a1e2420e860d014a09aa066c39519a902ae3e4878107f9005e27a8723002e186c7aa40178e461b443bf95fd27b6005c1f9861b0e460fac08087c90875005e391861b080a03bc066903b066e03c417b82ef0156005c3b340f1819a1c8c30d84050fa22a9411180ef01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc2f48cbf195632d45aa8c9c844706ac00583b913ea330c07d87c30bc232fc3c187af0bd232aca718cb5193a117c58a420d87720f64892932f0a3906f66358cc11b8205d45d34145882a05120d5c1ab1ba606f42f48d3283c708ec13782b3218506ae0d581e3182606f469985e50159078e0d587e31ba20bcc25741bd975606f46e986fb03c60e2c49f9205041a371c3fb8c73046a4a540908cfc841b2eac0de8dd30df6078c1c5893f240a0834739822f0fee5114639420d9ce61fdc6398cc9175606f46e986fb03c60e2c49f9205045e4a545a28cfc83c706f46e98bab00160efc66441bda9e637340de8dc70baa36742f081c589361e9c5d583011ae906f66e68bab097e06f46e8872128b21754ba78cc91b3a1a3475341bd8fce179c6df41ab9b8e1f946df80fb24a9024e22a845d0da500a6220840b0f8627d43c18029087e0cd40d585e924ba5d1404981c10b761bb40f841ab881610fc197833513ea516475680290f861e0c22085e903561ebc10581c10b121ca415541ab86f2094c171801080531f0c3c187870f5e5164220840b035610fc21c8335065e07ec99880a70052246a0d5c5e90f861e0c3c387af28b227d4220840b057e408c21f909d08720cd419781e3037a06acac9891a837b178c0c48f9d292a125c7fe41aba8b6542c6a04139a6820c8409c8ad0834f0d3c5b541a1864654220cccbe516ad06564e8836882b34554356914c82a72ea40a8c00b198e0eec638410d821a3eda0a4c1490e121c1a0a4c00b05822d8207cc40d084a068407c81d903b65b24a519424821b066445740e78e323adc03f903f0e821d92057c0af1c61038636d9310811f1c8420381a9159a19e4085864d078d023633f81588117316c0968c70808f039c0a4815301c2011c045808d0e320654257812100161f74508909b13c25b3c1ce83cb00ea5044047810c81cf054c02380e7045e011c3ee96cf032a05444f04195808e1f740a98aae82a308d40a8804682a706540a4410d821a011a095c311047e091c0068eaa81c305240958047011602340a9800b0fba27844d587e5154203ec070823521360484508415382a6065607d80470fba04320a9c0e7008d05463ee89aa8293011c3ee81488257011c3ee812b02931f8c562412b808e10243cb9263021b1f9455040e181c2011a073c4af01c31f74557408f81160234311933929ae28dc8324089856a093c03740878462082a023c0470bce2b2c04387190379021e07389b9008e021c4ed8acb134a1024044808d2822187c52e80e110ea1f7c1678abf046603ec5554087810e25ec07389b901160224046835d038a023c2008a0b148e228c452887311ae210c46a93f91556297409581491195023e07389b9021a021c4bd80470116023c04487d1277e187c54188fd14b90436044808d0f2e1f143ca87c90f26276c52e8aab01c221d446a40e7810e25ec0238089011a102c2de871f14ba038445280e71416297c15a810d277e1e5c0558e0f13b606bc50e812f1c310436525897b0116023c0448a8327ca241442293f913b60ce40ca866f0cf208bc55584690a11039e2058087008e022c044808d07ba291c1f283e713b610541a2879713e64efc1e5938f00ea4ce421b927b05a63d4a070c08712f6011c045808f0112210c48193f927ca276c5418797277d021e1068153008e58243be815113b6043420a8623081a021ca6b833707723cec1118a0b034e06ac09380e125ce039a111c71f056a1602106c3b7157d05460a98151008d054e4d289b9008e4614555810d0c461034044808d0466054c10683b904462afc19286ed05be0b344ed88710296153448b8a5d13de292a111c08b011a3faca1e89db049638ac84d8e1d07e6282a0a9c047230a2aac4dc82330112023419182cd10e2245c75b8a912706023404489b904660c8c166886d113a47c44388917021a0c4c20a80470c46022c0478abf067a1bb4080868f1dce5c9c3b987750c5a0fa42fc8a0b03522a0a086c0470c4610340478089011a033c191810d13b61e5c0a589a514ba054c4dc9185264a2aac525823308d2236c16641bd8fbe2afa0a9c047021a276c0a8c7972c110436023810d14160544b04878127dd05460868a0b008e4e341dc80cf0646022c0478089011a26e44d282310592098c4368777067e47c480d8a832bda17e2086c08d0116011c9c683b92136269411a91851555011e023815302a22f4408641a7a816291a086c10d0fc22a22086c5e1038a17a41ed85d50f22022c0478089034e241442288a7037a291c111831b14a643749fc810d208225ba18dc62f0ace0f6c2ea85e90bc2069c48088f913ea2a4490187e1146506f60d3890111f2273c4e381bd1395088e0d3890111f227fc50089fb037b18bca6e89f51521069e045808f27ca46245294153808e022c0478a9b14fa1754534856702a62f440e681c50bee4fa4482815f114e291a0a9c5d514d2159c045808f17a217dc0e68905114e291c0af8aa1072627ac0a985d514d1054e3d287cb0116023c2b386391d0a240447688f90bd217842cf8a2100ba126c8ee906d1522117c5518a8c808f022c04481510f22011c5e88153039a17542f485e114d2288402e81c527d2482c30d8973147e4fe48fc957e82a7011c5e8879102a6069c90587e11301069e5e881c482a710040e293e92462) (q (ReplayFast.packedGroup 6 0x4741af94c11c8604ac3c1967082571c4ca1487112022092c25887891c3e503a08ec78b2ce1044e200897704ae0fda05fc04f007201cc1dc80830412079406382a30706125c1948fef037e044c83181f504d210e2041c3b9009e01cc153835f0546008c062800b01061f0c08e91210cc21ebc3c39093017e199406a8ad12a9e449412982e323a646fc2fe93e8823b17a42f38196817f198433281632249020e01180b30221013e0278ee5017e020c0c483a6810702fc001804f1dca0ee404184091c86008c0629093087210fc189825326e60cf44c18f89057e050c0768189281e3fbc1f890e320c502fe0278ee5018a02fc2f18f890306062480e9093219a3fba05fc5e90221013e02780bf0223008c0629050817f013c01180b38dc6000a040c189281d013e01180c5077227d42f485fb00061b9c37c8c868047013c00185e9009e102400583b900463b3c05f826d036d008e027802307725312011c20d0f9605dc005979d15a2487c01181fb270e514c9594023809e04ac06383bf028605dc1dc840900165e74a6b94bd20e202cc111822f010228dc0a3945b044a1cb481f807f0f5209749d986db023a0914831901d224a44840888022848b1b6c54e4225af5608320a3c3b929860832040c003028e02040c7422388120e9c0a392a881670ee40278003081204ac0a1800b02ee487ca6b94bd041a41c40a5802104464edc05987eb0f1a3dbca2d861508de18aa111c04f0256050c1069071029613e4279862a841b4c8c02741b7948609cc11287ea82ef0ee4027812b036e05dc99141b7881206dc21b41778772535c00189f10ede051c1dc91c70696052c0a184090f2e002c9db824d146e47641108d190c024cec3c794e50ba606243dc84a909c1032e2eb9352809f002c02786f70bca0ee402789f500d703149a9404f818e031409583bf00160ee402785e9190601fc22086db04ba092c30780c3217e1f34187404f80160ee4027831d2de23ab48fb8438809f0ee409580cb0e4a092c1bc8f6d02060214027838d0bc61c8c06380c500d64964507817718fe2f54588818314f1032e06380c502560efc1dc844100d6092c06582450c1e01fca6f94e6819711041258f6d06f20cec042804f0bc61e442f3920b039a032c0bbc25d02ee1b6c37381f082ef092c85f8f891fde5df4849412b8256000c03583b902ee17840a841778256000c06383bf018a32440958003018a03ec17f412b81f603142f4935307721104390800b0812003444c82272c65031e0628177018e04ac106800b01f651a2106c00b018a05dc063819d895e06720dcc4af256104ae0bb9245025617942fd41778bd2000c0bb41b7a38e0b744bb4177825603140058c2b02ee17a461d4177818a1eec17c80c5069e04f607d93d0818b0f04062412b8256179c3fb8177001604f43ee8c3a82ef12fc001800b187a09ac062412b801604ac3dd80c502ee1fdc61e417782561eec06281b7097e002c1dc8003039a30e42ea85e102ee27d46178c2d02a230dc5aa8c34825704f406384bf000604aa0dbc4bf0372000c3f381b6827b0f0409e41b98f76031425f87e7032f000c0e640c5827a17a41dd835d00160ee406285d50bc205dc0a8819719ae32cc6518cbd046a06e20a8c7210f8611043c1967729c6042c90a8249256e13a424440c582a20eec00580c5032f1f840a8c35d02a205de2f4806a82a30eec00585d50bd217842f3805d19a205445ee95b504620eec0058c9f196e0ee44fa8ccb231605dc65280171d1658545be8af282ef1b9c3d184632afe59ec47787d3118e2484512827a82a3179c1dd800b0fbe1104666413d8776002c671835d027a1f7c086413d8776002c09e883d17c104f600583bb06ba05dc1dd800b02a2337c118835d01f6335409e8cb10bca0914379859b0ba205220a8c3bb00164a0209ec14b0016176c0cb412b8fca06da065c7e11915022e2f391fc80d7032c1a7806b088204f4122860f041a320c5eb86f302a204ac2e58c5b08ce57548b1808a82a3176c2e8815118b50836065834f00d6110409e860f048a002c1dd8cd50de60a7c065834f027a002c0cbc3bb02ef5e0c01f412b80160d3c01f84410c1e092c09581490c5e309a09ec12b00160ee42ea85e713ea065c10686bf0776088a035c0cb00160ee42fd82990baa17842f389f5032e08340bb86bf05e204f41dd87df00d5083600583b902b6083214cc5fb0d020d3c0868299069e002c66a80c7046a1f9c01f829f8bb6174465881518b360522065c00b019617542e88bb9007e05441dd800b2f05054606585d50ba22ee400582aa8197054406583c1177203ec17c40cb853e05440058ce3019603ec1d0429f82a2002c1dd83bf053e0aae1c3803e853f054407d8299877641420dbc00b036e333a0a8c12b00160ee42f389f5032e0544106813d0d7e05d4111d53b0c6218e465b420d84460a3413f820d21e1088e892829905460a7c85e8ee3265e43f20a8c3b90f861e0c4fa800b1cfe5b8c187412b82560eec1df822302a2179c0e6826f8fc206aa131c7e718dd088e09583bf0445003600e800c8447000c2f48222849f1f7c0d542238bca54e2095c00b0446331c095800b198a179c3f38cbe8447002c964812b8016279c1118cc7078212bc6188cc10256000a111c00b044633040d583b913ea330c3e185e70bc2) (ReplayFast.packedGroup 6 0x2c2c0a3800b08822fcc0f8823702a233940aad2951112246443980e7038105465a2814788822fcc0f8823719420e3c00b8d1b040252bc444891910e64eec15481c11d6e40fc03f41438006313208dc35722e902c66f48b352bce2df200ac24b0161004e0098014822748143f2836082231f9449f81cd130a3c82074c1db1ed6077206ec34f1425035e0e6929502bd01de3268186803317a400c844101f61c84a2c85d507b617842f487c30006050c3c1810b2cee1a6c95b822f27ba117c2448e8b01d2519c998942500ee008c0888113034a163406b407781d251642ea94670bc211042f4800307b61f0c3c1967727ba1c8434d810b0286122474589bb28620374117815100ee12e4ba780fb000210d40a38159023a2bb408b811b15e903a62f084410bd2000c1ed87c30f0659dc9ee87210d36042c0a184891d1626eca1880e9031d051e13e8b1705d22c620a1c021242a5a642b7965c8027004c35586a92235044e07d87510226073209dcc3b04ba2d5a095c13b0bd5048e94a8c44823f51a4693411d9b5e0c5c2f3807f0fba36ba08dc34105f62df45904117863e0c9a089c29d1699044607d805d0ea20a745c840ff88ee03fa074d32f071a1a8a06bcad904322b5a068c7dd014901265a281110e4e19dc068800b018e24fc9028113252a08bc350845f00920d7407481570506035c47581170fc6303460141178f7608c43f188ae822703a408887270f26288c062411181ae0344063893f11d648140058e73045e4a540888ce919d6477422f8e73045e4a54a938cec8223034400580c7127e4814739822f252a03a406b804911d6097c3f18cf119f255fc2dd40098c420022074c0e9045e39ca074c0d70092034400580c7127e481494a835d0f760da43f18afb01f617aa06bc04901a20d7473980e90506035a074c0d10016031c49f92050cee39cc11797b30f261ed411e816d2a9a1e3a06bc00b018e24fc902822f252a1f8cb05404987a20122068c0d727a2034406bc00307960122068c0fb20a9031e3dd80c7248a031c3f1807b00161744b0087be818f03442e880c681a31eec3f2807b00161f742208c19015a29245a287bf0f3603d46ed40c78fca01ec00587dd01a2031c6d340d185e6002c03d80d10fba1efc3ce8c0f01ae41c463340d7846e0ed2068c0fb0fba36ac063c79d0f7d03163f2815e808f011c86340bf808e1fe204fc047103d0146023881680933bdc2388049131611f494487b50f2619dc26c82391ce651c434c92d7023e5864807404980a2011c024800b0cee1e4c3da86a506fe129c25586c500023a6c033871b2f6639cc08a810b04ea087c8d092c5256e454c7828117255644a407b86050c160c0c575915524ee41da024c6770f6a1b2c567897f04e2129c33b86cb227a1e4c38d97b311b2042c02491ff0cb10146739800b0cee5a341088f0504e208e489e84bf0f261ed438d97b31dee41d408581b30b7e0124501920702460144b0c84fb06e241dc16c83771ffa4aac95c82bf12623e72041c469046a008c0c287750eee1a4c8b18c00810322748f881930ac24faa035c00b189a07f41c7402ba052008e1dc802b004601ac2049779004600ac00583b914865d1c139406b804600ac00583b9243649041a68a7e8073179c17f4023822203145e88023011500ae01180c7077e002c1dc802b051a0a1413f825d070200e4035808107060824898817b02064cbc9e0833d0bd20c5403f90870ba6503c0954081810200ac1469493050a031c1c2818320410206011802b051a031c01c838505160c4c9e0954f29820cf4bee80e902023a8c740817f00560a2c1468ec3018a3a543a481c301023ac40f08bf0810300ac146828b1e4a3b0c06383851d460964033800b0772519c08d8f8707b212042da81e71cf608aa035cf6d06f24384189920e8073031c015838504fe0a341dc803906f2060c80b404f87e642d201cc2bf018e00ac1c28381050a0a34062800b00720b4c16d9493226240847cb817b013e3fd4871929320dd00e6063802b0702097414683bf00160ee420580390006090411d804f070608244bb817b17a205f4a07807f09664a8a027c04f00d6060ca49406b809e07ec001800b07720b8ca29819f29a6174c12d404f8476090420580c700560e14142828d0016408402780d7260a514a027c0c7005609741df83b9051a0a2c1c28ea317a201fc001800b2546129c7f080808073031c015838505160a141468023018a00e48108ea3265e17a4828403988160ee421f803903f6102c00583b9009e1f0c2ea94530f0e519c1fe404f8072002c17082e3018e0314205802b04ba0a2c14683bf00fe013c7038e811d86344c041862300d5020e4ee8aef037e070c7588e9507e2519c08d805b03960552027c1fb00164cbc2e9946708e60ff4a294039818e00ac1c0828d07720e0c0c182088057013c1519093009e01cc1dc80830412031c1518383054e0d7c0f280bf01a6040419a8f89007204740688977005606ec0df8eba81a30ee406383bf009e01cc1af82a7010602fc0698335023a034410482a30706031400593dd049605e42ea8c910832310c38d8112823b0bb4a4b40bf8772013c03982a706be0a8c08e82bf05c202fc7c4411d80460ee40278073054e0d7c129833d00820472095d3dd02f104761dc8023009e01cc15382a3062a))) (q (ReplayFast.packedGroup 6 0x396a021c7950022001c3c8806100e61e4c27e84870bd61e5c12580670132382c307834f14da010c3e4818b278501ae003806100d639742698e5e80d7001c03084c909963992029c7930f2e0afc125805280d3208428d4067800e01840198e651c2a178cbcc8e07104201aa029c2bf006601463c98797009b38e406881468067001c3c987910d024e0c2e0402580c21f1c3c987950f8a399470384c11cb6121c0a781ed00a60e22003c095000e17943c8833b2489001e05580250f261df43bd87910f8a1e5cb388067000e092c19e860f026a38cc028836f0d9e03b2003c0670efa1f14b3880ab004a00443c9877b0f021f243c8877f066e1b7483a86cf254a014448d825124365bf49208715003e00cc003808d00d202d4a2d81f928565cd2003c7910f2e1e4ca2a8795082235c427d80070bca29d4026802b025e027a034cf0928065eba033c0ab004a12fc00880e901e201a47348067000f179400340f1828e0cdc15f8e5f0efa1f14b3880110ef61e04952891b01e21a94367921b2dfa490471c8e47041e04a40988e55060a0f7c1568e2110d207e4a3392751cd20eac70d413180221e443cb843303fe07ec7298e691c3616640a441298f261e443cb8d09188608d45b940f1828e0cdc3c8807f04f2469472186b11cd503b63c887c500fe5d3c4aa40ab815601ec07440258bca009204fc7930f221e5ca2a8edd009a4bec5028dc4804b00443e387930ef61e443cb877f013e5dec19b81350496183c0288e2306de1ec471496fb03d238d401286651c6d01463e4800b07a2014419a83a5087103a600583d11ca5027ebbd80110f261e5c19b813501ba1f1c3e293832df64cfc28d404d8f261e44026409d8f261e4491b40698efa1f14bc440678efa1dec3c0877f09ee4dc2003c7930f22001a008c0110f261e440118797069e1744814401180220f4400887930f22394c03d8051066e01a2028c7930f221e5c12580f080231e4c3cb80110496019c0288791013a38e43ee860e813b1e4c3c880698ba61a02008c5d300d20cd402880110f261e443cb80610d02174473289b5013a027c70385ad22f63ebc71c8bb3039a08d46ea409f8f8e1f1457f409d80c21df43bd86cf1e625e62034c7dd00cf01443c981b900a21e4c3c88df5179237b43768e530f2201446fa87931bda1e5c6488bc9046a1bb43ca8d9100ce0cd43c084331c72094c8ae8d111076119c2e9806080cf01443c8806700d237d45e486ed028d01a63c987911bd9019e3c981b880a300442e986f68087394c72784d31bfd004609487930f221b740a18e531c4e10cc72a81e50f2201a403f81290efa1f140a382bf065e014407191a5002224ec73594bf1e6604c47218e151c72019c358804301da397c22a809d0e621cdc6fa409d861a038c2c9882d013e13f448784fb0bda194c3228e6880a301a40a3832f057e050c7298e27086639540f28129012a1f1c3be87810f921f14952852700224fbc1e494bf1e6604c47218e1501d238e40338309008603b40da80511c4220340df809c828f1e4c3c887970c6d050e3c8802302520ae2034c12900d25242098c7930f2e0b4c12540698f2604a4958877d02521f14b3880110b261b5c0348e6b0e9e51442a285411cca149c0988e5f1cc6112c0a188bb119a139c2808f331c29050e72f950303065e62034c12900d224fc06384ae80d31b5c3e2877d2ce2004403482d31c721f8c3c887971f6e08d41054069922a1b5c03487910f2e050c7db88791d2d050e3c987970e5e02944d940698f2e01a204ac77d0f8a025404b871482530cdc3c987910f2e092c2e985c11c7202be068860e8157179425787930f222922035c4cf1cb5018603585e700d653cc03081511a91018603580610032051c2dd4061800607c4338806103821b6c0558c4f015e0bfa055c1c103e208d40f8806b0156070401180e1056e2474446929502521f840bc8ca28253050c03540ab8bce01aa030c06b025202ac3f081570bce01820abc1f1025202ac3f0816d0382116407082b7123a223494a806b0bce050e0af8393193d02ae0b681c1189e07c403580e1056e2474651888d072602aa094c06b0252050c2dd412980d607040118967081613f43c8943d15320e640948d3b03ae1f8402e815f02ae2c1482c81cc82f30e4c10a41778d4a0c3c0ba416d80460702094c003189e01ac2058a9902525d4c58681ab1a4a04bc81b903d19ce0e4c651408981b21014941808882b30364202808882af345430d8d2e82ab481419f9548815f01ac2e785d9015e0c620a1c7e70fbe050a0a8c7e11a6d051e3ef806b0fce050e2f38d3c815f000c6238a67189102ae1ba821480d701ac52080ab03e201ac25780ab00d602bc3ee82f317e902be063893f00f6000c00581f110f25e92055c20500d7353c0f5806b015e1084549806b015e02ac1a840af8286546410181f103823284057872500d602ac69882611a461594916845700fd02be5f9820303e2000c626823719420d040e082012a92222448c887301cd01ae057806b05e62fca035cce500063134035820303e208dc0aa40af83e60e3a055c14308822fcc0a3815103e208dc0ab95190352005c0ac89f7090e447405780aa82b31e5488e415788822fcc0a881f1046e0d74035838f028e5464206926304960f447174151828e1874b2b41478406) (q (ReplayFast.packedGroup 6 0x2cb46c28d65077a521201ec003095e4f3a01bc03d004600da01ec06b007a010c2f0826f00b9010e0318043006f01ac01b81aa80c701ac033826f197d010e034806300c2118c2bf84fd000600f4021840d00ce0f6c21f8073090e01dc19b89f504960c3c0de8b3f21a901de035806900c601848a1854f0aa236ea039c06b007a010c2068067003227d4187800104ba36e43f38dc880d7179c01e4069807a179c035807300d200f40218067081a0f6c8f481df026e05940e4931c80e700f402181ab1d161f846ac406b800e010cb63806984de3562033d4590079018e2f4803c80a31b7c030403d807a54e4af180070086188c028405f8cf201da028c40d2879012e2a88060808f119c0304043808600f40234045af664e9433c856b0c4a16448414043808601141e985e70bd217842ea806100a2012c0e640518bce17842f4806100860e4c005824f04de2c6c02e8dbb02be00646208db6808f011caf182f30085011e1278dcf18220114638804300162d1467d953901f6371411b92951112246443980fb1b8a30440738ba88087093c023804300a2373c10b8dc280a711a4a558c0080a300f40218051008e37142208047198e0114608823702a62ea4a578889123221cc11b80e68087011c01e8dcf008e010a028c045008e00f4638404d9dee143495540478bce011a025cc5f04c6315400c89f518d631b42338b150389011e13785e10baa01140e68b1b197e01746c98341025e5134479888d06c6008c5d24045800617a401e9539008a0c8ca7c4045807a011422095e2808b00f458e80451b8a000c0d58c110fbe373c5d482330a9a175c9c18d5b1ae601fc04d84691529011601e81ab008a2f44af04045807a0064021c0fb2a7100f63ee81aa806f1f845d24033aeae19fcbc940118882484a003c007031a0042003c0072f510096b8d8ba080230044003936880431f7428740118022001c3c9879100421a9401b8025115e00cc6fe8e451c765e3c938924f0ffe01f437a8e4c80671e4401288af006e00843528011000e1e4c3e487c50f2e00cc125934b041e00f4bc780431c825dcc92787ff00fa1bd47324043800e5e3c8bd8791115e1d743cb87c5000e1f243c9824b2696083c352807d0ffe493cbb98e42807b1e44012803d115d00960088025008a0a841438e42804b001c0088e3b004a393201bc0070f261e5c021824b043a4ae415f93c900be00dc7258dfd1c22012c7244037806e010c10e93c900be1e4c3cb824b057e4ae40088047050e39047068e3f009714142678a38808f00dc00880459bf6009470340378f2e010c95c821d2792017c01b879304960afc00880070f2222bc02282c3007a1f143e385250f261e540238e411cb20bf43f984bf00f1011e3ae8e5b02e6200440693571c2901160038e4b1bfa3844724804502e5010e0108011000e1e4c3be877b0f22011c45780331c9637f47168e3b0d9e010c72682bf0d021bd40b5868b09b23922019c7910022011c4578033007b38143ae8e0680671e440088047115e00cc720875d1c8500ce01087910022011c457804b007a1a943c9977510aa493c40687ff0a9612fc37a97991cca00cc0b988211cb5012e71a875d1c71011e023804b1bf20a1c714404b852602f2023c0071bfa38b41408e3a808700843528011000e1e4c3be877b0f221b2c367804b115e014437a80430eba38147208e352f1e05bcbba40438f221e4c3408797000e1f1c3e28e2d0c1e0d3c509870b09b2146a010c011000e1e4c3c886dd1c0e39347328e43050e1d7c4574011800e1e4c3e487910f8a1e5c01086dd297e381c72680111c720bbc14988ad0c1d004600387930f921f143cb821b00210086029802100861e4c3cb824b0099008603380530f261e5c3628e071cca39ac03187570416008c1498e531c7245ec039836524ae008472d8e151caa011c70d404380a6381c02980431cbd011e28281ef008d010e03380530d4a001c3e487c51cca5e6403084e100e60bdc71c8993007a010c731930725b5019e02980071c99014e00387c70f261f243e2879700a6392c034821b00e60d941258e490a4a3844033934a80d301a400380531bfa1e44716829b115d01a600380530eb2392a029c6a500d2014c3aa875d1cce1b1472e84cb00c21384035807380be3a42035c2a1000e5e3c3c987c90f221f143cb8e35007a4f5473089931c260bdc1638b430c1d014e03482a100a501a6702875d000e1f1c3c987c90f8a1e5c10582951bf2086c74883650496017c2928df726963804033d6fd0a0a01ec04e40538f2222ba021c2931f3100ce71c80071c9a1e4c3e487910f8a1e5c17b8e150c1e037427e80a0804b001c14782891bf9008600387930f921f143cb821b07365bf4008d34b0495001e01980070022014c0108ee100860092010c043000e00443be877b00ce551c7038021235d019e0298043000e0044a4e80259cbe381c2f1932f0049014e021800700221e4c3c8879700a617047038e6b0206021400f802107da12e47218e5f0d6201fc1a7818d1ca5014e00380110efa1f14a8091c10e1d010e008800700d647043e387c5008601a4736404380860044003806b2382014c3c987910f2a121c2f5866100ce1a0419b8bf680cf398c73282af1cb5010e008800700d647043c987910f2a13f42438043066e1a047318e6509fe) (ReplayFast.packedGroup 6 0x1f745a08b2d14ca09847748d8480cf00346548010808b1c7c220815880230154006804500224f3a022c00d0fc6004409e979a804303ec9a9401180420034008824b008a019c49f92050fba0292022c5e50022050a010c011004201548f54021801a1f8c008824b14da177c0108067127e48143dd800f0b8201540828099046258fc1b4952f024e0e5c2ef80610e3a22fc68290eb0936172c67b40218496019c49f92050042041404c805518362d14b1f8d0680231f8c0828045046201ec008807100e6045403440738132031c49f9205252a582a038c0111ce601ec082804504621f8c0068099125a01cc4468887128e031c24a80710fba511c59b8d8f290235b2038c6790fc6003c3dd837b006e1f749258d0f131201c2039d29515f60da2008c099008a041411880110226031c49f920501f6003403d8146802303ec03d8105008a08c4006809900e604940088111018d01ce536807b020a0114118800d0132023c04a8073018d0256bd980e52c9e1c6c33c800f27ba1eec00887b929c6046450180950bfe040ca18408f801a29b4bd9807b01ca04140228679011e174c008408f8132031c05e8155127d01eebd9800d168a01ec0898ac9026a4aac947811880f7003c5a28401020a011411887e301321f7467093511be251141a0825d1112221473b8863028901168be804514da08bc33c809900f6538c22f87dd15d21fc46034073927e4814039407b81f60114536822f001a02640928069018e2d1408840458e3602648be80fb0226031c5a2893f150a481447f807b1ce6189423f80452c9e477c8d8808f09c617c401b407ba2fa003407d807b0267026402640a5801a026402a8c850a1e02941b440318062089c9db4017802e1bc2006d07102660c44bd98003001a089c3b0413380aa41c45a0410f8c42027a083c67f0835012622d812f0aad003e02a800f27064ac2007c00f00921744087400f820e1eec9228133020a018437d80690e36003c083809900d504ce2f2810f820e1d82007c71b000606cc18897b3021e08fc00741078e82548a02dc47b29c6016c0998106828f1f9406b41438f76015452441058fca041203dc07b1dee044c23c94828243230401b410580aa48d408289a0822710c4008410f848e0c4204cc7e50046026491a8023020b03ec4564099821e008c02a90711759015608284af00aa052c0908055034605cc03d80c7127e2454117869508ca01842eb868f0eea044a003c099000d015625781470286031c49f891500f6048402a87bb02e627bc1178a6d00c649120b9c143024248920a3d3df0287110402a412180aa1cac85d8055029e1d8202ac7dd00a903262068629026d02b60a3803680ab12bc063893f240a002c344805502422fbc05680a5252a2f62056c17300aa1c6425780c7127e245403d86892d9e0e7411780c90e82513c611405582e612bc34480ad00aa5b3c1ce93b7049a28dc11084090e3215340a1837080ab02b4257807b0016031c49f887902e621bc48a8689049602945098055289e1a54645845f2b8255bc81f417382e645f20bcc60d006d05ce257807b0016031c49f8879015a23ac48a87bb0fba1f8c7db96cf00ea08bc093854d1ada052c0298d8e82d7264401b408f806e3bbc3188c0880bf023c02f416588c601820a8c1510046048c15c41518772002c99640b582d605cc05a8d091bda2cac0bc8d83025e05ec01b81930aca05940a887d725f505ee524817b22d236a20bdc165165605cc0bc8d83025e02d468489d12d5905ce8558c8282a70dfc01181c700fd02d62008ded016a30745a28cd514921f7c0b98de901da03c43118d6316562eec2148c830c0e545c0a98889034210ea0bcc5db149105ce2ed8ded016a1f7c6f48165002e360c0b58b2b0bca000c4fb86070fe2320a0b7c723011905ae0b593b282db103431180ec82d71034311976101da37a20b2c0231775055e20680ec816b2ab46f687df1bd202d439d81d682a7108466a8c1d14922eeca8b888b11e210040788d630bb617946c180612afe17446d44151825e40120a7c72b0c420282033c0c700cd052611b8368800f001c5fd4147800e482a0a1c00724c504fe00393be826f001c9924131800e15d2094c0071445048e003911c8207001c68940f1800e1292076c007287903ae003971881d3001caa040dd800e4672068c0072d0102f60038f48816b001c9fe40ab800e4e12050c007239d027e0038f54813b001c8264099800e51ca04ac0072385023600387d080fb001c3c74079800e04fa03bc0072d8d01ce3ee812280d7001c51192ba80d3004487440679ce60082026c7bb0fca4d4c0e88fa0807b186c01b401188821bdc00380211dee004433c80610e4200f40018b07286203ac02682908023008403380031ce6004477b802080cf008422080031ce6001c39086791dee4aac9f0810b02324adc1d786191a261daa021d593072100f6001810e804301ac0218003095e01a4033803d0f7606743cf83bd0372005c010888d128e06043df4021877a008464a4043876617440338069095e01ac00180430042188401b84af03721c8c8ca862d2bb60fac271819b2f1901ae2ed83b280d3001c0338629081a06e439187d080cf010c00180dc808712bc3dd8a490086018e00396088087001c205803d095e01842de94350c42015411787dd19ae)))) (q (q (ReplayFast.packedGroup 6 0x2d14035867f006e1e1c1ab8f4d1dce00b40f640378142034438e8623080e03b4035867f006a03e401b8ee70c46101c07681ed2836151caa7871707e6033a03ec541245500de2038623011a3b9c203967907fa028401a811b0e0659d431181d90e7e3a6406a81ed0e7a16bc03e40358c46101c0d480e301b6046c01a967907fa1c1401b81d10a76282201ac4070352046c31180db0f1a0d6401b80970e7e00d2091c0a11d2e048c0508fba821303447d140d9afb60362071c4070396023206dc1d703ca00da050c063233102260e380a080a31794028406f81c6035406d89ae80a301fc028806b00121ca4205806300ae16f403c8e731dee022403781c70486042449a870b01c6151c0da81870bca41220c3d007201617bc7e841099dee19e42de80090e5223642f285dc80d704240a7806a8213061c05a806b057201fc084814b0046015c4728b12821302d436e806b0212065e0e38078821301fc33880571936492a035d07100ae02d403f86710dba02bca27891d111a02c4011806b209619c447b806a816302bc05a92212cbe04241b38341034d01ae09281091f6d0116001805702fa0d1420c8045057218b403582310fbe2df48ea4045833a01143ef90510ac612540628583016223a44a7889d0fb6506439682a9285104061b4888b020229520c6c0950136329a084c237132a0522080ce970136061a051ce8d04223fe2039c099025e01ca02bc5e50bb6179c02b8101025e028c92541018006179c051905080af015c2f380a3004d03263ef80e48147176c02b80030bce02a407d80b50406028a054c199027d028e2e8800301f6179c220824b00ae176c0cb80af016a008c05480f1090e055486a80a307a20422054c0230006179c22080fb049602bc00a84010ba2015c00185e70bb611040cb80fb016a06341e8842f0212028c02381b921be083476540a386621a547df8b8b1829015e311866d024e5a3c02b8101019e03540698623081a07642e892170151015e09380a32d1e176c2f385e500c6000c09480570006018c8c280c90d0202bc5c381e080af092c02b8727016d07860aa90e681471034093968f1dce078421f80cf12c207ac05191e723e907ae091840d024e5a3c0318ee703c210fc06780f1016e0f4490f41e18c4610340ec81f912c246f40f0833b00c65a3c07880b7003a048c0f54041887e023408082e70081067e0cf8f7883cf02d411a8b13015d070e0e1804d040a2d920e1cb670406334a028c051040a082a0d7d533020618bc082417981f60df2096c1e9007a252c01b8179005e5c32085c6792f661c84b3b810b0d3604b4238927f03ce089c0d79397164e070a0f3d7b30e4219e4085869b08e249fcb3b844125564adc0f3939701dd04b600184410e4219e434d810b2cee4aac12481e92ae2072404f406b962601aca0f919529d6414407d80b50cda071c30f8fbf02e604b4477891911ae4f4c2718ef500fe3adcb2f406189ae018210cc4d500c1085e2608060842b131c0304211898a0182107c4c900c1083626780608413134c03042058dce0182101c6f300c10806266806083ff134403041fd8aaa01820fac49b00c107ce37c806083e31bac03041ef8bda18aa0f6c5ed0cbd06d62f681b483d717b490640378c2600da0f4c4f5006d079e27b803683cb13e401b41e18c9200da0efc647006d06be0d78036835306a401b41d78af200da0e8c57b006d072e30e80368393186401b41c78c2e00da0e2c573006d035e00580d681131c6c04441a78016069a0c2c0230309070e200835a807f002c01f41c1804655220dec003050506e6072813d083202920dbc3ff083906ce232806083572e1c85b40bd86860d0405e41a58a9e01820d1c1350226026404180e4801b1f8400641a18fc203f2006c00d2ed1054e0068152816b003405a419f801a3d7a09dc00d02750056006801481630034058402b801a00aa073c00d01cd04260068108833300340cc410d801a04320cec00d06d5033600680cc833700340f4403f801a00fa0cbc00d0ce501fe006807e830f003428f4183801a0e520bec00d176105ee00695e682e700346284159801a0db20aac00d13ed051e00689d6828b003465d4143801a35aa09fc00d15bd04f60068cb0826f00345d94135801a2f22099c00d180904960068c24822b00346fa4113801a35ba088c00d1a2104160068db4820700346f040fd801a338a072c00d1b21031e0068bec818b003468640bd801a3262052c00d19e502660068c90812b00345f04091801a337a047c00d15f901ee0068b7280e7003459c4071801a2e32035c00d17ad01a60068b6a80cf003457b4055801a2e62026c6d900c1011600691268023188409b400d80220114220918d00190116008800d00aa018c5a040118fc6004400680550fba37ac38c8129168100460069185035a1d82007d6fd04ee0c74b9e400d801e0044038804500ce02640358a6d045e01cc0068069018e24fc90292950bb60312006c10500e6018437d8071001a026495d809901f60132039c011088201c403380110e3e003c04c87bb0ec2175c0ac87e30fba492c6878b37081604fc07e803680d701c433c806b129a1d840388009002101ae08280610df601c4008871f001a0264048807301f601aa039c0710122041403086fb001a04ca038c06700221c7c007809900aa) (q (ReplayFast.packedGroup 6 0x20fc74f936500f100960048001000e11040d6824a8043001c0008021000e000449b8009800200949a980250012001c220803104623eea018c007006200cc206862902dd00ce00380310e4600940048023000211047d193631eae3f9c3a38f750066422c0df904f1566261c0fb90d921a6199c3eb81028067005c04f803d035e19f486c4031804a00240118001000e11040188fbb1f46170c9b18f57013628d2018c007088206b400380250b863e8c007840d0012008c22080b5010611a4093843f0872435419d89fd03550036000800c804b174401280090046000400380fb03ce015c7f380b50062305438c812920f200cc0b994e521a900ce0038001028e026407d866109fa17941d180608063000400380fb03ce03ec05a802300ae0da4444891901c20272012c0090002001c07d81e71f7e03ec05a84410266015c01181491112246443980e68013001c0bc837d000e110400080af016a000c00b807b00aa597c02b80872029000e000800708820154012837d01f6015c057816d0ac6597c09f858316fa23cc1a0888d034e0da2000c00707ae41c4000837d00061104b67889914fe533c05a833f029a067400484b313590026204807f02a61b6c09e8145012a060c1d84001a0e20df400383d720e253142048031243a008c0008009081200c490e8003269211044f883e3207d00c62048003088201d41ce87d500621c043648f4710fa5be451b82211ed2254413340098336054c0d04007a48a001c01991850e4e043c004854d1f6e492c7dc8053001617940488fb9024a492c08a85d10089014e393810f018a002402b9299110600fc8ea805301031594040403f80ae4f2a019c0070a9a492c019803f018a1c74087403fa3aa02d47db810d0ac6015c94c888b11e217940238584806702d42a68fb70c42015c925803f018a00cc773815103be4c4c043c5cd008d00ce2a68fb72496188401f80c5068602d47dc85cd029e011c0bd858c800f49148388007248a015c9258fb700660144394810d007702242b29165154608bc22f8642806700cc3ba8773024a3edc92280572496050c15c81c1111623c42c285e502c900ce0928fb7010e3edc922805700660d0c1a080c5012255cc00593ab1f7206440804033a4963edc9228057022a0d9c44180330ba24752019c5630f461fea003d24500ae492c0a180b502b2001c0598fb702f600ec9ce9432800f4914035814300ae02d492582b901063edc001811500c63ee405f8c0111d247c40cb80cd23aa12ac3d98ac10e3e001c08380330e9a1d2c7e640cd8c7249442f984e30cfe064c0b080c4817f158c2e691d4800f0e741a4800703c604c2030c0b5008e47744778921118e1e8c03f85c10ce207d4b3d86b70d660864030863b0c7a0c2c07b80be814719e405140538cf207a4090932712961ba41148052818f06549e580c7046201ea054c5831d520b9201ac0350016008c0548068806b4a5401a836881470714096409783ea167a037c06f012e3bec1079140812f085c1068efc80f3028c7fb407383e607c444b405f888201449224053838a03ca01fc079002f003c2e88016807711a41b3939d111623c402940178076172c00b822d00be10041ae8fa3007e2a9405a80af001a01ca01fc03b0b9607bc01f407380d22224445891911e2014c2e1403f8b963e8c01d8017045a017c08f834126c60df42e1812f030a042c05a403b802e172c116805f0802047c0b7803d007600fc9ba802b805640f201fc35d00ba00fc81e407181ce02d201dc35d001b003401d406782ca142a01dc07301c9005e068801700be3474001401781a2005c92285cd0005005e068840301da01fc001806700761cb42f280b50e320df47dd9363012e3adc48e887700e2170c00b876708660c8cac34071a77a28c2033c5cb021603ec84281ee80771c6405a80d90ece172c068807f168a02d406d80030e320c8c01d85e506f900ee03f80b50ce22d1401d86db00e2244c48e891f10ee1ad452d80d5012a019c0669173031a0b4206cc0d100fe0d2c001874301b20c8c19d80ef055217341be8fbb012e3adcad382ca81b7015409e81331e2e296a06cc0d108063b4407640d580fe0df40cd8a5b034101c63478071021e025a038c3c30d1e2fe4119807081a317449a940cf834a22440d981a5039a0cc41b940a59f76170c052936303662a2a052d353248a08dc050c4411f7500be017835723b20874a90971c812f0df41198fba8127175c1be408f812e1f841be82b7112101a61b4836700460d04034406fa2863c04108914a80bf1744922402d83ea59ea007c00f0e3600b201bc469016900d6047812f014900b60168129248900b605080d900be003e01a8037005a02d4091806f001e2d1488b871901c604240d781a10682024c2718ef500fe0adc1be4093a72624041be8887038100de01680b500de0d740078b451ef2024c88b805d0ac600dc04ed38300fd024e016924680df00b4acb935280675bf43d9867f00661c543a6874b21fe0272007c02d168a003c92287b30cfe1c640b3903f1dea1d0407196fd012648ac0379266801f00b42e59597168a02d4203807f006a1c640b380ed01c604242b28037001e04ec3f0809781fa0adc09a400f8b96003c2e98bc50302055488c4037826e224491681cc806b4914016c5d1006a188c20380ed01f2) (ReplayFast.packedGroup 6 0x540128ef704950096105800d2dfe1fcc039916c80230004206843f003e003c78d8021265e00540088487005200aa008c0010baa103421f800f00424cbc0378001000a27d40148b48801f00040088007001e103421f84390baa009416a8041039e074c0c781fb08e6474c0168169014d00b60009459266100960088021003e003c206843f0872005400e802d02fe00bc16b80252cba121a012c001001e00440038021003e018c0dd88cb004900be007840d0e3e0bd2012c025004600a2012c015090e0092016c1dd03aa063c02782c48023103421f800f066a008421c81890bc6021400881dd13d20fcc162400f881a10e421f8313000e483c0008007081a10e421f954f06260cf401689f5001d009610587f3001a0092007c0010042005400f8487000e10342ea945909760c3ca7f800f06f2004c2f3951c805b001c2068439087e5344465802b8002103421f8007003e008421c8313067a27d400a91db2982007495e942d29fe15b2013d4590001009678890a12056215c872401d8002007420684390baa05040c790b707264cc200fc00128b2103406e843f000e4f0403b80a6800f00047458007000217542f38719003e008c196401f8002535c2ea85e700420064056800504960054243867d003e1fcc02c80df21b20174ad88d9e803f092c86a909922862c048a240118bc6587a003c001081a516422087c30f0e1e0c021832b087e0c4c19d802515a24e1c00085930bce0084a2c832b081a10fc22087c30f060cec012801913ea0c74002824b003e0de400a8065104a1fcc243818f028202dc00381db1dbe004453581cb0c5e2a3a012c425036e0f1200fc001081a10fc19d832b28b211043e18787008600842f181890182168200dc5e70001000e0008003000a007c00c80391909000e00080050bce073400f83db13ea00840128441008e006c002800323ba23bc48c802b17b218d4013402b808e0a5c10189f8804f00145ec8bd50f4600b2012c001000a00942f381cc804b00540028fd8804317a4000401f80020014045401b8baa000200bc019150d00562f08000801f003c1048201042a3c3a007c00f1e2a085c78e4011802208241008f1280233c8c0ff916a801f08341079166801b07f40258b88801312e4037400783ee029a002cbd10001000e3f08c66800300042ed9245000a00042e58441000e177ca97899d014200140008007000654bc77a84e303d200342b3800f26a5001e0038001002a170c00880b5000611041be8203015e002405081b30d2a24749a98021014a2234ad481a528f6035a004c0030882004405a801706fa008c10180090b85005e00080158c4e055a008c00500021104b5c85cb037a1bda006c0010b96067a004c0cf0149001602f8005000600042e5800901f6003400892150036016c25c837d0046163c0c5818900dd0046002800901f600042e58d950256002400280011b2a097c2e5872101fe12e400680fb00fe5d240cf81f500063eec1be9353046200847bb400f8002172c0d785f11202221c05e81c106f90036001800f00360032007ce730009003600480050002000c3908ef708f6097c24288c92d3203ec2e593dd256a4adc00692ab28521d0c08c807d02c605ac0fb81b0801b100404f802f0391002691c8000800b00140359244800b02d4002800100fe1b6c04985c0800b01fc0018441015e02d4338868f000a2474011888d0162015c1be4005800a000c0008441015e01fc05a86710d1e24744468009019601a402b808e801301fc05a8671015e1a3c48e888d04961c6403f80010b962c0c06190eb027607d4a578144800b000c220800b000e0f4400240078bbe0002002c5c10029000e0a5800180021d44059800320960002001c00316a60002001c00500021f7c3a8817d0802000c0088112800700043a8924b0fbe001c002817d002e04142b18e970006009c02b85e50096160caba8066800f00043ef805706ba1d44028814f0346492c44080b500461ca401d4005800a008c4408000800b00043ef8751000a491401f85d1020900160648000800710341ae80010ea249143ef80570c46023438d8011034602d2000c00100120014007800307a202f400384411f760df411881c11112246443981ad00e10016001818b00090006000800926a5001600080091fe60014006800700061c8c00f803d01562a9a00fc00100124d4c7d1802b023d00361e88002800b00340128001000e1104004800307724d4c010801f000a10045e58a2d288e10ec20a8421033a047c15d825500da0df2006c001001200340038441002e007e004800708823eec7d185c3004200144f68a2d017602e4a23801f01a60af47f89135006d00960048001001b4d4c004800c80433eec9b1809b0b8500262f2800700060024391862101e202acb7a4009800e03ec00084410006092c057805702aa121c0c58fe88007000400384410012092c01280070882000400493dd0042005c001840101f61c845a2811f02ee01fc3a0975704261bda012c0090002001c2208025125a03ec010822f006a220c7dd8fa31eae4d8cb27803102be02040f48a1b079a170a018c00701f60004220802500420024117803506fa24b47d18f57004603d43908679134e01fc0ba93631106485400d80c70fc2041408880fd0f6e02040b89209075a320407580e90146))) (q (q (ReplayFast.packedGroup 4 0x47400692e100b90086013801b02b5007e00085d500320ac2006c7e70002004c00e80190bce0054006888b11e251346bf400d8002009c009801d0032008c00d801f08020c3c01080010bd2175400d8007000651342b188e911ea00946708cd9001a18d404b402580465bbc012401f80064a644b28c968013160c00080190bd2175400d80030eee1594806845f02ca00247fd81fd042e355c7fc8727007a0e7a004c0010bd2175400d8007000a005483c81890011004e000801f003a179c00380131b32007400f87e70027000400c85e7002500960ba8b2e803f000400e8019002a179c00f80028043006c00a8d87000605dc657401f825e35fa009c007060e004a00ec001004617a42ea801b000e000c00a801f28b200a4010801d040a070c08e8b29040e3602010c0010006008c2ea8005002a08c4175845b00424b841a9839317bd00860018005002a012200fc001004617a40018203046a007600080050052092c86d401b93ea0002009c007000600546c7812f166d004602b800700060054baf805c801f477483f804715b500363d087a30239001e000801f0042003c206843f1e36006c0088023000e082c006932f003a002c90d8439002a27d40128487268e547401581390025009600087c30f060084007801f003600440118007000a) (ReplayFast.packedGroup 3 0x160c47494e9175a006415240058002003400a85e7000a0024007801100ba2d8c2b1800b072602a2007c001001200342f4801b000e000c00a800f16be2db45b38ad3068e18d40fa91ed20fd003e000800f001a0e4c00580070006004c3f08ae12d5a2dd2009c00d002a2d3a007c001000e003400a85e9111623c40098b4f001e000a009c001001a179c00b40098002003400a85e70bd217540038003173a2b5c5c88b61025e002c1c98b6f04ca4a64023888b173e23c4004400d8002179c2ea801d004e004c006801f196d00360008013004e007400c85e7001a56da009c0010042004c01180150bce175400d800302ea)) (q (ReplayFast.packedGroup 2 0x572002c001001200143d5800d0bd2006c003800311d223cc47a888d00165bbc5708add0c6a07d44e6400b800223a447a88ef1242158c00480050f560dfc00680150bd2175400d800700061f8408b81f50b460e143f3820b00322ef4026835480130004002800d002a179c00d8003175e004402e8bb50ac6) (ReplayFast.packedGroup 1 0x20f6c000800d0baa179c196800d002a00245a78009001a001c001800520fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42065 : (runProg 6 (evenMask 217) (s42065,get4 s42065 0) p42065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42065 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R Z7153 u104 104),(R u1 Z4 1)⟩,⟨(R Z754 u80 80),Z4387,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5272,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2328,Z5998,Z2328,Z2328⟩⟩,⟨⟨(R u76 Z182 76),Z3551,(R Z7378 u104 104),(R u76 Z182 76)⟩,⟨Z973,Z4639,Z973,Z973⟩,⟨Z1756,Z5405,Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R Z6729 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3737,Z7588,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z4991,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z6843 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4119 u127 127),(R (R Z7846 u104 104) u116 116),(R u76 Z580 76)⟩,⟨Z1346,(R Z5135 u84 84),Z1346,Z1346⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6963,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7246 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4487,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u96 Z1580 96),Z5305,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2388 126),(R Z6286 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z270,Z3593,(R (R Z7463 u80 80) u104 104),Z270⟩,⟨Z989,(R Z4671 u127 127),Z989,Z989⟩,⟨Z1789,Z5452,Z1789,Z1789⟩,⟨Z2611,(R Z6759 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),Z3789,(R (R Z7625 u104 104) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u104 104),Z5667,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2809 126),(R Z6872 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z628,(R Z4179 u84 84),Z628,Z628⟩,⟨Z1379,(R Z5163 u84 84),Z1379,Z1379⟩,⟨(R Z2212 u44 44),Z5797,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3029 57),Z7003,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R Z7298 u80 80),(R u1 Z40 1)⟩,⟨Z907,Z4530,Z907,Z907⟩,⟨Z1659,Z5337,Z1659,Z1659⟩,⟨Z2425,(R Z6430 u104 104),Z2425,Z2425⟩⟩,⟨⟨(R u7 Z306 7),Z3649,Z7501,(R u7 Z306 7)⟩,⟨Z1077,Z4724,Z1077,Z1077⟩,⟨Z1819,Z5482,Z1819,Z1819⟩,⟨Z2656,(R Z6790 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z477 76),Z3861,Z7741,(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z5066 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z5695,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2852 117),(R Z6896 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z657,(R Z4252 u127 127),Z657,Z657⟩,⟨Z1409,(R Z5185 u84 84),Z1409,Z1409⟩,⟨Z2235,Z5823,Z2235,Z2235⟩,⟨(R u108 Z3107 108),Z7054,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z88,Z3509,Z7329,Z88⟩,⟨Z935,(R Z4586 u127 127),Z935,Z935⟩,⟨Z1714,Z5383,Z1714,Z1714⟩,⟨Z2454,(R Z6654 u104 104),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R Z7537 u116 116),(R u71 Z330 71)⟩,⟨Z1114,(R (R Z4920 u84 84) u127 127),Z1114,Z1114⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5507 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2673,(R Z6813 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R Z517 u12 12),(R Z4052 u84 84),(R (R Z7789 u104 104) u116 116),(R Z517 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5093 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨Z2908,(R Z6927 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z707 7),(R Z4311 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5220,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5852 u127 127),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7077 u80 80) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R (R Z7165 u104 104) u116 116),(R u1 Z11 1)⟩,⟨(R Z782 u32 32),Z4414,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5278,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2336,Z6030,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3568,(R Z7399 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,(R Z4647 u127 127),Z977,Z977⟩,⟨Z1760,Z5410,Z1760,Z1760⟩,⟨Z2560,Z6735,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z389 1),Z3753,(R Z7592 u104 104),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z4997,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5575,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2758 117),Z6849,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4131 u84 84),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1355,(R Z5141 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z5781,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2961 121),(R Z6969 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,Z7265,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4503,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1585 96),(R Z5312 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2394 126),Z6350,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z288,Z3606,(R (R Z7472 u80 80) u116 116),Z288⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨Z1797,(R Z5463 u127 127),Z1797,Z1797⟩,⟨Z2619,Z6770,Z2619,Z2619⟩⟩,⟨⟨Z446,Z3821,(R Z7650 u116 116),Z446⟩,⟨Z1205,Z5042,Z1205,Z1205⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z635,(R (R Z4186 u84 84) u127 127),Z635,Z635⟩,⟨Z1386,(R Z5170 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2217 108),Z5805,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3033 57),(R Z7014 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3470,Z7307,(R u1 Z44 1)⟩,⟨(R Z911 u84 84),Z4546,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u1 Z1669 1),Z5353,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2429,Z6502,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z316 7),Z3658,(R Z7510 u116 116),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R Z4730 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1825,(R Z5487 u127 127),Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z6796,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z481 76),Z3866,Z7748,(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R (R Z5072 u84 84) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2024 u104 104),(R Z5701 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2858,Z6901,Z2858,Z2858⟩⟩,⟨⟨Z683,Z4272,Z683,Z683⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5192 u84 84) u127 127),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u108 Z2271 108),Z5829,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3206 126),Z7059,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4595,Z942,Z942⟩,⟨Z1729,Z5390,Z1729,Z1729⟩,⟨(R u64 Z2474 64),(R Z6702 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z334,Z3707,(R Z7547 u104 104),Z334⟩,⟨Z1119,(R Z4936 u127 127),Z1119,Z1119⟩,⟨(R Z1895 u53 53),Z5532,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2677,Z6820,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z522 76),Z4068,(R Z7803 u104 104),(R u76 Z522 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5099 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2099 57),(R Z5746 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6936 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4342,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1473 u61 61),Z5228,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5860,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,Z7185,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4419 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1545 126),Z5290,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2345 u125 125),Z6058,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3574,(R (R Z7418 u80 80) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z981,Z4655,Z981,Z981⟩,⟨Z1764,(R Z5417 u127 127),Z1764,Z1764⟩,⟨(R Z2584 u58 58),Z6741,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3763,Z7602,(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5016,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z5586 u127 127),Z1957,Z1957⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6858 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z599,(R Z4150 u84 84),Z599,Z599⟩,⟨Z1367,(R Z5148 u84 84),Z1367,Z1367⟩,⟨Z2187,(R Z5788 u127 127),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7275,(R u65 Z32 65)⟩,⟨Z875,(R Z4510 u127 127),Z875,Z875⟩,⟨(R u96 Z1634 96),Z5319,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩⟩,⟨⟨Z293,Z3613,Z7490,Z293⟩,⟨Z1054,(R Z4692 u127 127),Z1054,Z1054⟩,⟨Z1805,Z5471,Z1805,Z1805⟩,⟨Z2632,(R Z6777 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z461 u12 12),Z3830,(R Z7703 u116 116),(R Z461 u12 12)⟩,⟨Z1212,Z5049,Z1212,Z1212⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z6888,Z2831,Z2831⟩⟩,⟨⟨Z646,Z4211,Z646,Z646⟩,⟨Z1390,(R Z5175 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z5814,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3048 121),(R Z7020 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7311,(R u65 Z64 65)⟩,⟨Z915,(R Z4552 u127 127),Z915,Z915⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z6558,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z3666,(R Z7520 u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4905 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1834,(R Z5493 u127 127),Z1834,Z1834⟩,⟨(R Z2664 u116 116),(R Z6801 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z485,Z3881,Z7753,Z485⟩,⟨(R u121 Z1274 121),(R Z5081 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2042,Z5712,Z2042,Z2042⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨Z695,Z4284,Z695,Z695⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5200,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5836 u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7066 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3530,Z7353,(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z4602,Z961,Z961⟩,⟨Z1741,Z5395,Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R Z6716 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3713,(R Z7564 u116 116),(R u7 Z338 7)⟩,⟨Z1125,(R Z4951 u127 127),Z1125,Z1125⟩,⟨Z1902,Z5548,Z1902,Z1902⟩,⟨Z2681,Z6832,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z529 76),Z4094,(R Z7818 u104 104),(R u76 Z529 76)⟩,⟨Z1328,(R Z5108 u84 84),Z1328,Z1328⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),(R (R Z6941 u80 80) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4362,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,Z5253,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5867 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z7110,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7217,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z4477,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1566,(R Z5297 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z6122,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z247,Z3585,(R Z7445 u80 80),Z247⟩,⟨Z985,Z4666,Z985,Z985⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨Z2605,Z6752,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R Z7610 u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5028 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6864 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z621,(R Z4168 u84 84),Z621,Z621⟩,⟨Z1373,(R Z5155 u84 84),Z1373,Z1373⟩,⟨Z2207,Z5793,Z2207,Z2207⟩,⟨(R u57 Z3019 57),Z6992,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,(R Z7293 u80 80),(R u1 Z36 1)⟩,⟨Z887,Z4518,Z887,Z887⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5324,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2413,(R Z6394 u116 116),Z2413,Z2413⟩⟩,⟨⟨Z297,Z3642,Z7494,Z297⟩,⟨(R u117 Z1064 117),(R Z4707 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1815,Z5478,Z1815,Z1815⟩,⟨Z2638,(R Z6783 u80 80),Z2638,Z2638⟩⟩,⟨⟨(R u76 Z469 76),Z3840,(R (R Z7725 u104 104) u116 116),(R u76 Z469 76)⟩,⟨Z1224,(R Z5056 u127 127),Z1224,Z1224⟩,⟨(R u7 Z1996 7),Z5690,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2846 u53 53),Z6892,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z651,Z4247,Z651,Z651⟩,⟨Z1394,(R Z5180 u84 84),Z1394,Z1394⟩,⟨Z2230,Z5818,Z2230,Z2230⟩,⟨(R Z3069 u127 127),(R Z7028 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7318 u116 116),(R u65 Z68 65)⟩,⟨Z922,Z4579,Z922,Z922⟩,⟨(R u65 Z1701 65),Z5376,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2450 u127 127),(R Z6610 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3677,Z7528,(R u71 Z325 71)⟩,⟨Z1107,(R Z4914 u84 84),Z1107,Z1107⟩,⟨(R u108 Z1846 108),Z5500,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2669,Z6808,Z2669,Z2669⟩⟩,⟨⟨Z506,Z3947,(R Z7771 u104 104),Z506⟩,⟨(R u121 Z1280 121),(R (R Z5087 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z5725,Z2052,Z2052⟩,⟨(R u64 Z2895 64),Z6923,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4306,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u96 Z1433 96),(R Z5207 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u108 Z2280 108),Z5845,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3231,(R Z7072 u80 80),Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z164,Z3545,Z7370,Z164⟩,⟨(R Z968 u84 84),(R Z4620 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1750,Z5400,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6721,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3719,Z7578,(R u7 Z342 7)⟩,⟨Z1129,(R Z4965 u127 127),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2685,Z6839,Z2685,Z2685⟩⟩,⟨⟨Z545,Z4114,(R Z7826 u104 104),Z545⟩,⟨Z1338,(R Z5128 u84 84),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z5769,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6954 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4368 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1496 u125 125),Z5266,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2321 u61 61),Z5974,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z7156 u116 116),(R u1 Z5 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z4396,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u126 Z1533 126),Z5274,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2330,Z6002,Z2330,Z2330⟩⟩,⟨⟨(R u76 Z185 76),Z3563,Z7380,(R u76 Z185 76)⟩,⟨Z974,Z4643,Z974,Z974⟩,⟨Z1757,Z5406,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6732,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3739,Z7589,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z4992,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z5571 u127 127),Z1931,Z1931⟩,⟨(R u117 Z2752 117),Z6845,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4120 u127 127),(R (R Z7848 u104 104) u116 116),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1347,(R Z5136 u84 84),Z1347,Z1347⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5777,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,(R Z7255 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),(R Z5306 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2390 126),(R Z6294 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z284,Z3594,(R (R Z7466 u80 80) u116 116),Z284⟩,⟨Z990,(R Z4672 u127 127),Z990,Z990⟩,⟨Z1790,(R Z5453 u127 127),Z1790,Z1790⟩,⟨(R Z2612 u116 116),(R Z6762 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3793,(R Z7626 u104 104),(R u65 Z431 65)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨(R u126 Z2812 126),(R Z6875 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z629,(R Z4182 u84 84),Z629,Z629⟩,⟨Z1381,(R (R Z5164 u84 84) u127 127),Z1381,Z1381⟩,⟨(R Z2213 u44 44),Z5799,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3030 57),(R Z7007 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7299 u80 80),(R u1 Z41 1)⟩,⟨Z908,Z4531,Z908,Z908⟩,⟨(R u1 Z1663 1),Z5338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,(R Z6442 u116 116),Z2426,Z2426⟩⟩,⟨⟨(R u7 Z309 7),Z3651,Z7503,(R u7 Z309 7)⟩,⟨Z1079,(R Z4726 u127 127),Z1079,Z1079⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨Z2657,(R (R Z6791 u80 80) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z478 76),Z3862,(R Z7743 u104 104),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),(R Z5067 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2021 71),Z5696,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2854 117),Z6898,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z663,Z4256,Z663,Z663⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5186 u84 84) u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2241,Z5825,Z2241,Z2241⟩,⟨(R (R Z3119 u116 116) u128 128),Z7055,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R Z7330 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z4587 u127 127),Z938,Z938⟩,⟨Z1723,Z5384,Z1723,Z1723⟩,⟨(R u64 Z2462 64),(R Z6666 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3692,Z7539,(R u71 Z331 71)⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨Z1871,(R Z5508 u127 127),Z1871,Z1871⟩,⟨Z2674,Z6815,Z2674,Z2674⟩⟩,⟨⟨(R Z518 u12 12),Z4054,(R Z7798 u104 104),(R Z518 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5095 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6932 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4316,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5221 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2285 108),Z5854,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7082,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R Z7170 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z783 u12 12) u32 32),Z4415,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5279,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2339,Z6046,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3569,(R Z7401 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z978,(R Z4648 u127 127),Z978,Z978⟩,⟨Z1761,(R Z5411 u127 127),Z1761,Z1761⟩,⟨Z2576,Z6737,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z392 1),Z3754,Z7594,(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5000,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5579,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2761 117),(R Z6851 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4132 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1358,(R Z5142 u84 84),Z1358,Z1358⟩,⟨Z2171,(R Z5782 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z6975,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R Z7267 u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4506,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1591,Z5315,Z1591,Z1591⟩,⟨Z2396,Z6354,Z2396,Z2396⟩⟩,⟨⟨Z289,Z3609,(R (R Z7477 u80 80) u116 116),Z289⟩,⟨Z1044,Z4687,Z1044,Z1044⟩,⟨Z1799,Z5465,Z1799,Z1799⟩,⟨Z2620,Z6772,Z2620,Z2620⟩⟩,⟨⟨Z457,Z3823,(R Z7668 u104 104),Z457⟩,⟨(R Z1206 u32 32),Z5045,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1984 7),Z5678,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z637,(R (R Z4187 u84 84) u127 127),Z637,Z637⟩,⟨Z1387,(R (R Z5171 u84 84) u127 127),Z1387,Z1387⟩,⟨(R u108 Z2219 108),(R Z5806 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3034 57),Z7016,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,Z7308,(R u1 Z45 1)⟩,⟨(R Z912 u84 84),Z4547,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u1 Z1672 1),Z5356,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,(R Z6514 u104 104),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z317 7),Z3661,Z7512,(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4731 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1828,Z5489,Z1828,Z1828⟩,⟨(R Z2661 u116 116),Z6797,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z482 76),Z3868,(R Z7749 u104 104),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),(R Z5076 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2035,Z5705,Z2035,Z2035⟩,⟨(R u117 Z2863 117),Z6907,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z684,Z4275,Z684,Z684⟩,⟨(R u96 Z1421 96),Z5194,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5830,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3207 126),Z7060,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R Z7341 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z4596,Z943,Z943⟩,⟨Z1734,Z5391,Z1734,Z1734⟩,⟨(R u108 Z2481 108),(R Z6710 u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3708,(R Z7550 u116 116),(R u7 Z335 7)⟩,⟨Z1121,Z4946,Z1121,Z1121⟩,⟨(R Z1897 u53 53),Z5533,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2678,Z6822,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z523 76),Z4082,(R Z7809 u104 104),(R u76 Z523 76)⟩,⟨Z1316,(R Z5100 u84 84),Z1316,Z1316⟩,⟨(R u121 Z2112 121),Z5750,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6937 u80 80),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4343,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1475,Z5229,Z1475,Z1475⟩,⟨(R u108 Z2289 108),(R Z5861 u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,Z7203,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4420 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1546 126),(R Z5291 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),(R Z6082 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3575,(R (R Z7421 u80 80) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z4662,Z982,Z982⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6743 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3775,(R Z7603 u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5018,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z5655,Z1959,Z1959⟩,⟨(R (R u117 Z2769 117) u125 125),Z6860,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z609,(R Z4154 u84 84),Z609,Z609⟩,⟨Z1368,(R Z5150 u84 84),Z1368,Z1368⟩,⟨Z2189,Z5789,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6985,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R Z7276 u116 116),(R u65 Z33 65)⟩,⟨Z877,(R Z4511 u127 127),Z877,Z877⟩,⟨(R u96 Z1637 96),Z5320,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2406,Z6374,Z2406,Z2406⟩⟩,⟨⟨Z294,Z3620,Z7491,Z294⟩,⟨(R u117 Z1056 117),Z4703,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,(R Z5472 u127 127),Z1808,Z1808⟩,⟨Z2634,(R Z6780 u80 80),Z2634,Z2634⟩⟩,⟨⟨(R Z462 u12 12),Z3833,Z7705,(R Z462 u12 12)⟩,⟨(R u96 Z1217 96),(R Z5050 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u7 Z1992 7),(R Z5686 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨Z647,Z4227,Z647,Z647⟩,⟨Z1391,(R Z5176 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2223 108),(R Z5815 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3058 121),Z7021,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z7313,(R u65 Z65 65)⟩,⟨(R Z916 u84 84),Z4555,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1695 65),(R Z5372 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,(R Z6562 u116 116),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z321 71),Z3670,Z7522,(R u71 Z321 71)⟩,⟨Z1103,(R Z4906 u84 84),Z1103,Z1103⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨Z2665,(R Z6804 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z486,(R Z3903 u84 84),(R (R Z7761 u104 104) u116 116),Z486⟩,⟨(R u121 Z1276 121),(R Z5082 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,Z5715,Z2044,Z2044⟩,⟨Z2884,Z6920,Z2884,Z2884⟩⟩,⟨⟨Z696,Z4292,Z696,Z696⟩,⟨(R u96 Z1427 96),Z5201,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5837 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u64 Z3219 64),(R Z7068 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z7355,Z141⟩,⟨(R Z964 u84 84),Z4610,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1743,(R Z5396 u127 127),Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z6718,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3715,(R Z7566 u116 116),(R u7 Z339 7)⟩,⟨Z1126,Z4959,Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z5549,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2682,Z6833,Z2682,Z2682⟩⟩,⟨⟨Z531,Z4095,Z7820,Z531⟩,⟨Z1331,(R Z5113 u84 84),Z1331,Z1331⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6947,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4363,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,Z5256,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z7120,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z7220,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1574 u32 32),Z5300,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2382 126),(R Z6226 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z267,Z3586,(R Z7446 u80 80),Z267⟩,⟨Z986,Z4667,Z986,Z986⟩,⟨Z1773,Z5443,Z1773,Z1773⟩,⟨(R Z2607 u116 116),Z6754,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3782,(R Z7613 u104 104),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u104 104),Z5661,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6866,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z623,(R Z4170 u84 84),Z623,Z623⟩,⟨Z1375,(R (R Z5156 u84 84) u127 127),Z1375,Z1375⟩,⟨Z2208,Z5794,Z2208,Z2208⟩,⟨(R u57 Z3020 57),Z6993,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,(R Z7294 u80 80),(R u1 Z37 1)⟩,⟨Z895,Z4519,Z895,Z895⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5325,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2418,Z6406,Z2418,Z2418⟩⟩,⟨⟨Z298,Z3644,(R Z7496 u104 104),Z298⟩,⟨(R u117 Z1067 117),(R Z4708 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5479,Z1816,Z1816⟩,⟨Z2651,(R Z6786 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z470 76),Z3841,(R Z7730 u116 116),(R u76 Z470 76)⟩,⟨(R u96 Z1228 96),(R Z5059 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),Z6893,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z652,Z4248,Z652,Z652⟩,⟨Z1396,(R Z5181 u84 84),Z1396,Z1396⟩,⟨Z2232,Z5820,Z2232,Z2232⟩,⟨Z3071,(R (R Z7029 u104 104) u116 116),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7320,(R u65 Z69 65)⟩,⟨Z924,Z4582,Z924,Z924⟩,⟨(R u65 Z1703 65),Z5380,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),(R Z6622 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3679,(R Z7529 u116 116),(R u71 Z326 71)⟩,⟨Z1108,(R Z4915 u84 84),Z1108,Z1108⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨Z2670,Z6809,Z2670,Z2670⟩⟩,⟨⟨Z512,Z3963,(R Z7774 u116 116),Z512⟩,⟨Z1282,(R Z5088 u84 84),Z1282,Z1282⟩,⟨Z2053,Z5730,Z2053,Z2053⟩,⟨(R u64 Z2896 64),Z6924,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z702 u80 80),Z4307,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5210,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5846 u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3237 u61 61),(R Z7073 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3546,(R Z7372 u104 104),(R Z165 u12 12)⟩,⟨Z969,Z4622,Z969,Z969⟩,⟨Z1752,Z5401,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3722,Z7581,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z4976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨Z2686,Z6840,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z574 76),Z4115,(R Z7830 u116 116),(R u76 Z574 76)⟩,⟨Z1339,(R Z5131 u84 84),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z5771,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),(R Z6957 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4375,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1497 u125 125),(R Z5267 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2323,Z5978,Z2323,Z2323⟩,⟨Z3327,(R Z7132 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R Z7158 u104 104),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z4411,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,(R Z6010 u104 104),Z2332,Z2332⟩⟩,⟨⟨(R Z190 u84 84),Z3564,(R Z7381 u116 116),(R Z190 u84 84)⟩,⟨Z975,Z4644,Z975,Z975⟩,⟨Z1758,(R Z5407 u127 127),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6733 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3741,Z7590,(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1143 7),Z4995,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨(R u117 Z2755 117),(R Z6846 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4128 u84 84),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1349,(R (R Z5137 u84 84) u127 127),Z1349,Z1349⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5778 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6965,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,Z7262,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4491,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1582 96),Z5310,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2391 126),(R Z6310 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z286,Z3595,(R (R Z7469 u80 80) u104 104),Z286⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1791,Z5457,Z1791,Z1791⟩,⟨Z2613,(R Z6764 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z436,Z3799,(R Z7630 u116 116),Z436⟩,⟨Z1195,Z5040,Z1195,Z1195⟩,⟨(R Z1976 u104 104),(R Z5671 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2813 126),(R (R Z6876 u104 104) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z631,(R Z4183 u84 84),Z631,Z631⟩,⟨Z1384,(R Z5165 u84 84),Z1384,Z1384⟩,⟨Z2215,Z5800,Z2215,Z2215⟩,⟨(R u57 Z3031 57),Z7009,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7300 u80 80),(R u1 Z42 1)⟩,⟨Z909,Z4542,Z909,Z909⟩,⟨(R u1 Z1666 1),(R Z5339 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6450,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z314 7),Z3653,Z7506,(R u7 Z314 7)⟩,⟨Z1082,(R Z4727 u127 127),Z1082,Z1082⟩,⟨Z1822,Z5485,Z1822,Z1822⟩,⟨Z2658,Z6793,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z479 76),Z3863,Z7745,(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R Z5070 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),(R Z5697 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2855 117),(R Z6899 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4260,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5190 u84 84),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u108 Z2269 108),Z5826,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3204 126),Z7056,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,Z7333,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z4590,Z940,Z940⟩,⟨Z1724,Z5388,Z1724,Z1724⟩,⟨Z2463,(R (R Z6682 u104 104) u116 116),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R Z7541 u104 104),(R u71 Z332 71)⟩,⟨Z1116,Z4931,Z1116,Z1116⟩,⟨Z1893,Z5530,Z1893,Z1893⟩,⟨Z2675,(R Z6816 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z519,Z4060,Z7800,Z519⟩,⟨(R Z1312 u58 58),(R Z5096 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2089 57),(R Z5742 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6933 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4334,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5225,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5855,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7084,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z7174,(R u1 Z13 1)⟩,⟨(R (R Z784 u12 12) u32 32),Z4416,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5282,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2342 u125 125),Z6050,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3570,(R (R Z7409 u80 80) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z979,Z4651,Z979,Z979⟩,⟨Z1762,Z5415,Z1762,Z1762⟩,⟨(R (R Z2581 u54 54) u58 58),Z6738,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z395 1),Z3756,(R Z7595 u116 116),(R u1 Z395 1)⟩,⟨(R u7 Z1149 7),(R Z5001 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,Z5584,Z1955,Z1955⟩,⟨(R u117 Z2764 117),(R Z6854 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4136 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1361,(R Z5146 u84 84),Z1361,Z1361⟩,⟨(R u108 Z2173 108),Z5786,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z2963 121),Z6976,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R Z7270 u116 116),(R u65 Z30 65)⟩,⟨Z859,Z4507,Z859,Z859⟩,⟨(R Z1605 u127 127),Z5317,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩⟩,⟨⟨Z290,Z3610,(R (R (R Z7481 u80 80) u104 104) u116 116),Z290⟩,⟨(R Z1046 u53 53),Z4688,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1802,Z5466,Z1802,Z1802⟩,⟨Z2623,Z6773,Z2623,Z2623⟩⟩,⟨⟨Z458,Z3824,(R Z7695 u116 116),Z458⟩,⟨(R Z1207 u32 32),(R Z5046 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u7 Z1986 7),(R Z5679 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z6886 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z641,(R (R Z4188 u84 84) u127 127),Z641,Z641⟩,⟨Z1388,(R Z5172 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2220 108),Z5809,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3046 121),(R Z7017 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,Z7309,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z4548,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1689 65),Z5361,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,(R Z6526 u116 116),Z2432,Z2432⟩⟩,⟨⟨(R u71 Z318 71),Z3663,Z7513,(R u71 Z318 71)⟩,⟨(R Z1099 u54 54),(R Z4732 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1830,Z5491,Z1830,Z1830⟩,⟨(R Z2662 u116 116),Z6798,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z483,Z3875,Z7751,Z483⟩,⟨(R u121 Z1270 121),(R Z5079 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2036,(R Z5706 u127 127),Z2036,Z2036⟩,⟨(R u117 Z2864 117),(R Z6915 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z686,Z4278,Z686,Z686⟩,⟨(R u76 Z1423 76),Z5196,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2273 108),(R Z5831 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3208 126),Z7061,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3527,Z7346,(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z4598,Z956,Z956⟩,⟨Z1735,Z5392,Z1735,Z1735⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6713,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3710,Z7556,(R u7 Z336 7)⟩,⟨Z1123,Z4947,Z1123,Z1123⟩,⟨Z1899,Z5539,Z1899,Z1899⟩,⟨Z2679,(R Z6827 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u76 Z525 76),Z4086,(R (R Z7810 u104 104) u116 116),(R u76 Z525 76)⟩,⟨Z1322,(R (R Z5101 u84 84) u127 127),Z1322,Z1322⟩,⟨(R u121 Z2115 121),(R Z5751 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),(R Z6938 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4344,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1481,Z5233,Z1481,Z1481⟩,⟨Z2295,(R Z5862 u127 127),Z2295,Z2295⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7207,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4470,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6094 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3581,(R (R Z7442 u80 80) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,Z4663,Z983,Z983⟩,⟨Z1767,Z5425,Z1767,Z1767⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6746 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3776,Z7605,(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5021,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1960,Z5656,Z1960,Z1960⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6861 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z615,(R Z4160 u84 84),Z615,Z615⟩,⟨Z1369,(R Z5151 u84 84),Z1369,Z1369⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6987 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R Z7281 u116 116),(R u65 Z34 65)⟩,⟨Z879,(R Z4512 u127 127),Z879,Z879⟩,⟨(R u96 Z1643 96),Z5321,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2407,(R Z6382 u104 104),Z2407,Z2407⟩⟩,⟨⟨Z295,Z3633,Z7492,Z295⟩,⟨(R u117 Z1058 117),Z4704,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,Z5473,Z1813,Z1813⟩,⟨Z2635,(R Z6781 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R Z464 u12 12),Z3835,(R Z7713 u104 104),(R Z464 u12 12)⟩,⟨(R u96 Z1222 96),Z5054,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,Z6890,Z2834,Z2834⟩⟩,⟨⟨Z649,Z4243,Z649,Z649⟩,⟨Z1392,(R (R Z5177 u84 84) u127 127),Z1392,Z1392⟩,⟨(R u108 Z2224 108),(R Z5816 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3059 121),(R Z7025 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7314,(R u65 Z66 65)⟩,⟨Z917,Z4563,Z917,Z917⟩,⟨(R u65 Z1698 65),Z5374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u127 127),(R Z6594 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3674,Z7523,(R u71 Z322 71)⟩,⟨Z1105,(R Z4909 u84 84),Z1105,Z1105⟩,⟨(R Z1839 u44 44),Z5497,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2667,Z6806,Z2667,Z2667⟩⟩,⟨⟨Z491,Z3931,(R Z7766 u116 116),Z491⟩,⟨(R u121 Z1277 121),(R Z5085 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,(R Z5716 u127 127),Z2047,Z2047⟩,⟨Z2885,Z6921,Z2885,Z2885⟩⟩,⟨⟨(R Z699 u80 80),Z4303,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u76 Z1430 76),Z5203,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5841,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u64 Z3220 64),(R Z7069 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3533,Z7359,(R Z162 u12 12)⟩,⟨(R Z966 u84 84),Z4614,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1744,Z5397,Z1744,Z1744⟩,⟨(R u57 Z2522 57),Z6719,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3716,Z7568,(R u7 Z340 7)⟩,⟨Z1127,Z4961,Z1127,Z1127⟩,⟨(R u117 Z1905 117),(R Z5550 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,(R Z6834 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z535,Z4096,(R Z7821 u116 116),Z535⟩,⟨Z1336,(R (R Z5114 u84 84) u127 127),Z1336,Z1336⟩,⟨(R u121 Z2123 121),(R Z5767 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6949,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4364,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,(R Z5257 u127 127),Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5872 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3323,(R Z7126 u116 116),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7225 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4482,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1576 u32 32),Z5301,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u126 Z2384 126),Z6238,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z268,Z3589,(R (R Z7451 u80 80) u116 116),Z268⟩,⟨Z987,Z4668,Z987,Z987⟩,⟨Z1787,Z5446,Z1787,Z1787⟩,⟨(R Z2608 u116 116),Z6756,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3783,Z7615,(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1972 u104 104),(R Z5662 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6867 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z625,(R Z4172 u84 84),Z625,Z625⟩,⟨Z1376,(R Z5158 u84 84),Z1376,Z1376⟩,⟨Z2209,(R Z5795 u127 127),Z2209,Z2209⟩,⟨(R u57 Z3021 57),(R Z6999 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3449,(R Z7295 u80 80),(R u1 Z38 1)⟩,⟨Z897,Z4526,Z897,Z897⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5326 u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2420,Z6410,Z2420,Z2420⟩⟩,⟨⟨(R u7 Z304 7),Z3645,Z7498,(R u7 Z304 7)⟩,⟨Z1070,Z4722,Z1070,Z1070⟩,⟨Z1817,(R Z5480 u127 127),Z1817,Z1817⟩,⟨Z2652,(R Z6787 u80 80),Z2652,Z2652⟩⟩,⟨⟨Z472,Z3854,Z7738,Z472⟩,⟨(R Z1231 u84 84),(R Z5061 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5692 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6894,Z2850,Z2850⟩⟩,⟨⟨Z653,(R Z4250 u127 127),Z653,Z653⟩,⟨Z1398,(R (R Z5182 u84 84) u127 127),Z1398,Z1398⟩,⟨Z2233,Z5821,Z2233,Z2233⟩,⟨(R u64 Z3089 64),(R Z7036 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7322,(R u65 Z70 65)⟩,⟨Z926,Z4583,Z926,Z926⟩,⟨(R u65 Z1704 65),(R Z5381 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),(R Z6634 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3689,Z7533,(R u71 Z327 71)⟩,⟨Z1110,(R Z4916 u84 84),Z1110,Z1110⟩,⟨(R u108 Z1853 108),(R Z5502 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2671,Z6810,Z2671,Z2671⟩⟩,⟨⟨(R Z514 u12 12),Z3967,(R Z7777 u104 104),(R Z514 u12 12)⟩,⟨Z1288,(R Z5090 u84 84),Z1288,Z1288⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,⟨Z2897,Z6925,Z2897,Z2897⟩⟩,⟨⟨(R Z704 u80 80),Z4308,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u108 Z2282 108),Z5850,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7074 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3547,(R Z7375 u116 116),(R Z166 u12 12)⟩,⟨Z971,Z4623,Z971,Z971⟩,⟨Z1754,(R Z5402 u127 127),Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z6726 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3733,Z7585,(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z4977,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z5565 u127 127),Z1924,Z1924⟩,⟨Z2689,Z6841,Z2689,Z2689⟩⟩,⟨⟨(R u76 Z575 76),Z4116,(R Z7834 u104 104),(R u76 Z575 76)⟩,⟨Z1340,(R Z5132 u84 84),Z1340,Z1340⟩,⟨Z2131,Z5772,Z2131,Z2131⟩,⟨(R u121 Z2951 121),Z6959,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4380,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u125 125),Z5270,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z5986,Z2325,Z2325⟩,⟨Z3328,(R Z7135 u116 116),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z7161 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z781 u12 12) u32 32),Z4412,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u126 Z1536 126),(R Z5276 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,(R Z6022 u116 116),Z2334,Z2334⟩⟩,⟨⟨Z194,Z3566,(R (R Z7390 u104 104) u116 116),Z194⟩,⟨Z976,(R Z4646 u127 127),Z976,Z976⟩,⟨Z1759,Z5409,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6734,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z387,Z3750,Z7591,Z387⟩,⟨(R u7 Z1145 7),Z4996,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5574,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2757 117),Z6847,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4130 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1353,(R Z5138 u84 84),Z1353,Z1353⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5780,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z6966 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,(R Z7263 u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4492,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u96 Z1584 96),(R Z5311 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2393 126),(R (R Z6342 u80 80) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z287,Z3596,(R Z7471 u80 80),Z287⟩,⟨Z996,Z4683,Z996,Z996⟩,⟨Z1794,Z5462,Z1794,Z1794⟩,⟨Z2616,Z6769,Z2616,Z2616⟩⟩,⟨⟨Z440,Z3818,Z7636,Z440⟩,⟨(R Z1203 u32 32),(R Z5041 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1977,Z5672,Z1977,Z1977⟩,⟨(R u126 Z2815 126),(R Z6881 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z632,(R Z4184 u84 84),Z632,Z632⟩,⟨Z1385,(R Z5166 u84 84),Z1385,Z1385⟩,⟨(R u108 Z2216 108),(R Z5801 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3032 57),(R Z7011 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,(R (R Z7302 u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z910,Z4543,Z910,Z910⟩,⟨(R u1 Z1668 1),Z5352,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2428,(R Z6486 u116 116),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z315 7),Z3656,Z7509,(R u7 Z315 7)⟩,⟨Z1088,(R Z4728 u127 127),Z1088,Z1088⟩,⟨Z1824,Z5486,Z1824,Z1824⟩,⟨Z2659,Z6795,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z480 76),Z3864,(R Z7746 u116 116),(R u76 Z480 76)⟩,⟨(R u57 Z1250 57),(R Z5071 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,Z6900,Z2857,Z2857⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4267,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1419 u12 12) u32 32),(R (R Z5191 u84 84) u127 127),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R u108 Z2270 108),(R Z5827 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3205 126),Z7058,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,Z7336,(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,Z4594,Z941,Z941⟩,⟨Z1726,(R Z5389 u127 127),Z1726,Z1726⟩,⟨(R u64 Z2464 64),(R Z6686 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z333 71),Z3696,(R Z7544 u116 116),(R u71 Z333 71)⟩,⟨Z1118,Z4935,Z1118,Z1118⟩,⟨(R Z1894 u53 53),(R Z5531 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2676,Z6818,Z2676,Z2676⟩⟩,⟨⟨(R u76 Z520 76),Z4064,(R Z7801 u116 116),(R u76 Z520 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5097 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6934 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4340,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5227,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5856 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7085,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z7181,(R u1 Z14 1)⟩,⟨Z811,(R Z4418 u127 127),Z811,Z811⟩,⟨(R u126 Z1544 126),(R Z5284 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),Z6054,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3572,(R Z7413 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,Z4654,Z980,Z980⟩,⟨Z1763,(R Z5416 u127 127),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),Z6740,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z396 1),Z3757,Z7596,(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R Z5011 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,(R Z5585 u127 127),Z1956,Z1956⟩,⟨(R (R u117 Z2766 117) u125 125),Z6856,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4148 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1363,(R (R Z5147 u84 84) u127 127),Z1363,Z1363⟩,⟨(R u108 Z2177 108),(R Z5787 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6979,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R Z7273 u104 104),(R u65 Z31 65)⟩,⟨Z864,Z4508,Z864,Z864⟩,⟨(R u96 Z1633 96),Z5318,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2402,Z6362,Z2402,Z2402⟩⟩,⟨⟨Z291,Z3611,Z7489,Z291⟩,⟨(R Z1049 u53 53),(R Z4691 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1803,Z5470,Z1803,Z1803⟩,⟨Z2625,(R Z6774 u104 104),Z2625,Z2625⟩⟩,⟨⟨Z459,Z3825,Z7698,Z459⟩,⟨(R u96 Z1210 96),Z5048,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1987 7),Z5680,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,Z6887,Z2830,Z2830⟩⟩,⟨⟨Z644,Z4200,Z644,Z644⟩,⟨Z1389,(R Z5173 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2221 108),(R Z5810 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3047 121),Z7019,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3475,Z7310,(R u65 Z63 65)⟩,⟨(R Z914 u84 84),(R Z4550 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1692 65),(R Z5362 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,(R Z6550 u104 104),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z319 71),Z3665,Z7515,(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4904 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1831,Z5492,Z1831,Z1831⟩,⟨(R Z2663 u116 116),Z6799,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z484,Z3880,(R Z7752 u116 116),Z484⟩,⟨(R u121 Z1271 121),(R Z5080 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2041,(R Z5707 u127 127),Z2041,Z2041⟩,⟨(R Z2876 u127 127),Z6918,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z687,Z4279,Z687,Z687⟩,⟨Z1424,Z5199,Z1424,Z1424⟩,⟨(R u108 Z2274 108),Z5835,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3209 126),(R Z7063 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3528,(R Z7351 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4599,Z958,Z958⟩,⟨Z1739,Z5394,Z1739,Z1739⟩,⟨Z2507,Z6715,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3712,(R (R Z7559 u104 104) u116 116),(R u7 Z337 7)⟩,⟨Z1124,Z4950,Z1124,Z1124⟩,⟨(R u117 Z1900 117),(R Z5541 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6829,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z526 76),Z4087,(R Z7815 u116 116),(R u76 Z526 76)⟩,⟨Z1325,(R Z5106 u84 84),Z1325,Z1325⟩,⟨(R u121 Z2117 121),(R Z5752 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),(R Z6939 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4348,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z5234 u127 127),Z1484,Z1484⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3320,(R Z7105 u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7213 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4475,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1564,Z5296,Z1564,Z1564⟩,⟨(R u126 Z2377 126),Z6114,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3583,(R Z7444 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z984,Z4665,Z984,Z984⟩,⟨Z1768,Z5428,Z1768,Z1768⟩,⟨Z2596,Z6751,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),Z3778,(R Z7607 u104 104),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5022,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R (R u117 Z2771 117) u125 125),Z6863,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z620,(R Z4162 u84 84),Z620,Z620⟩,⟨Z1372,(R Z5152 u84 84),Z1372,Z1372⟩,⟨Z2206,Z5791,Z2206,Z2206⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3443,(R (R Z7285 u104 104) u116 116),Z35⟩,⟨Z882,Z4514,Z882,Z882⟩,⟨(R (R u96 Z1654 96) u128 128),Z5322,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2411,Z6390,Z2411,Z2411⟩⟩,⟨⟨Z296,Z3635,Z7493,Z296⟩,⟨(R u117 Z1062 117),(R Z4706 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1814,Z5474,Z1814,Z1814⟩,⟨Z2637,(R Z6782 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u76 Z467 76),Z3837,(R Z7716 u116 116),(R u76 Z467 76)⟩,⟨(R u96 Z1223 96),(R Z5055 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2842,Z6891,Z2842,Z2842⟩⟩,⟨⟨Z650,Z4246,Z650,Z650⟩,⟨Z1393,(R Z5178 u84 84),Z1393,Z1393⟩,⟨Z2226,Z5817,Z2226,Z2226⟩,⟨(R u121 Z3060 121),Z7026,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7317,(R u65 Z67 65)⟩,⟨Z919,Z4566,Z919,Z919⟩,⟨(R u65 Z1700 65),Z5375,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,Z6602,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z324 71),Z3675,(R Z7526 u104 104),(R u71 Z324 71)⟩,⟨Z1106,(R Z4912 u84 84),Z1106,Z1106⟩,⟨(R Z1842 u44 44),(R Z5498 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2668,Z6807,Z2668,Z2668⟩⟩,⟨⟨Z493,Z3939,Z7769,Z493⟩,⟨(R u121 Z1279 121),(R Z5086 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,Z5722,Z2048,Z2048⟩,⟨Z2888,Z6922,Z2888,Z2888⟩⟩,⟨⟨(R Z700 u80 80),Z4305,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5206,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u108 Z2279 108),(R Z5842 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 Z3221 64),(R Z7070 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3534,(R Z7360 u116 116),(R Z163 u12 12)⟩,⟨(R Z967 u84 84),(R Z4618 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1746,Z5398,Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3718,(R Z7576 u116 116),(R u7 Z341 7)⟩,⟨Z1128,Z4964,Z1128,Z1128⟩,⟨(R u117 Z1911 117),Z5553,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2684,(R Z6837 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z538,Z4111,(R (R Z7825 u104 104) u116 116),Z538⟩,⟨Z1337,(R Z5127 u84 84),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z5768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6952,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4366 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1495 u125 125),Z5261,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5954,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3324,Z7129,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7241,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4486,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1578 u32 32),(R Z5302 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2386 126),Z6266,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z269,Z3591,(R Z7461 u80 80),Z269⟩,⟨Z988,(R Z4670 u127 127),Z988,Z988⟩,⟨Z1788,Z5447,Z1788,Z1788⟩,⟨(R Z2610 u116 116),Z6757,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R Z7616 u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5035 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u104 104),Z5665,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6869 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z626,(R Z4177 u84 84),Z626,Z626⟩,⟨Z1378,(R Z5159 u84 84),Z1378,Z1378⟩,⟨(R Z2210 u44 44),Z5796,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3022 57),Z7001,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7297 u80 80),(R u1 Z39 1)⟩,⟨Z899,Z4527,Z899,Z899⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5333,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2423,Z6418,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z305 7),Z3647,(R Z7499 u116 116),(R u7 Z305 7)⟩,⟨Z1076,Z4723,Z1076,Z1076⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨Z2655,(R (R Z6788 u80 80) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z476,Z3859,(R Z7739 u116 116),Z476⟩,⟨Z1235,(R Z5065 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u53 53),Z6895,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z654,(R Z4251 u127 127),Z654,Z654⟩,⟨Z1403,(R Z5184 u84 84),Z1403,Z1403⟩,⟨Z2234,(R Z5822 u127 127),Z2234,Z2234⟩,⟨(R (R Z3095 u44 44) u58 58),Z7046,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,Z7325,(R u65 Z71 65)⟩,⟨Z928,Z4584,Z928,Z928⟩,⟨Z1712,Z5382,Z1712,Z1712⟩,⟨(R Z2453 u127 127),(R Z6646 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R Z7534 u104 104),(R u71 Z329 71)⟩,⟨Z1113,(R Z4919 u84 84),Z1113,Z1113⟩,⟨(R u108 Z1859 108),Z5506,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2672,Z6811,Z2672,Z2672⟩⟩,⟨⟨(R Z515 u12 12),(R Z4050 u84 84),(R Z7780 u116 116),(R Z515 u12 12)⟩,⟨Z1302,(R Z5092 u84 84),Z1302,Z1302⟩,⟨Z2055,(R Z5737 u127 127),Z2055,Z2055⟩,⟨(R u64 Z2898 64),Z6926,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z705,(R Z4310 u127 127),Z705,Z705⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5851 u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7075 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3550,Z7377,(R u76 Z178 76)⟩,⟨Z972,Z4624,Z972,Z972⟩,⟨Z1755,Z5403,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6728,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3735,(R Z7586 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z4978 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z5567,Z1925,Z1925⟩,⟨Z2691,Z6842,Z2691,Z2691⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4118 u127 127),(R (R Z7835 u104 104) u116 116),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1341,(R Z5133 u84 84),Z1341,Z1341⟩,⟨Z2136,(R Z5773 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z6961,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4383,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),Z5271,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2326,Z5990,Z2326,Z2326⟩,⟨Z3351,Z7145,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42065 ok42065)
