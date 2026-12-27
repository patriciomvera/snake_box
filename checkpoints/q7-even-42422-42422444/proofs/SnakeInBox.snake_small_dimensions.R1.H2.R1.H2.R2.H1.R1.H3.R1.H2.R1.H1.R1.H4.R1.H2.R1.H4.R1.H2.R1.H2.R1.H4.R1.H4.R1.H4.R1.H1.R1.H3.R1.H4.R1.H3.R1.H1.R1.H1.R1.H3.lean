import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s40418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 6789149504627947126816) (lf 57349)) (node (lf 125905692565637) (lf 1117009263874179083) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 1103483075587145776) (lf 6510338137) (lf 6510338137))) (node (node (lf 86321394720901) (lf 3490125) (lf 7969759143044550311974) (lf 86321394720901)) (node (lf 1417261) (lf 8633895967397272535068) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 981902372551442496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108013067185963174) (lf 7969732104954111623176) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1237015) (lf 3506553) (lf 909828285167910968) (lf 1237015)) (node (lf 97318457409680) (lf 112155286831144) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586627) (lf 9150593984532266614870) (lf 6107586627) (lf 6107586627)) (node (lf 62129856716849) (lf 6789194529629104635916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 963869285364187188) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 8634085127377715462188) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 134699570298892) (lf 136904298930391) (lf 136904298930391)) (node (lf 1941725) (lf 8560199059796312801302) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1204359) (lf 3440941) (lf 891800692518862880) (lf 1204359)) (node (lf 819750800901554310) (lf 1026943867054456839) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565911115702276) (lf 8855446061760190873654) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859683) (lf 1103509464403476536) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 3227993) (lf 7305766428382346068006) (lf 385055)) (node (lf 95119232770189) (lf 8412670146501176623132) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173398212802) (lf 1080987063388209216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 8560081958509419560968) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 12416458903) (lf 1008892084880637963) (lf 891820485741428804) (lf 12416458903)) (node (lf 12148170899) (lf 1080980466318344232) (lf 12148170899) (lf 12148170899)) (node (lf 186922882998340) (lf 8855473103149164445786) (lf 186922882998340) (lf 186922882998340)) (node (lf 679987) (lf 8560199054298754662412) (lf 679987) (lf 679987))) (node (node (lf 12819095707) (lf 1008906378532012043) (lf 12819095707) (lf 12819095707)) (node (lf 32439015923739) (lf 8412553066105004310580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 1103500666028621846) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 6272631660065350516762) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 26940786647049) (lf 1053968763756265483) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1080966172667019322) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 134703462858822) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10805715085) (lf 3375461) (lf 909820588586516522) (lf 10805715085)) (node (lf 1433647) (lf 9150638988642703196188) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8412724216084984234060) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1630363545429098538) (lf 6272586616372495335436) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 50031738724379) (lf 116557292929064) (lf 108859033780294) (lf 50031738724379)) (node (lf 12148170917) (lf 1080990361923141672) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748167) (lf 9150666050922397696102) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 720658409120333846) (lf 2007221) (lf 2007221))) (node (node (lf 10805813393) (lf 116557292929088) (lf 10805813393) (lf 10805813393)) (node (lf 12685107381) (lf 8265105214304626065460) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 134700912476192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 792718202181648410) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188972292462395396) (lf 3195205) (lf 7969786163542802956324) (lf 1188972292462395396)) (node (lf 90067113590792198824411146) (lf 1080949679992406044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143175) (lf 963882476215304256) (lf 15638143175) (lf 15638143175)) (node (lf 9003074085041038983332) (lf 7969624018563054534664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14161240211) (lf 3162479) (lf 8560181059691454447664) (lf 14161240211)) (node (lf 12819226791) (lf 981883680853491752) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 738667310071709708) (lf 16175177901) (lf 16175177901))) (node (node (lf 1279039888305635340) (lf 94562295316491) (lf 1044953868188581976) (lf 1279039888305635340)) (node (lf 101717107957927) (lf 954857684640202796) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1103500665089097736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7010591492808599076886) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235080355) (lf 131948912050187) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 9150666023434607001652) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756454942) (lf 1103475378334548006) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 909811794506760218) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3227943) (lf 8191147090228696973344) (lf 548869)) (node (lf 1026915284114751620) (lf 1053959967663112203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 9150539923744552026166) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 1103492971191943216) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293049477) (lf 3244369) (lf 792724799251415078) (lf 95118293049477)) (node (lf 26941055082509) (lf 918820090991345692) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509478091) (lf 1053959967663112256) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 6789149491433807593480) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 101162452385848) (lf 10256777044238822162438)) (node (lf 131953275027600) (lf 123151745286184) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 8855473100950141190230) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 7231952416195958210572) (lf 7583965233) (lf 7583965233))) (node (node (lf 6375612447) (lf 1026919680147488820) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 9150611975841031946284) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885015) (lf 134699570544652) (lf 16711885015) (lf 16711885015)) (node (lf 16577716415) (lf 8560262110191096102934) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597587) (lf 3244337) (lf 909815093041643552) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1053965465221333003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289283) (lf 9150611981338590085174) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 134702925742142) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187975) (lf 3391835) (lf 8560262118987189125158) (lf 1187975)) (node (lf 103915728511141) (lf 8043744272225569259548) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1080989262411497536) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 882780299124572168) (lf 15638257893) (lf 15638257893))) (node (node (lf 14564139159) (lf 1116978478555529244) (lf 999906875724660804) (lf 14564139159)) (node (lf 12550824099) (lf 1117010363385823272) (lf 12550824099) (lf 12550824099)) (node (lf 14832804037) (lf 8855464099248444571744) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 1044912086343876620) (lf 2007251) (lf 2007251))) (node (node (lf 14966841503) (lf 1080963975187660854) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559979) (lf 963869282075672628) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765570287405265141786) (lf 1103472078994309146) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 6789149501329412243482) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1351813) (lf 3391803) (lf 8191102056431446442020) (lf 1351813)) (node (lf 57727112224777) (lf 1117019159478976523) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504854511622) (lf 9150548933142830039098) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727339044) (lf 134704670638160) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 11879587985) (lf 3506533) (lf 972870983906623530) (lf 11879587985)) (node (lf 7449485359) (lf 94562295316520) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097415308) (lf 9150593979034708475980) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 129207851638955) (lf 693631313797922828) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 120407060603027) (lf 123151745089547) (lf 999907976310145094) (lf 120407060603027)) (node (lf 9002857885867424759972) (lf 1117024657037197352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1103466580228128776) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 6125057705276382412822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1008894837821505680) (lf 119855827861568) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12685058205) (lf 8412697181293080428596) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1103475378200330276) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 7969822186842263846938) (lf 3162383) (lf 3162383)))) (node (node (node (lf 145138219294726) (lf 3211591) (lf 7231952429390097743908) (lf 145138219294726)) (node (lf 102815948431523) (lf 7822194192156302082076) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564237449) (lf 1035940071326974016) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616103) (lf 6789077433839769534472) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14295474323) (lf 3482023) (lf 96764405874736) (lf 14295474323)) (node (lf 62125695688745) (lf 1053941275965161512) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 8855464092651374805076) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 6789149493632830849036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521223397517) (lf 1026915279751708683) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642841255) (lf 1026915279751872556) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 1103464381473275916) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 8191183113528157863958) (lf 8120901689) (lf 8120901689))) (node (node (lf 1351717) (lf 1053954470104891403) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 8855274924974350483510) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025162959) (lf 1103490771497566246) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 84669777969178) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 855771895499833376) (lf 548875)) (node (lf 1368103) (lf 1117010363385823243) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 8855401025763917086774) (lf 15235375299) (lf 15235375299)) (node (lf 6510223393) (lf 134701986463792) (lf 6510223393) (lf 6510223393))) (node (node (lf 774704907479523460) (lf 3375445) (lf 7231952430489609371686) (lf 774704907479523460)) (node (lf 1351106279510458380) (lf 1026906483658850332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 1026940568519524416) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273498665) (lf 7969741112153366380552) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12282224791) (lf 774704900767711243) (lf 1044936276002537528) (lf 12282224791)) (node (lf 3959857203) (lf 131948912050216) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8412724223781565628506) (lf 14430134419) (lf 14430134419)) (node (lf 16175169712) (lf 7453367388276404027404) (lf 16175169712) (lf 16175169712))) (node (node (lf 4228112407) (lf 1080962874132037643) (lf 4228112407) (lf 4228112407)) (node (lf 11511056563710617616424) (lf 819754092523339828) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777877) (lf 1103473178237517846) (lf 1777877) (lf 1777877)) (node (lf 1818814) (lf 7010483408616565243930) (lf 1818814) (lf 1818814)))) (node (node (node (lf 872488965) (lf 3375413) (lf 87968312852512) (lf 872488965)) (node (lf 57727112241189) (lf 1117015861950873696) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 9150639002936354357302) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 1103492972534120516) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302663) (lf 3539291) (lf 8560081977201117233194) (lf 1302663)) (node (lf 103915460010125) (lf 8486511165991677591580) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 1117019159478976576) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905372803301) (lf 6051207673089068548108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1515657) (lf 98959536488459) (lf 1044942873072304196) (lf 1515657)) (node (lf 1387139475112869924) (lf 1117012562409111592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 8855491120846208843872) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 6789095455934860443670) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293661) (lf 102258876825611) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276699) (lf 1035926877187342388) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1103486372645683226) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 7305676349792728727578) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3522875) (lf 765702101975515172) (lf 188423)) (node (lf 57728185999369) (lf 1117024658043895920) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777987) (lf 8486511182484352008250) (lf 15503777987) (lf 15503777987)) (node (lf 128108474425509) (lf 1103503968992739416) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1237139) (lf 3228009) (lf 828759093828583472) (lf 1237139)) (node (lf 4228243495) (lf 1008900880973791272) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (node (lf 1062978719843958954) (lf 720652911562194956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 837756402579759250) (lf 131950455947304) (lf 111058057035850) (lf 837756402579759250)) (node (lf 31339772698647) (lf 8855247897879028072492) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1103475376321282056) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040055) (lf 7010501420816051503126) (lf 2040055) (lf 2040055))) (node (node (lf 2886000675) (lf 123151745286155) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 8634085131775761973300) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1103489671851704356) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 882790196742488090) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3342663) (lf 7969822192339821985828) (lf 352267)) (node (lf 129204361715875) (lf 810733699129049116) (lf 129204361715875) (lf 129204361715875)) (node (lf 118760544960648) (lf 963886874261880896) (lf 118760544960648) (lf 118760544960648)) (node (lf 108203214782563847118798886) (lf 6125039683181291503624) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1745053) (lf 3473779) (lf 7305766438277950718008) (lf 1745053)) (node (lf 62126769446957) (lf 963870381587218472) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756686) (lf 9150639019429028773972) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13503521126143666798638) (lf 6494019602851450667020) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 103914386186381) (lf 1080958476085461003) (lf 103914386186381) (lf 103914386186381)) (node (lf 135802505322647) (lf 1116987273641459756) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486510676) (lf 1103473177566429196) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121531563521933528) (lf 7305793441184017317910) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894308389) (lf 963886874261880843) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 963870381587300406) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070935) (lf 1103503965637296166) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 6125057710773940551712) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 882793493264105504) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1053962166686400523) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 8634058111277509328950) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 1103492971728814136) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918828892453707908) (lf 3490133) (lf 7969822193439333613606) (lf 918828892453707908)) (node (lf 103915728511147) (lf 1116978477548437532) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982156300482) (lf 1117012562409111616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642341) (lf 6789194527430081380360) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1319063) (lf 85770967187484) (lf 104460987269182) (lf 1319063)) (node (lf 3691405347) (lf 1117004865827602472) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 9150593986731289870426) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8560181039900245147660) (lf 974931) (lf 974931))) (node (node (lf 10805829783) (lf 100059853537291) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 8633895980591412068404) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 1103486372377247766) (lf 16711950553) (lf 16711950553)) (node (lf 991297) (lf 7969714100451206758426) (lf 991297) (lf 991297)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 1044923081863004192) (lf 4630618117)) (node (lf 31338833174537) (lf 1080989263955099748) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369543813) (lf 981886979388473402) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 1103509465208782916) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695903) (lf 3277151) (lf 891806190077001770) (lf 1695903)) (node (lf 8707655931444491223180) (lf 8855464061865049227292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 9150539935839179931724) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621465828) (lf 7305586270103599759372) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14564139169) (lf 9060220968) (lf 909835983762571334) (lf 14564139169)) (node (lf 169328549208100) (lf 1117015860944044072) (lf 169328549208100) (lf 169328549208100)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 1108019663920054450) (lf 693636813369327638) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297089473536073758) (lf 1116994971229945914) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 855787295844221082) (lf 9150503893848021368884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 1103475377931894816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 8560054946807259938842) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3408193) (lf 7231916400593078714404) (lf 1237127)) (node (lf 1400875) (lf 819740897712603164) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 9150620990736868098106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 134705744560232) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403111059) (lf 3441003) (lf 7453367408067613327408) (lf 10403111059)) (node (lf 11879702695) (lf 98960341893160) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 9150548947436481200212) (lf 7449731147) (lf 7449731147)) (node (lf 15906726093) (lf 6493992581253686394892) (lf 15906726093) (lf 15906726093))) (node (node (lf 981886983952621714) (lf 810742499986800684) (lf 118754638495824) (lf 981886983952621714)) (node (lf 93696104730989123407855638) (lf 9150404810258172526636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1103489669972656136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023655) (lf 6494019608349008805910) (lf 2023655) (lf 2023655))) (node (node (lf 12013838499) (lf 126450682822667) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 9150611980239078457396) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 1103500666968145956) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8191246166121964421146) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 972867685371740196) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 9150395794262824747036) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 127557845942408) (lf 1035944469373550656) (lf 127557845942408) (lf 127557845942408)) (node (lf 135805324288199) (lf 6493992579054663139336) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14295474309) (lf 3375481) (lf 882806687403638840) (lf 14295474309)) (node (lf 11216124835161333678124) (lf 1116992771199516712) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107603027) (lf 9150566962934502342742) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 765688907835981836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506840682637) (lf 98965106720820) (lf 121506840682637) (lf 121506840682637)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1103486371706159116) (lf 14564384981) (lf 14564384981)) (node (lf 1121530463204868280) (lf 891795194960723990) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125905692565667) (lf 1053958868151468043) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1035927976698970166) (lf 4765294659) (lf 4765294659)) (node (lf 14967038111) (lf 1103483075184492586) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 7453223284083444187168) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 7453250305681208459296) (lf 90117)) (node (lf 125906229436549) (lf 1008923970718318603) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 9150503894947532996662) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1103486374122078256) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 3539277) (lf 6789194543922755797030) (lf 95118293082253)) (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1008923970718318656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1044962122311188646) (lf 8191093033839028895752) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 47832447049751) (lf 3539321) (lf 8560199078488010473528) (lf 47832447049751)) (node (lf 131953275027628) (lf 116553870213160) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107586579) (lf 8486529212276024311894) (lf 6107586579) (lf 6107586579)) (node (lf 7584161873) (lf 7305703363693911605260) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214846491) (lf 963869282075574283) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558569) (lf 8855446056262632734764) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272279) (lf 1103500665357533196) (lf 15101272279) (lf 15101272279)) (node (lf 1941693) (lf 1044917583902015510) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335431) (lf 3457325) (lf 8560181050895361425440) (lf 1335431)) (node (lf 1035923583015338118) (lf 1026943867054456843) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931139) (lf 9150593966940080570422) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 134702523334712) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 3277145) (lf 7453367402570055188518) (lf 647199)) (node (lf 130303739125925) (lf 8486457122796149047324) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1117015860944044096) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044840) (lf 7969822176946659196936) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14563942551) (lf 1026906483658555403) (lf 7969903274725300846660) (lf 14563942551)) (node (lf 12550856883) (lf 1117009263874179112) (lf 12550856883) (lf 12550856883)) (node (lf 14832804051) (lf 9150621008329054142554) (lf 14832804051) (lf 14832804051)) (node (lf 1666396739890462770) (lf 909804097925365772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966579355) (lf 1053942375476805639) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814629418) (lf 9150422829054728552500) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 1103509462121775126) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 6493992588950267789338) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3522871) (lf 7453232293481722200100) (lf 1155205)) (node (lf 57727649128485) (lf 1080990363466727526) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664488512300269574) (lf 1116994970222854202) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 55531981545509) (lf 134703731048522) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879456909) (lf 3391845) (lf 7969903260431649685546) (lf 11879456909)) (node (lf 3288719403) (lf 9150666010240467468316) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 8486511192379956658252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1630363545428901930) (lf 6789095450437302304780) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 85231410240267290920763402) (lf 116553870016523) (lf 8191327255104513048646) (lf 85231410240267290920763402)) (node (lf 12685090997) (lf 1117019159478976552) (lf 12685090997) (lf 12685090997)) (node (lf 122610110881991) (lf 9150666053121420951658) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543))) (node (node (lf 15100813469) (lf 116553870213131) (lf 15100813469) (lf 15100813469)) (node (lf 12685107373) (lf 8412679166894570913844) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1103500666699710496) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 7969786158045244817434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145136138895364) (lf 3227973) (lf 8191147092427720228900) (lf 145136138895364)) (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564253833) (lf 981896874993221696) (lf 14564253833) (lf 14564253833)) (node (lf 1892455) (lf 6051207670890045292552) (lf 1892455) (lf 1892455))) (node (node (lf 1286291) (lf 3285391) (lf 891809490625151024) (lf 1286291)) (node (lf 1450033) (lf 1008905279020367912) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8634085149367948017748) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 8560027917512914272268) (lf 15906676941) (lf 15906676941))) (node (node (lf 156132597514252) (lf 918828887084204043) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015777091751) (lf 963864884029161516) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1103503963624030216) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7305739397988488773654) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 136348502523968) (lf 12013887651) (lf 12013887651)) (node (lf 12819292335) (lf 837769590544482358) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393488019486) (lf 1103478676869480486) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195163) (lf 972862187813601306) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3260711) (lf 8560081971703559094304) (lf 286727)) (node (lf 1026919682161262724) (lf 1080981567373705302) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161600707) (lf 8265105215404137693238) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 134701986218032) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093893) (lf 3260753) (lf 7969786164642314584102) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 954848888547180572) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410282221763) (lf 1080981565829988416) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 7305658325498614562824) (lf 1908841) (lf 1908841))) (node (node (lf 10256777044239291965446) (lf 3383707) (lf 8191327247407931654200) (lf 10256777044239291965446)) (node (lf 131953275011216) (lf 125351036977192) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 9150621006130030886998) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 7453313345080875483148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080595991) (lf 1026919677798285323) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 9150620983040286703660) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272277) (lf 1103466581167652886) (lf 15101272277) (lf 15101272277)) (node (lf 2015454) (lf 1044917584304865302) (lf 2015454) (lf 2015454)))) (node (node (node (lf 1597603) (lf 3260721) (lf 972865486348484640) (lf 1597603)) (node (lf 26940786663461) (lf 1080987063388209159) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311491) (lf 8634112154473037873206) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1103500668712976446) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 3440987) (lf 7305703380186586021930) (lf 1302673)) (node (lf 97318390243469) (lf 9150548916650155622428) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1117018059967332416) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 909801896888844296) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1319049) (lf 1116978477548142603) (lf 107759522152516) (lf 1319049)) (node (lf 12550824083) (lf 1008926169741606952) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 9150612004428334268512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 76973196574732) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1080963973643681803) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 981883680853590068) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 1103473178505953306) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 3440955) (lf 8560036937906308562980) (lf 1613957)) (node (lf 31339370061833) (lf 1080992560946429963) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768159698950) (lf 8265123232001670463546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 134705073340496) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 792721505079361672) (lf 3539301) (lf 8560262121186212380714) (lf 792721505079361672)) (node (lf 3154468903) (lf 918828887084204072) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 129758144512202) (lf 693631315811188748) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 120409073885339) (lf 125353386082344) (lf 1044943972583931974) (lf 120409073885339)) (node (lf 1499191) (lf 810742495222071340) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1103469878763061256) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 6272631657866327261206) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 119852807749643) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 8855419039062914973748) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1103478676735262756) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 8191183115727181119514) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187977) (lf 3227975) (lf 7305739405685070168100) (lf 1187977)) (node (lf 129204227498147) (lf 8412490002516081475612) (lf 129204227498147) (lf 129204227498147)) (node (lf 15637979273) (lf 1053954470104891456) (lf 15637979273) (lf 15637979273)) (node (lf 57731273252903) (lf 6051225685288554807304) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14295670931) (lf 3359091) (lf 8191327243009885143088) (lf 14295670931)) (node (lf 62126769446959) (lf 1080962874132037672) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513262256791076940) (lf 9150611997831264501844) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856929895) (lf 7453232280287582666764) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537361549) (lf 1035922479140667403) (lf 10537361549) (lf 10537361549)) (node (lf 105015642841239) (lf 1035922479140831276) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 1103466580496564236) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543862660726840) (lf 8560117995003019984918) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 29140078370853) (lf 1080976068271767563) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356228129) (lf 9150422830154240180278) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321431) (lf 1103492970520854566) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 8191327230915257237530) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3522857) (lf 8191210140623480274976) (lf 548883)) (node (lf 30239724216359) (lf 1008926169741606923) (lf 30239724216359) (lf 30239724216359)) (node (lf 8338874188302428700867) (lf 9150548930943806783542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 1103486374658949176) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 918820095555379332) (lf 3391829) (lf 7305739406784581795878) (lf 918820095555379332)) (node (lf 1351104630041640972) (lf 1035913683047809052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 1035947767908483136) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14429905047) (lf 810733698323546123) (lf 891817185193279550) (lf 14429905047)) (node (lf 3557187619) (lf 136347495432232) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 16175136944) (lf 882782500161093644) (lf 16175136944) (lf 16175136944))) (node (node (lf 6375596055) (lf 1116991672695062580) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 7822239241346715402292) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1103475377260806166) (lf 16711885013) (lf 16711885013)) (node (lf 16510599358) (lf 7305631313796454940698) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 8560262115688654241824) (lf 2483101701)) (node (lf 31339370061863) (lf 1117015860944044043) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758931077) (lf 9150666024534118629430) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 134703328395332) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433735) (lf 3162463) (lf 7010591503803715354666) (lf 1433735)) (node (lf 130303739076749) (lf 8855446047466539712540) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 1080992560946430016) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145189) (lf 6272568601973985820684) (lf 16175145189) (lf 16175145189))) (node (node (lf 1777801) (lf 100064618266664) (lf 909835981749305414) (lf 1777801)) (node (lf 169328549208114) (lf 1026943867054456872) (lf 169328549208114) (lf 169328549208114)) (node (lf 52232775720983) (lf 9150639026026098540640) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7010456384819777716246) (lf 1859795) (lf 1859795))) (node (node (lf 1297071879269629980) (lf 954865381221548043) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 105015911211163) (lf 1053941275965259828) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 134700509823002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7453250302382673575962) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3244351) (lf 8191120070829955956772) (lf 319495)) (node (lf 89464347826477860678582308) (lf 1117024657037197323) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430101703) (lf 8855446063959214129210) (lf 14430101703) (lf 14430101703)) (node (lf 125909316706469) (lf 1103509466550960216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269907) (lf 3309929) (lf 8560118009296671146032) (lf 1269907)) (node (lf 7449468967) (lf 1080958476085461032) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 129207784521898) (lf 720652913575460876) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 981871590655615122) (lf 131948911853579) (lf 972888577569128522) (lf 981871590655615122)) (node (lf 34638307581975) (lf 9150395803058917769260) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1103478674856214536) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 7231862349700968775702) (lf 16712130791) (lf 16712130791))) (node (node (lf 87650737709102135901454371) (lf 125353386082368) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356211759) (lf 8855446060660679245876) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 1103490771363348516) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 7453376403172240179226) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3162443) (lf 8560118002699601379364) (lf 614411)) (node (lf 129205167055019) (lf 7822230220953321111580) (lf 129205167055019) (lf 129205167055019)) (node (lf 127556637982856) (lf 981901273039798336) (lf 127556637982856) (lf 127556637982856)) (node (lf 108203214755541699262988326) (lf 6493974564656153624584) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1482885) (lf 3506547) (lf 7969849224932702535736) (lf 1482885)) (node (lf 62126769446953) (lf 1026920777309929512) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756684) (lf 9150666041026793046100) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13503521126143398363182) (lf 7231889365801174908940) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 121506572230797) (lf 1116987274648551468) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956297302) (lf 1103475376589717516) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1121531563521933496) (lf 7453367393773962166294) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894341157) (lf 981901273039798283) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 981884780365217846) (lf 4362477601) (lf 4362477601)) (node (lf 14967070927) (lf 1103509463195516966) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 6493992592248802672672) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 7969876233336327274528) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1080983764853276683) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021381) (lf 8855419040162426601526) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095008) (lf 134702523088952) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 253963) (lf 3539285) (lf 8191183122324250886182) (lf 253963)) (node (lf 97318390292621) (lf 8633995046589074866204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053955576194228418) (lf 1026943867054456896) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129454227497) (lf 7305703361494888349704) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237129) (lf 85766202163211) (lf 8560262132181328658494) (lf 1237129)) (node (lf 12282405043) (lf 963886874261880872) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 8486529214475047567450) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974899) (lf 891789699415851020) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 954863182198259723) (lf 12819112095) (lf 12819112095)) (node (lf 136351858475188) (lf 8855256909476329340980) (lf 136351858475188) (lf 136351858475188)) (node (lf 2040025) (lf 1103489670912180246) (lf 2040025) (lf 2040025)) (node (lf 925793) (lf 8191075029336124031002) (lf 925793) (lf 925793)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 57728185999399) (lf 1080989262411497483) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 1008908577555349562) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 134703328641092) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695919) (lf 3318163) (lf 7969885246033140170794) (lf 1695919)) (node (lf 8707709976289488486540) (lf 9150611967044938924060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 8855401037858544992332) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 7453160222693544607756) (lf 1925227) (lf 1925227))) (node (node (lf 14564139145) (lf 4295294987) (lf 972886377069412422) (lf 14564139145)) (node (lf 12416622771) (lf 1035953265466703912) (lf 12416622771) (lf 12416622771)) (node (lf 65426780905495) (lf 9150639028225121796196) (lf 65426780905495) (lf 65426780905495)) (node (lf 2040053) (lf 6493974572352735019030) (lf 2040053) (lf 2040053))) (node (node (lf 10805829789) (lf 1116994970222805003) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844155546) (lf 7896161325630509187124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 1103483074513403936) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 765696606430642202) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3440961) (lf 7305703376888051138596) (lf 1368199)) (node (lf 58827831877675) (lf 85766202261532) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564253893) (lf 9150639005135377612858) (lf 14564253893) (lf 14564253893)) (node (lf 9003074085041039229092) (lf 7231754255613330292744) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013723795) (lf 3457387) (lf 891809488611885104) (lf 12013723795)) (node (lf 12819243183) (lf 918833285130780712) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8855419056655101018196) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 6789140486433576091660) (lf 15906726061) (lf 15906726061))) (node (node (lf 1286173) (lf 810742494416699403) (lf 122053173428304) (lf 1286173)) (node (lf 93696104703966975552176150) (lf 837764092986343468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 1103490769484300296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023639) (lf 8560054944608236683286) (lf 2023639) (lf 2023639))) (node (node (lf 15235063971) (lf 128651921014848) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309471) (lf 9150620987438333214772) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034775) (lf 1103503965503078436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8560181047596826542106) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887652997285959254020) (lf 3375437) (lf 8191327236412815376420) (lf 9887652997285959254020)) (node (lf 1053944579064430763) (lf 819740898383806492) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1663051) (lf 1053958868151468096) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 6789140484234552836104) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14295670941) (lf 3408249) (lf 891813886658396216) (lf 14295670941)) (node (lf 11216124835161333678120) (lf 102258876825640) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933443) (lf 8412724221582542372950) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913457) (lf 8191120057635816423436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684861581) (lf 98960341893131) (lf 12684861581) (lf 12684861581)) (node (lf 1515577) (lf 9150548925446248644652) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 1103489670241091596) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007277) (lf 7969885235038023893014) (lf 2007277) (lf 2007277))) (node (node (lf 125906229436579) (lf 1080980467862077524) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 1053942375476887606) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 134701583564842) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 738678305187987488) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7305703374689027883040) (lf 155653)) (node (lf 810742502000967812) (lf 1026938371845161046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 1103489672657010736) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479126669) (lf 3178833) (lf 7305703377987562766374) (lf 112710479126669)) (node (lf 26941055131661) (lf 837755296893321244) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 1026938369496236096) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 8560027915313891016712) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10256632915856606773254) (lf 3187075) (lf 972878680488017976) (lf 10256632915856606773254)) (node (lf 1080961229026328720) (lf 117653516058664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 8855464093750886432854) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 7453277316283856453644) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214846487) (lf 981883680853491723) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023607) (lf 9150593961442522431532) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 1103503963892465676) (lf 16711885015) (lf 16711885015)) (node (lf 1810621) (lf 82470754713622) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597575) (lf 3506477) (lf 891800694532128800) (lf 1597575)) (node (lf 1035927981061849222) (lf 1035951068658057312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295802051) (lf 8634103147273783115830) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 1103489673596534846) (lf 7181475939) (lf 7181475939))) (node (node (lf 647215) (lf 3342681) (lf 882796791798988838) (lf 647215)) (node (lf 103915460059277) (lf 8634031075386093895708) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1035953265466703936) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404901) (lf 8560117987306438590472) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12416376969) (lf 1053928081825431563) (lf 8560199085085080240196) (lf 12416376969)) (node (lf 12282388643) (lf 1008923970718318632) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 9150639022727563657306) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 972854491232206860) (lf 2023669) (lf 2023669))) (node (node (lf 12819095703) (lf 1053942377423388726) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371814629402) (lf 918833285130879028) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 134700241633302) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 7453223280784909303834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 747687703466000420) (lf 11074117765)) (node (lf 31338833158153) (lf 1080990361923141643) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106338197510) (lf 9150503897146556252218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 1103500669518282826) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715081) (lf 3424613) (lf 8191264189316566958122) (lf 10805715081)) (node (lf 3288719399) (lf 810742494416699432) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 8634085144969901506636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1630361895557480490) (lf 7305604284502109274124) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 85232590831888008332066826) (lf 117656804573224) (lf 8560262136579375169606) (lf 85232590831888008332066826)) (node (lf 12416622757) (lf 1080992560946429992) (lf 12416622757) (lf 12416622757)) (node (lf 122610110881943) (lf 1103458883646619656) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 123705863938193) (lf 117656804573248) (lf 123705863938193) (lf 123705863938193)) (node (lf 12685107357) (lf 8486466143189543338036) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1103503965234642976) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 7010591495007622332442) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188972292462395396) (lf 3342661) (lf 8560081973902582349860) (lf 1188972292462395396)) (node (lf 102816082665643) (lf 6641602571436743295004) (lf 102816082665643) (lf 102816082665643)) (node (lf 15637995657) (lf 1008918473160097856) (lf 15637995657) (lf 15637995657)) (node (lf 57731273482311) (lf 6124994647185017716744) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1482899) (lf 3309935) (lf 972874282441506864) (lf 1482899)) (node (lf 26941189365801) (lf 1026919677798285352) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 8855446078252865290324) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 738667312084975628) (lf 15906676909) (lf 15906676909))) (node (node (lf 156132798865420) (lf 1008900880973791243) (lf 156132798865420) (lf 156132798865420)) (node (lf 105015777091735) (lf 981879282807078956) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1103509461182251016) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 828744800177422358) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 136347495432203) (lf 15235113123) (lf 15235113123)) (node (lf 12819292319) (lf 8264979114614571089974) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195735) (lf 1103483074916057126) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 999883785980477466) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 792721502729797664) (lf 155659)) (node (lf 8412526040113556504708) (lf 1080981565829988363) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 8486466144289054965814) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1103500667773452336) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835717) (lf 3293521) (lf 8560081975002093977638) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 963856087936139292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206375243971) (lf 1117010363385823296) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 7453232278088559411208) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12282159251) (lf 126452897726475) (lf 8560262128882793775160) (lf 12282159251)) (node (lf 1466419) (lf 126450682822696) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 9150639020528540401750) (lf 14698602707) (lf 14698602707)) (node (lf 16175169768) (lf 828739302619283468) (lf 16175169768) (lf 16175169768))) (node (node (lf 4228112411) (lf 1053941275965161483) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 9150638997438796218412) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272277) (lf 1103469879702585366) (lf 15101272277) (lf 15101272277)) (node (lf 2015422) (lf 6272613645666841002010) (lf 2015422) (lf 2015422)))) (node (node (node (lf 873787397950718084) (lf 3309873) (lf 999887084515360800) (lf 873787397950718084)) (node (lf 31338833174565) (lf 1080987064931844192) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 1103509464806129726) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 3473755) (lf 7453277332776530870314) (lf 1433745)) (node (lf 103915728511117) (lf 9150566931048665137180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920104516) (lf 1053968763756265536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145191) (lf 8191327221019652587528) (lf 16175145191) (lf 16175145191))) (node (node (lf 1515681) (lf 94560953106443) (lf 8191327254005001420868) (lf 1515681)) (node (lf 6863008549520194945170) (lf 1026940568519524392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8855473106447699329120) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 972854492708667404) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 1116992772206690358) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399583387) (lf 1008905279020466228) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 1103475377529241626) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 6494019610548032061466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 6789167521225479897124) (lf 13221798021)) (node (lf 57728186064937) (lf 1117021358502264839) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165251) (lf 9150566947541339553850) (lf 13893165251) (lf 13893165251)) (node (lf 1603336999258325028) (lf 134705744511056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 3359079) (lf 972870985383084074) (lf 1204243)) (node (lf 4228243499) (lf 954857684640038952) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8855473095452583051340) (lf 5436465227) (lf 5436465227)) (node (lf 129758144512170) (lf 7231844329804901122060) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 120409073901723) (lf 125351036780555) (lf 972888576092667978) (lf 120409073901723)) (node (lf 34638441930791) (lf 8043591158634331406380) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 1103472077786349576) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 6493992586751244533782) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 123151745286151) (lf 2617548835) (lf 2617548835)) (node (lf 851282596235411612) (lf 9150566944242804670516) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101305037) (lf 1103483074781839396) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7305793443383040573466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3260743) (lf 7453313358275015016484) (lf 106507)) (node (lf 129205167038635) (lf 8633850931400998748188) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638143113) (lf 1080976068271767616) (lf 15638143113) (lf 15638143113)) (node (lf 56631493189671) (lf 6272586614173472079880) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1286277) (lf 3391859) (lf 8560262124484747264048) (lf 1286277)) (node (lf 35737416605737) (lf 1116991671687872552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271052884099148) (lf 8855473099850629562452) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856897071) (lf 7969741114352389636108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12684861595) (lf 1053936877918584843) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 1053936877918748716) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498068) (lf 1103469879031496716) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775456441) (lf 7305766419586253045782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 55528357437477) (lf 1117004866834595916) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356162593) (lf 918834384642506806) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 134701315129382) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 8560262112390119358490) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 8560145022098342395936) (lf 548899)) (node (lf 56628540153895) (lf 1026940568519524363) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1103489673193881656) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918828891648401540) (lf 3424597) (lf 7453313359374526644262) (lf 918828891648401540)) (node (lf 1351106279510409228) (lf 1053928081825726492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314800843) (lf 1053962166686400576) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243881) (lf 7453250292487068925960) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 118209782145171) (lf 819740897712504843) (lf 8560181067388035842110) (lf 118209782145171)) (node (lf 3557187603) (lf 1008918473160097832) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 8634085152666482901082) (lf 14698569875) (lf 14698569875)) (node (lf 132506990739632) (lf 7453376395475658784780) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 6375858207) (lf 1116991671687872523) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297269) (lf 8264961099116549947444) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950553) (lf 1103478675795738646) (lf 16711950553) (lf 16711950553)) (node (lf 991345) (lf 7453205266386399789082) (lf 991345) (lf 991345)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 972865487824945184) (lf 4630585349)) (node (lf 26940786663433) (lf 1035953265466703883) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369674949) (lf 954865381221597242) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1103500669115629636) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695879) (lf 3211615) (lf 7305793452179133595690) (lf 1695879)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1117021358502264896) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 6493929530858903093260) (lf 16712016101) (lf 16712016101))) (node (node (lf 1777849) (lf 100059182333963) (lf 8191264204709729747014) (lf 1777849)) (node (lf 1387139475112869924) (lf 1035951066443415592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 9150666047623862812768) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 693636811356061718) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455674396) (lf 981886979388424203) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 102816351084699) (lf 1080962874132135988) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1103500666297057306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 765696604417376282) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3309887) (lf 8560054952304818077732) (lf 581639)) (node (lf 89464347826474012186542088) (lf 774704900767809564) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15503843527) (lf 9150593969139103825978) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132901) (lf 134704670818392) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1466515) (lf 3359083) (lf 828759095841849392) (lf 1466515)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 16175177963) (lf 6125057699778824273932) (lf 16175177963) (lf 16175177963))) (node (node (lf 981886983952629915) (lf 136348502523944) (lf 999917870841004112) (lf 981886983952629915)) (node (lf 93694038668630720082395158) (lf 819749694476828716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1103483072902791176) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 6494001593950499291158) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 125351036977163) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211743) (lf 9150593965840568942644) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832738461) (lf 1103492970386636836) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 891797393983979546) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155085) (lf 3195211) (lf 828752498772082724) (lf 1155085)) (node (lf 129205167022243) (lf 8264952078723155656732) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044953874094915720) (lf 1008922871206674496) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 128108608643271) (lf 6125057697579801018376) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1745029) (lf 3539315) (lf 8560145035292481929272) (lf 1745029)) (node (lf 11215908654132681343016) (lf 1053942375476805672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7305676342096147333132) (lf 1974385) (lf 1974385))) (node (node (lf 10805813389) (lf 1116987273641295883) (lf 10805813389) (lf 10805813389)) (node (lf 9076653869361651925142) (lf 7896161321232462676012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956297300) (lf 1103478675124649996) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1121531563521802424) (lf 882787995705966614) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274378863047984037892) (lf 1008922873824018516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238511067168) (lf 1008906378532094006) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14967070879) (lf 134701315375142) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 6789140497428692369440) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 8191237162221244547104) (lf 1335429)) (node (lf 127005875298467) (lf 1117012563415990362) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953868503918561476612) (lf 9150566945342316298294) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958062240) (lf 1103500668310323256) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 385035) (lf 3359063) (lf 8560118003799113007142) (lf 385035)) (node (lf 130304007577771) (lf 9150503880653881835548) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053962173398221003) (lf 1035951066443415616) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500738601) (lf 7453277314084833198088) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1515671) (lf 954848888546885643) (lf 972881980499361854) (lf 1515671)) (node (lf 12550840499) (lf 1008922871206674472) (lf 12550840499) (lf 12550840499)) (node (lf 186922882998354) (lf 8855464095949909688410) (lf 186922882998354) (lf 186922882998354)) (node (lf 811091) (lf 7969903243938975268876) (lf 811091) (lf 811091))) (node (node (lf 14966595743) (lf 981884780365135883) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1103490770423824406) (lf 1794139) (lf 1794139)) (node (lf 925761) (lf 720660610156855322) (lf 925761) (lf 925761)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 57727112241161) (lf 1117018060974129252) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 1026922976333267002) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 134703462613062) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 927837191354318982) (lf 3342687) (lf 8560181056392919564330) (lf 927837191354318982)) (node (lf 8707709974640019669132) (lf 8634112140179386712092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 9150548943038434689100) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 675616915288408076) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878685320429704) (lf 112159246352424) (lf 999907975236288582) (lf 972878685320429704)) (node (lf 103915996995749) (lf 1080989262411497512) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 9150666049822886068324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 7010483406417541988374) (lf 2007269) (lf 2007269))) (node (node (lf 123705863954589) (lf 112159246352448) (lf 123705863954589) (lf 123705863954589)) (node (lf 846779546229620890) (lf 8265096207105371308084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1103486373048336416) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7305703371390492999706) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3547567) (lf 7453277329477995986980) (lf 1630343)) (node (lf 58827831894059) (lf 1008892084880736284) (lf 58827831894059) (lf 58827831894059)) (node (lf 15637995717) (lf 9150666026733141884986) (lf 15637995717) (lf 15637995717)) (node (lf 9003056068993060733092) (lf 7453115184498247565320) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161207443) (lf 3506539) (lf 7969885249331675054128) (lf 14161207443)) (node (lf 11745452199) (lf 954862082686615592) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 7305649320498383061004) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236557) (lf 819749693805658123) (lf 8560289168072744091736) (lf 18143888236557)) (node (lf 93696104730989123407757334) (lf 9150422824656682041388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 1103492968507588616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023607) (lf 792716003158392854) (lf 2023607) (lf 2023607))) (node (node (lf 11476983971) (lf 128649974513675) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 8855491096656953032756) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001951) (lf 1103509463061299236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 891797395997245466) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9887797112474035109892) (lf 3440973) (lf 8560262117887677497380) (lf 9887797112474035109892)) (node (lf 1053944578930204834) (lf 7822239228152575868956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 58829979623499) (lf 1080980466318344256) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608413863) (lf 7305649318299359805448) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14295670917) (lf 3449251) (lf 8560181064089500958776) (lf 14295670917)) (node (lf 132503030849709) (lf 1008908577555300392) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 8486511197877514797142) (lf 5704933395) (lf 5704933395)) (node (lf 7584211025) (lf 8560054939110678544396) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832345229) (lf 918833285130780683) (lf 14832345229) (lf 14832345229)) (node (lf 35737953558581) (lf 9150566939844758159404) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 1103490769752735756) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 8560181045397803286550) (lf 2007261) (lf 2007261))) (node (node (lf 99517413499013) (lf 1080980466318344203) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033746499) (lf 1080963973643763766) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1103500667370799146) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7969732118148251156512) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 792721500716531744) (lf 286725)) (node (lf 1026919682631049378) (lf 1035945568885194763) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15235326147) (lf 8634031089679745056822) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1103490772168654896) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 3211601) (lf 7453277330577507614758) (lf 112711552868493)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 1035945568885194816) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108013067185733798) (lf 6494001586253917896712) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10256777031044682629126) (lf 3219847) (lf 1044936275599687736) (lf 10256777031044682629126)) (node (lf 1080961229026328720) (lf 119852807749672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 9150611998930776129622) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 8560081960708442816524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228128799) (lf 1008905281637974068) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 8855464070661142249516) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777879) (lf 1103509461450686476) (lf 1777879) (lf 1777879)) (node (lf 134156258083004) (lf 8191327228716233981974) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1335443) (lf 3522861) (lf 909815091028377632) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035951066443415563) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15369543875) (lf 8855464076158700388406) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 1103490773108179006) (lf 7181492323) (lf 7181492323))) (node (node (lf 9961593105864873558022) (lf 3359067) (lf 8191327237512327004198) (lf 9961593105864873558022)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 1053967664244621376) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 7453367386077380771848) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14563860617) (lf 1080949679992307723) (lf 972885277557784644) (lf 14563860617)) (node (lf 12282388627) (lf 1080981565829988392) (lf 12282388627) (lf 12282388627)) (node (lf 14564368581) (lf 9150666044325327929434) (lf 14564368581) (lf 14564368581)) (node (lf 2007267) (lf 999876089399083020) (lf 2007267) (lf 2007267))) (node (node (lf 14966579351) (lf 1053942375476805643) (lf 14966579351) (lf 14966579351)) (node (lf 1414162721943142426) (lf 954862082686713908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 1103469879971020826) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 6272640667264605274138) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 57728185999397) (lf 1117019160485757030) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504384708614) (lf 9150539925943575281722) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603338648727339076) (lf 134703731294282) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 11879456905) (lf 3457381) (lf 8560199070791429079082) (lf 11879456905)) (node (lf 4228259887) (lf 819749693805658152) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464460) (lf 8855446073854818779212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900137643) (lf 7453178237092054122508) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 102815008792731) (lf 123154362794024) (lf 972886378545872966) (lf 102815008792731)) (node (lf 12685058213) (lf 1117021358502264872) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 1103464381204840456) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 720658411133599766) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813457) (lf 117653516058635) (lf 15100813457) (lf 15100813457)) (node (lf 12685058221) (lf 9150548929844295155764) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1103473179177041956) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 7453313352777456877594) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972292462395396) (lf 3162439) (lf 7010591500505180471332) (lf 1188972292462395396)) (node (lf 129204361732267) (lf 774704902110019612) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638143173) (lf 1026932871938015296) (lf 15638143173) (lf 15638143173)) (node (lf 61029942616135) (lf 6493929528659879837704) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1745043) (lf 3342703) (lf 1044931877553176624) (lf 1745043)) (node (lf 35737416622121) (lf 1035926877187244072) (lf 35737416622121) (lf 35737416622121)) (node (lf 122059683872966) (lf 9150593983432754987092) (lf 122059683872966) (lf 122059683872966)) (node (lf 15906480301) (lf 6494001588452941152268) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805813403) (lf 1026915282100977708) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 1008900880973955116) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 134699302109192) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 7969822184643240591382) (lf 8121032793) (lf 8121032793))) (node (node (lf 8338730055520019054755) (lf 1026932871938015243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860289795624386718) (lf 8633913996089433210934) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321435) (lf 1103489671985922086) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 1044919782925271066) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3408169) (lf 8560118000500578123808) (lf 286731)) (node (lf 1026919682631049348) (lf 1117010364392734806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14161633475) (lf 8634040096878999814198) (lf 14161633475) (lf 14161633475)) (node (lf 6510288929) (lf 1103509463866605616) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552966797) (lf 3342673) (lf 7010591501604692099110) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 1008892084880932892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314784459) (lf 1008926169741606976) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 747672310303211528) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429642899) (lf 85764591550475) (lf 972878681964478520) (lf 14429642899)) (node (lf 3691421747) (lf 128649974513704) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 9150666042126304673878) (lf 14430134467) (lf 14430134467)) (node (lf 132506990739632) (lf 7453340366678639755276) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 6375596059) (lf 1080962875676033076) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023593) (lf 9150666019036560490540) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1103472078725873686) (lf 16711885013) (lf 16711885013)) (node (lf 16510599358) (lf 6493974574551758274586) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1089541) (lf 3326257) (lf 1044923081460154400) (lf 1089541)) (node (lf 22542605918217) (lf 1080987063388209163) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295867589) (lf 8855491097756464660534) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 1103490773510832196) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3490139) (lf 792726998274670634) (lf 1695889)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104460) (lf 1080990361923141696) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712016103) (lf 8560262102494514708488) (lf 16712016103) (lf 16712016103))) (node (node (lf 1777825) (lf 98965106622504) (lf 972885279034245188) (lf 1777825)) (node (lf 1482805) (lf 1080983764853276712) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 9150621011627589025888) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293663) (lf 102263641604154) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911276715) (lf 1026919677798383668) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1103483074110750746) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 6789167515727921758234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3506491) (lf 7453250307880231714852) (lf 73735)) (node (lf 57727649128457) (lf 1117021358502264843) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430036163) (lf 8412724206189379584058) (lf 14430036163) (lf 14430036163)) (node (lf 1603338648727093284) (lf 16442572880) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1812127763) (lf 3408231) (lf 7453313364872084783152) (lf 1812127763)) (node (lf 7449468971) (lf 981879282806915112) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 129758144315562) (lf 7453205258689818394636) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 120409073868947) (lf 126452897726504) (lf 999910174259544138) (lf 120409073868947)) (node (lf 34638441930775) (lf 8264952087519248678956) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1103473177297993736) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6789140491931134230550) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885984291) (lf 123154362794048) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 8412724202890844700724) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1103486373316771876) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 882790194729222170) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3293511) (lf 828752496758816804) (lf 221195)) (node (lf 102816082649251) (lf 9150359765465805717532) (lf 102816082649251) (lf 102816082649251)) (node (lf 127557845958852) (lf 1117004865827602496) (lf 127557845958852) (lf 127557845958852)) (node (lf 61029808136231) (lf 6051252706886319079432) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1482909) (lf 3424627) (lf 972874283917967408) (lf 1482909)) (node (lf 62125695672361) (lf 100059853537320) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078771788) (lf 9150621005030519259220) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110620845065368920025317422) (lf 8560036924712169029644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832345243) (lf 1080958477629521964) (lf 14832345243) (lf 14832345243)) (node (lf 135802505322663) (lf 1080958476085624876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054346977364) (lf 1103472078054785036) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136904835801273) (lf 8560145016600784257046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139809902597) (lf 1117004865827602443) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592289) (lf 954863182198341686) (lf 4362592289) (lf 4362592289)) (node (lf 15101321375) (lf 1103500667102363686) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 972862189290061850) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 7453367399271520305184) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1035947767908483083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505150531) (lf 8412697182392592056374) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958095064) (lf 1103490772705525816) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 918828892453732493) (lf 3473749) (lf 828753596270444582) (lf 918828892453732493)) (node (lf 97318390292645) (lf 1080949679992602652) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 1080983764853276736) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500754985) (lf 7969759126551875895304) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7896026205551422750854) (lf 837755296490422283) (lf 1044939574134571070) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 1080976068271767592) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 8855446081551400173658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 891789697402585100) (lf 974947) (lf 974947))) (node (node (lf 10805829787) (lf 100064618348598) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 8412535051706494795828) (lf 16711622839) (lf 16711622839)) (node (lf 1843417) (lf 1103483073842315286) (lf 1843417) (lf 1843417)) (node (lf 991329) (lf 720660608143589402) (lf 991329) (lf 991329)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 999887085589217312) (lf 2483134469)) (node (lf 57727649128487) (lf 1053967664244621323) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295801989) (lf 963872580610555962) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433759) (lf 3244383) (lf 8560172049193664806954) (lf 1433759)) (node (lf 8707709976289488486564) (lf 8634103132980131954716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1117024657037197376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 7231799293808627335180) (lf 16712081641) (lf 16712081641))) (node (node (lf 12416458889) (lf 102258474024971) (lf 8560199086184591867974) (lf 12416458889)) (node (lf 169328347856932) (lf 1080987063388209192) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 8855473108646722584676) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 8559982887014198624278) (lf 1728691) (lf 1728691))) (node (node (lf 10625756967207516225564) (lf 1080966172666970123) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 855787295844221098) (lf 1116991671687970868) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 1103472079396962336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 7969759136447480545306) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3350935) (lf 6789194542823244169252) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 810733698323644444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15503909063) (lf 9150611983537613340730) (lf 15503909063) (lf 15503909063)) (node (lf 128108474179749) (lf 134705073471582) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1728659) (lf 3391851) (lf 855780691592855600) (lf 1728659)) (node (lf 11879702699) (lf 819754091852234792) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8855401042256591503444) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 6272631652368769122316) (lf 15906726117) (lf 15906726117))) (node (node (lf 981886983818403986) (lf 136347495235595) (lf 1044953867785797712) (lf 981886983818403986)) (node (lf 93696104730989123407855654) (lf 8633895976193365557292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1103486371437723656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 6789149499130388987926) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476967587) (lf 126452897726528) (lf 11476967587) (lf 11476967587)) (node (lf 96111964126363120197550110) (lf 8855464075059188760628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265136760400524181660) (lf 134701180911652) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211543) (lf 7969885237237047148570) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42333143932933) (lf 3244363) (lf 8191264186018032074788) (lf 42333143932933)) (node (lf 837765199746654370) (lf 8412526031313100505116) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 127557845958792) (lf 1026937269984591936) (lf 127557845958792) (lf 127557845958792)) (node (lf 128108608643239) (lf 6272631650169745866760) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1745077) (lf 3252619) (lf 7453367412465659838520) (lf 1745077)) (node (lf 11216124826914795126824) (lf 1080963973643681832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 8855419057754612645974) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 7453250294686092181516) (lf 7584211049) (lf 7584211049))) (node (node (lf 103914654638221) (lf 819754091852234763) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1103483073171226636) (lf 123709622509781) (lf 123709622509781)) (node (lf 9187586568371679461560) (lf 7453376400973216923670) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413499043) (lf 1008922871206674443) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1026920777310011446) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 1103478677137915946) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 7231862355198526914592) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 882793495277371424) (lf 1597573)) (node (lf 127005875364007) (lf 1117012562409111563) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 8634085132875273601078) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709823844512) (lf 1103503966845255736) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 647179) (lf 3178841) (lf 828753598283710502) (lf 647179)) (node (lf 103915460059301) (lf 8265096193911231774748) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173263995074) (lf 1053965465221333056) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642281) (lf 7969786148149640167432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1777815) (lf 981870486713761803) (lf 891820483728162884) (lf 1777815)) (node (lf 12148170915) (lf 1035944469373550632) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 9150612001129799385178) (lf 186922681647172) (lf 186922681647172)) (node (lf 811059) (lf 8191264172823892541452) (lf 811059) (lf 811059))) (node (node (lf 10671579287) (lf 1008906381149601846) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 837768491032854580) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 134700241387542) (lf 52232909840411) (lf 52232909840411)) (node (lf 794689) (lf 6125057707475405668378) (lf 794689) (lf 794689)))) (node (node (node (lf 1122437) (lf 3408183) (lf 7010510435711887654948) (lf 1122437)) (node (lf 31339370061861) (lf 1117018059967332363) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 1053944574500143162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069))) (node (node (lf 9731940489) (lf 3514795) (lf 891806192090267690) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 9150620974244193681436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 9150566957436944203852) (lf 130305886822541) (lf 130305886822541)) (node (lf 1630363545429098570) (lf 6125012663782550487052) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269787) (lf 112155286634507) (lf 1044943972181082182) (lf 1269787)) (node (lf 12685058227) (lf 1117018059967332392) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215151126) (lf 9150639029324633423974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007253) (lf 7305631311597431685142) (lf 2007253) (lf 2007253))) (node (node (lf 15100813471) (lf 112155286831115) (lf 15100813471) (lf 15100813471)) (node (lf 855786745484361882) (lf 9150539922645040398388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 1103489671583268896) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 7453277323980437848090) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3178821) (lf 792723699739787300) (lf 1122313)) (node (lf 58827831861283) (lf 1026906483658653724) (lf 58827831861283) (lf 58827831861283)) (node (lf 13356277897) (lf 954875276826345536) (lf 13356277897) (lf 13356277897)) (node (lf 9003074083391570215076) (lf 630578719991365640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 3539307) (lf 8191246178216592326704) (lf 12013756563)) (node (lf 12819226795) (lf 963869282075574312) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 7453223273088327909388) (lf 16175177933) (lf 16175177933))) (node (node (lf 156132798865434) (lf 94567060209708) (lf 999917871914795096) (lf 156132798865434)) (node (lf 105015777091763) (lf 918828887084367916) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061472918) (lf 134699301863432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 131950455947328) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 9150639001836842729524) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 134701181157412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 909811792493494298) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9887797121270128132100) (lf 3457357) (lf 6789167522324991524902) (lf 9887797121270128132100)) (node (lf 1053944579064422562) (lf 8264961085922410414108) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 58829979639883) (lf 1117009263874179136) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108013067185963206) (lf 7453223270889304653832) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 954862087519223940) (lf 3473785) (lf 891813888671662136) (lf 954862087519223940)) (node (lf 132503030833297) (lf 1116994970222805032) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 8855446079352376918102) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 765688909849247756) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414157133615939724) (lf 954862082686615563) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 31339772813353) (lf 8412724198492798189612) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 1103492968776024076) (lf 15101272279) (lf 15101272279)) (node (lf 2007229) (lf 909809593470238742) (lf 2007229) (lf 2007229))) (node (node (lf 125906229502117) (lf 1117009264881107028) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644359235) (lf 1116992771199598646) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 134701583810602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359011) (lf 6494001599448057430048) (lf 3359011) (lf 3359011)))))))
set_option maxRecDepth 524288 in
private def p40418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e1cf818d059a0f5a90ec053243948e606780512471498602d9260a4171d4c905520f8eaa483a32dc73d0cb5088602d82208453016c114422580b60892111c05b0445089e02d82268ee31cec3b8411780b2045a32cc73d0cb1198639e86608cbb1cf432e465f8e7a197a295c73f0a550d263a083488ee71cec3b947778e761dda3bac73b0ee947ae3a991eaa3631d048d8516b80b645aa939c2b10f0d01869398060a537183494d52cd8c7200b2965c6d90f0d4b2614992c7906e208e4748822a58b1b8c3c352c38dce0ada960c5850eaa1dc2934d26903654afe37384c0820b063402983530209116602e845890a71f6442948559176215243cc85710f11f8648287e0a57b00a421f52bb89e24ae63ce81b8a56f066405e52b5805610fa959c1d504111f3e22b855c814f1f3c05352b18b2e187a403c80700fd4abe43387b28f57013c03987ab25254ab62cb8616a557013c11a8060a55323b446752a7a4d206e2034c04f00d14876165921ca54b21a443ac90710e94a8e16b80bca5430bfc05e529f809e4a7a921c0a72486041a94fc0630012110a94ec05b05b202f294dc06924aa06e2946c04f25194a66064861ea52f02bc1845295806201fa949c4cd009e0ff42225291809e1112947c88509d94a3600480628fa71f4c053528b809e041a944c11106e94a1e303918c92131edc44447c98f92029a476c90911da1c8a942c04f045e00cc03052838f6e20a2940c04f006a018a93fc60709e148ae053922b03711f2e00b80a70f961e9240dc8bb1035218e47b8862a4fb075c15d487190ae21c293dd20324b1201e40380a6a4f30114150927783ae08128c6c0a709e246343e4527581860c02939d25503651f9e0ea87e6a4e3013c03d806324df1edc3e14105819e0412130c39f04c149b627f85db0b45485602d9214a4d701c4130484992122122934c7d90ff1499e44788570f8d499606182ab0601498e54a87991581492e06182ab24951e8e3d1888ea4c30b64110525f906e20464748810a42b0b6490a48a9921222a23e8c7d1014d224e4848892a4bb0c44199525b86220e9292cc311066148ee060923a8f5b02fc3d6525382820c449294815920a205292bc1d10cde086a404c8f7101149563fc87b791ee1eda929c33123f60e92423c90b108d1f0648387c0a4a31924910c72324422302925c0450121205e4838816a47b014c925480d83060574053807d100f1f2448287be8f5b00f404847ab90e21e8e05387ad0fa50196403880d0f461eac3d9886f00c91f363e680a680cb48f4032524f814e11143e6886b91ee21aa926c80d117621ba925c1d104311ea602887a8a493033c3d4524780a20412922d243014d1ea63d480a68fb323dc3ec52438fb223dc3e652418e02322a3d4c7a90f9d48fe05387010fa20be4416c7ab105948f60048444a47705d490c47d5920a1f5290dc061014e486c3d947e785c2016c1b182208fb7238c3f347a98f521f6c0825223a446201a91cc18b020948de1708376a46b241440347e3920e1f8a919c1d704fd219e48288668f97241c3e552318fea06d2917c07105860fc4916c1b3014e48ae90d87f4a45302ac18052278fb6238c40552258faa488e48287b2a443242c475521f8f56203246bc90911ad083e16f827a840f081c00e820ea43b074410b521b920a1f2290cc0430121485e02d82e1242b07541105213803e00ac102521189ca185a421c73f085e174429547af8f5e210a8fdd1fb108d483e39f857b0ee948360ef81e10e71482e39d858f0d5e1dc2904c11306ed481e0a0815ea40b0ccc901c8fb106724244195201a35600b28ffc045041120f6485883ca3fb1adc38651fb921620c28fcc4f90a3947de18791f5842a0d5a477c8ef0e45225647e8894914f229c48587eaa3e71d443c647b18f62229c2d051f1915e22fc42751ef912247b648588a6a3d71cec3558770a3d3032418051e78e761adc3b851e5817a478e0e3861ea3c3168c8efc723115623f447751dd8a7a224444ec90b1139476e1dc83bb065209e28ecd1d30e71475e3f6883591fa20d28eac4ff0b45474e01380290c7947462ea8085038a05fa8e7c2df04ed473616e8278a3971cf432c87810a55472627b851aa38f07640eb83bca38b0ee41de91c383ae470616f8278a37f075c14f82768abf10242af51bd89c2102425051bb87860ef28dcc75b0ab946de27281a70aa617ea8dac009000a000426785350886041c8d9c86d0cf3238c3ed46758cea19e439c51b187820c741a451af834e15543ae8116a35b02d401651ab83b2076c39c51a989c612828d3c05d0ee21d4c3aa8458a34b2e3c1e18c5ca347035c28b51a18b9a131a8cfc19d0bf546763ad8d0091672414459519b8b9a13228ccc0a9016207228cbcb710786310a3bcc73b0ef1465669591938e761d443ba519181920c228c7c4eb10ce46364828884a31703940fb802c8abf138424c45598abe1cbc2ac5189840607ec01651878dce1ca48c2c5d507961e1a8c1c5d50f0d46060ee8276a2ff23ec461c909118545f639486e722f717343c351798e6e1cbc0cf81a106e945de23e85a6a2eb03840a951738e661cbc33f5171a2e233942b38cfea2e315a42b58cd6a2df1424285802ca2db0c5c1e883a2a2d7077416e8228a2d3176c8b3c4ff0b4145961c2838f15ed458e10a838304a5) (q (ReplayFast.packedGroup 6 0x1af437853d785be02f29eac6d90d994f4e06f83b10be205629e8c0df02b14f3e3d287b4a79b066c05e524380a2490a9e5c04d00594f2631a93c78ec21ce29e2c08705754f0e16181cf0506098a2a4c5492783067c06c8116a48b0614922810aa77f06841d982df07cd4ef6157830b81860252181c30b015a0c0a5ebcbd7277a2bb434d8bd8a77b1a7c34c8ae497af2f84575869d17ad4eee3118648a77313dc2b2851ca4a3188c92853b78b32173c30c53b58b961e1a9d9c5cb0a554ec63ab86b10ee54ebe0698150a75b141c42153ab8a0e14aa9d4c6d50f0d4e9e32393a5918a2362520ca4109614e8e18793a190760cc29cfc71f0c8d4e7644988c30c8e1c7428d539b8d6619629ccc76306e94e5e46a881ea72b10ec32f536ba3f64972950c26d2375472e31686ca9493171c24785b8948b172451a4a4191aa21ea51ac14b0b75289e21a91ca93b318c4317802c92d7141c2dc45a98b5229143ce89d8921b0bf495045a994824dac51385ed0bde16a445688db146a208c486806d00e21c4417189d914921e3416d80bd05fe0a444b54a498ea229229c9c3c30f0d4e46392878a94931e6452445a9a6d6289c2d48a4194821e2a9c7c1c5037a02f29c6c58d0c2d29063a88a40942f0bc41484a07904621322d4c06f00e617642f385eb142e281c27f85a8a7171cbc3c55389904e0a4a9c3c3ab0f0d4e162f3878aa707211c3f5538184da1b329bfc26d076d4df643f88aca6f70c441d353798b1e479a9bbc1d704f14dce039806d26e54dd6039807126d94dce27484aea6e301bc036936f83620582520ca490f32276251ac07300e21b7436a8a3514824db631286c4a6d71e7c4ec536989f2169a9b3c87f0fdd4d9606080bca6c7006c10253618f061e14260535f8b8e16fa954d2a90ce14d760238092a6b71274250840323354d661a293578092082a9aac7c110d14d4e22292af00cd4d463a0873d04154d3e01a824f00cd215631986ca87af0b1c1f687d110aa0f5a9a6c4a9007201fa9a5c4a90072201a9a4c035088a405e95780629d9f3b3c25590169e2b3c8c3378f14a68f00f40495345833e03640a853438b6645d207dc04d0412081c01580fb087d4d063ad878ca67f0d3c923533d8b2e187297ac07b25ea06d299dc0df063a054299cc0d3032e059c0a85337807212ac03f533582a2055407085b8a59b00cc033514f8c764b3289ad13509a2136c8995135a29e133c89a53338c7a1ce2998c7830e194cbe2e98786a65b1d743c5532b881a102c39c52278b9a1302082c353020a489c10b42ad855a05ec3d6532991a222ac2d0532785b647a2992c4f90b414c8e2ed81b4a50b0fac03048f1806223c2911c1cd250a488c10b532186360d2298fc4e508b14c7626887c8a63701640d280bca6330b6c18053178eb617ac3c75315806212ac989c06324de01f2988c6d90da148c63ea9230a61f18b432c530d8daa1b3a95bc059256d4c2e0188062a6130b3c3e64819859a098494d8818a60f00cc03152d1a4960acc968530589a61f22981c1a907cd4c062bc850510854bfe30684eaa5fb0fe422152fb8dbe1e1a97cc0d1022d4bde0da807d25eb1f043fb52f3921213aa92ac60d00d249540da42b985724872978c31107454bbe255807ca5db00c403352eb89ee2112974c60d0369005e33c801690af215c37852e7a3560822972c73b0f0d4b8e4288722a5c322ec37852df8802116296ec28101294b6e2e88786a5b34964422c7a71061202e1fc844487231d6c3c542b9901621141c842b585721e0c15a52d78862130296ac88509d54b4e0bb8090a51f1f2494752d182f605f43c341b383664b063fc929b8f6e018a94ac7b300c54a461f98060a5170bdc3ce82f4897f19e43dc806282f305dc0bc8786880f101c20287388567011415984bf012949ce1599272a4ff063c3e4527180ce48969129238a4af1c04926c4d309d946be3ad91a78bd61e2a8c5c83d1061242e3db8066920f487c3dd8068920b493422248fd809e4a6a403c06d100d1eae26a87aa80cb015403248f781e6462a130c07104c123d6268927e91e7015492b48f180da49c2477c73b234d23a60c2928a91cf133c94848e580da4a52471c059235d019e027806680c7013c031414380de050a10bc053042d01fe036807e84c701c4131414580de0512223c055088d111602a844480f701b403d448380e6120a221c0550885112e02a844a88930154224421b80a6086a10cc0530431041e028810682130144084410b80a2042a240c073090101f6036807c91c31cec96048d191fa23ba420c8fd1081231647e88c4917f23dc46848a191ee2282401c8f710051f2648287c88f4324143d04873920a238242ec90510e5214642e88509077217441d482790ba209a409c85d10251fce42e87f2915f22fc4574899917e2262440c8bf11011fc645f87f091b723a446d487f91d221fa463c8e9118d1e9e48587a683a7242c0e948d592162352466c90b1199215e42b88e6917b215c45e48a590ae2292447c857111d219642b8864917722ec47248d39176234a402c8bb100922e647188b89147238c451484591c621123fdc8e30ff51e9648387a490c3241c4304801920e2002391c8f50e4523ae47987228fff23c439147a791d61c8a0e9c7ff03a5005e3d380168f4b1e9400b47a18f42005a030c04f00c1) (ReplayFast.packedGroup 6 0x1e6c27649338dca1e1a497c959125e1d548c983990ee2251ca5f492f92b224f48c9875107320e5c3b88947128a24bc499830f0d6a252c3a887710d16464c1bd805d00ae11c43578415129e188c32394e31192250444c91c8928f02cc054805b00ae006401186b50416251c7488e810456422474f4947816602a402d80190046082c4a39047048242248454947816602a411782352112418249ec9591d1e017402d805900ae00640118ead1f0e429c8a1893d047208bc11e910b20f6535c8ae493d80ba015c4a389450a6e11dc23886b70d6a1abc345841512a2252c4a784e90c4624f4323842f119251244a04959a97e256402c8057073204f4077919892b325641bd919292b325644b3c757072e1dd24acc05d00ae256423b86af1d1e182c4cf49599d1e27d4a7489590ea21dc405980a90032008c35a86b704160c24a6249598a321d9405980a900ba016c02c8057004a0064011847708e21ad435b86af0d1610fc105830929961db44b3898712f2263c2b2860d05e626047ff903b0aba46644c4918712b1259e00c8023041628144b3899713a6275ca73830f29bd281605480b30612016c02c8a0b1eaa40ec29a8a049417016c02c8241141625be29a8f4892cf02a40598309099e017402d80590a5a157494f88a30ae618344b3824105da0bcc7f8896f230e46624b3c05b1ffe40ec8cc918712cd4d261fc9348a9d31d443b891e70d6a015c02d80a901660c2474380190046082c73a94e705e6263c0f88a38a9cf25e40f889d293eb3a3c3b280b30152017402d805900ae006401184770d6a1adc105830929961db4a6294e71cca3a1c29a89f5141727141798a0aa9cf5314267805b00b2539c7a485350ae2228c94f54e780b6016412080331eaa018c29a87b9114615c2a62c05d00b6015c7459041a08209048424e8f8b3651643a88771072e0e64a5f94c51d1d42268f3830893eb28944fd879b13e93a3e3a887710d6a0064011820b016602a48f3830900b6015c747904504824222502c1f1140953964228330a9c702d40588a250bf6141c2e2852b082a0ccca1f8646a98b479c357899f298a1e6c52154c5842a5312a70c22b045e3a7aa6fd3a127754a0e94182f6a9bb0c3c0f8862327761d349104a2580ba0164282855c933f267c10a8a24a9b7218420e54d98ea21e2aa6bc6b50732082aa6ac7570ee53a861158ea0a9a7017402d8686a9a30f043c351838792460a4b3c1eb03e2259aa67c5c90f0d533602d805907ba0c8c1bc54cb80b6015c7449083048240f2a64c235045e415aa63c05b00b20c6c1bb54c58f3e265aa61c62b0d09530600c802304160f1c10454bf928e1e7c49c54218efe508294fc7b910da4a7a032c065043152f6399873703cd52ee1e183b8a9730b4c10c54b78ba614aaa5ac4eb1217242c44454b388061262a58c0ab0be2045a916c18707d648b2a57c75d0f1952b62d98158a957483411054a981220254a53c3c52305529606081690121528e28794a188221ce2a4fc0a90806012c016454f8b6a157a10dc2cb0435149e025843f0a4e11da06ec0dd0a9e045aa27c57f0c2d505e2bb94170232513aa45d38f2915527646d88aca937235441854998e8e1e5c3ca8799194246bc6454641906220ec3d389030c821daa4c4d499129607ac4c4549983e607b4497549780b602f28f0c31702824782a4ac8a702c1524e3ac878aa92314143b18738a91f163c421548d8c4a191a38cc7190e3650aaa45c5cf0c3551963159464a913220446454878c5a099c36654858ec6155a9cfc835118a4e7c19953a78c4a4e9c35f54838dd6189c35f5481884e10e401652bd80364af2a3fc1ed05da0a52a3ec047013151ee83f90950d7a427aa3cc38728ef085484e54758c4a51ce32493a1a742232aa38c59b0ef151be3a986af0ee551b62c98774a8d710d423a54698dba1c3281fc34f207d519e31986d2a8cb1aa432c54638eb21e32a30c3cf0f19517e462884aa8bb212c1d24eb7a8ba3af42528eb6a8bb129c2548f74a8b70b8c14a54598ea2515e2cd8774a8ab1d44a2854538b02504aa28c5990ee9513e28285eb0eb6156aa26c419289723aca24c8990a35511e44c88eaa88b1b743c354438b1614aaa20c649287f231c41b543d861e0ccaa1dc75f0f9d50e626c94378de622ec3e854358c4a1922a19c69b0c9150c623e85a0a85f189412d942d88fa1b12a15c51d28530ccca13c83b113550962d194238bb21e3aa10d3510579507e4638646a83b07b49dd541b8952147aa0cc849107d505e2f58618a82b00c4031926f11c9504e3aa8774a8231d542c48774a81f0b740ee8222a81b0b64a02540b83c6079439c54098e7207941de540780e20b0c3e8540583aa088aa01c66f089144b60679242a03b093c9fa909ca037406c2ff860d2039406e896860720355006061829b01294ffe0d083b302a14f3606493cca7fb03240ce80bca7f70b5c14b93f983ae09da9fbc19b27bd0e861d088eca7eb4fd4750823921194fd6126823304963a4a9f9c44f00590d7602c835ca7e3143451a53ef8f3227fa9f6c6250c994fae63d879919e14fa63ce8d42a7cf30bc3ce8bfaa02f405c22153e58da61b6424c435d80ba15621aac3550e360d729f1c031094e01f29f0c6bd09054f7e16d83e68de321cc37853dd89a613aa9edc90909d94a6e94d87c2a7b3))) (q (ReplayFast.packedGroup 6 0xb7c04a83b91d963b1475f8731145319bc34485a8942b24fc2ec8925094601bc03989710dd2254c45685a5142a286a4a9c06d00e2208c14981eb12a528564b68a53140f166c4b1496d8f2e179c51749258f0201bc039806d0dca1b8451d937511ba220445784b10b4a105420c8a1b13fa141c295858b0b1e28bc3cb8a528d87292c370896c860f25f4183879d0d86176449f806f00e6277436d86d71de2207c41291ed110216949b989cb0bce27da183c97d124a0c1c361806f00e21e744ee89b10db61b5c1888ef1140e0e9a492c93f0f0201cc03689250dae28a42fe8eff0962185c77c879d14293bfe49286d70db6220c413879d1de301b403889612a562752514c6c32a5d2496361893f124a277451489f726e64d9c9b84a298f02185c3618a28860f1b0c3cd89f7060e3bc277cc41927113bc6361879d13b90c1e3c08ef90c36071436d86f50f0601b4038878b0f221cc41ef83071fc20ef4a988eff0e023bc27f0c06f00e60ecc3638fe10e023efa77cc06f00e61e2c3c887311df20ecc3638fde9df31e0c0368071077a3be4a98c78102d2186a504c073141245a450c552f8f3627daa96c731076d54ae0f982929453165451453898b2a1e5451f4a298f2a293a4fbc93f0f0201cc036807114521b6c36b8965144607cc149881f104a47b444084b1082a10644fb93892a4f1644295538980de01cc27a85070b4e284a50ac78113a24e344e149e78b16187a37fc14b29d51b0e49f86ff00de01cc036807113ce4dd436194830d8a16a4310871d29264e243cd86fd144612bc2f3887b142a47b42d353898eb21e3437295270d4e1dcc3b886810cfe0b841b1845b0cba27ae0ea822093cf24fc46e88810f3a1e549b986ff0f02279c4f2807300da2374440879d09624dcc45788d9118a01bc4f593890c2e17642f385a513954e265118625286625224f5c595144610642c789f693cf1b944b28975131b16544b1c6b526a51bfe039806d00e21bfc36188df11ba209c440952f05211bfe036807112c61bfc148496380e601b441288810dfa12ba49fc93f0dba1b8c4f5879d137d24fe49f806d00e2279c37386df0db225a451d8a3712c60a44177894c92c701bc0398071103e47b446a94830d8a1e6c2d4871d1446524c2d385e7142924fe0368071127e26344b186df0db2292c4b889e9a6ea07cc9c488de92c72634036807113d6258c36a81f313d20a4c9cb9374931b1b8437389ea927f2634a9586db0dce27a49ba862511b22314a19893e931b01c403681f30526207c46a93750f3a2632a95c9630db225b49ba862511b22314a19892caa4f1e544ba552586460dcaa19c1f1286526364ee86d9137d25f6a9389912a4a26344be86e72a612636a929527132254b44c5807300da54ac257887b11aa4dd44c686db2a63256c178897aaa5b549c4c8952500e601b436b86e3131a25f4a9688dd110254be38484aeaa5b549c4c8952500e601c437f86c2aa575494a938709132154a62bc852aaa4f1b544c686dd13164dd446e888100e601b436f897d09621b844ad807111be209ca9386450525549e370895b0dba262c36a898d26ea236446286250c9207b4498552580da01c4a9289910dc21b5436e895b131a262c9ba88df104e0a42a92c79d12f5548e1e794aeaa43161c2ac551f87820edaa0ec6912839547616c822684ab1a440f682552776546e461880eaa33009c00d820aa5a70304969436186c20892a8bc1d50449545631686d70cb54f969f286cca5bb1cdc1bb42f9863a0f041dc406587f2111a00ac01500c9085e0e6822d042d086e444870105921f3427884ed035e128c96e82f883a3074410d55138eb614342f88556aa23012407f550f88324fb2a86c0c90c39542e3b0862b0cfd54260638308aa0f0ef414b91c4a95b33bc20c8cce81c30384a5655058c1a13c2535c0cf02ba29aa9a3c0bf268d540e0eb8208a9d7141c2dd533f8e72101c934c637005948c61fd84a5090147360ee91cca083410411a94ea94ef062c918923894d706141f59269267d299699683e694bf1b6431c848d0d95295652a8a5f14ca07c45354a5f83d607b453b4a5594aa297c0f98a56aa030c043708308a97f173c1e594bea50b061c94254ffa9fe31d42b38ca2a9ff15942b48c7ea9fb09b415b54fb85b2088aa7cc047012152e633794b8a9ef17aca4954f589f2146aa03c5b502a546fe1d491bea4d7081432f481ba4d6206ca03444ba366112aa79c06d00e63baaa78c5170e7153be0c98539020d53b62e384c6a307460c4e754eb845e416aa74c05d0032008c9a88dd28f470a2403f44ef8f4613baa71c25b22d9535e1e28152a9a7226c41d8338a99b52643b554cb83e60ce4a62d43f0c9d48f6165923ca44708bc91154bf8dc21e1a9a9c7510ee13aae0c281b89cbf3aac2548e5ea30f1d74a6651838f3228c28aec7a711f10036436886b0cf21f340068106902320dc4088254a28718ac32d4ea19d423a4a896c74123052036164806f1019442e41983388d0f1a1c3968682a14f123c3654f878dce023c2644ead8eb2534a74fc3fd09013a3e0c5912c944b1d6c5124a0b8f2e1e7c4f14a058f3225524fac1f124b1267e0f9864e802b00540039352931320d41984987894610fa4c0c6dd0cb1256601a8063083e21843da49478c46191a497c59b125d2516447893d89d6) (q (ReplayFast.packedGroup 6 0x4072514c77b2841286e34b9478942b06a49e9410585a20412506c0c90391282636d94fc8f4700dc3d149f7847253224f4c783239526de39f94909357070c9db497d89ba500a4b6c2db2799254e36f871484c30b3413048f3859e23ca37fc5cb28850d862e286fe83bf077c1b0493f899a48c2426c1a3280d20be2ea8f868d8f1b6ca4346c38d1a4eea341c5c927e112be33785a8860f0c74a8f42f78dae472a070c1a301c1083616f91be82d3068c9a1409b85ba4602040c97d00e601b4038830701021b5436d86d712e228ec0f98293103e211c17d89b705ee026c77b8edf04ea027e024820c81370bdc04086d5060e1b5c51d897d127e01b403980710db625c40f98293104a2204258841913fa207c42382fb136e47b435d84a300de027c7d9904f013601142ec80990b4a052c50d409f85ee020436a83070dae28ec4be893f00da01cc03886db12e207cc1498825110212c420c89fd103e211c17d89b7095e47b435d806f04ea027c7d283b302d217642d28a1b23e625b4529416980e605a44fb860520ed0bde04086d5060e1b5c51d897d127e01b403980710db625c40f98293104a2204258841913fa12bc40f91ed0d7601bc36382f71d821a0c2ec85b50b4a286a341c06d00e205a477d860513ed0bde04086c70daa0c1c36b8a3b12fa24fc036807300e21b6c4b881f30526209444084b1083227f440f884705f626dc8f686bb0f0601bc04d85d90b4a286c2da8fa1238e027e022820c813701cc036893f00e225c41498825110212bc40f884705f626dc3f891ed094601bc0b489f70136292c50d86050b49026e037806d00e2249c04c8161008a181c8294081860e25f4037807300da01c404d86c301021a0c78f8ef71d8e27a404f91cd12e253cc4a9884d05f626dc1d98f0f0f1e1d743ad89ab27820d4c75d409f80da01c40398ef7127e000c04f809d05021b94151829d14763b7c782937503e20bdc46e8829105e22043db888f096212bc3228f2100ce13c472e85ff08da3c724f4c0810d0601b403986e10dba25f44f489f9840e3b7a4f4c6dd0dc22852341c08112fa0c1c04d893f09461e04037807313f21a0c4b889530fde213445682fb136e282449389e91496286c24f85a726d2100c20784ff13fa14ac2bc8a0c941301bc03681610356186c51786090c223c9a4f4c06f00da47344f480bb09c209e413d802b03ca127c0a585bb1d7e3b2c762872f145127a624e849b0056103c51a827c8d071a0c040806d00e225f4183809b13f21b741038a151dad1a0e4be8307013627e449f84a30d06007400f82790176126a341c97d060e026c4fc91cd0dba020449f84a300da1a0c05d82d709361c4c01584090d5a083450a85a91dba3b943378ed48d07473436e893f094601b413c802b03ae079424d84e1142a3b747728ed50cde16a43568682924b1e043c587910e5e0abe1d985ba802b19bc00a408192fa0c1c04d8781124a39b4060861b010228bc3cf89e0810339b43c080c10c3602fc06180ad0d860abc49f84a300e601b403886dd1412020473f90c52182400c303896513d2288a73fc0ad239a09e40eb8e7e9413000c0398071013200740228279218a413c74a90c12006282448588f49cdb1b0c77882af927e1e043bd8003013e0274039806d00e20a0437286e124e60abc1538a3b218a413c856937503e2237417b8881105220bc25884af0f6e223c322806709e2431c74a85ff08da430a492c97d060e026c361893f09461e0473680af0182127424d861b003e103c2dd892502d60262492c93f0dc22492736c93f094627e474e4a4b8f061e0451bc14b143316ec39b83bc942b39b4504c1f103d625a24fcc6c3127e01cc03686e50dc228ec9ba88dd110212c420c89fd02d22496517807300da1b843728a3b26ea237444084af0c0a2492361c93f0f0201cc036807114961b0c36e8a3703e60a4c40f882523da22042588415083227e40b489f7142a14ac2828507141128562c78797149d0bee037807126f505a63c0938c81370c1c4be893f0f0201bc039806d00e2176404d8a4b0d861b7451b81f30526207c41291ed110216942588a19082a10644fc85072a4d026e4be83070bb224fc4928a150dba0bec77c820700e601c40368ef70dba24fc2ec89250946413c04d870b277a431c01e8e95049239b204dc07100e6413c0368ef70dba24fc2ec8925094642b404d80bf1d2a0904736409b80da01c40398ef700de3ecc001809b012e02540ad8169007a400c74a8241252101863cf80609df30bec4be8307142a1b7449f85d9124a01cc03691cd1dfe02b413c801d03ae39fc38580c31e4253cc76f82311cd939fe36e807300da39fca798ef91dbd39fe36e893f094601bc03980bf013205ac73f4eff92fa24fc18385d9124a473417d8a150dba3bc479182071dfd3c8e037806d00e63b1c0d191cd29e61c2c16b8f211e4609e4334802303ca16a495184e50d053bfe03680731dbe53cc36e8ef99e0a08ac7364ef1927e128c74ec043012939fe7d58fa5105a39b64a681f3125920b64168e7f046a4172416c22b045e3a7217dc97d060e285436e893f0bb22494251878300060274037806d00e2138c24d849d0056007c20884090b6a08347788ec11f4202549de80c1017e3eb47c68e6d0482019c3dd882d07e60bea778c06f00da473413e8279015a) (ReplayFast.packedGroup 6 0x1064aca878b0e861d443ad8a8315560c3c27b87fe8757569c55d83ab155d56a6a6c8a9cab171e645488a6715132a24ac58a7a94eb569c53887990f3e29e41d58a74ab4f17241e290c6a91312c4a44864cab4b1d94ad28799273e31ac5b685c310fb106403c887cab4b1e6465355a3a9b231baacac8c72b2956866018e6d199e0c3c1be874d066220c43d384f7235e32f21d5d57b1dae170c24d92e5081e0eac2dd5581855e056cabd849b2aff00a400f80fea33b55fc69c8c29233a189c3a6830f287a170cac0559fa9b2332aacec7510b2a479aacdcc6917da2d7caccc68f1f4207cca20559797ee2da46338ca5061e1d247d080790c4e560641888390f4e1fc4ac0559591ba5232ac9c799174a2ebc5a58bb100f2106434784b129125232ac8d57b0935563e0228098ab1b166c8f3558b83e60c3c1c093a12a1d56261878381066128de2e483c5146d528620794a0ab0f085403c8ee8ab0b1ac4386558383e22b4243ec4b110fa220c44a87f30a3e56060b184f5027e16eaabfcc2906fa32aaabec5670ad633ea935c02b003e49aaabdc0bb015e557aabcc7290f0d55de0f98079052529065a98bd9177201e420c8a4126d9557e1808710a4d71044201926aa3171acc32d42afa9b20f0c1578e9d2abe3c12157c3c3055e462caaf939ea3170f0ca9694c9079e557c8c59536aaeb55b4ab9c7970f322a3a8c5d4932ade46745ff8cb1061e1d34589821506fe0d5c8c5943caae350fc19b519d8f3e34bc61186270e9a0c3c1be943d10621e9c27b919d0f1555be3cb879917ea327418787491f42189c41887a709ee0e44641556983e22c4aaacc8c9119620ec44c9559066d3be61c58ef8aabf170c86355598e42147a46ec68b0e1916de44c8520855f16dca6c82af2a8516dea6c85b70e7a55649cf85b70e7a5564aaf847b04b254dca6488dd2ade1e7c6978c230c4e0c3c1be95690d8955be6588bff0c4e1b1446c8835287a54ee1bf8b1291bb1e5c3cc8c9d17ea189c7d0949b0d8916de12c85b708f6524ca6482af11ba4e7ea9d8eff8f2e3bfa46ed537273e2374736556d956a55ae3cf8a9891bb23746518c231a560c3c1be936d2ad3526c19948dd8f3e32ac9b6841911b2237444a88810a42559e30584ac9cdb31bc3cf8cc8855f0f0c2e195591cda1ca4157539f8f321e5ca9b8c9b17ea3274632936d08320e04347939f11b155963348356aac70e2c1c68b0eaac31acca4086590cc21044100802caabf556c14b8710aabb0e34580555b8c561a9432d4adb871e2b6aaacc5c32725555e28a814f0b7555560f893baa78b34ac2b28d069ca310648e449db8ebe19fa48cc40909c2126a2dbc3c30b8e394451b84b99ca216dc1e190c70e1a555c25c82bd0d6654622dbce510b8e4e4c39e83c30e560edc3928a19029a16dc09f92e5090e0f7c1ee93c500b2017450595550ac201d4aac89190f324ab4518491993a6278c48c89db132e27044e2862502c60c3c3a484f70fe223aaaacc9790f32264aaabc3c32a5a0f840a9878b0e620ef2a96d52d0f1d555600c802304160af29e2c90d278a02f29c1c16327060beaaa9d1cb26d155260559548aaa31d6c39c554f815e1282aa6c75f0d11552e1c0838d15ed55260a980af00521282a48d3390c3150862c888429ca33944a489420aa8f47c41d35545aa8a1e6c3ca8ce6aa8b33943cb8cf2a92352441e194d90f161c948bd95439d3a3c12aa0d5410f3a1e643cf8d34aa8355043cb87951941550665b879b194552461e194910786096423d94d929261e2c39287430eb61d748bd953faa7e1e5c3cc8bf51906327c64e830f09ee189c856553faa764edc3cf8d191a5e308c27c8627061e42b29dbcc991962328c6468bff09f24edaa9ec30f23bd54ee65a879f1a655246a6c94912a6f54dca9cc7970f322eb2a9bcbd50f3e2edaa9acbdf0f322ecaa99c2d704fd54c600f820aaa5f0e2c1c08bf699671e6465954f3804a53caa8fc50f005953f63908330837706ec05e54f3816a1282a69c411094153261ee9486a9234e448bd548b921a1c42a43c75d0f2551e628f944391322322a10c79105be09fc01584a1280702e453253f18b06155a9e6c7330e5a155a9e0c43128c94ef61ba819f833e03640a953b7a2d20c3c31391dea71723ec419889306664e26390851ca6cf528c2504f1d8e9a3c729a1d34307120df457b534396220dfc5fe52918b3611ba939c02d065649162888738a3df13e49b491ef0a3548c61c4838b168d472e4538162a3031c943c34e51a30239428dfc2df291546062e383cb218f4e443c350c5a5f204f2861d37b23f64962860c62725c542b646888d90d8941de82790538f3a1e7c5e9504f975a1e6c5da4e519ca2171c9c585baa03b1abc3405003a0061e7c3ce8d30a007327c3cd8cb29fc30df4a1e4fa1870250f27c3c83b28793c8e100865e9e3f1acc21884729e3b234446c4f0f8862197a782cce70f3231d277fc799193d3bee02892449df30e045fd4ef1a9a6148276ec1b102bd3a763cf879718fd394672884871dba3a72772c1dd05ba09fa76ec0ad015609fc01381509daf1d443c74e9d9d3a1e4276ac197039139462e383c3076639b26e2ce510bfe18346e24e9d85be4ffc0d0802101793a5639e87869cff15ac2b28bc69ca3370c3038e509cdb1e1c392878e94771a34a6f4a3580be)))) (q (q (ReplayFast.packedGroup 6 0x17149c684b915361e64acf8797292653245b38c9d14962fd254dc2af0b8a29b69c695369107510419c44b98dc20abc2e2873f27250abe94886df14da2a6c15793eb0e76529c25c8c7b110656ca9f5ca6d15364faa935c6dd24d54a465368a9b055e127c20191bd2b0a4a446785585953629b4a8dc79918f55296a8d82529537536454d50c78dba56125bac4ff16e92a6e53682af218e524ca648a9b18fe31e45f783810c4e0c3cad086dd11ba5292ad0ca6d29922fbc187949318f2189c1c082af18ee1a3ca52c74918e611ec3c587910eb60f3c63884ff11d61c8c3d388af0f5e23e42d083590a661daa54dca6d055e2a6c39e86dd27e252949c9849d093e02e43c587110052104420187310cbe0a5cad095a49537431c53682af2b792a265448a9aab7b532423d878b0e621d0c3ad879919ba33ac6048cd90c4a0c3c1be84ff11d61c8c46888af107623642d3833126da04fc0f9825923762ddaad2c7992af71e7c67353b786460efa863ca4114db0abc53690c70e7a1b749f894a52726127424f80b90f16536438880290822100c398865f052e56849cf50c7a9b2431a8dfc79f1765431e53694c9237e1b7ca5293b70b9a186c30b81ab0ac6431c1e295352b4a32d45b68ca7152a3be4abd55a58f3230c45c68d3b2b4a2b02abdc1f3154553ce39883bea37f29b4a649493055e127424f80bb01721e2c01580290e621c943a1875b237e09e49db95a10c2e158ca9a94f30f323be45b68ca7195a32545fd81f30c4613e4a72c30f29c953ce6868d3f186234ec66884f70c460c3ca2653b794da4e7a8dfc49f0052007c3709393276e4e7a536c2af14da53cc36f85cd294a186cabd91beab4b07cc1be8aa2ab475234a24d449119153ce1578a6d093a127c05d80b90f1600ac014873129e609e4ad0861b2af61e0c1de81c302a556863c285cf02a60ef2acdc4192b6d558627c8cf989ee33e2a79c2af093e1e2c3928a6d003e00a43709393276f173c07f4a6d855e4edc9f894a514d94fc636e93f094db4edc36e82af29e6127c536802b00525582aa4c37b0d1651c2a9fc1f303e22b22a9ecd2b0f3e32aa9dbc2af276e5294a9e86df2af554f6250840300561b7ca7987910f160f7c1f087310e4a09e405e94a72a921c441de80c30f0a1322a52c6df0786529486353b7a992524c157847b093a127c05d878b29b200ac39887430eb654dca9f87830dc209e41de813f2b421894acd95a3276e1e7c68c8c2309f254f49b455a38f2e1e642b38c82ab37566c9db8e6d0f3e10648f78d18ab371e5c3cc8c8f2b363192ad0d59f1a561e7c9db559f8f2e1e6464d559b883247baa9fc2af093a5364a9b849f0056007c23d871129921e2c3ad87430e4a1cc4a6c80af0176524c18083c32726175c105959b057a0964a9f559b878605cc14d83bc94d321fc46d950f14d212c2948c6b72521565e1108688ab270dfc19854a58baa12e28dfd4f309424d6c00f80c125a652a4a5280910e560ef48df83b890b7231442d556f88324e72ab2c2590579220eabd888309394fc6935957b0941220e2e688830c35498e05780bb0601220e2e6957b25ca1284441935aa33b0e2c5854a738eaa1ce2492c7250e4e19fa441c01f25a521f62e68616855f0abc37086dd0dbe21f4a4994c929b224944418a7314ce2a9a441d4931482299c6778c0919722ddc6758c7f03e601e455b8837118e220c34593ba94cf1e645b08c7718f22fbc525c1f30d1e0c3c1c094de94832efc3cc8ba69107208c14a82e30e2521f615786df0dba1b843c0847b29b2249444192632b4a334469d887d1719220e15786df124a5364a6486dd110629045258a6715762a745418a9903e62daea878a89a87e2ada533c79915122a42525c6e1149624945374a4b8dc21e644928a66948353644928a1994f21e645384925924a292a441c2af0f021e441e786df29b25324a4989190dba1b8423d8883143229045b5862503e621f4ad095a296d7567c6558079233929063cc95970c4a21f4acd4a1994322e245b98b5917162dc43128419061e3f843a6837d106e20c446388db107a5234ab286be94331e64ab78b6b0a1a1d6c9f84883a9261b7c36e86e10f061e04ade95932a6e2ee45ec8a4100f2106412c84b11432220c09f87f302c256fe0d5861aab7b564c5a955bb84b24db2290d4290a4156e627b87a6ab6f55649f645b78b6e2322adac59923d556ce3cf8ce2ab631d44ac652eb829a0f842dd8fa18e5e1e3a5b5cb7116d62d545b18fa10e92189c18792eaab5f189cad542af855e171c9c355ad8ac64d4aad5c30f108a3f82ad4c8310c4e569e187874d0f4d4e1e3c8878b0e5e1c949c385baab2b0c3c1985591a87e0ce2ac5c735238956061cb93b0a713308c53a8b849537189454d4ef1810a07040bf4abd906a22549c48336954b14343b181130ab52a8e19c8ef1107210543f884c900ea0592550c6ab0ee529f61cb877294d30a1c9b643ab8d5a1c32157c2af29265324ad38a6d075656045348aa5154629f45458aa114e607cc3138ab7106e231c324868f29b22a9a55bc30f06fa0cc254dc8dd0c9129d6187837d03e60cc2536d26b2b210eae15795a72992524cac08a7507562a6c5368abd15022adc54a841903e6188c187837d274219321d5d5a72992562c1d594d915310eaea6495a72b161e7c1d586252b52) (q (ReplayFast.packedGroup 6 0x52cb2296470e6e12d49af8a45077612ec2ec85f507be05fc49781c10179476e55b8ef1a87e50d2338c1f328e912d61d791f28117166c9a986af0ea21dd4078873b294e175425a808a8867189c3a686eb016b0854338408b823a3bc439b8329065602d42ae805d089e11748de84c3011600b205ac3c5016a10cc05b83df0bf63b5a219d1db07c258c205ac32b0652579c05a8423086646b205ac0b50e6a1cdc2ea84c30116578c2268412ac6317eca6c4ef18baa0f148e083bd077258c401182df07c2590c77844b58baa0f1434196452c8e1cdc9af848b096a12ec22c8471026e05fab23c5d52c8a0f148e083bd0772008c16f83e11de159162f984870b79590e2fb84530ab1590627185faac7f527435f563d8056145ab1dc51f28865232ac9d5932c0d58e623e84acac6f07ccaca51ef88fa1064a7a91ef112e04fc46d95bb077958c68e083bd004e58c2b1ad1ed118158ce9958458ac6300ac28b940aac5f1064a7a962da886193ab15c4192b4558a673696278f323192a15c30f09f250aab12cc830f3a33fa516c0450409273e516879d139d588e663879d18c9574e01595d2ac4313dca2544b981de281c25c561f8bb25362b0ec6b511c1586e9a085fb0f2158663ac867eac2b143caa856058a1e113c20955f789c61272aedc50f0e7157368f685a2ab9747b4b01559391562254a7a558b861e07acac95567a9021962a14c4390cb947d61ee91f495a350a45b382f315a150a617882ef161112e625c95410b920f14a2253f189c6126a25cc4b92a6d4e6e36e939a897312e4ad2879713131e6464744b9ab964fc4b0089890f3e03c41e28e9d2a8239b49cf8a0b17fe13e4359942908fa0c3c09f9177115a21fc25c84152ace47ba25cc6dd097258543a68cb093135804611830f170a28c407883c52a82576ca14813f13125812a14c6b30dba57dcac58329065652029f8d4290ed21d9c3cb939f2c02572c3cc954118ca1acc9f8847d0736440aa14d39f2c02572cb0c84f90f321e5c1e2954117ea573463286dd0d660c3c3a49615082a50a2b0cc7990f2e585e0788c74ac2b562c32c813f0c42584e8ef9176a7d7044c9f555d983ae5762b08c62b0cb9276e22b89daaab71b74aad560f8e621e32b06c5d90f15582e36e866093132ce445581eb131150a6a1494f4ac1317642d0560789f2168ab02ccc92bea34648bb8d32ac0713e48bb560187ba52baafbd5f7238a196a9e3c73d0c564f1a341c5f10d0557fe1c58bee95af2b5c1c2838715b12b5e56b838f17212e565d68385172957f6177828cabf730241bf8b22abf30c3c3a48356abef1cd431891c0abeb346427c8ce6abe7147c67355dda0f654eeaee837d2a7541ee1c5838d07022bba7fecffd20f6181c83c55f187160e3458155ef87160e2459c4b93977e2e9c1c28b92abdb5734aed55d3804e145cae955ebabc60edaaf4c49d2bcf138ca6c55e5815e17eaaf1c329065600b2af0c2d12445577e3a4874717e1577657c838917fd576e611837d1945576616b8278abaf30843ce8bf498171d1c3a48c0aa7d70c8c1ee875d27d60de2aeac0bb0bf5511639e9444aba71cf419486310e7149260289248aba307ac198558b8cb2562c33055cf8a0a15ec29555cd87020e2c5fa53c18dc64f02ae5c73d0dc6529aae4d1ab040947d63ab8323078a0edc8e691f49de33bc405e55c786460f741dc55c586460f741db533f8eb24cfaae1c403093d5706157938d29b20d849cf55bd8dc24e4aac1d43f27754e269188cb486c353641b051f5872e5492544c1f32b0529b616c870e86c30abc9c6953706c229b43c5873123ea0abc0788a88a6db4e246514a89893e12742018411005202e423d815315121b848dd870d0e22096434582970cbe54f4312936d11b2231432481f12b672c4ca93c79f16712a26201840f0056549c8e04a6daa6e0d848fa82af0dbe1cfc2e8878727264fc4ad2847b299254f41ce8a890f3e2ffc8cb830f03e629b4455878b22d21d6c6464a898dbe328c5c28c2303e62a22ad2cd192b431e7c64c55998ec218dc39c54218086030c04851f5855e47d49c69536a7d747341db4adf871e2b7a8e0c3bd23820ee28fac2af23ea4e340789572959f07cc56751f586c20abc23d815b28424fac24e849f01724e3401481532b32524ca64878b0f221cc43a183cf237609649b687990f2e236464e8bf516122104187838123e956661b093eb093e00a40ad849d0172054c201840f00560abc05d82790f161cc41de95278f0a549a9f5c2af27d60abc2e886df2842189439f949329924e4c3cc8797193a2d9cacc8bf4a843056c1b082af2842127424f80b90052104420181532b421b841e1938d0f161c4439895070cbe567a9c6c5cb27195686a10849f0052056c24e80b902a600ac05d82af04f21e2c9f88731077a1e149c6959ea8430abc39f86df0ba24e4ca1055858e6a0edaa10c2af27d64fc4acf53eb8ba24e329c3c1f114db20d419b4a4b8f3e2ad21b0c3610dba0abc2e2938689731b7431586a50cb10d8615783610b8a1b7c9c34361855e0d842e28a4b271a55b415785070b8a4fac31284b9149629b423d958518de50845b85585855e141c2e2938d27d6189425c8a4b14da11ec3cf8b85199250860f9807929121054a9353eb855e1714525938d2a794a46ac893ec9537141ca104a4b855e) (ReplayFast.packedGroup 6 0x16eab42cb492d070e2465b5681846e093c744553b95ae54eab3fc62d27031b6c9c0567d8db60f2cb3d553baa762e745db838315d959ee2e78786acf313fc2d3507b8eca550256bd07b15ad4d6e3ca9170804b0064012805700ba10fc23851a189ca11da242d1a126b612148d455ffabfe1d941c08b92a98b53141984361abee0d82659c795196559de0a585beaceb04ac2385673971607cc5ed567183e607c456a506d8c2e187c2f6938ea09b413483a86bd20d959be47d876aacdb13e427b8cf6acd70f6c05e5669861e19c2b33c3dd28c51a0e2bf8682accb1d8434056638f321e545b756618d3a2c42b2ec4f909ee3202b2dc7950f3231f2b2cc3cf262d595e3ce8cb4aae3173cab856558b321dc24d5c5eb13555946637879d19a5593e5c781f317c159365db96478f3a2f82b21c9e32c631e7452856298b2e11e2b12d6430529588e43a8886ac2f1d4c2ca86af0ee157ce2ca861eabaf5074b21947e8d87488436155cd8e9e593c53a55cb98fe1e7467955b98b9e1654ad6c1c30c3d55c60e192b0aa9317b43c54b7589f22dd2a7fc4f909fe3362a72c3df0f195276a4e9176a3ff075c8ff4cd58ad23352662ccc5066151ce0f9957127d949a631a9268a7d71b7c21784c08c831d24320536d912214728edd4ff19053c16acc802c98171c842d1408b81e2022a534cc9907122cc246cc6ad2cad1b16adc88c08d07115c23744b98dbe1322256c4190b6e543a045c4ad0972567c25684b9011654f2256c6c5095a3c142568a6911b21b14605868301160f149cf87992a6e189464781f309f24fac5fa95ed0e925392782c79916cd29a646c86c518161a0c2568a6898c7499c2754a69863a1d0404583c5273e55043cc8b81191e58a4b2684f908321d9cb1d48d9895a022c78246c598161d6c3c684ad011634cc6738b8507ba328c61186c517aa07cc9b691db106e1a2c463950f2a824df466446c5895a022c699862519ce302c3418d19170a0f143a09541170258a423e84190d8a04fc9b488ab115a231453446c5863a57d469983bd04b21b1446c88952be512b63cb84ac983f1b7c1d544ad981612b49a046018f36349a256c08b2006022c6058683183e12b43cd95a50f3e0f745db8cb517fe32dc0f9830f0c0250d463188ca8c0313e434594730c024df4637847d0f62543aa39d3a118de1064a87944329e94e86345937d8dbe1c329bcc691162547d68f69606895b1e5c25651efab962302801c79f16e117de2fb878a895b0c743a0868301160f149cf95410f3e56945c084f918de47bc23e84190c02182c25685a090370b0c40d4641861e0e043d3944b0c8223e419886450ed5338e347869d1669302e04580ef19c64e7c78295370c4a5804af690030f32302c5b38c8317ea07cc27b94e4a007340427b8c232ca24db2671c0ef0116307c9cf87970f3e54dc3128c8d16e213dc0f9960117fe0c3c3a7872318c720eca9d8330983f022c74e4b818dbe529a5b5d4270a3d1ba6ae68830896b510ca87408b811612d425c8c9b0f3a56c469444b58972022c3cf879b2b6232a2045c6e90d0603bc25a808b23ea03c45b58b81193e307c6714b6b81e2318c3ce8b6b2c8a2e0a5b5c0f12006318c9bc81f32c8a1e746728b6b2bad4de6b229076a0075914b114c638c4a2d9c6328bad18ea2fd464781f308320c3ca878ef11192158c44c94f48dd312d425c873b078a318c2e986e90f0d34562c99352998b50fc9f64c6381de12d404591f518c62e0464f8ce32cb6307e6628bd1183e345420c81f3156e20dc41c88c71132267cad694f498c7400c077808b23ea1894631879d2b6259545c150038e7612d4b2c4c6396ce2eb46418c7517ea07cc63144b581160f142ea92e5200647d431295d701de41dc18793790f3a2e0c0f98ef10b0a0f142ea92e501de41dc04593790f3a2e0c0f991f52bae400c31289cf2c4a595463184b519c94de61e285d525ca022c8fa95d701de41dc18790030c4a2d9c0f98ef10b120f142ea92e501de41dc0458b6703e647d4aeb90031906318cb0b4ef18ea24d4c3ba868b06f651ca631c30f0c4a13dc3a787230ffe20ec46383312a9250d2374c6e90ea24de2256d37d0959022e078808a896b174c0a585072c8e16fc07c9630811703bc77884b501161d448fa965d0b124d4c3ba868b06f6597c3cf879b18c613e49d0841908fa58aca4686010f631ec446053a1ab1a31b2631cc6317e62eac567950f061e4e82b2ec7512cba597eac69002acbb1894b2e87510f3e1e6cac6859b16de31b4645907726a607cc2b2868b2c5d59763cf8c6317e632045d58419061e15943a79620a893106427b94492a1d3bc6045965a896b1e7c3a8879b2b1a31f2045c79f0f360f142ea92e516de31f4801875123ea2ff4077907703e60c3c0458c8b0b121dd41bd935306621a2c778408b8f360f142ea92e50f3e47d45fe9077096a325c27c90030c4a176cb2588ab0b4604fc045565b8e76596625c85c9078a1e1cad886e8acaf115c34356559842345c5e98cff2ca707cc18784ff0e9e211455b56518e9e593e1878844ac9b323c8f78c64ab5b1a2cad64acf83e22b3ab25c30f0e9e2342b24c6af11c12a860f982ed05190e563ab8395154159163aa858523cd4b9636f92e48d8318943605409a8124702b21c827119558c624595e2896b1ceca5385d5078a))) (q (ReplayFast.packedGroup 6 0x20a494557618dc61982a94c5052a513ee6038806f1f715d760ea836d05c2088200ac4dd00294dfe3a6821526fd2cee59d975d167e2d243468b42aebf2cfc57681f315a934de0f581ed17b12cee69b975f167a1a4c59d575f8d1e1a645a04d378d2e1a7434f8d36ab930104ae4575daeba34f434a8d38aebb1a4434d8d40aeb7093c034482b8ff620aabacc0cf020d5d5e8d59358aeab033c0a25753a81609daba8c4e30b6a52caba7c1a107664cd2ba6c4e329655d2e0c281b2ae9316740a95747a816473aba2c2c724553cce0c38f32ae87090403357418a6a15bab9fc3fd09aa1112b9ed2c10371279e2e589e6874b0c5c1d2573b83460542760c07100de3b02b9cc4d309ba3c5a953c185254e491a1a6cf4f069a3d22850d0a121260d4c87850a186a20d3c850486590ca1f1ab9bc041041608143728658ae6b077416e8220ae67031c16c8308ae63138420484588cbb10442df85bb0cba5cbe20193f0adfb1b5cb7e401786b65c7c0288016ae5b123c9af572b8b86179c2dd51d7a3ae481ab94c11302795c9e9418066ae4b133427652d986224b62b91c57b0ee15c86072802cad930e4c18d96c92e1d104639985bb0b7e10449f8571f86ae0d6c0c88106ae3b138c24c571b8e6e1cc42ad53c98e824f22b8cc5d109915c5e8b7852aae2b09649785713892e16e29b7c31726de0f443f5884707495c4602696baae1f0e4cb5956938be25a4a42bd1f10b452076337866921f9002e38086bd059e13340378857103a1f4c0058262ae1b15442a5940aae1705ac0a9521b809e486ab84d20d04495c1e267853525f95c16062861eae070b7405e570189aa0ff4221427b84f609dc0f286caadff180c804c18903693cee80490050a723ceab7ec62d0d9953ae2e294eaadf744d450556f98b26464ab7bd43d2deb509c9dc56f3879e508ab78c1f119895bbe3cf89ceaddb07c451d56e9886a1b94a3256d78c664e02b3bc86d0cf2041aac2c75113c553561e8925aa8a3052c1e283b8920b13740e68904a4db05049365439ab7a022aa0bc43527354fae34793ba9d1f164474753cf86221e9a518d3cf00cd273e4e793ab14621adcb4b93ab0ea228c29f3c6b729a94eae3b28a0aa72b14e44d2537f862e0f441ab529f87864dfa8c1c59b26a544d61bd9458a02f16ac3654eada70209b4ac24e8f886a2bd2617c6ad1d5930ae267929e984b176489a4c198daa1b32607c5cd2be5301e2e496769417282c8c14bfb8ba24faa5ccc6e3272928261e18a08829317240a44b578dca5b5a57ac5c527552a062e59416934f1d5c1cb9450843720a410d44c580e650e21ebc18707ad0036028800c898713143c084c2920b19bc48294b8934b4a7c33c88e90026001480b49a380de3a3a44ec04124011856b60808a8a7f115c29ec58708ed0c562e196ec86270f1c3c341ef8c2a4ac41898315173207bc77c945518610c568d78c0f0b86306427f85cf1502172c6038c250c2a269499e85970bb217bc2f690c500d602f4072851d02a622448f68b570b450c4e5fd837b03de2e641cc96ee83df172c6038c25235e303c2e18c1909fe147444d883b06660c4c18a8339112222748f687190c2a269c4d1933d0bb2168c2d0853d0a7e0ff491c87d70f4a07bc57a4c25a35e18542b1861f0b965ba461887512b1a4f9a5f3c5ef0c352d5e0a08be707be0be230ac61517f5216e90391d724b9185661796f10c2a5bc43c546158c2a5bac61887750ee247ac1bd86b118562bd4612878d0bda06ac4d283cf12da1c445fd86e116ae0bb4a0e885b07e95bc63a896eb186130be3ce8c2eaddf1e6461856ed8bce186ab75c79917f55ba66038567181d5b9e366809b0d115b9608a8376a48b5a2c92256e3821a0dda04ac0bf01295b86317842d0cb12e56af68b94abff57fc5c956df8ec61572b6ec7350e5a0dd2b6dc4f90a3d5b662ec8618adaf18c40fc865a9d2b0f2c36e85d51d295b561938158ada718c48c556d18a1e104aaedc7632bb55b3e5dc838916315576aae8ba4ad9b29a45e656cb840a5b260ea9208ad8f2eac1c68b06a7930c6c9e456c5ad7e1c42b61c25b0519440e23e9102ad830f14b3d568783520ee28c5c6dd231505260a49686a4d749ac24d56bf85ae1b32b5ec2d704ed48a605b9228a5df00e49775363804e4d8ab5dc403005944d626b9134ad730b7c13f56b7881e1262b5acb4307122f6ab59c11324124e64b58c2e104455abe29c8e8e99f353fc67c8cdcad5b19bc9a44e9981861c524fbce991cf627dc81e56ab978e4e26594838919192f7e9c48bde95bf2b7c5d495f1871a2c1256ed5f1174e0e3c56e56a983d6094ab53c1eb24b149163b19244ad4b196c39a8348ad470c7c190802cad170c94b4556a1834e04f2b49c50d2d253a66b508e98ad170c9c0164feda196446c1cf8fec95bf0e2c56f55efabde5a2a67ac51b29ea13dc67a56a1848208ac744569f9d4a434c11a909c81d303a401653f5a7ea31fa904c76324113a6684189f71d315a761629222ad370cb439c53f596460e245df424da7ea0944126823b1d0d5a6606a80d70e715a5e2cd8770ad2b1b6c3c341bb838206eab40d681210608f474c4a7d8eae29f2b49c5c90b715a46188830f17c95a3e4f189390d2e275ab46c0db0ab957beaf78ca3071a2c22b45cbd515c60e3c5d656899672085469756878a2a) (q (ReplayFast.packedGroup 6 0x1df43d093070f661ef43ea888f0c3e2f3c0848d8d0dea367c6d284d32a091e863a0873b020a0e6c1a5813501a603446818db51b424894983410585fa009c392872b01a21d0439d81052a760ddc11184178dc20eaa082c0d11a060bfc3a0873d2a3237340198105004224343d0805f027a105c70d47a189961bd407181c90bfa242470d4105817203446cb80d31b5e1d0439e95191b9a340c02f8021004e1df439482fd020a06a44b68e1f0b7636ec09e89431c2a4c1c3d087b3039a1f546f29239069649824a1c45b1c2e4e5470d47a19a06008417e802701a21d0439e95191b9a034c6d7810512da36ec6cb818b00de00cc02780cd00524c1c3d987b90faa1e844a194ef020e0fec0ae8e170a5a38646bb8459237a0a6c9454943831619e43ed87fb020e4c8c0a241059b2e1c9439583751c2608846f2822f039a0412400c67d0e19105e68180330996017c06680290036009c39e873f05fa1b8414086f5303a018c3d987b50f7a1f5491a888f09da128c21f84730d5a088c20b8da51b3a364433797e0882f105c6f48de729de12946f884e31bd5105e4008033009e1cfc11781cd03ea395c7178419082e250c3d24e57a9de52e471d8e57094a138c723581d88c21c32bdfc73b0e820e6ca9d8e1c921313c448480629a071d0439e9519004e0bf4c0e982108ca1ab4236846b044604c408d8904979f1cec39f8741179e340c2b28569177d340e5e7873b0e82607cbdf4bcf8e7a1cec5e797bf0ace34ac0f88b38979f1cf439d873f0aca15a45e74bc58262241639287290aba1cf4395873b0e820ddca9d8dcd1c2a388c70e8d971c2e37941fc85350cde24145e281f11a05609639d87411c9238746e295eeb03b60746af58218dc21c32c0ed81d05fa1b843869823021a009c392872b0d5a088c0968376b03b352cc11834b05fe033417e86f501a2034c0718d471a92062c92387df111e6074c108d62b0471cec3a0839b30456086071982101a20084392872b0e761d0427684f30996183405e8d61035204d41ba9823aa763552c10c02900361cf439f84a3087e024c6ac84ab1a89607e2b38bd4b03b1344014801b0e7a1cfc47a84ed0946024c21f8d6d095636fa9ecd40f281a0af2514c02b003e28a2921d30725023742825c2cf27b105360a682f89d4b490c0068e7b8026110a118c23120e642741178ea48463412c11e82311cf5412e81e82491d113a4e749904b04a239d2749c245048e3a4a9cac4d12729602e8dd81a1076d5a7e0df861c849b0934b40969ea20f441c7f8823d1cdd441e12482311ce13f9e06f81509d433a84883980b1fce3a84883980b1cf1606e56c953f1615441e7508243049208c47434fe7846e39d2794c6d52d7e1c3a535cfe7222e441c7c1902f14d63ca2c0cc4b30b565d32c0bc5cf2561605603c8164b02713dc2b3851cb02310d4a94563f88fa58fc2d0580f8b361d4c3b851858dce4612c06c7310e6a19fac05c23d049e092481d56a7ad4e4b1cb61580987ba4edac03c15d0369601643584449023204419a49538f0a1e0c21886b3099219849258952b00700ac014832cb0031b8c32c4f238052144c9af973b0b7110f6372843d1e45282613683c314125ffe15e97fd8186024abfdc63103f22e62bfcc5f107215fde3c0870cafeb1e5c64157f38f2e1e5461057f18f2a322abf7c79717e95fb63cf8c22afd71064a4657e985361eb2bf3c79d176d5f963cd8bd4afc75f8c5df55f189121b2a9c4d389071657c2bf1c41917715f866ce97dfa692366abeec7250f192d3e39d873f0e822d3c5dd57db88a61572becc19b0f1d5f5e38886b8afab1dec38857d386960e6a5e7cceb03e22c8a5a7ce7f17812b8e5718bcf03da2d3a5bfcbc70f322ea2544ca8916fe07ac59957d183e2298abe7c79f19195f36594879916095f2e3cc8c84af9331843cc8cbcaf8f1c7c19857c58c1a57babe1c60d1bad5f063be861eaf7f1cf439f874119be2c740f88bbcaf7b4abcb8057bb8c4648869108646a89f1df4a2780bcaf7331fc3ca8c7caf6f0b4c1628e10af6b0734bd9c2c504315ec604382be9c97158c6e28e4b1b815ebe2b787970ae1217e433885e9c97180c3068e4aaf5b12dc21f57ab8c46569abd4cd6508ba3562affc73b2a8157ee25192bc972757fcafd8b92a89f17a4a2757a78f3e34babd2cc232f471e7c5ff57a18f3a32aabcfc77b0e195e763cf8b12af370b6c3c657998622096c1d357978db65e42bcac26d04ea082205ac74d01695e4e36a870cad535474387525fa4be5aa2bc8c6330d995e3e04182beaf1b1cfc1e5932eaf1707c41bf830f28e95e26344978906d21ce2bc4c2e129555e1e20785b109415e16b4c802caf0758343d8578184d246eabbfc0430131477620c91dcaefb1b940ff9142aef71b9432d57798ba210ec2955245a48a00b2352c6a528d15dde3ad85f90f1d5dd62718854ad0f068cb4357738eb21a02bb8c215062e0d5a750d7711d423a12bb8d771046a08bc8325771a09609048464f438316060c0c78f42aedf181c0db576d809e0b0c053576b8056008c00e83c52bd55da60ea9358aecf14143b181130ab95c5e39f85c50f0d02562e99716807b00f404a47b189f2189420c864708fa1ec2bb2c04b0a5547768e484f723b95d8e27f94308da31b6c13683bb076e1cd406f884d0da14a2e3198c189053) (ReplayFast.packedGroup 6 0x295c157815b02d636bc0c180610369295e25186f51c36493471142af8efa1c9c39f87410e521bd49ae80931c2a007c70d86cd055e37c470c48f389c2041439f874111e6376a514c41909ee58ea479c7410e7654ec1a595ef002a0914270803302b623cc08f816b1452369c9388d8c945309140198a291b16060c0304a29830a0182479c7410e7657bc00a82452a76138414d803300be04f402c8111022624344048dfd1c920d2c3928dc500ce13943d992350f1a0db46f78e5511e638fa404c73b179e4e245a744e1802a00cc0f4877d0efe1cec3a082ff0dc20af427080630f661f544048d03145235dc1228d791b06295c6b48d6d0c3e5f126b4c1c31ad1295e39d874114ae296c1c58a629ad31d0439d953b069657bc2ff8d85033a04640e48d6902ce35aa6bcc2450066018c3de888f0b2e5bec6bc812f1ad935e637a88f5250a36146bc81a927ae1c3426584e308ce13b46bf84a51af5340e40480150066018c3d987d51452340a6b5d2391ad528a63a0873b07360d2c3be8135023a04b46c18d690c3e28a46b64d0382b6202427080150066018c3de888f0dc21dfc02f81050e4a1cac39d873f0e821bd46bb953b1a0610546f88d7f01fe007438686ad27b25accb9883771ae3047c2384d0382b61cfc3a08da91af5202627080150066018c3da87c10f6648d4140941511e24cdc25184a702b6340c40487410e7654ec1a586e10efe041439f80ff00961c3471d86ad27b2379c16982169a070a04478815b09c2005401980630f6a1f0499b87b30faa04143be873b0e7e1d041cd834b01fe04d408e812d0096187c6df8e351b3628a65e781850215202639e873f1c2a340c70c44e18dc21dfc00a81e9057a041417f828109c228a46c088f12fba4ffc6e0815d1b651386097812d023220242708a2982b623c46c044e18e7e1d0407f801900961382404c7250e561cec3a083752a765cd46cb8e131bca0d4caf044e18efa066c9eb81c91b02185ca0a84e3248500566e884e11b920a5c514801505fa1b8437a88091bd635c46bd92810f7a223c27684cb09a2133c6c294e927f935c637084e11b920a5c5148dd1101237ac39e87410dea013410581d51ae2362438684d308ba13b46be88890cde21ac3db928d11cd37ae39e873f094637ac912c04d087d37ae251804f0dea35ec25292811afe1ecc3de888f10ce35cc03887270d9a36246f5891909a60b3c6c28d7d09e21f241fc85dd088520266e884e11b920a5c5148741020a1df4393873f0e521b8414088090992505425384ab1c6223c40ad86cd055d202639e873f009a20226e8c4e11b920a5c514873d0e7e0a046e8804d087e128ca0a8d809ba313846c081051b92138414b8a2905023744a0a84a3244a490e71984a91c8548963be873f0e821ca4157815b11e1374614b87270dc21b32157c49b27e2127c05c82af02a216ea6e4cdd709c235bc140941509461cf439f84a7095637546e88d038806261e025843e89c3340c4c382ab05361b8437a84e1011e1c3422e8dc889c3340c4c382ab05361b8437a84e1011a011c6e4cdd11b921c9c3668ddf1232134c6ea83fb1b491386681805d130e0aac14d8dc900e20054027877d05fe0bf437086f50126128c72b8ddd08ba377c26084d3059e1384947818126c9395e37088dc9bb7010c07f4d03930e0aac6e984cf0536372400a82ff0dea377c6ed8d9f1baa1af41fe8e570946340c2764e5782ea4d726cfc0470e7a1cfc6cf4ddb85560a6c6e48ddf130e374c267801505fa1bd46e883f91b4a37546ed805b2d5a371a6edd39109c64ff26d2c4a51be21af4681c88710ea120a4c3c2ab1bad0056681873d0e7e0bf414080151bae38cc9328297009a36045148809930e505200acd03020a1cfc3a08281002a376c4048da51af5202614b8a290e7a1cfc140804d087e128c40494151ad9202639e8741009a082c0ea80230e7e0a5c08295110e7a1cfc514843f09461df43bf873b0e820a040ad817f11e235cc6b88e5711121edc4048069047a08e46c38d7708ba0e6c6c48d7d069623ca72bc6f511ea13b46c284cb034624326edc73f0e8237446b788f102b636a602580fe802b340c39e873f0556374402380151b3f100cbd640159a060aac6e88047053637240388db7009e041439e873f0e820bf437a8dd5099a03fc0b5808f1b521e8421f8183080200543e982cf1bbd00566e984cd10e2223c94995050cc6376411184670029340e17e82810dea00d46cf8d030556375c03187b70f7a22246ed8df11ba9376e1558dd70536041437086f5111e23d46ed84e31cae489425184ed09a6377a912c7270d9a127272bc59d0b6a36a40c1873f0e82018c3d987b90fc21fec02180ff02b64ba40a28dd9019e047c6c74d0385020bf46cf8035082a1df437086f50992340c6c08d6f052e28a403187bd111e23d46f58d849be31294b924deb8e4e362436684d327e213b42528d7e9a07041414080351bd6340c6eb4deb8e7e1d046d2c8f102b654426cfc0351b6e37049328d6d1a074a6c99b49438f322c3200acddd1bbe374c6e382d3047a00523d0c73d0e7e007495a41058e7a1cec3a086f52a32340c06880d3020a0e6c096813506961e846ec8d8f1b5236dc91c87df0cf2223c3dc8dd70e7a1cfc30692432bf613ca3d0c7410e7604141cd834b026a04b40688d03019a))))) (q (q (q (ReplayFast.packedGroup 6 0x369e26781850a6a369c0088ea49b4f06146d2c5351afd202e267880a9b371c046d24d998c5a197a6c9c4db2d5d3646a5d91cd077d36363c58d8b8e5a1b2a6c2c18914ed360e26982d50f9936061f697449aff00342214d7b8f6e4a026bcc6790f7201a26bbc7df10e211226b6c1a30f1d35ae29c84489ad3137429a8ea4860b0a5c1824d638b624f94bc34d03834a045a600c0c9256d2f9626683fb0905112e225810a978b0fb40dc4b4f8e024a3a53bc4d1250d295e02b80c7017925f60c486070bc5242e0c382c70f91241603882cd0f9923ce20393ca90331c1c278480989c65e1a400c6bb09351f7645d888c8f434dac92d454781e24eba2a0d59f2a7913be64d856b18ed0b4e8018b84855f151c2a0873884c3055c10bc3c33015073e0e7828705063ad20e7ceb1050a3d320d7cb6116ce15ac5b84199ad164e620c0c7630ab5049e6398c5f2ec631c2082c90b1be1018601581e1231610fa00ac01500c2049c6a5812d002a049cc11834b00c2352c392872b1aaa06bc08283771a9e01640cc890d0996359c169818109ca138c6ad8d5d0cde0ff4222886f243e085c0e88d4d052e35420c0cd5f1ac21df439d87410c2e358c2ff95ee820b018400a81271a96041437081811002073a0c0c77f0e7e1d040c093d8839f049c0d786ad08ed06be093801500c204bc6a5412780ae01843be87250e561cec3a08729026204ac08d8133256236ec6e1953b06ee0dd40e78db71012156c2ae845303522432030c015020a1cec39f87410dea01841a5839b2a76608c01f811b01fe04cc6cb815b2f7e061470d860d25d21ff444784f109a6388a030c015055e049c6a381af00c204143bf82fd0dc2098440093d9044613bc01584cb0b0e1162130c127002a0abc6a38d5f020a356c26784ef04c20182277c1850e7e1d0414d8ddb02d635446a48071019e1ea41678d66855f06bc37082ae89c30f7477242af88da1c320e7c0410221049e0d78061002a049cc11836d2fb906be0d781cf023606ac3be861f035e073c03081050e4a1cac39d873f0e820bfc17e86e1007e03fc130829b011e05ac8dd82af06ea54ecbdf8e1b1bf236bc709860d073e2f92157c1ab02d600fc088877d0c3e1c9c39287290dea0eac111802b0f421c3436684650aba13840d493f1253a0abc26584ef1c9238fc6fe8e351caa39141fc8da489df1cec3a095ef10125f0a270c1ab0efa187c39d8741304a392caf78d971c2e37e46d78e1f1c46136c03882cf2d5d09863bf86e107564f620e7c1ab09de04f20d7c061002a041439e877f0e761d04370839b06ce0d8c0988d471aae5da46a681af28c64f620d7c73f0e820a0414d8ddb1aa205ac0e782611a91044639e874103aa082a030c01500c2353c09880151a9e1c94395873b0e823794a9d811b06ed01860d580150efa1b84030805909c2608c088890d09de04a46aa92b10996014c3be873b0e821bd4af7981d1abe356c3038d632f3e138c3568467098235746b38d5900e61294169866f251e06bc63444ef802a06ac39d87411ac25f046af860d2bde04746aa44e182360182165d4ad1a710186270813309c20b2c030810505021f742774817830a14d408547dd8e4a1cac39d873f0e8204c401f837701fe54ec0ad8d771b2e385c70d81850c1a46d497a44ef8e4a1cacbdf813106ed138616580150e4a1cacc118d471ab60ddc0c281351ac214d408587df10e225f46b344bf899e5412165c06100a6005437086f5059612fc6a38d45030a01b409a8d611abe1834386868b1ace0b4c26984ef09565ea225fc46530410b2e0d580150efa1c94395873b0e821b841bb953b304635dc0998e1d2562117c70d84c91c2a18342558c0080c360841558015059601842708d4c85970aac00a87250e560ddcc1186ad08da11ac232890480c30b2c14d8061002a12fc270c46b08ca0d9225fc1ab0efa351c6a88d5f00e2134c09a8efb102e35821b2c131026a11c2165c2ab002a359c356846508da11ac5e2406185960b4c6ff401580c21d0439d839b097e0d941b1834b09c20a6c00a8105260e1ecc3ea92350fba488c169822f243a37fa3eec73f0e82364491c8dab02d6376a25fc061026a1f743a0873b00c20e6c1a584e10536041439f811d1bb6056c0b584bf1b5a364c6fe8db914ee18346fd44bf89c21d0439d80610fba00541cd811d0e7e04146ed816b06960a040e784bf1b7a36341308da6897f13843a0873b00c20e6c08e873f020a376c0b5815b069612fc6cc8db11c5629dc3068e28897f00540e784e10e821cec030873f020a376c0b5839b06960a0425f8da11b6a09861309238897f00540e784e10e821cfc0828ddb02d600cc14084bf1032362a25fc18709c21d0439d80610fba1cfc0828ddb02b60e6c1a580150efa12fc0da87f90fb2042c40bc61f179d12fe0c380150e821cec030839b069600cc2fe8bcf097e042a3eec12d00c109863eb881704c101863a0873f020a13840c08060855f365c6d78df90e4a1cac37a83e706960ddc91c929d0fba132c3c588bb1c46138c8258e18830305d46ed40618efa4ac44798dbb002a138414d8df9039e013c030822f1bca016c70d8e2309a606043d9930683030b3c0388281102a1f24131818103121af44868e1f09c63862030c8f31b760054270829b0066041417f86e100ce1ee43de87fb111e) (q (ReplayFast.packedGroup 6 0x61863b2985fa35e0f1ca9b585d8d52450a911d4af24465e5ac2dc4311b316166547856b15150d762f5835ca5070f4442b42c5858a4a0411a9282a4231e149085855b0aa196291bc763246d615eb94803f01fd18660908618b0ab27641008660aacf2d5cab34857828213e41d2c8570749614e5f1943d173d614602e8476b09f296c34f8a969fdb2cec35c8feca46f1574758ceb105c24b720ccd68b033120ae7e187011fdd0bd617a882b037106663b192370331612e253984ab09b14149d9584b899a201a605c15f0fda1fac41a91ed18160ccab6cc1ab2db1612692e8bb6b08f0f441d2584586f65042c21c7351b5d479618891e4b0830c44a3a4adb87162b6ac1fc5e510f95f0e1bd941285a31d54be1920e859b0b44166907eb07b4d7415a4cff8f2e1e5467f583b81b6340a754cea90b7d60e63cd8cd2b00f039c07a802cabc3060cc034bd1abc22f423e7c75f0f9d60de01a92c09ad7136c6b54f2389163c8a368c3c30da14dfe1c1937eaedb01c4bb658358daa1c4251ac23514693a7e26a8e9e97cb12945f252fd899e4bf2711c6e71c454e461b69390a3ff0a848ff52278dbe489ac19c6332ee55d9e2be9766ae07016cb8158318dbe47f2853c175214d065e0b38196a61f1b5c98745f78eb617da80ec6d510a93b060368ec0913b015c44e47538ea6407251ac2e314695b1636a96c4abf3173495852eb870257e22fac5f525d556661929598b05f03049ae504b8b6a412a900c04924015d660c59758b05b0894111834b05821ea2c15c5cd0c3d1f4602881910fa136e61e283cb2d7905be0d180d302de36e2c14c5b52351609e2f088b30fe94b7639792dca86f0654a1b52d78b9a1b8c96b582585c2089abe0c6230d1e159cbe0496b8be21714a89891912d55c8e31190670d1a510c92154398b9250e2a53c7552e4546fe370978c97a3529c0454bb3976646fc5e854a78dce529abb8c74d2ee1607e36e86b30e2960762e99528af835f048e4580b80d6020c065580588f24b7c23b57e1934e4be2be3c4250a554ef63ae95c706460f749de55358dce4e4a5eec62301692ecea9a8bdd0f3a2ecaa54d7c70dbe06fc3c587910e221c943ae82db07ce5f1c2e686df2b7a570491384c7008e0304a544e5188325f0472857dd8e7e4ed2be3c5cd0c355f161f194aeaa6b5674a9a57c3823a1572be0d41f112d558e283804925cd2f7e324943f2e152ba65ef956315d20e3c5d94b9baf822ed45f0838517355f06be08bfd071630cabe0c37d070232dabdfc75f0ab95eb60799720a66b17d499a85bd0b7206847d046d3817a17cc36993358f023632369c5bd0b724cd4397873329921e4c9df86d2af3f17cc3c557878c6618dc13f4f4b88624e6a759c5d10a55073e7a581cf1d655da69b19510ae8b600c9955725844e0b841db44338d2a10cab65c6b12d955c2e1888336adf7173c30f56f183e25644a1956d5ab060ce26d7c37506ee0b846d756cb8dba196ab57c2e104515ab63d794acac830d243988774ac5f11f4a4e86beac4b05041d255fb8c46490aaf6c1f12c5d578636c94a6954b17c45524d998dae3662a9ed21300925a2cb655223879e488aa8fc31711d953a6220855ca9bf133c27654d783e6230c41994c5af8e1922a61c3972821419e2b28e509d0b23841cd423184623a127a7d03d20ce0d4c7a749a5899e2692a5cc1850369260639a8327064a52044c054ad8c461d2c391548586225312a14c7592a914fce21897609ee71a3ca6f41818302521408a93f29d5305440ab81a30b71372626c8dc89d4f3aa42538ea69eb33adc7b94f4b80ea073c7a582891eb14f861709302a7b3030404b53cb8992171c25084c2a7331acca8a53958eb21e3a9c8c1a505c20f9a960d2c12dfd4cbe021817ea647066c0e480ad07cd4ade20c963aa56b035ca8f529d86fe3fca782c31b27923c1270cc9d903fe3862813c0d302a53b4681384a91da1065e069819702a5429e0608e938086024a441c1f10d3a220a5cac5150a2646223e7c5870f9d08ee5ca90a6846308c411d8e92a14f57b45ea4e8584623a4c11c822d1d093ffe36c90a684fb00ac52f827c9fe707c490f83389fe3123c9864e738d561c32738cff11ce239cc1178ffe9ce309041158e709fe33fcc73782351fe14a6e1d980e0a51f009c00d8208a51b589432452878352518a942c6db04da0f0c15e52718dbe45ea926c4192de1490e20c8646a47b18ac3549428a44709641d1521fa87e192a90ec65b0f064c82904c31b072648228f2c1f128e942c622b94c29dfb1324263840309413b8e0e3933c9ba3535c1db42839ba23c1c77182831df941563b08374a097068cb2050038346056277dc3232da93ad69f284a09d631cbc39b837492671cf44994e4baa924792722c31103e60cda714c5052ef1388e2e383129c3f0a2c963833086271d041894e198dca197a709c72d0e5e289a32ed5150cb937fe2b38e509bfb123c9884dfb878a1cfc9974df989a206543e44deb81a65c2a6e8cdd121620a1c8324dd185120a1482a4dc987f64f826e2c4c30dce46f42e384c89b87011cb5d4dc18e561e1a6dfc5690ad631c26dec03500cd36e62d68152820b00d40824db585ae0c22182c2d7060936ceb9a92150579201611781cd0066019c0fa88050f7536c6483923c9b5f48341114dad87fa60126d5c2c90f99) (ReplayFast.packedGroup 6 0x11a422f81d52e6a485411092172a2e046c8b982c1026251bc3e7834f1f163e0c7be8f6f18a23d7c7ad84d30e0201540c3807123190d3e38983e9229644fc870911521fa1c041f6834f17f90fa63898f4520160fa41f6853522c244348ab834f0e022ff2805d0e71b4e43b27a2d1171b4e446a1f4c3ed2fe23232084c12b08d2117c8119033023604c47a2900f0a6a042490a92172a2e45cc80590150f9e0fa41a78bf0821311a4095903308be408c08d8f450a6a04c4807902f099e010408881d500ae0424a7d82232d62402c91b901520721c4c1f4924082130d2c3318761089221b433c8109019a504e4799481270f0d041055055a81a046c82a537983aa010402b83c3060e57ac10580290c5e1b94ab346198b861434a2987550bca18642ad53558c3e067430b52db8a4a468a952d6750c3d4a36a888da90cbd49fe98f8470a4f70e5c3ab946c897b12f49ae5211817212628b8c1c701953e4653287909e8f45c469a8d0f0aca33ca79ec6db0c7609ac3664f339b4e3f0a6bccd79020d3cbe797818b030a06447c84f2f9e5e060c0c68f3c9e5f3ccc7974f39a4223d1c0c18f38a423062c0c28f9c9ba337441df51f58136083c1b951b3a5fa465e9aa9336a26301bc93f51258a665d62828c1a107623f9a770d0511dc20a1482f45e38c4607c42f150b78c7218ecc03504f8d6e5e4a81fd27b0ed53e2634795a29dbb1cfc96d435186a240fa670d131216e1af48924c519f1218347c14c4b80ae00fcbc2481da222207484e4c158bce524a369c4950da52d3e2698b4e980b13749a44b2ba3665d6257ec30321a12a7e03882c30f992a4e74f92a52e012a1637286b330aa2d5ca404a5d85da07b494645b7883216dc9214a4b898e53e426049f589fe0504b174609aeea17ea168c3cb153218241e582d115761acc99842d1879606b455589f5157e0b4455384f7078e29e41e18a8706222a64a56883b09ae298a4fac3cb13ea2b0c420c78307550b461e582d1108227d456181ad0f0a1dfc3c1858b0dfe187c397873702561c3423886ad242258ca4fac3cb0f3a2a62420c3cb153218241e383cb14f22a645318389082a0f0c5438783086a2aec38681f10d165212325c1190c3d18263ce8ac28c070f8ca3145e38d22192a26bc38913e90b461e5956c835b0f2c8d7941b0c0606b452591af28365fe40d68603209e0f1c1e182d118aa57bc68c83ef828249744188839108e1fc492d83ef240d0b463cf8602835b180c3cf97f9235e0f2c1e18edd0c06413c14081ad1a26312c595838924ba20c441e937f298630520d6c78505a206b4628984515fa135cb0e8c4e89af188cb78964518a506b60d68a9f156213e418894c314fe1d3452e937f107e20cc4768ab70c42188c0f48aaf2d9661a20d6c141035a3384a618c0529aa212c58e884126fd06b60a0852d09f2611442d925d035a20c441c91ed0fe222649b485a302c6147c26b84a9007201fc2f188b30f7d180e8278edd283646bc1e186031876328c64e86092c3a326a304c623150a2c22301d7f9209e3b741e18603192630e43048c91160e188c542c1f10d222f7a304c6032ff2506c64c88e10d62619a301d41b0c12180c63f878530221824a0d8cab0c12506c76e8cb126f23b74a0d8cb10c460a048cb904f2ad22f7a304c79b0f0a180c1688c7d0f0a0f0c76e82d1209e30d463c8b03062223842c486b123ea31da301d04f1dba506c1e583c707860a043cd86030c122a4c54c8a85152e0c4447085890d62296c54891f58c4607c47784609a3f2224444d91ed0fe61824a5391968c13050490386092c0d180e3cd904f07960f0c2b193870eaa504c3b8837b23ea180c35b8c40a3eb1adc54b46038282216c92e860323ea20c29c3c519209e506c1e583c70502465c54c8141270e496c1e795cf0ec6508cb0388ab116220d43f9984902be0dec0d59856ab9f506c1409197209e0f2c54c8141078e4e1c92d83cf0eb6508cb0388ab106a54ecc2454a7a9861624be1985320a7509c8fc504fa35e0f1cafa904f078e57d48d7905285a3529c2c485052b9e117416858618282611ac2fcbab14e205045cf55f5ac8a617aa0cd84728324dfa77ec7850f063bf276ed1af078e592476e9536a70f212c42788950fe222bc8fc815f0c06581a76ed41b2c920a0476e919730c25fe464c8141062246bcaa086a528c632ac1e7925b16264e1c4254edda35e506cb2483c3284a6184bfc91af2836592476e879f139e34640a091fb30c6308a8fdcfe123f6611a76ed1af2c920f1c76e879f2bdd3b768d7941b2ff25924c30875f07863b74a12c79f18a93b7692e8831107247b442387f11dba0504ad24edda4b63b741e78d192bea5092c36c79d18a5619e3cd8c96b0c71e143bf85052b32618ac30c3cb235e506cc309867156a238435598698f3a2acac33c3cb235e506c3cf986195322a3c47086ab0f362a5aa0dc7972835615e2c3811330ae009c28880d50f9e5acaa0dd8690f325fe48d78c8f0f0a604463a84f930ce0f2c547814130c21d94aa0895318ca61b492e8831107247b43f8889926d2506c0b1586da35e1d941e395eeb0d346bcacf91af0f0661a43b283ab2a8161a63c191af30c2619cc348799193a188c5ef986b83e22c22c34c7650d161c34aa05867a35e0f0c3cb98658f3230eac31c5050afa5d9cc0384010a55))) (q (ReplayFast.packedGroup 6 0x374677d8dd102b10d3e0808f2f1d6e3b9426790ff1fba0d3c8124ee580a21ea43e680cf0fb23f7440b8f9c9d6f01c40378fba9b5b04c408096dd08261d746254d778696040408881d50cc619ec3548677041603bc1a087391d723e3c78c8f391aee454c89c8da72051366e6d690ee9aef01cc02887d30f5221c4067973f1fb913863658eb685b33e04a0682d90d5a5422032cf8108ca04c4099812b101a002c02081d500ae3dc433d86a90d5a19dc105806509c25ccc1a0811103aa35dc90b878c9aef134c077866306961ce475c8f8f1aee366c224973f101614d48914d9b9dca3f4c7e683fb1b353e3e8bc8f8b204d366e2698f331f623f4c6cd8fcc9dcb134c037818b249113860ea80411f021aa410592b30cee203408080572e6a0a8c7ba8eb90d9613826bbc86d10d619e4444923924ae3cca032c1d500823e047b886a904160d0407780e525660a0433b86ad0cf6198c232806b026604ac40681010016044402b8065060a5cd415191ff18960d2c7ba8eb90d960fdc9ff8ee507b65c0c2658879088a21b433c92391fc6205c7cb4879a05e447a130cfcf1d924d2c7ef40658cc60754bcb80651f1609840a9406580ca35dc0c588789aef3f8c7da8fd51f9e14d426e8739089220244348d771fbd21e6028806f019e3e3c85c911f0e72202489984d91b9221e43e94f8f89ba0b7429a912721921ce41fc8809088a45344348d7790ea372216ecd77020d019689e915522523f9416e853500ca033cb3b4f418eae3d021cfd0db21ca42bc8038fc121ae434429a839f07d630da799cfbd1e663e3a7c0c131101a040400581d52072545cb588f80a17b32ac3ce8d3ca0ab1e5c6945039808207540058f7b01ca015c934802d08a258623eec2210fba1bca817c05121b63c5c8999021059213640c2934a8de7134c16487010de53dc6a8b81d51ee1086e269821aa0470f0c1db5015919a19ca807cb1919a61a6c665500d85da0bcc5c7500b899a129c275926700fd4016038806d00e63bda7f6c3f91eed3f6eaed92449b5b36b48064d9380de364a7ebcfd70a6a3d1c29990df227a1c048a44fd780a23f5c29c91551fd6457c7ed90ea9faf44ec7eb914721ba3f6e0378b4e95e32bc47ed8c8d070e2c127edc38507062ca27c2c79516212bc65788c13071e2fc279bc5352365203608d880d0016075479b95172d6204c47c0d6dd2e6e1d747ae4f379e6e518a7bcc15b268d3dde02a84dd249d3cde0ea800b101a3dec0208057242e3cdc22897209eeb1d847ae4f71ad6252ba406c80d2a2e1d740ea880d2d621e327aec31b07260dd27a0c3970d6a0dd418d820a9e7f13fc6394f358052213275ec15b109920367dc8f8103aa0104354820b0cf604ac10f92b30cee1abc356846d08ca002c088880d2a813ae675d97ac9d6f3b9415d480d87260c6c1ba80ef00d64cf40d4873902d2542414085fd01de198c02b97ad017a0fdc75d84cb30564d1c75b8eb91e823e147ae8f791eea3cd475e80550072203275ccf3f09d6222443584451ee23ae49a68f769f73485ca314f8b8e72144e28a85129f074ad43e745138a2600b27c0d75d28c52bce7c08c2915e60e3c5fb4f819f022cfc1c18caa9f030e1c1c28b0a9eff15ac5904f7d986632dc1e88c5c94b329647be8a7b070e2a627bec383071e2a0a52cca5914c60e1452d4f7b8082082c31597369eb31e645804ebb881e4f2275bceb71eb23aec2558f7e9e7f1f0c3e3886b111e11142758f7b0c1a3cfa7a1c6f91e8d0b7608081851e86064c7cd400b83aa015c235800b05ba545c53e94fb0e262ceca4080410ca604443ae96989edf29e4531838915313daeb428be09eb75b3c63741098212491a781d0dd200a3ef4781860d2bc13d162b3856b16493cde3b081d52a1619fc10586352f590b76235845f0082044402b9173301a4cfc16e81d50082039410542dd88be11ac16e4f19899e134c26691389b5b369c8714c5189ba35dc0854a6b96922b541788b1287d332a4b308cb685bb194cb0c422189a61c0427841098a6a35da005c1d5008204ac11082dd0202002c19380d3021204c407280e301ae082cb588431268e29aa084c00b01a60334014810905ba0614110834b08d2117c0ea804100ae491c3ec87f907d245147ed860d25d257840ad8f190f5a02fc74988f70862082a1f4c0cd030a034c193804103aa133c06b940f1f7260b2005c05703aa0104088800b28250d3e067860d07e24a9a005c221008229f4098805703aa5c4408482dd030a0404028834b025611a422f87310ec20dbc82a940f044602dc1608713290200b4959820b08460a049bc80ef268e4ebc5358ec1069e002c7a284cf1b4e3fb41eb400ba29642f489b800b1fb50d3e80590e085bb0884084846908be0b7408d834f030e0f3c020811103aa015c7c18f7d18a23d7c267940d0262198c3b096dd1ed65a641f5971103723e046d687f8869f010408881d500ae046c7b796b106de0da447980d781ae03949e3820a85bb0884084845f008204440ea805705ba046c7c18f7d1ede133c02a87e72d620dbc1b48f6b07e223cc06980d71e6e4f1c037818325663e2c14082c9247d0b7608d845f1efa04c47c1810907da0b1c0c3822108d2010408881d500ae015426782dd069e1d84a02434f879e5b74b4c941285bb0b7408d8f5b18a201c491542218212) (q (ReplayFast.packedGroup 6 0x265c8c389ae8faf1d4435796968f530904748467b80ae1adc2ca98508cef0f0493844e18db6370495044d9919620ec722444b8a0e45d2222c739076a5d4a1f5c7950f2e2cda1ebc79b18b90e7ea07952486df1ad42c7877086d31a448b1434f8e5a1cbc2c78a26860b1cfcb4c852524010b6631881d50cb50b3e1f2977684c3129c472416d95122b8a084c8272d8501961ee878c8017010408881d500ae002c4068101026601ac0988f8108ca019416080a1014a50144f586630cf61aa4356867706964acc10580ef06823dd4130836902120aac150934711ee128c1fb8ebb02da0b3c29a844a859f0b6487182cf21550b6616182c9217d05b6052816d05b2437416190ba82db21b44358679111248e441584ec8213015c02081d5022204c47c0846500ca0b04a0289eb0cf619dc354820b01de0d0440681011eea0da4099806b0d5a098495982810696198c05280a10256002c0b683050212451c8978f2d232e0b62084c34f019e48e408487d722423c6c3e09336869f3f747e88f371d950c1605280a1059e0b241a7836f060a14d462843059f7a0c147d8436f819e48e408487d70fb21f043fc8f03060a3bd499b90b4869f0d3c91c87df0fb221c43fc82d91e060c1485d43699f1e5e221a7cfc3060a3eda16cc80b2e7e448a130c34b0cc60294050811103aa5e247c7834f059e0b2416c830521b643941308fc0869f3fa48ac826122810b668648fb521720986067810882db0194160940513d607540208f810d52082c02b8eb880cb05b40ea96b11f021ab4b9982d903aa01047c0816d2d621aa410580ef01ee4acc33b86ad026251bc331921706960da41b7812b00ca176499e8465101a0404a9081930266002c08880572f12312c7c788f707ee09849a384a31fae042c3eb87df10ea21c46b5839f22663b9488f8dc921710986331834b032640141308d771eee0e7a130cc250d524acc140866303260144772826110f2033c29c82dc85b307540208f8102da5ac4354820b068e4acc33b86ad242e0da41b782e100ca1764232806b0222015c8ff83050546312c27084e72cd505b67c0880d02020754020816d281e5cd43548f75041505b67c080650bb205b433d879282db3e04232880d020201942ec9521032604c4099812b00160754020805729f6545c111834b1e8202dc0b693b705b213441a7839f89a2064c0288ecd1fba3ccc7c98fb10e0201c453b42d983260b641cf84df07d643ec81090b907ae444a1f5c4df03260d3e29c801080cb3e042328131026604ac40681010016010408881d500ae0194251834f088a53eca8b940f04465ac405b8f410f520faa0b6cd6902da05ac077820504161b9415d43eb9b5a0d2c0288da507d613746bf8ecd220a43248728fe3245e056c6b443eb869644f487d90b921b6444c1f583d709b244cc6e88fd5259e214c91c43d780e20144766922f07ae3f540ad839d275d35fe26e853500233a940088d7e9b4b40ac80c902109ba0fe46d24dad830a064480847a98262040475880b702561ea40c281911e5e36b48098dd181a616d46e847a989a604c40958101246e3ac405d80b70696014402080571d9a36b43d4815b01de03c4071820504161b1c37283cb150a127415d816b1e661c0475b83151e8d3ade7cc8fc9245e3eda3d4c4d306963b3408080510082015c9a38d691d823ccc3e487a90e02221406684f10bfa3adc2fd875d15ea3d74a884eb79f363fac25f8fd89ad3034c6e893af005a2bd4183957e888b3e0409880410222075402b867b0d5219dc959820b01ca03bc1a08739088a3e3c7c59735242e408c0ab444580ca128c1a780410222002c406812b02663e0423286630cf619dc0ea86a9041603bc1a093471ad2134c75b81851d9211141a58fb8888b01447668ec70fa61ea44388013088a3f4c2538ec49d8f01b40398ec69d9b01bc9244ec983aa01047c086a904160d0433b867b0222312a75bceb71d9e312e39c840f18953ade25384a51d9935a62518d69203240b439c8d9b1da135a60c28d691e2e5ce47938f250a6a0b7439c80cf02d23b226b4c18500da3adc8938d69223d3ade03684a309523fb489e91330e72366e2d884e32d6d0d3e03284a31f021194099812b101a002c020811103aa0d3c33d86a90cee082c0778341268e366c8ad9159228240c48958f2b0e7214d40c283f9095235fc8a884cb0b625ada6cdcd9b1d6e369c89784ab1e593ade89084ab1e35366e80f84ab1da50d3e03284a31f02119409881330256203408080510016010408881d529f6545ca0782232d620d2c05b8eb1246e3d0416c8d9b069e44748879035228e433489784cf00e212ac9168f791e590b6688c9159228240c488483eb0a6a205c9c48c8d0fb22ea43fc80f71df501967c08465026204cc095880d0202002c0ea804100ae019475b834b05b23b9411196b11d6248dc7a0911922b24504818910907d614d440b8c8d18c21f6442187f91df736fc7554ee583aa1aa41059159228240c48958eb90a6a06141fc915109aa35fa75bcf81242e545c33d878c85b3019416c8f8108ca04c4099812b101a0404028800b008204440ea8057069635dca0782232d6202dc7588d9b069e44748879035228e43340c884cf00e21ea41eb922d019a033c1ce815b02a23fba1a7c34b026236b41a780d31ba216d481b8da72291) (ReplayFast.packedGroup 6 0x4e9a4dec72d0f1926e627b95a2912311f420c84f913721a2c9a9856329ea22448f6961f0b4126e6b0f87b0935f009cb1e49ad8e5e366c3c549a98abe5e224cbc74b0c464b8a270c3c309c1264e4c983b32e59264e36c848f0d9d263e1e294ce92f307cc51d45bd8b8e123c6fe974f0b7925ce00c85132e2600b24aac72d2709254639c894f8032453a4a5c5c72595250682586ca925318e4b8e48ff8be2156a429c019146e29141348512905b1b7c8cd481d86c65cd23ebc4291d6519ee1d981548cdb03246da45e5843a59921a8cea71cb50d367a78351069a3d422f1c3f90839151e36f8edc8a7b13dca8f452f8456353a1ffd3a901150d7636d86cc86a720b4821908704823a32059c6232c4102c603c829481531a44a6e405d8d22251a02dc73d0dae1e1a02cc22f1ea9015e91a87b32555009626784428047167424c40219186523200cc5e5016200841cb835d140a0064058802107260e5c1ae805d00ae11c420a802311fe264c51e85e3230e232c4dc883b09ad008e02c80b100420e5c3364019816200841cb835d00321acc4294019816200841cb835d140a008c0f4801880470d7429780b30152016c02b93f31d420c2401296ee803302c401083970a5e23fc4ff8059148e0e4c4c9837b0032008c10283ff0e6618841a98a0f0e9613dc8c392d913710ffe372802111fe02c41c983970a5e0dec02e80570cb2105429e8993141e0ffc44d883b24b2461c4dc43ff93fe017402b91c90ac611da02cc0b1004230bc1cb892880430d743cc80210a8e016433d86b30a5e27fa02cc0210a8e016450389fe80b300841ff80b10b2214bc35486b5148e0e6c5128058804300842a380b10032008c105839911fe03dc4ff452f80ba015c40e4021804214bc2a380b301520c243eb805d00b6015c7508941103b1644a3547d78a5e00842a380b106ba1ad41cd80f712e500862978547016202cc054805b00ae0c24010868b1d4225044a8894b01ee1a341cd87d7129d00861ae87990162151c4aa802100ae164402e881d082a11c240ec9550a5e02c42a38021103a0d743ce8a38903b14bc05880f707361f5c1ff835d0f3a25e2010c021003220744ff497992a2263c5218623253924be1878ef080b302c41cc892f00b2283a4b9c79d13f514be1ae85470a5e19ec9f7452f81ee14ba4aac35d2ae25bba49cc6af26a524be058835d0732294417989548a8f151c1ae892f0a8e0d74c0b96ee925f070cb77492986ba214e47f96308a8f0d743cc85470a3202c40108019103a590a02cc0b30152017402d805912aa0c2410a8f55210a14d4845481d873203fa2a3c8ff0cf6151c058835d13da14bc3a0834324e25bba2f2c5e506b919ee05883990a5d19b647f8a46804b165c012454786ba151c2f2c5972ddd151e2518519004b017402b84770d660092297c0b100ba015c1cd859b0a8d0ffe1ae83ff0f3226b21ffc3ff0b2e017402b852f0a8f1adc23b452f86ba1e744d443ffadde0d72058c35d0f3202c21a9c05d00b2161cb6f40b1816251641ae835310a624ba1a9c99307122552058c35d0f321794a2c835d00ba016c02c805713fe164409e80f701e206ac4c991990bfa20745078547135a0c3c3a78fe1106202c41e783531ec639a47ab8f670a5e15d43d3889f0cda0ffc43388e71ec902c61ae9459135a3f8441b88c70bca27fc2e5873f016602c402e80570cf60f9c3ce8a51254a56f423b8415086a25cc345899f1479151e078892901ee264c058805b00b24b748c3854713725cac92e91d71439207602b80590b2204f40788a8123311796a2c835d00ba016447f881d0b2e24e427c84f7143a283c2f295209273017402b879d14a230bc2388477148e105434586b30a3e28f444b8623283d0d4e33d805d00b642841a98535213119ee02c867b1ec214d4879492f935a0e0c4aa48ff8f320d7240ed45914152036497906a8cf7017402d805921423db2119c2331cf10d7633d89e306ba516233dc67b0f2a277a33dc67b185e275a33dc80d06ba017402d8939103a19ec47f8979071a257e835903d125f19bc83a48ff86ba46c4429835d016602c402d8059132e0f9c1c38f4e8cf7207433d86b313a624e41ae80b30162539c0f691b112be0f1c990834907ce583a43cc6e10625207600c80230cf61acc10486e12982082c9a881e9101a0c4c40e89bd24e24eaa40ec67b0d66274c345880d2776232444c881d1382172c9d5481d8cf61acc4e984a3101a14643cb8dff004a273c2bf89c48cf7198c40687652d1e0d7440e8997101a19ec49c838d12f2214e3ae94c690571064be0481d901a0d7402d8a1b127119ee02e805b10390d761ae89df105619ec4f1958523cd19ee9d5882b06f60d744ef8c2f13ae015c33d985113c61acc49c89d310a625e41cd94e7230e3dcc18889ae90a70dec1ae89df185e275c02b882b30a21acc4e986230cf6278c3a2868b00ba11c420a8647118e23fc3b591af138a159c07b89c0905720ac2cb89ce90570d744ef8797101b278cac2958c86bb24e41ae879513c50d76415892f0b2a20341ae89c4901b20ac497859512c6274cb0b89d701661bd405483090e96214c2f389c909fe20341cc8978901b188ca1988c10f4e569c188880c90a724bc2ca896300b6015c00c80230732082ca7390631d0608d4824482b8bb21e54a6c89e2901b)))) (q (q (ReplayFast.packedGroup 6 0x43745ab875d0dca42bc85050dd8eba43742f38ee2a1bf42ec7a290bb21ae52bc4a1868b009a18ac32c907b28521e041f18f38a1bb4d8c90982050a2e46aa86bd0bb21ae3d1286dd5491e71435e4a1868b228643463c090bb0eca43367ed9540a19342ec83d50bf886a582a85bd0bb216e3d163cc86979e8a1a7c34b8caea177250c85cc68b28d140e636e8f4b086218bc81c50b792861a2c22b950a9eff10ecc004e13a37a11ba16cc00b086a1cf4345859105b2384cae4811b25b92cd606991c4963f42dc7bf8693163e2cd27bfcf7f166d42de34f86971a5a15ac6764f459e8a2c42781c6e51e053d163498b0c85b31a2c372820105b2196258dcf45163542d61c9921ca15f250c39e9698a15b0f24b3d50ab879a5f72850c68b1d22276432c50858f2e57ba661c697198529b65368222a0db10d481a50638b0e5f6a363c6c70445415609a8fd085b31a2c16c9049821a27626dfcdbf1906159c63a5039a796498c3894f1f9e3e0114b9884c2a06f4fc4ae050358d165b8432c86311e090b6639a872d06ee0dd416c96b09c5315f47145031815e02e40e44f2f8eba0f94797403da8fa00f423c502f8d165e4a816c09901953f362c88fcd15e903a621280e89fc7170c3c34fc18d1640b24a1cfe31f823f8c347869d128540b6370890d0e293f0681686971f8140b63cc8b0a95cb46745724b1f8ad62c7a815cca50d2e2c2a814c02b003e0822812d4eb09c63aa213dc27b0d9d3aa628385c51d52034c2df5021959e2b827f1cfe30d161c343c08fdb203f1d942a087990f2e1a745844cdf882a47220ddc1bb017a2434c054cd599aa337a58dcb1b0ad22c7280ec3e30179404e34580bd25321c4a7e9c0fd1fa540460798208a00f1744214d0050a5610a478250058a123c127f7c2b71f020aea7f5c5cf1c8a187a7f4c1a901793f962e58fda9fc71d947efcfc30d323f763cc83e89fb750a43018f3882af034c0ab4fd98f32322a7ebc7971a593f563cc8bb48dd31ba492e4fd381d600b27e8c13108f13ce62cb93551e713f3e2e1861e9f9b10947824fc9864e5b8a7e1c7950f3232a27e0c79919493ef62cb8c4a9f731e5482a4f9d878e0c6c1c988f791ee0d22756c3c31d593e6e0f495649f3320f49754f9789f22dac92e45778aee61327c9c4970d953e3e1e5808f0baa05fa7c5c6df22590c4e2e683129ecb0c5c12d8f649f07176c8f04f81808a082a1bcc323034e068c6c883789e57164c79549e38daa278c3c64f7989fe02a24a0c6d526821e343c887310e5a25041dc4f758bb613fc8f04f7184b642b27b6c1411e8313fc7a04f67861e3dca7b2c47d09fe0504aa385a687ff46fc1ff4f55a6aa3d521ffc73f0ba60ffa7b1d02723893d56a728e4a8c13524c9438608947b17b451e4f5193fe49c27a7d4950b4d3d06a4e942e87ff0f141ff49e393c624a2374c1410dd11b0646088d50d813ce68f180bc874b17641d24f378b96141cb9585e729213c360a091769e131e440cd8a64895312a472fce5f094e12947844e5fa1ee12ac7854e5da356082a1a8c3511cbe12942558e5c89533c3488084a921f13cce2f787909e5f17bc3c74f2d8ba61634ad64c4b8b9e312a04bc0c3012d2976311881380f229721b4c1ed283a0bb4465881306d13cae1cc9192860b0ea4494401980320c12793c0191f15144e00c85129e4b00647ed4eb980323ae278dc0191f053c6600c90b69e2f00649004f058032601a542c0191509066600c81989e070064ab34efb803254f24c0c01913012e5600c8b949c33006470c4ef580324ad2772c01924d1060600c81809da700647824e4b8032392a6e1c0191b8523ce00c88f29da30064b884ecf8032513a4ecc01913b13b3600c9272812b006404a4ec9803257aa0ddc01903753ade00c96ba81d300640744eb180325a8a753c0192d153a9600c95e29d230064a404e8d80324a8a741c01927f939a600c93d692db00644b6490d8032243272dc01926c9391600c938e91ef006447b4dfd8032462205ec019017900b600c802c9ba300648b74dad84da36b26e4c3cf268137069c0826d0e6a1cb498691bb20961e2a46bc8d7119d19de3a086769b6b06ac0b24dad92521e2a6d2c3dd262d35fe00c875b0bee17ac98b858329ca0f8405e81c70c3935de3a891a69ad70e64a2a4d698c725852189c6e7062531464a793809493179c5244c4b803241b2617c6912c55309644c98128da7006436f848f0da62b8c99a948a95c71b7c2478ff11ffe09ec3968a1a9513025c53bc0c30e211b4e00c80bb015e02e43694a518f221e2c397872d0eba16ec9df8c18948f179c9c289550f221cbc3ae8c19277e5caa361c6230e961b0a522d56f2cdd290e9719846947b006436f85ef291528e60a0941889af135ca1f941c9393272442583a6946f1cc439a831f0f1a473c60c4a278c4e511a512c0150e21287613f8a1b85be1e32507d18514170054502c6df0e2127ee24280c1149627ec04849ff8b9a1b7c43e861f090a03049698a4b13f7007c8d44109821250d24f6d41d03da0bb4084c109119527ae00c95492915278e16f827b135a5d1a4efc30113af030c0bf4929a61a24a460c49d38032524ca3181a90eb21b54319901d25165dd42af93d72dce0bfc38849cfa4660aea4e4c3170e9223424e2c6d50c664074bba855f093200acacb49c188fa) (q (ReplayFast.packedGroup 6 0x51d40f88b030c822c12548c7652a762a42633c3c324652a4690e915f0f2a1d2418592670b9616346da8a9119522da4917861f23ae20e40d5842f0fe2059403c8c669b6b172c2c6862524d2493c46488cb085e1fc441d943d14e22d2c5d2861f00f236d2933c7950b96163439f874924ce49a45d78a911952187c9c695bd0356179c61e885b192149a6312948d082a493a933c5cb0e7e232446587f1107650f45388bb50c3e4e34ade81ab0bce617c0af524f8b96163429584f523ae2ed418788452879475e2e5858d0a56142430f92a5271a04ac98f86ad2c51457e8eb915ea4935504923c6dd248b1acc386515fa2be1d2418587650f2e320c07b8dbf242e550a920c3c1187548fe23886ad2e61457e3b2915f070254da8afc7652a820c2c8af923d0e9236fc3b588fb0eca54dc419943ca47b505c07a80e713b1457e8af830b247e48f45d68569175148fe64d8569190948f63cb978b161148ce1948269077a085c813515f8e920c2c8af522fa87a2eba916c76b0ace5fc290ed57123ae03c46df879718ea320c1858749242f1dac90ac8fb1126604a902d81318c1475e1c391969e430c2c5b38c8323ae4c042e985c518ca2a3c647807908fa46ec35994170bee00f4a698f20a4032ea45b196691909479e35993f2938310644e040eb886a03aa8e4d1c91611475ec088c82a3930c2c5d6978b193546ee3b287952196322a8d9c1f12b291c6e198871b0ed5469e5179371124d467615e9533057d466663e8a4518d9465e3cb8b08a31b46a4ae05189aa3a1c428c3c215212945e690b9735060d45be2e18878a2cb2d9c0f68b0896bf45940f68b61148a2d7a8b2cb03148a2c028afc76b11f620cc8af5163a86a4586a9f981b03da2d2a8afc7970eca54dcacf8b0903e256228adc7990f2a2ff28accc5f08fa31ca8abc4f92a3d438e61a825b16c142b63b2954290131e6464446198e8242b207ec6ff26c220249c640eb81d603f470c437987b60de22c0c5810c3125f6268897c80c30754030440f89c6103a85fc73121c51d7e35990be8c6f1aa43af45e58c6e179233dc1a10cf50d3e35a834e880b101496d4f238b8e3c8a215c62f08553b1e0378ec6a2ab0dacc1d4a31809e28c2441c38d11053b4e3a08ed2969f0b245a751538e7e558a6b1c1892639018600e8060881f103c6b14a098db628228a8c4cf25fd453e0c4976ea29b0c6cb8749818d6626027eac7951fa9452e1858bb303de1d2418792050ed5452637097dc8d0b104c3978684a28f46bcaa050259d52126c05c93af204945168bd9540a1c71cdc871972aa283101c4c350cb950255027eec4ff2a3d3f4e18f8fd28573432c88682b921513cfe1f08cf787be02f234bcf3f18e11486642981318ed0c2e3ca830a88170f7ca31430ba28246bc2cb830b0a42070cb7d430b81ee1e64606876507d21d043cc8c0d0d161a5c3158fdd0eb2305467b87390816468a155c2ab0615102e2059172a28732a43478cae9a0704f489e8d0299ef1a2c67b4fdd840648f27a2d16516220e1c5fe4cf7b01a114475845218f2a14846068fd499d35a3439c45218f2a30348a085210eca1a2c7ee85cb0b1610d423c8c278256187a341c47d265114867a287950ece33a416c8c0d2a964504613868b0f3231f4c27830f2782148420a94650d061b9467b4ce985b230343cc8bfc984f1e543b38c0d184e0c3c16c954b22821a2c674869d168a2c842908625082a19043418b2699d30c3c674943d0a4220e420a88990d06604c68246418ace13dc3204f45981a3d1267bd43d10721fc444c981323f22de465d8cf7302a179c2e195be978315ac2b38bc0984f0b64613869d15ed45063b28c0d2a8144fe957973ea27b034409e4be9861e2fa289dc5ef2719449e2829126a2570c7489551399ba244de2c897c71e0944ce2fc8390a25f17bc896c1bf267944ae4868297042d44a60728a8491ef0c7447b51278af24d0485cc75b017a4c6c2fc855a981b42e46064127824e31ea891c627224311f47b8511f8b5a1e4288ec5f10f15446e22684e699ab55f466a511987c25dda80fc5c70be9303680f879920551d163a28c0ca22f1cd418f8321222b3a449cd511389f250c2815d02b0d1e1a745864ef99df22eca7b1d1b1063a3d8a786c4f91e19443e3cc8dbe834b06a40d28558a03f1a9480f510989be50da80fd01f0d161c343c094632852441679c90fd85b61c4a87dc71d0c9929fe3cb8a7ea1f31e64bf750f38b222bd2877cb5503e62fda858cb6103e631da3afc75f216143ae03c8eda9c2710bc5fd93ad1c253dc618b8f70981b1d1c3a48c0ca1cf1e5c55850e58dce3b72871c5e720a21e3a86bc7971935434639e86e322f541563cc8b10a06b096c418884728c24bc2612d25d184a20e21c2d52f172e0e145d7502d9dca1a024a1c0b72ba90b6681680f721ae40b44a1868b086a164481a905505b211e281ad02d128610d48689034a1c35f143ae85cb1e5e163472550dfa3521e2a499c3cb126543763a3874521931e6464350bb8f321e5c5b350b7a63e1e2a85ac799188110ae2159800a15f0f94944502da17640b47a250a181863a4a816d0bb2142250c345977d060643243018f2f285202f48578203278203bc03581c7205942be345862b2169428685d8f450d16250c39e90b721ae52bc86f90c90c560f8c1f29429017a) (ReplayFast.packedGroup 6 0x95677f80b58f3202d211dc1ad0dbe1d6c2fb911929ca2434bd880bc816b02d42c180b504760f5442288810ca246bc12a80f7215a1e5cab98b6718761a9418b825b193a189c4a989fb2889194605a858307aa09544408845016a08ec18e83c10dc61d04a22875b0bee44642e394e5017a479c8e2917502a6554401486530ca23a649e54255816a46bc4408845016a0f5407b825521ae5fe43b286250f2e55ccaa18b671876323c18b825b139127ee2e38c8f139313e40a089c884ab1d94aa083d51102211405a823b0dbe0c741e080f70e820c2c3ad85f722321e1c2e39367204e3d8c8e29409077a13d48e6837b0dea42b43cb959f16ce2c2464791652c76106c12a847f8756327212ac21520860954822847f1211220607783d4908b02d48d787652a8202d411d86e715210f5605a83d50b0746bc83d43d5847621141ea884504761b7c05a830b11022d7c2c185cd305660fc4fd887c9103211411d80b5061622045af4845847602d40d688450e7a49c43b288452a7602d411d8b011c521a943b290ad0f2e54dc6478c9d287a13e4ad44b01908a02d40d6823b0b8e5112422c0b5235e2e4c3a48765177a2c043cb95432a6e567c647830f287a189427c8844977b5fe405a4b93816a08ec0d685469103160c323423b816a46bc11d43c98e7a59ea11dc799061602d41e4823b1726158c3b28bbd30b206bc3cb8c7518ca01e4aa0888109de1a9436e86b316125aa464e803d173708547774881afd610644648881096211f45cd4bbd81ee02d41e4823b06161e5c2b1852d1e422d7a5c9c79901de2e4a5cdd7f9191d2e4e11d808b06160f2405a80f10f2e30ec6328c750eca06bc3a4954116be17dc93586a52d263274647862709f2448211dc23b172602d407b87652a8240e443c4a918bee44cc536c90d0e2108ee3cc83c906161d94548823b0f2e550437083ab2392327454286b307362c240138a6d28ed2a461e48769016a141439f876515221e5c6328c9b1b6a323caa0847d0eb61a942fb839b16123274b84849d230d2a4631f8a90972703bc3cc83c9016a03c411d830b0eca1e5caa08c650bee47245de86b3191e1274742910284771d9411d856b17250f263cc80b50e920c2c3b28b9b079237245e087972a821a9464e8b09070e1dac47c883d26825fe41e785d72ee24904a224bc181ee37221e4cc8117361d241858765011603c45e083c9232e0e1c3b588fb0f2e5504aa18c3b0d4a511464e85c90c4e455c6474bc1816a03c46408b9b0e920c2c3b287972a8254dcaa1823b0d4a17dc3b58c9d24d623e431395a72d262f02640cb9b016a1d940d68c811b9203acaa0944520735fe42eb4dc9973602d43a4830b0eca1e5caa0953704762c24352876b193a23e410a883d1b924baa6dac6e5035a5c5a640c0ef016a03c40d68b9b0e920c2c3b287972a8254dcaa1823b0d4a51143b58c9d0b9223e431395a7178313e46474bbd8dca06b439e94ce97772434bc780bc97372a443a4830b0eca1e5cacf8c6501ee550c522838716112d7e3b287972b3e54dc5b3823b2cd12c063b2879704752a463cb91c8816b1e6405a4a8db05648ec4164a8b8b9a57e430b923b0256179c6da84c28c8f070cc1545698dc6165c9e0843125ae466cb9887ad08e10f563598f4b23ce18c4516903886b32f045dd85691779040e1ea810306b10c1e51e887c816b0c1c05a83871f0902d63a48307016a03dc1858795152102d6183874906161d9405a879517362ed463e922d240650f2320c759081742fc39c40b5860e02d48af921d15ae102a290d7fb200a5de2205c5cb0e9210d487986ff09ea1cbc3ca8bb5152e325c927878b0c4e17642f68caf0dd23ce42058c40860f491c05ac307016a1d945794307816a1e547a280b5070e1904290915f243a1d94183864715e21da418584f72c56568c20a8b5f1601191e32080b5070e2c0a183c7690e820c2c1e386e122de1a5c581962b22f62c0205ac6410e920c2c05a8c8518ee049e2b39216816b19043a4830b0f2a2a4490e915f0a42190409387410e920c2c1838647119e23ec3b585630ace2a345b18b05016a438c63040b583da50d4465882711922204312841900f212c4149847d0d7a320405a8c15190d191e31288c30c8e50d4921841515162d7e8b1937c951731842b38b5e860f1d041858a8b16c245fc47d876b0ac62c0c0f694351192232c3f88827060e01e462f90e390fa179c7a8430796c22a2c149825921c60c1c1e0831d07c20ef409f902702c206ac7e7517f96c2230ca1a81ed1605049e3ca87490616049c548cc7d191648549164127878e1d043a4830b0dc245bc34b8127152223ec3b5856722f60d5695b8c60824f45bc34b86e1078e18943a0874906162a2c6388c7322f645648bf883f119e23ec3b58b03075631e410a86730a6214d409391e106aa22b461a83cf11b656ec183517f8e922a4618588c3286a07a45485163a44e1b7c2cb919b0f5a48fa858d73108e136d68de84709523165c1e388a911261894185916f0d2e23b41868349025a60ac99e85d9024e4adc9024697acba1a5a320c0f70a431d94a9d8a910c8248bc41c88990a411906185915f15221d246da92010c822e9c2b3876b22fe458a320c625061e51d432090b09b6b1e543a4830b1b6a2ea45d38bb50ace29145d29267947a52a26dac625061e))) (q (ReplayFast.packedGroup 6 0x5e5ca49946304ce465a951c31d07820be481396870f2148beabd8c7ea15f1d7485750c19956315c69c8ceb185248bc69d95610e9a0c5c8605241a48232aa545cd1f1a0e2a2c2ed8d2aa53b455c32f5299957e342c691926d1a5d4a2e621879d18b9265e6a08d0f18ba33cc69e8c33251213dc4cb5289958631747be8c332c4a349a939d1ed22cd2a2e6559241151549aeab0851ea28b1b9c8a24a1b94364572877c63b21dd46868d09804a4d3170c933c5e72559493e62c8abf1a16348c6168ccf1eca2e2a921cc59157e348cc308c2c994f329c66946c3862e1b0a920cc5707a230a2916d22d0f3a1e7c694522fa45e30a291fcccb1a76315c55d8c291a3e2e247b28d06a45f34ec62b94e3171148b664d879b1951489e6858cef0aca34ba74ccccb18ae2aec6148d2b1a3e2e2403c8e98a43b48043ce91d6932f0c5c4cb512396e22ffc6588c6f18861a5c64c8cb50e9a448a90bce6d0832550a90ac64d27da188c69f52118c4613dca265205ad5e1e32901c72d183148065b88a9917fe31bc6468c4319323d9465a51e38f3a32c28ebcd4319a630cc6878b8f1586349c7b28c5ca39f1bac4fa51cdaf4e32c28e4d0a70c3d465e2f783e6a30f083c3c64f218c463c828bfd1cf0f1935b636686cf0c7212620aac155034235b28bed1cf05be0f9c0159210a2cb2e3c8b1c79d16e1457e3ce8c6e8927124c3654a099412010c942515d8f1a4c0c3c55157880e53c28a5c7310d9642fcba6878aa2875c743654f898eca1e5c3cc9543273e15047c48c9ca2431d943cb87992a861504641812722335f0464e4f93929e3e4c01651038b561e2a87fc6d513c61c4439696bd183133b6b8e849928061e42666cccd1a1237fc67650ef929e00b4a5086caa16342c426050e38f2a1e6463e8567191542d63cc879522b631b464b8c7d195e0c5c27c90ad88325eea845c79521693e867e793850e5e4ce4b954ca58eb2524c9f0878c8d27450c34c8693194931067e187991f421e546204fa18e8a1e545fe8c97195e450c645831709fe188c8ae94cc94931d6cbfc89e393c61e2a2dec5e712aa29242de8fa0a1031b648bd50478db23b724edc63313b541168e0903b9e6e409a81cc3bd1e26409a7c5c6df1ec710bcb8c4f37816e09e47894f21883251e49214f13876e06841de4ef98b2e1e148f14a95ad424312539d32b235a58ca33fc50f14e518d66788a95188d104e31a84130cfd09f631c827d09191a1631a86849de713dcbdd4eefad0e5a7a74cc14126dd3a5ebff82b69d031b643654e618b86555a725c6d923352ef62f98bbc9b931e6c6808c55184634ac68c8d2f062e3722714c45908e1372627f86c29b6b215c68c4a8b951633aa698c4f9256d12362469310995b15e4212844f08e91a363468cd0994f1064679445588aa18cc9f2468d99e234fc3468d3a8ac35cc4237455b8ab611842b04c89a65615722abc5570ac108e611c8e808aaf047c2ab4c8196022d1a635cc230f3630ca334d7352df9104e39784128ccf199c334866b21fd199e8498667213d3196a818be3929e1b323d4c7a929c23a0411a90608f53422c3d49046850f2f041178e61050e3a5a5e0d0471dda0a1c8404bbd892217025c9c4c30bad2e4602491ab0e723c5c317820896db1e543cb8d3096bf3bcc78886bd1e252d5614b95d8961f2e3c3cd8b848497092c122823920752c0658c847d16612a5612d8b7695172aec62b8c2910ae347a513d3b909ee1d3c18b8a2694f7350c3cd8d328d1b1a344fdc6230b6d23fe2f5932c8c3728f430d484391fe31da07ec42f01fa210c8be8a8a93931734797875d2f8a392a47fc567190919463ae938481fb10bc07e4583890a21f2093cc65083231d205ac0b5024e5baa1eac1e90525049e05a915b248e049a12ad23b0c3d049e12a80b506160f542c18741024e1e648ad876917ee2fbc8d78bf109ee58ac2cb957117da173443e927110f2179c4ff412787aa095405a830b0f322fbc8d795df024e2fc22c1c7652a760f5412a80b50616160c3cc915b17ee2e445f791af24ce577c5f88b550ace535cb3745838f322fb45fb8bef235e577c4228bf087ab03dc56b8255016a0c2c3cc8bf717220f54877959128690f562c68f2d0f3229ec5c8915b0b961cfcade91af1e6e2f8c5f8858317e5095687c80b5816a09549238cb284ab1e6412a80b50e920c2c3b28ca707aa1d0447f939f196646bc7c59271191203dc63d8567139223ec32849c9a73a10548b1933091ff0f5405a874906161d94635939f235e27ec64443d5816a09545b6874906161d9477c8bb3061e58dc0f994d7273e32cc41b8f7311f6231c656876b133e53dc20a8c890ace475c63d425591fe0f1c3a083d50dce45ec12a48ff816a0f543cc8797193e499c65943d58f320f52440c135023a14343ad88fe87ab02d4440825507aa03ac63d89c9235e32224e4c7490616159cc098899120219464e4876a87ab095444080b517660f5477c8a9519661a946568b0f042a194463d943d1062452c41e856725d65964644465195021942440c255235e2202548c71d0a3d220612a80b518d6329c3a4830b191222044fdc0f718f6159c52289c9870e2c3a440c0b519120f5454a874906163be45d98cb30ca231ec422c56714891946644873f0b1a172cade8c3f1e6e32542c1c4ff10b65b6437443d5aae2) (q (ReplayFast.packedGroup 6 0x2ad40a0933e946f509462149899a3e2cfc62b87af957634e46148141283232aa19fc097067e1d0436d83c7276a1ebc87c48f98f322fd23d7c6c30f2e0e1c3a288f930ca0c5c4c48799193a2a3c6418623042a13fc39191e10f5e14cc1ad48f9870e1a743b588fb11f2212441e9865146e296464e8c830c463f7252cd84726fe05045584a37991e4dfc68946c38f2e1e64584433f812e03ac3a086db078e4ed42a0433d867a304c3a58c2c867b1d343a78d0a84fb34343a78c3082131a44bc14097867a025c084827d016a0cfc3618f231fa64c72361c109067e3db4aa0433f82121d0404b86c3067e49c2361c097217e09f419e80b50d8603dc975427d812e0c7c39881090e6a3a04247917f04fa12249f242838b9a436a084c33d02120a0c05a80f726390a0e5568109867a025c85f8283016a48fc9008f6525fe2914176931103da042452e4283812e42fc19e831f0e6228dc8bf83030d722cec52c86c325fe0d04bbf828294b30cf404b8a3716761ae4181831f0e6245fc1a0977f0506598a19ec09714b2310419e90d12491310637187351e1d296604b8a59222e5502556c097146e550252cca590682025a52cc09714b242fc6204a598e6a1b5c8a58d98945334045148cc8943733c469f89fb19a10d0e6868d330aca33c2178c3eb070e5fca04bc097155a03dc52c82f11e8a31941a18ae319c64ce21a1c0f714b20d0c04b8aad05e23d1463295271436338a632ccab16264de463f4a1baa4e4d84a938a1b092e261c36a80f318ca0b4c2a0921703da41a27a2c0b515c64482513c0b519462ffc6588c8d188631fc5138cb49e5307ec88a4f01886a3662556c09705e24cd452cd24705e1291605a8c31196a4a0c56046c58c5a3d2a178d541012f2914362874101e603dc17883472a2e40a4a81820903b629649388c19016a127c8608f6524024bfc1768aad012e421c4f6924e94b30bc4a8b80f70d8a0d0c35c859714b217347804a5982ae5dfc7a286c314b24bfa178c0e501ee03cc36283430e820d243c282f10b2e4ac4956812b0bda46843458f291ea23ce44a796c49e5345f405a90c124023d949a592fe85e30d0c1a4878501ee1b142cb935525f20bc2780d5f90256468430b42f196761ae41818f450d86265c97f82f1217a434c7af906521da2bc429981ed1ee11b162b486c5148a310605a92010f3a491c8eb4b5da5b62a9a362c6c5148b165c7d046c58c5a3ca41a186c52a2e055cbbf8a45150e29645ae8b7094b32a1c1818c4114b24a2c74c8c6f17fe32c495a8c989d331e741c18c3298832a5c6378a9917fe561c6584a9785da1e747808cd300f22b0a543d2d9169129161a186c50b2e545c07b977f152d1b1636b862d06923664a8a878508ce109c8a1861686874874891834506860dec3a08135026203cc07b80e50d8a550436f87870b8e3db2362cc412a82291474c82d32a82291462086c514365cc424b898708e1297662c8a87188a297462152159a562aec0d88caa8d8b550c2a08ce30d893a663a080b50daa286c59993a9129e1b347c985ab04e21e445329229221e1ea2620ce991881448e90e9122859707b41659214a6074e94a1742cba83a0b2a891c37b025a04d409880f301ee03947e7939b305645f405a912321823d9497f8aad267a421c8d0868b260545f636a8a1b129e1b34b98917d0f225d34238539b81ee310662089970f3a1b0a90ec345243a550407280f313b2462a90ed2470686434409681351f9e0d1490e938f9f9e18b436b8d99084e450c30e4ce3816a338c16953798d8a2dc29b2cb2316922c6459c8b43167e5c8c594536187065fb29a6c56518454d2e5569303210d3d167a28c409ecb3d9456a4f458f2a3d1298ed54305a6150499c8ce30d8b2ffc6588c8d18860c5c3a686230d8a5072671c79f18aa4c746994b33844a5cd40f08c18948b291458dcb1b16722ca42b28b22948b56cc3a2879716662c5458e8ce31489286e36a930d0d961cb450d511593b2445299fcc231a5e506462a5339816a56ca794d6fd26721acc7945339a7f25b4c13b4cbd8aca32f299acf6d1d313e0e3118f82a63b34bc4f68d2a9edb1b7c3889263245217ec3c882db14c93a663a0931d016a480474c879f1ed94c7636a89e30e5a3064365917d0f22138cb8e85fb005602dc13b531b8b2e3d42988c691249d4c0e31281ed05da04244098c44937b173438892632bf23ce499389bd2d7d421e8438c5a9ecb2cc45a38a6316522be457f8f651631421e8438c30a5574aac9cc5283a10e316a7b8cb311646298c57c928315fd2ab65568a9d15562a1c55f8a83158253fc23e874b1ee1421e6928a391a7d025e62c8beb189a311462d821508fa01e484380971dd54bfe5ae8ad48d8732646558b1316e22ffc6588c8d188632dc27f81ed0d854bae3ce89969883438c62052e38e6626b43654b5d96b22e2c5ae8a6f14722df296ec56515553b9e177821500f23b9a96dccdd181233bc5918a39188d3bb62cb8a978f2a598c3cc915b21c62c4454b8c6d195e01e410a8eeca5b31e74589521d816a4872632d28f18c94b4e561879b15694b3ec1c8cc89ee3189c7b852b5842a050403c8ebe9edb2e146808c551a3234cc55a8f6d19914aae3168c192d8a4fe2953cce7083233220a6c3e102994a966198d0f1a8633cc944831709ee1d3c31292e2a32f) (ReplayFast.packedGroup 6 0x518c0d4831387ce1b8417e871081d7550402e8c1501d601740aa83130c86235c4cb8641074a26a2320c0eb132e01740aa83130c86235c3ac89c1074b19041d249c198b6311c6268c452f06315a4d4caff18ba1a6c62b464193524a921d2c05d02aa235c4cb90bc81d701740aa899701d61d0432090bd0eb24a2c4e08d2718662b0c6878f7d0f16050427f83a493830554189874100ba190432189a98f3a26a45ff46418a0e255432049a9862e457c54c8c8d196a32643a78625028213fcb094997aa820174228815491af1aa4bbe464386260f1c3ac87410c661b6ca4988551fc6518c6cd89a888a3465c05a415580ba0554a31949303520f9c16d833d8d5a1c4a0aad54100ba1d649c28303061a02d43ac918702aa114419e8b8f18ba2b0c6a18cb71a4e096c0a082ed1f590cf605a9163016a114418182ef0f3a2a646218cb5067a326222ac6ad0d0103f62c580fc88a30c0c56a8b4715fe298c5358b31067b096c0a08fac861b524c2f78759270a518c3198ca507ce1a2416f845108a902ce58c8b31167e2d1c4e08b22812f520c46b843280bb03dc0598097061a017419e80b52f490cf604b80b301ee0c3402e80b526720cf47118a590f3e289a19ec0b522520cfc32183d1248231fc6378ca31962323419e8cb48a7b13dc2b2962a867f31646248c5b18ae31546238c45067b13dc2b28c2e80bb02d419e831322de2d7467c8321148a44a44c4805d185a2fac5418c03183a1a440a091ef2fd50176312833d067e017418b853d11a232c4425924280bb10643128c591892313410a869100ba58ac3d888c10a62405229ec3170c4e547c468883f11564dfc64c8f0d15310cfe6228a9d199e31bc51c8cbe864302d45a38b4315f22bfc5318b131662189c18b814114850c36aa080f70166025c1899269016a0cf467c830d148a14f4313832118262fac5418c331806473c60e43218c4e4a2c18b833f11a21a54190453da3c6350219fc2150c4e4aa446886eb0643212c944430d816a2a1a178cd13186502ce04b83c70e821b6c19f82f11fc602cc43c86d3061a0c841e7853d146e5e94321c33d062e1504321922f14fe2aa420c92270c460174460883d2ee21a444cb9220955332f46644a7f867a0c5c3218a7f15171a448e64a7f867a0c5c321922f1cda485cab7883f239a0c5c31197712896265e27b8af08f5f1e7c63f464396862ca45918b1b24222c6229ec09701661b6c178833f0da60c343a083c71fc644821b2c79716390c863c687910e5a405a186c1ff273102ce3a08097078e1b6c1788fe3067e0c3459d8321067a0d9405984b30a7a18065548c088a7b1d041e386db1fc6388c18b8f472a8a1e6c9678d2f1a02106477944b3a78a33aa059c36506420cf43a08097078e1b6c1788fe3067e0c346358741078e1b6c7f18e23062e55141f584b31a82343c65380b289671e6c9678d2f242234021f5cd2b0f3634f21b2c741012e0f1c36d82f11fc60f5c190c33f012e0bc43a083c70db63f8c9ad809705e21d041e386db1fc65fcc04b82f10e820f1c36d8fe307d60c843a28097067e0bc43a083c70db63f8c1868b3b06ca388c3b588fb11261e547dc956f199a32ec311853c86cb1d041e386db1fc65512190c741012e0f1c36d82f11fc62ab2186c6db078e07fc4cb8d9908720c8474b42f1867e025c18683650f5e2cec17883d7151612cc3218b1b0c024b7455a460189662aa47a3833d19f229fc46786010f3634bc6808623042a4784298867295534d34609464387ae12cc67c92d318d60cf418b86431a5e188c3d3936c8c87190c3cd8d0e8c870cf430081410bb64784ac986230c8637246a046018c02346253fc33d11524a64311951f182630749368c2289670cf467c8cef19ce2a9c6048cd91f0633721ebc3d718a90bc61b2833f061a4d6c04b833f061a0d943d78b3b15623ee417884b287d70e1c1f544b38e8a1dac47d95450966439c3118aa92a3e29fa554c4f909ee2aa2259c7450ed623ec45487952cda12cca8f8c21183649b460844b38c463f5a1b2c30d067e025c36d83c710f2175c620871105fa45743968c190d960a5cb9884b306ca0d22558c30d155b1e543cb8c52932f07fcc2d47af83fe18b46cc835d064309ac0728e90861b2ac41908741012e0f1c840833f061a265c59d87ae932f025c6208aac8f5f2d743d7833d19f2265c6718d138f3a2ffa671c31722be1064910862323c52d765ae8c7e861b2ac419e833f19f20c843a08097078e420462c8aff18ae311c62286230d221064910928b061a2ab2632cb21164e20ac5a04ab186421d0404b83c721020cfc5588c6518822cec6898fc298cb2ab46718ab10e82025c1e39081067e344c6324aad955a025a689c7452169338e1908097155a2cea632c321012e2ab47e14ab1812e2ac48458c418e6a1cc48ae826718312ac604b908b155b1d041e390810db61c4417e915d0e5a306436582972e6233b41a4840306c90c8604b862d06ba09ac0ff8d99155a0c847484aad83fe1d041e39081069204d4096938e8f5f347c3d78b3e94bb1e7c6214a5994b2315219fc0970db60f1cb8b809701d61d0436d83c7276a0cfc4c48a3714b25e8c52c833d062e56945568a5d15322aac55f84ff2d5a4dfa52ec33d14b256943cf8cb114ba3232556cb431652298c52ec6231ee929666518d191672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x485c2118a29203640621d3c0b50f5e286c31285b7074d1906818812b0c811c2e34580b50ac604bc099846101963cfc2f986770d1b286c31286c10b6f16dc7364677a42a32ac6838b8905da3cea22acb1b168e2c6459f8b2328922ca2226c05d063a0f043a080f301ca09bc226875929263b9439c8169077a5cd422a444d80ba0c741e0844d2e6a5c92226c2cb016a0a5c02e8097236204d40968fcf2b6604c4226910715164852226c2cb016a0a5c02e80f7012e46c409a812d1f9e56cc098844d24c6601414b82cb016a017407b91b1026a04b409880971f9e56cc226926304de5dfc18e83c10e821c2c3c382f907be190401591c104f216b433b834309661b0451485652f9d19de3d782d3050e3ff2320c9871c5111363d48e71068612cc211d5430c1e28a217cd11f05f10b2e14b809700ba0c741e0874105964a8436d814f129628240fe84228597025c02e83c10e82252c22686d50596550219fc30316761ae44e0936485970a5c22686d50606017404b82cb2b1e45e42f3949316761ae451b805d089a025c2f382970daa524c35c80f7059645e41818641067e093409581331f9d19063a2829716760dec513433f8f2a0cfa226c29705964a3c024842380ba5e545f142cb812e01748d88135025a3f3c16586d52a810b2e07980e5012e2f8c02e80f301ca09d47c9429780ba0c7404b829704060f040ff82cb238a053c794954105960a5c0ff805d012e0f0418e91c5029e37f45ca85e70b8616e42488423076e0f7c2e18f388847470c3c842cb812e0a5c10181fb0dae03947c9429781e603944ec918b04dd03ae80680eb196d09be02e91b1012e04d40968fcf2a8103ae8068640812f03bc02e809701d60f0418e903914b209bc91982cb052e2812165d1b1026a04c407280f3005a281414d84231b8a11c2137c09700ba0f040758547063a40e43468a59016a33e433b86df059600ac13781d72362113409a8131140a498c18080c327961054c02868b150f550c9cf963b0a8129fe07280f300591a36075868d012d03ae226805d0782025c3a0914501d61ae402e831d078240e4b9a80970606296405a82cb03ae46c40988ea1150d296602e827501ca03cc52f802c8d8302d41d38ce68d1b1b7c92240eb80ba025c1e080ea893f1b04a1a4097812e113602e831d078240e4b9a87590e8203dc07280f31dca1ce48d183eba6561a22165c31d0782411204bc05d063a0f043a0849f01e640e407b80e5246609b4016809710f21b842eb82cb07d640e413285971dde409c1dc84e71dc64cf405e812b089a11c2273c6e10f1227aa1f5d5c3228210042cb8eef204e0ee43c48711267a139c4b642cb81ee21e42eb831d078207fc8d88135025a290c777861d016717b4486409781ee127c02e831d078240e413680b519f248cc07980e5005a099452c8b3b01660b2c04b8a7f07d61a34b1d879d194d1a361a1868d1a8529fe35c92a307c229fc2cb846f08f2113403580bc94ff03dc18e8741228210042cb878908ee04ac99e4a59884e3862521c6e10e21253e13692031b5902ce59d8b4701662d243758b42842f085c0a9449f80ba0c741e08741148640e407b977f2e6a253c2eb8787288a4ea452c9045016a46c401581350262127c4c38a5d14fe498c385980494ff33e42eb93a9288a1ea475084b306861a2caa192b71cd9253e07b805d063a0f0481c8a43129e411401581d723625b4c09a812d0262261c93f933c94bb2c8c56a8a631632320459f807908323c424a7c05d063a0f0481c80f301ca290c3a086d504ea253cc1a802d0d9648a49318e8d2942409c1dc87891dc5296618e83c10e824ea451c91c503ae40ea522c59708e1290e02e831d07820c0c81c977f2e6a29145438a5d14860d1452c4a4380ba0c741e09039148a2a1cb9a83032362290c0988ea094bb2a646378cb1196e2ffc7738b7094b31e7474c8a97171d290e02e86b901ee0c741e09039148a2a1cb9a8303236204d40968a43208a574caa092a30f121872165ccdd059632e2521c0f301ca09d4521802c948b0c741e090392e6a5dfc07b8eed2a81290e07280f3129e46c40988ea10d721b5c213865e812f02d46588097196d28de4e08a3694730c741e09038946f0c0c56a8a63163229ac03c8f06944f1e543cc8fc321c6466250ed4e521b527064e08a9918de32c45ff8b7100f22e6a4e0c79d171e30cc6a082ed042a423204bccb517fe025c4dccc6f196a11f464c49a9a3564cca4cbd39f242e33824c4c6ad2a81215e62a8c470aca31223d7cce71a5634cc68092a713710b2e6048cf319de190c67842aba6060b2a022c04505551c8e3708bba867f2cf46328b1682130cfc6228c59188e313462b8c5b0eb6042202ec0ef00b903ae868954080bb01743ad911d01d50e9e05a87ae81d703ac4cb80b52926176402e91af28c603dc1e7954313520e9c51b97a510ae56821d3cc231b6a3152190c781075503ae075805d235e265c05a8a5901ee2d741908a45248e2624ab58a5d2f46189418b95a50f3e13e4658874d042a1a4439188d12552214445583a6864302d45a18af916621d3427c8320935302d4ab6499781d601743ad86d522ba4d0446bc2db0e211af6a058a1c8c8711f404b43a782820e9c35e93688c830bbc5b843a58f3e2cda0aac79520a903aeaa091af00bb01740aa80eb2926) (q (ReplayFast.packedGroup 6 0x11c2104c71127f62f8a030c0972f8a0c6c1c990af0eba0824bcf823900c21a2c05e81fd80d66012030c74100c2025c3ae81fd063640a414389a909ea08e410483932f8a19448a9979f2c6642bc05e806b074e11c2143c09703f60824030875d2f8a19449fc874108460d1c1a84239812e0e44030c0970eba1d0418d82092f3e58ccbe28393215e018411c9497050e01ac2384287812e0c6c1c990af03f65f143ae82092f3e08e4a4b80f703fa1d040309633044616e43458415241a13d407980e526421e0c3c282b9270a2a1a11cc09707261d7418d874104120184bcf963306ee046c23880970eba0c6c1c9837702361d040fd820901e6039499087830f0a0ae48fa8061215e4ebc9c281fd01ee5e7c20a8407130e601453f868b297a16fc25b871105c608e458d910f244e12cc42b8343128e550c54388cb09ee209c5bd81ed2d8508e61b995b305a62f04143823920e10dce3cb959f2a861e6488c8c82857343bc52886cb0b621ce2030c0970eba07ec104831b07264c843c293850f0603dc3a0979f2c6607f4be2811f02660ddc6d7940f044613d43998c1900c20ae425c847328425f5a15cc09703f60e4c99084672661018603084730d1644842a09217150d08260fe81fb012e1d7418d874105724a3c814837307d603dc28b873923563db410443eb8572025c1c8c75d06360e4cbe29405023e0dda1b9d029251e025c18d875d0e82165c4e489e31352438428b42b9812e07ecbe2831b07261d7499082b90f061e141bb811925620e443c542038d8656ca0fec09703f607f43ae83932f8a50141018fc91e5107f60fd80972f8a07f404b80e501ee03cc36e83930eba0c6c3a08373255647d44ec81e71e4d0dce04b875d06361d0432041fdada6088a0fdd147012e0dcc23a81fb03fa002caa080970726194ca3185972926184c9c8813c83fb11d420981f7012e1d7418d81fb03fa03943a08ee507d629fa209c097063611d40fd875d0e8219dc10e865501ee039407992b309223ae42db91a32656104a32ac4750cee002c04b81fb043e0c0c18d8393215e1d04079834725661954aa0942922f61e1ca4980bd2efe184c065467788ea07ec04b875d06361d0407b80f30922468c2028ebb265619dc342449186364f1c248467783f611d435490288a27144c76946539fb6025a23ac097072607ec990878521990fc63d6923b2e5107ee8a3809703f60ae41b9c6512a810ae607b875d05724e443c642b987260c6c3a08f5d1b5e26bcb5841fb812e0e4c3ae831b0e823f241bb80f3023e046c0fd86b916760fc415c81f714e623cc23a42b9812e1d7418d839306ee046408d811f01e603dc1b983e306960cbc181902927f2124412691a30ca22c6c15c43f196761ae404b875d06360e4c1bb811b023e03dc1b983e306964c841188785078e0c0c86d8b1b20fa43b4854969d1d5d0ae615c90ed221a0fc481941fb812e0e4c3ae831b06ee047c0fd8fa12a8107ee3a080f3012e0e4c3ae8fc90636194c0fd8a7301ee16dc1bb811b1ae1194e04b83930eba0c6c07980f71f921d0499087830c83276494e45b980d611da2dbc65322ad0d464f18351275116be09584768aaf1e7434d8b1289231d0497344558dc63c3a226cb73199e334458c8c6f13da3112211c6d31ed90e4617c955e86a3440c98642098e8240a410492250c7a010487f86b908f10cfe3c1871085f302acaf242cb8c7233b498642a38f3a2b220f2d3d90c3d025e077805d812e1d6c02e831d07821d040f282a30a1a17c44408557265623da151c05d063a0f0481c81e50596025c3ad805d063a0f043a0826901e603dc53f8ef52946101c17c91b105420a8c5c9878685f304d408e8c8883cb025c3ad805d063a0f043a081e5077a0be4286814f11022e448d842f980ba28e40f2c05d012e0cfc3ad94e506a20b2c3a08279281613d417c8131026a03dc1c8970d03ca11dc238868b074f105454341e5a6ee09e40f2918a86a3017404b831d0e8209d46b48a7e867f0b2caa042f9863a0f043a091b10092075c77a95030e722e443168b34859701746bf8096852f12ac2528ede84fb298c58c807915a909be3ca8cc6829b4104745822b1d35025e077827d04de21e414b814d0596017404b831d078223dc17c9507225616b42d7911a85f309f4521826e852f0d140a6426faa82025c13e814d0b86179c02e83c1063a1d047f182a3076e07dc0fe8e61005a144c2dc84911dc63cfa0a6c27d012e388c14b805d01ca03cc13e8097029a0f0413786e11d2e09a41d9802d0a262ef4536429780ba46c404b827d025a04d47e7954105f221e213ec09700ba0f043a0827d0b8e4becaa085c724cd09f619f8759052e0b2c05a844d03d203dc02e809707820c7493484552052261c94791c52b1e45e43a09463238615044c494930bb24fc42d98687113a110423c8563132e09f4736921706a22d7c11e90a5094e428a13ec27d19a234348ee8cf0867f0a5c16580b5089a03dc02e809707820c749349029130e05341a280492a060edc1ef833f24c64c9c52b84591a06158c239868b0d1a150219fc05d052e113404b82cb016a45e407b958f24d20cfc389805d07820c7414b844d012e0b2c05a814d251e045c07b958f03d249a41a280492a060edc22a9029130e1a2c38586411a0611940358f3f0be619dc1d383430d82) (ReplayFast.packedGroup 6 0x179416c87970d0a1a1c61d831130d651d2343d0e106191a163b290e1273d108e3cc840b0bca0c3416c876508460c44342947503e21a1ca4688cb10764972343c41916051a169cf8c7b0ca210647cb8c94884730fc61a862508323fcc57d440b8f3217945d9830d0eca1d742118ba708162d2c3ca95370d3a2ed2205cb9f0eca54dc540840b17522eacc2f8f4088472ecc16c97eb0f2e23045d691ed0ca2108a2f2c7990bc9102e39f850712aa102a2f2c30d0eca179434287970f2a1b0c0f88687062249647b98831108e1a349118cae8d1b1d743c684170f160f942738c9c8d0f1d743cb908b0d3a30ea342c5e5061a0b643b283cd0d0a1cfc34687950d0e07c41889259290a3dcc41b8415118e192438b903f0ac62bd43ae89e32a823f9465746878eba1a1a342c30d05b217943b2875d0f2a1a1c0f88685062252147b9841918f203acb2d4685986a1064342468794e22d2ca9b8bb503da01e452386d513c62a246b745e5861a1a1c3cb879516221d743c683e50bca2c22361d537176a1b063ae869d9e5e1792343c30d079a1a1c3ae879516221cfc36a971713c51a363cb908b18761b54bee468796060c3416c810908321a1456c981b29091a165cf94cb16b50c363b2830d00ba2b5a186c79906190fa62ce855e861b0c341f48bed016a1d940308ba503e20c3c7b98c690f2a03ac636430d8f320c3219fd6d7232d0c36342874907d21a7405a81090eca0cfc19781f1061e19041cd879720e63dcc41b883b118e240c324864f0ed6188420a84190ac61a1caa086b92cb61d642e58a1d06191a1e36a86ad0d96327463c89ad27650cfe342874907d21a7405a876500c20e6c3ca9537176a291c36a91af175221145d397dd01d62ec4599833f042a40f40f6938d16960a64494468587d21a7405a879722b62fd436a8a47235e577c5f8884517de4e344f385ed12521c4416b8e8287d30fa43428ad687d33d64343869902121e6405a8765205603ac1f446878f321d94343832f073602d40848aef0e921e5c3ca8b0916221b5452391af160a211458197dd0d1a282419f82fd05320b2e1658c188d1b296cc0d8ac9151243aa343c7990eca017456c46858eca0172341d34726ba11c233fc567178519de3488bdc8cb72db453d46558e7619fa30dc5cd0c35194e3cc91ba8c830dfc8d9463986fa46ca249c639092518de35689da881f1ccc207448d8c721232304c5090fad0dbe6b58060869f0d3c1b745e58dc227aa06bc0d501ad16fe2fb91268b730b5488445b78daa18222b5c4751eb5144e13686d12a590f1e0f88b50874f07c47b9429783e23d9a10ec06b22e107fec0194a082130e9c14b8108835f0f14ae24109874e07fc1d3955b03c210141d3955b0212438c1d3955b03c206bc1e34109874e042408984390c6e087478d45118eba165c62583e30f190f2637283c88a1b1acc372870c89df04546d744b3a1ba1daa256cb0d071a2ec223acadb2ab90e9e23a907b0212124432883a70eba078423a96010f2a32cc3cc949921161e2c8dd8c6d176a32bc64b83110bb213fc313868289233c041d341f7808607da23ac75f074d11363cb9626873f1d741e183dd073e5712211cba530be580c5d54413ada65aca1f5c4f7279d0e9e0f081af074e491c1f584058f2a0fc63cc8bb5071a3e121f5d0e3078f1e543cc8c7d050e2ed21d3c765248e451a1c9c1e107231d9484243778e5a1cf4824834686e7366c36543518d96366c3c94349a082053473e43478e66610a1a1c65f08d6196a190cea915ea100c81242f5ad324a3215cc4670c3d0aae37283cb07910a5e21a81fe850f1c649c5876a84ff17ac99e424788d6119c89e8da884132daca1e41ff8d5258420aac2c707da0bd2084c0b51b32545422e82090ac60424316873d2dfa09ac74881ff0a2205520ffc0b50c5a462c10481ff21c508e63c282be841302d408481e10eca0a04a8a8d990c7e119c235839b2a7619a48389099100a3a8a0aac75b19d1042605a95150d66078456b80b503c21d941cd8669021205520ffcf01016907ee1348e9683ef3a5c74980ad04fd07863b28060835f1a2ca8a830a821354546cc939908d60c0c4fb40f38b8616ea075c6d5075501860778060812f03ac5354061812e1d741c9806107820f74ae391b1277a5714a92814f03aa03cc289940e80c3025c0fd806101ee0424a4994f70be208e490486a503ee01249594109812e01840fd85f7022648241c9831b0eba1d048a696c9281e36bc01581e1264214347ce8c1902123bf42c383f08213025c1c981fb00c203dc90485f7229a5b24be2831b215e525c089875d0e8236bc0158f9d281e078460c850d26ce46bcb6984f5003a02648a081ff035e29742a08109089a550c9cf95a5256e0aac3488b8a835f158c18586c30f3206bc277806b03da04f48f48ee1150e049c14b856b18bd07fe0ff8a5d0a821134aa1939f2b4a485c95b84ad08fa091c87b41ff8f2e567c7c48799024d01860fd8061041207fa11cc879183e175a104c32110f107fe0fd8061012e07fc35686a50bca40420ffc1fb00c2025c0fbc39310824c82030c09703f65f1418d83930eba1d0403083c70dc203dc07280f3069207fca0281f706ee29cc08f811b04120a1c7118238850f025c3ae831b07265f14a0283770236047c3a08471080a101c4d44239a282))) (q (ReplayFast.packedGroup 6 0x2c4c9dc81eb112e607c411945a88571acc39e93c10862479c7a5842b26c61ccc39689d9113a3c7a1c4cb3f17b20e24655438f8e7a1d743c696fd0f160bdc1f283dd2e8e138c2d885fa871b2b941c7838d175d16de2db86311efd16de2158f048aaf23dc5a943158d6a29f2128c5d52589083e125806104960c541bd820f0eba3cbc2cb865104a22f342ab957121c25524be289c9177e3ce405e856b09f21e040e3806b0756615cc028bdb0d163c822abc24b062a5934128c20f0a22083c2db86c1062a092cb428557062a092c107894b27ea5a144a885cd0ad6106412849518d0e083a4a5d0e1041d16de18a824b041e165c3288a690eba18fc10396710b6e4384aa497c513924fd479c856b09f21df4422879315d116de797809706061364a1486031fb602f42e6977f0439136659d86b920c9094612881f125b10946aac864e841f092ca9b84d90b6e1a2c12583150c7e07c41c4869b0d220944b428cb12f8a40bca4994631cae2ba40d483dd041e081c47b8c430e26096c9318a571ced16de12595ef062a5e7226cc24b2a6e136412595ef11d60c541bd97c5129616dc8df8a0f0ad625449c485f7059e06ea4a8c79f1d3a485c589906703e258b24a5d667073d16de125837b11d613642db8ae90c4a57bc18a879f1626310c0f88bde8b6f1d74370878d07ca16dc2fb8a6c8b6f1d743c683e50dc216dcbcf8a6c8b6f1d743c683e51e7a1e2cbe286e10b6e0be42fd87110446072424984e3002a3f24386930d235a0a6414d80f52752091c5c944d984961364a9b4947908e548c97844d9862a092caf784d911d523de56a838916e11366b38879f0eba01945b88c4309b24e7c3c683cf2e162f7c4188621108e5c5460c48f38f5a42c2475c24b2a810f1ebf28be084970dec3ab9456848b09141e38ad2848b07b40f98aea847f408456781ed169908ce3cf816c845b08b412582331ce908b611f822d048a3a1a440c141179921e60a0925a90bf0c9cb7248578f3a2eb2422c4b5084513660f984d890831e746a0482797aa39fc5df4805a8163a5a3ebc32307ba4a7a3d7c5d109811e4e3ae806513c5121636f808509090c563b28061062a1d943cb95ef03035f140c045e98c7e458218ac76500c217a41c987650f320c542b545e98eca01841c985e90c7e3cb4103830c8bc7217c2f145e983c2101437085e90e1912b6256838b071e2b9a2b0c561257d1da62e591388ebf084405e45e98eca01842f486ad080917a61c9863f0eca1b0435c457f871e2b82141c199089e48da0c0c75d050503a62bf80bd1d9e17a42298181279a1cdc792409581d20252323c75f0c8e283c02e475f80ba55c402e80b50c8e1b642ea98352452498c3af83c5170246044a08727264e3064a7293bf13bd1d7e57193df2c35191e3af907b0c8e01723afc59720f503b6076802c88a31b642ea83c52af211420a4c5c9029225ca3a2cdd112a11c6627287908e171c2c79881931f951c2e0c5818f1ed11b4e1898f168b7b297c9ea8275005911462478c06862700aca98405d80ba1d940308ad684231b64af8405d8eca017405a87650c7e114434c868f06261e647ea9541195e0cfc10881f32cc510a62e8859108511146369870b061e0c4c23a80b50db21d9422887950f3255042e687190e7e411c9c9966303e63dcc65797910752518a228c6d30e160c3c18980b508ea1d943ca87992a8216f464b87190ca6411c27f83cd08a232bc7c394ac8e331d94aa087990f2a31f414391af21c51c2e1898fd4891b1b641e1826d250a0234043848d1d923cfc24486ce8da70c4c8ad46c384b25e42189c475016a1b643618313078609b4289930d07c21224536431388ea02d436886c30da60c4c2db870b0f2e1d1423a80b50db25a443cc8c3b17ea2a3c6478c9d1906050431184ff11d6478445785d90b4e11ec6c6470b816a11d436186d32a710c4e9a0913306251b4e30d8a3d0f224fdcc1a46c388ea02d436186d9075642ec3b295370f321e5c0f98bf51ece3272368c6d31ffe1ccc39689930f191b0e23a80b50d3b1b644de469384ea40e2346c2650179179642e92d488eb18fc3b2806108e909be3cb826e89b31364a1a421186161a2cbc98bfd0d265654c199463106208441e78f9888eb0c3405a82071e7a4d5a205c31117d10e1644c8dfe861b1d94030830d0212567c3cc830d02122ebc1c2840b05b211d4084830d21c21a721c2c109061a2ebc23a8c85016a0e143468b690bca309463b85cb0db63cf497191368d1b042418680b50d1a40bc7e1468d82120c3423a8c85175e0e14140868d016a1a747e185cb0daa16347aa80f501ce3c643978be30d964ecc13a8eb68d3b31dc42182868d1b0e1405a8baf187a0f346128c770e7e172c9d48fc288eb1e6423a45e5941230f223ac109061a0e42205c38d16150e463cb91af193507de0fb919c861b0784186847508150c363b28061061a0e44205430d861a43842f246878eba1a1686d80ad0a3d17963cc840b061a1d9403083158ed20b643b28add080a1d7479797c52a9202f40e3831504fe27ec34b84ad2c56518c57483dd13a5147e797875d0f1652bc2f6901c8847106428f440b88161134343840b061a0b643b28799089a317cbe280610eba3cbc5d29549050e02f42b38c610bd63b8a205c76500c2102cb00830c88171e64211830d0816) (q (ReplayFast.packedGroup 6 0x13ac25184ab094e424484a855f0b3a177c299807f88b64262033c06d212e426c26880af015a28e480080c518023a24841804f006229648988df91f52423c03f8067296a1ef4255888f2122294640c80d988ba427203fc0d91d1200c48419097146a4c2c3da87c114a201fa52cc031212e1ecc442806709d628d4528c4ab148f11748484a3980da425c84d84d1148e28e46b14a47a12e1ecc44284eb0956424422f8a269473013c0358e88946f4254514c15b02ba3ea40699406944f4c2c744407f80fe01f4142815b27fe41fa50dc3b11cd127ee44287f50c1a06e4179950493ef1cec5e849df83e61924a1f925893b75294a0e44e1829613824cfc79d15b121063ce8d0e852b0a543758f7c8bcf39a43c64295816a32d461883d118b5059627c95aa817302e40308bdb1716277c65891cd00c20a546778bdb171627dc55f89db067220dc41c88c710461fc40b28ccf0b1a4734658879d1a8201845ed8b8b0bce2a320b2c07901620fcc0b245e7882a10ec9d0899f1a710a56658879d1a8247340308bdb171627dc55f884118b2276c4fd8339106e20e441188990bce06ac1f980b1052a333c03a8d7f305620b4685856319bd179e4fb8abf13b60ce441c88990fe260540b28ccf00ea1b7c2e6882d154610542b196db10fa179c69149fb80c22f6c4ef8b8a93ef55c48e649ed8e6a25041d78c18908327b405cccb10f3e34bc05c884093db32c44208b4300c22f6c4ed89ed1a7259cc92c88371046231c5c58cb112aa2a8469f825918321884817864893db2e2c0308bdb0622276c6588b4312aa574469f88312dfa211c12c92f122da0f3ca578c2c93b7276c5a140b98dc202e438849db93b632c205cc01505fa27b462c8cb100c252fc5ed8abf0172243479785ef185a1e443c581a10e5e03cc691814123f502e605c85ed1f2127b637083c32fba33bc4f680af0e2200549388fe32cf6333c69184f900c2253caa485ed17b623ac69f875d2b8211f4616839b0412440420a8e931cbd27b6521890d07c23cca4f5c64d11322a424efc1eb1685276e06b83831859276606b8af293831edc985405980b21ea24dec5b52e3926be0389308935b1be4276499393265d7a4cbd6711311264e4c48d372ce22d4a4c4cb3f1a6e2e224c3c37d2b160bb492f49818d2a0bbc10a925f2b152556176895492e70bbc4aa496f83e257f44108835118a574438f943292ab07acb534233846617a24a8d4291e5e180c05e494bae9a185a47bc0d715ad23ae06b953a90bf4fec38747778e7246ac06f8ed08d8f015403984d50f99198625587c7111e1f0c431886b07f2202ca6f841f0cc61bd431f86b88cbf03442038f168bd317a4c0d8baf03d62da232cc6a72ef508b611689f68ca332a455c81b11a5118c63cf8b828aa3348c60e82151661136e9319834895b1a443118672887315442a591aa88570ddcb11893e87cf12ac8c7880a876302b405583e6873f1d543bb4377899a1294275434787624f4218ac7d510ce14e426d8e7b29dd05364d791aa80b3016418a83470456053429a8e64868f39f429a8e62862b4104120823512dd0a360cd819d1dad092e05b824a83034cac85b4059830214d47a680591ccd0a0e5b1879d16f1092e0558308848f02ec94b420fae6a547415a4201a94212620fed23b30565dfa0ccc2db23e506060a6905a822b60948f9410d864e4762074d09309b6426a06bc0d70496018206bc28d134e083c0cc80d7055607f206bc28d0b2e07f410789a703321b9439e837b01ae04340d68113022a0d1c0c085770aae197cc2b8201037e071c14180e883031acc3728435087210c41238657305e0c5206bc6e50d525194c2e862b16ae10e406b8f02821b0a344d3857f041e06640fe837b095a06043ae839f0ca204342ab837707121acc1f887951ede18c428f86c71df23f2421546318ad60fc41c58ae90c4e1bac4fa928a821b1cf421a8439084e3a9c08680270c62455a1c4c557087a1bfa18ac3151d2d06060c0828c868f1cb41a34199871a0e2208acb570dca045433086590402066208ac439084e045474843778dca198432c820106ed094639e83cb04a10c5633682be851b0a3418a86a5051a0dec18a86b303fa2a14014801b16ae1d74086457f95be5aaa18ac315051913be56e93f487170e2cb664315862a5502256c4ad2d6a32c21f8c3f11ed510ae372928d2a2218b40fb410d9d4e04321bac52b085a3c120ccc73d0e6618bc0cc410d805a04347e496b106e906663b18ea709de00b208ac1150856066411145578dca18c40fc865e887b1ccc21e8dd0851b083c1bd828d071a4f9c1c44511aece113c782442b8ec6217a071c0e30391104e7e197a0880b1cec8c2428d841e48b20fec28d235e0a34ab8820f03fa0e342028109051a4384bb44405880a083c0fe842b0719101620281fc87175b1c1c5857e871f172c2c68f051ba210b429541fd851a144414691af051a3cbc3ae838f08261a94be29549017a165c35981fc88270a341c783030ad25dfc10e851e871f0a3410789a707110a3689a9085226a083c1bd828d07123bec47589812ab6104a146d1350aae083c1c488eb085615ac47b8f6f247a4fd4af795370f3e4e241c786a5162632c427b8ae9011607ac3a586271886607c12d93cf05c6207c14648f780f2083c1c4923d27ea57bca9b879f2712) (ReplayFast.packedGroup 6 0x101c84989a51eae15542a6865e880f0dc4296888d212206dc77480c12002030c02a8e8904c2154c22e8f57049a06146bc4371911a4244082909900aa3a240db8ee90182400484b860d0186420c0278261015637942f29093099e427c16487010442369c48488851eae000c019890b0f924be481e908f030603441b88fa9080e3c5c2d98dea91cb013c0c3890b13f517964469091020a426402a8e89036e3ba40609001212e1834061908308ba42742f2975a911b041484c80551d1206dc77480c12002425c30680c321064a042f2c7bd111e1f4a0dbc5e5015e098405681b720023a0c84180551d12425c98587bd0fd3223c3e1d257213d1bc626690948bcb02bc13080ad036e4004741908300aa3a2484b84a3094e12ac84a90912e5e1aec84f84d305921c0498586f10f6506de02a8e890062041484c8261212e183403187b50f721ef43e087fb111e57847d481b72122179425184a70f85179684b80ab00fa13ac2668a36836f01547448105213200c403187bd111e1ed43e090970c1a098405592ef06ee28da02ac1052132098484b80ab017e031477490010c1a015484884ab036e056c0ae8fa91452409c274d0950b3a13342f2893e836f02fc774909700aa4244255810521320314800860d25de1f143e387fb111e13ac05192e880ab015422f909280ab02fc774806d018a40040639083020a42641309097111a424447284a3094e4254201974d137a16747d4815d030601540a280cf09d1015626780550c1a1fa43ed87e1111e029c3fa84bf05d606da472d097099e03148008105213209848a88889110e21ac43a87c10f76002422188d38a6a13a23ddc0bf1dd2031480080ab00fa1eec0ad815d0b3a409c7d4488d818a400405f8ee9212e12ac8a885dd911221acb8384e982363d5a082c1330bba3ba408290931d1213a484b84cf261625143de4877a10640f452d926f0f4513a60578261015a041484985dd0f7e400474190831d123ba484b84ab212213a43db846714b913a625182610bba3ba484b84a7212a12ac848972f015e02b408290930f7e40047419083111228e4274983508ce0934a38879716911efe7748e89212e133c4e087f911121a8c84887bf09d6578425184a710e73ea43e1d75121291efe30890968f7702ac03e8e9f146d1a8e26784ab127917760828261017e030c7449083093e4244351975b0bb91a8e84b8261020a127c84880c321061ecc4398467213a427c33386f28bc314b42a289a51ead1776233909c893f030c84180bf1d12425c849803500c61ecc3de87b7111e127c276c701213d127e84b886725fa14b406090010186420c26780551be213c484a85fd20963ea4037818305d336ac84f410584c2425c22d85432122118484e82e91dd202fc0618e89049a420c9a787070f76041446990952e62198c351983306150ba6230909d08b6424484b84ab05d2420c0638e890bc2427c24dc4d313590ba622d9091212e12ac23084631d120ba4240c4d3213d098684b80af015602b484d84d1093e181c2ff90012132031472d80c91d123ba484181492126098423082e9a12e427452e870727b5098624f8149212602ac05680af212e426c30390011cb63ba42ff90990956116c8484149815602b405790972136181c8008e5b1dd2031474480310192420c2ff909904c2425417484a309d212ac848909f080652cc164849b02925c9c2338a348293425c255909121060a04144828500f240f483f804d03ae540c0a48657049a1c4c53042e9815602b405790970c0e400472d8ee90192420c26882e905020a24142903d20fe4ddc84f86bb05921c0492b92e111190ba605580ad015e425c30390011cb63ba40628e890062013c06490830bfe426426888e50f861f1c43587b7111e297497684ed05d2201c2ee92fd08ce4242130d0970c0e40040649083015602b40578e5b1dd2031474484d107fa129c43b82610f861efc435885d2e02176c2404877a12e129c056828105120a1481e907f26ee1aec241887710ba1edc44292ed05de13b224fd09b093e424c52883e71dd1289e08c8f5687cf425c268909f144e420c0638e8907ce425425385e109d50f9e84f8a272106031c74480c92002015484b8a6907ce23d42f0c9c111110f9e5139083019240040c480c71d12425c26880af0dda0f9c84889c1111222dc27585e109461674a594a699d12400403690971ac6297e3d9930a944f01b402a909705921c041108d85111240043db80c5144d2946528909a94b73a2411692cd207929460619083212e1f4c0609001017e3a2484b8a5114b1127e52d849f1dd229460618a50893f426c52d849f1d12031c528d0830b3f0b2484f449f893e4254050909709a24c2c3d987bd1166223c27584a30abe16742f0449fa12e13445288889110e1edc43188750f82127c84180c3018e289c774449fa12e0b1c16482c3211e41fc24f8ee90b3e424422e8a5d0cf7117c744459f927e4bbc2ce859f02b619ec7d44a5d946a4bb224fc0bf1d12127cbad909c893f425c345845d212200d42528dbd07f62f9420f8241093d294684b84eb094e12947749091018629448414a5ba136019c77480bf018603048418a391d12400484b8a59809e222444287b71ac6000c0314a39a12e1f4e110909e80cf425c84d84d100da019c7ab805103261f243e98885117a)))) (q (q (ReplayFast.packedGroup 6 0x62484b860709a2609a003d0970002426c2688055017e030c0608e89210640040278607000e004484783ed058e453c3fa8df9267a2742008c18922aa14b42ef88bd0ffa06d2003d0970002426c06090010c0e02fc7448f5729721fe43fa87b7062a4a040128a472125000602a90970022042c800831b0002424401b8e89250200d43d987b50f721f843e087fb019a3ea400392ef036606d477485fd01860be4841859d07da051484780cf01b5001e0009091006e3a2494087bd111e004484b81c11dd2030c841800705f217f43e9400783823ba4021805501aa00048488037093e3a2494087b310ba001c84b859d127e42542048eb121e6376a066c001212200dc74492810f6621740038055212e02ac06f8153109a03320e0c0012122042c01b8e8925021ecc42e80072002015484b80ab02ba28a47d4909501be054c023c59d127d00de00380010216400402a80ab017e3ba401b815d1f52037c99d8153007e03fc0998af4800f0004848909702b6001c0238fa902b6000484880550022042c800831b212e3a249408035262a1ecc3dc81b31dd21f843fd80c3036a420c2fe83ed05f2423c2ce9155028a033c7ab404782b6000484880550022042c800831b0e6a1cc439b9097015a37940238e89009e4a0498a87b71dd2030c24f8083010a420c222854f20fe42542668a9e808f056c01bc0012122425c003c0c7017e420c77484ab25de1fa43e34001808e3a240008469213100060238e89017e3ba4063908300aa004408590010636425c055860d006e056c0ae8a291f5242540518fe7099a402c1ce83b50002001c40d907e806f011c74480bf1dd20154008810b20020c6c84b92e90ffa223c0e080370802100c8499095094e45420e0d0970216400402a801106364ba43fb87c10c1a011c74480bf1dd2031c84192f500fa0704253840321290c6e0c38185211e036e8aa8f56806f02fc77480550e621cdc6f28037207a035444e40478216017c06d80470279063629a89a4808f042c80080db1eae061402f804f00aa425c22d9093099e1efc0618047210606343db8a9f20fe078c18d807300de42547d480df1b850c6e02f810b2002116c84987bf0186420c02780db1eae061484b84cf008e06343db82e8831b017c02a8a5b004a076432b938681b7015400880ab01b6045c18d832522aa423c0859001212e012c08f949f1d4e426484a8073099a06340ad84251b5106360c3909724aa4ba447287f9210627040618ee88217042c84880af015a3a0c84180ab1cb63ba40628e8900aa1cc439b90971bca4c2c3d98815031a128c253909508064fc435d80d5009600b478b81e3207a4f0c83f41c180aa02b41408289050a40f483f81d9009a3a9413b418da6161ed43e0803100aa1cc439b80ad1bca50543d1807d05020a1481e815b20fe076402692e704ee3a94216831d2afd042e05780ad1d06420c0558e5b1dd2031474480550e621cdc84b8de5095650541408289207a03540248f1725ce0fdc31f8958819b16740e040a380aa1cd43988737015a379414082850215004602a90970a5a004484880a31d124a043d987b90f7a219c3ea885d0ff6223c97e90930a86154c84c8f57031a5d648478fa90322037c066900104c3065c2ce85b5038324fc84a40cd8c1a06d41bb815b109a4252051c0112122425c06380bf018a028c8418ee92002424c03684ab0aa63d5c0288185169e427a051c011212202fc7748039212e12ac29692fd10d221d43e087ba802314b484b8011014a028c26784cd2126425422e845b0aa642647ab845f213a015439a87310e6e425c05780ab015a379474480cd2002396c7418ee92106093401887071af25c9c0678281050a3ea4085c44520fd033674490970c1a00943d987b90faa1fec4749759036a033475e8fa8804b3a2498580691dd2030c12640118a5a015484b810b004a42642a1854521263d5c0088e8904c230ac80086792eb23ea40e090508023424c06380c5210640040c2859f002100960358563021614b402a909701563a2401290010c1a0dc47ab836b01b6154c849804b18561fec45185730ade1d9428c84ed03063ea4a58834689db4ba40ad806101fd0dc684b8563004a40043068185031a1f7c3ec888f0ff24ae4a82418d8a5a0154bac8a151f5100962968055015e02ac0568e5b1dd24c2c3d988670faa00947ab975927a63ea2012c52d00aa1cd484b80af06d6154c84981c703820094b80932307ee42541d795131d69042e29680550e6a1cc439b9097015e02b46f2908f06e23ba40859001018a3a0c7449083058e101c0c681911f523d5c2a9909326161ecc43380252e020fdc84a89bd0eee128c43b44079d12013c03687c914bd042e847852d030e042c74480c721060b1c20390990a86151484980111ead101e0858e89018e420c1f682c7030e0dc477490970c1a01b4915821d1399042e0c383711dd201b42968055212e013c01882612132183408280630f661ee43ea87c90ff60b341e995e1036a042c7d4815b1eae0ed49a24371a12e02fc06180c11d12420c80083ed030e098484c88fd020a000c47242618a86178484941058c1a5cf202ad097090206dc77481052132015474480c12002425c30680c321060984276890884c30dc4296888d212206dc77480c1200201547448261212e37940028033207a) (q (ReplayFast.packedGroup 6 0x1ecc43387d524724b4481e8033031e425425b840330325d342d8865d0a4d063e1fe973f1462199418c944b06ca2c8a0c6d2650461055684e84411d1221ac3db80630012199c4734151a13a3a24027904b212a05443db930b00d23ba4126823102d6492a0a8c4cf11121b1c84f849b135e0b2425184a720fe420ca008ee88293047c7ab812f2002425c0998e89134a14e484d84cf0882161c000909108e600d494083f926921a2c3d987b50f7a1edc3ea888f0d463ba40a48fa902d605bc8259219257e3a4a0a4c9a50a6e14ec0c2804f00de033c91c87a5063218a447692a9107e360c1ab412396564bf2085c607062a1fd4a5c40db8002128c2558e931dd103560ad8175262a3ba2066c11b1d11029e615818d0cf24004bac81971f51019e2c89099212e029c03380cd21222bd406d909308e2234c06a40db88ca3a2494087bd111e036c1bb90950abe128c079d3dd213d03562c880cd15ea424403380a72132425c28c80d52126119474492810f72228c2b780db8c1a17fc800909b09ca467a06ac0cd2122164484c90970a32110497e847110da228c2b7860d006d033605385912132425c28c8001085e1094235845d1d12424c0628ee901e23a4a062d30b0f721ef43fd888f019a14c429a909b1eae0464800860d2bc245447d484a7137a4252033c0f10b22029c0339093260214b484c90970a3200047498ee9018a4244212846b1d12033661580550cf2228c84a856f0c1a17fc800909b137a3ea408c97591ead031697e80390956178a033d3010a320004232845d1d12424457a981d006a4a042af8e930f6a4254254886100cd029e2c89099212e1464000909d01e2029c980839f1d263ba4062844f1e0a035445187b926163a2422f812b15ea54a480087810c1a41b406640d58a5a37942b785710bfe0c3421c909a818b425c1cf8505213a426428c909308de11dc26784350256046c8008f570f9e183459d97410dea228406240a7a13a164484c90970a32029c849846f08ee133c21a812b023640047ab860d0a6a5d0467d8b2511421a6c062c88909e1029e2c8877901e2427400080a70b6e3a3c21a923d261e3a4c2af830b09524b3a053c0f1213a164484c9097014e424423c8af50256400430680c5019a174406a98332379035626192bf0f5903369a3855f0952332466082d908e90316b988b3b212a2fec2528b1519863322053c0f1213a164484b8001085e1494294935d08be3ba4744930b0f7a223c0539731212a427c253849a814f3a2498587b9114644dc84c851900023794acc80a3213617fc3b3857481472a540ce81c8814300d494084a507f6536c3da407fa14e3ba203dc30b0171019e1fd841c80ab5ef4985403782564002012c6670891004625588890f85001e25384ea800306dc77480bf1d12013c06190830002426c00890010312425c303800709a20154055803720fe009414082a1045a01a40aa87b30f721ef484787fb111e0d1c0dc88f51f520bac8984037809e062430384d100e20b0cbb68a9f1b0a1fec3db81b905e601a2012c1b71dd202fc744804f0186420c000909b002240040c490970c0e134402a87350e621cdc0568de503c609dc22283af1f52423c0378d80802302ac05680af1cb63ba40628e89006203240038001213601543988737212e379406a81971f52063c008803703b20d0478b83f7004a093410582050c7e195c140909109564cdc432841e804b02ac05680af1cb63ba403680c51d1200c40649083212e000484d84d1004900de05580ad015e396c774806d018a3a2401880c92106425c000909b09a208b4012c59f243500460649083015602b40578e5b1dd2031474490970092012c116903d21224bb4144926f266d001e00080550e6e425c2ce800700223ea42dd87810f0a171c0128ee902ba400406280c9210600dc024804b045a40f415f9091051212ac565403780aa167400380111f52009477480d502ba400406480c500021cdc07994eb02b61cc407f8119068204bc11690992e361dd458d40258002015439b859d002216ec2e387850f0253ac2e0800702b60354021977f1bb60d0418e8eb1063e125c0fb4011800e056c84b80012136134402a80ab01be41440a8908f076a065483f80111dd202fc06180c11d12420c800976d0c0e0fb43fd81b880230154003815b20a2423c06f80ab02a20ed483f80012136065484b84d10022420c0638e89009e2704482401180aa001c0ad80df015605441da907f00e2414484782cd0002426c0ca909705c60a140128e89018a400430380111789009684b80012136134402a87350e621cdc6f2805f009e00c490d984b100e08b484a84ab0eee4242003d0970002426c26880071dd2009480080c501923a2484180370bfe426403381231eae01ecbaa807f1f5101ee018804f00da1f943ed87b70f8a029c97682e500f501fe0649083018a3a2405188f080cf00040a490932136425c2ff909900aa063c0c981951f523d5c847836b0a9100de0038ee90002426c01b80a100ce0f9c8494037a12e000484d84d1000e3ba40129001018a3a240649083019a00dc84880550bbe14b403f8f5722aa423c1638406819b00c445b88b511721edc3e0888b25da01ec17784f080ff000484d85390a6601fc84940378956318c97740258002426c0c490970c0e06d4008c0012136) (ReplayFast.packedGroup 6 0x1147748175200205ac7d48183000a17f40ad81b50ff21edc0bd80011bca4c1c81e82b32cf5011e25184b70de213aa022c00502b617f40239091006e3a2403e9001212e4c2c02287b921361fec804407d83860012033c18b00624c4c98584a3094e1ecc3de90950fc2223cbaa859d2966132c84f86f909e100de01b80050266173c0d5861e80ab0614a5c8535000e1fd2023c0551eae056c02380392626033202ac0050072056c2fe804700fa1f143fd94b903864002023c4ab212d004e1ac88268023321c3488c84800b425c0089099000a183480081191eae425c0089099000a183480080a32136011c8488013212614d4033846b1d12029c615859d0cf25d647d485b5212a2a4c02a84a300fd019e7ab80112132004c84b80050c1a16bc8004013a12e011c84880050022426430690010902028c84d819d0096000422e84e5014a14b403392de800b425c00281191eae1204051909b000a067402390910096004484c8001002614b429a90930802117498f80678eb2038c8164013800a000405290930026062c03340d5894e3ba2052c0a32136067400084e5017a0b044d180679f52059c76a40138022426484b91b5000e1ecc00980631d11004e0958005808e42440089099212e4004002845f08d6046c849909d1eae14d42678da7030a0b040038885097e206437a95092105001e43387d50886004c0834005a12e4004051909b008e42440088e89000a0024774930b008a04f43de81a7111e28a484a84cd000d002600092191d26128c25b9095099a13ac44488870f6e21d40319307001240f424182a128f5001674490972002028c84d80472122004484c815b008a3ba40b58fa903064ba43fd87b9260e40f4002813c808b00c498587b50f721f043fd807d27c657842518872800b03440ad8e890146426c02390910022426484b8067000237940b5817b05663ea40c192e90ff21fdc3fe87fb0f6e1f8c4478063000a05142ce88e3236e424c23b8c2b22a2195c29684a323fe03ec0a680ef008a3fba051c0472122004484c90970bfe1344051815b014a3d5c08d8e89020a40040c496ff24aa03543fc87fd0a621edc447909326164c1c275845d1dd240f42518045049904160528a2681ab17fc0c496ff24aa1fe43fe87fb1142223c615857311ea424c34f80d8814b028c0ad909709a2004484c85ff008e42440c98533014a3a2406a87d5023e041c800800525810296051815b212e011c848845f2126042c01b40a3a12e134400890990bfe011c84880a5200204647ab811f0146035629980d5020a0364849411f8a66064c3ea88b3224a177c7d4859d032d041626885ff0f66221444f806909e21a7c2b940d5832646d418a9294814b425c00880472122029484c8f570a6606ac2ff85d9027a117c23590930ab2427418a8b25113e15cc442869f11e902960c4909709a2004484c85ff008e4244000811b1d12013c05288f509d61bd4251935d1dd201b4018930b020a1ecc6b182c105d60c2484140a5831222244458a590f6e1fec9858069260e06e477482e7207a492c84140478022426484b8047213617fc26880a5200203547ab811b1d124a04c1b87bd02b6223c06d84ea81ab13442ff853312fa22e445e888b0ffa0542052d097008e426c2688011213217fc08c8f570a6602940c98fa9032e16742ef812b116e35ec74440a5808e426c008909902323d5c89286790f724a04051c12b1d11011e0239001025600040088047200204647ab90971d12035494087b30faa21741308fa92eb248e4296834b0145011e20a80112132425c6f2860d014a3d5c0d3811b1d1211c423c9281236e154c3d987b90b3a217497c87fb0856011c84a8fa908125cc42d895e10cea3ba40218ea6814b425c00890990c1a047c06d80a51f52034c0d1884d09d2054a052d097023e036c0528e89002242643068067025e14b4bac81230fbe424c44788a508ca115c2798573213a1bd458f412fa12e004484c860d023e036c097888901e504be000811f025e425c00890990c1a57847749219027e3aac0528e8900ce21ac3ec97072472424c2728465213a050c0d4909f1f82464c7a14143a13a00047498415211e0f441f6908324965fa4156903d2ec20eec3228c4e825f425c08f80db0022426430687fd111e03ca08fc185212e004484c860d00ce056c97487f90fee21ac3ec87e30f825c1c97790931dd213940b58fa9019e5d6491c81432eaa464c296859d0bf606a484783d123b5029608080110356017c09e4011a12e00042c3812f0266047c8008e891eae013c0a4909308b6424494087b30f6e21740aa909b008e3ea403780a52106004477480430436427a0aad2810f7a223c3dc87fb0c0e13440a8d4b909d6056c06d404789ca412c0d19095008e17ea052d2810f66424c0c2804f00de029424087c8814b4a043d987d524721ef444787b90ff600d40c28001058202940a8908f2576181c84d84e51fd1054600083d3059a5d2c0ad815d1dd20a6c90c4149825e400408f8f57030a04cc744804f212e161c26789a50a72426c0a4804b08ce05447d4806f02aa1fe41749083031e3ba430895e0831f04cc744804f025e400408f8f57030a425c2c389a50a72426c0a4804b08ce05447d4806f099e05543e682c1019e427420a85370a7611042cd856300ce00046f2818d00d2))) (q (ReplayFast.packedGroup 6 0x1dc35f84df0f9505768c4800082ab096c06b925d128e20c20a8d8031ad1053eac58b48828b30ecc3695b10289052635b9352828b30ec3cc8c5482871e64b23413380c20e6a097c05d1f85048e29587370a121a4c782411f86725c2c06b8bea823301841e3410b81464632083c62d282d04162e6953481f71d3c0b240e9868a5442072c5971529038e03088ea819b0dec028c0d700a1031613983cc814b1b5442f96fc8147029405185c70dbe0334062820712a65112062c5c702960f1422887870e564712052d1e70dbe171c0528ff1018a0334ae0848b305260242e380e3097202947f886df018a0334ae0848b3052407c24380a30e221c3423597f901ca03240748467152903ce53c8ac115762a0cbc58a6281d360c41cd40e5817a4c64a7994e481c7028c36f80a51fe203142e380cd2b82122cc148a0501864c6406dd60f077d03664c98dcc81ab29540b681b10bd103461bd877311d5033e4c99072818b02947f886df014603142e384c714ee292a062c14b0c2a1dfc39583bc814b2a6c2e386df019a03141e280a5091e028c06782d70e21033e13c801d004e03fa062c0a5091e171c36f80c5019a028c97287872b8e23ac1cd80a71b9903363a094d0818b0eb42da87870e825702052c6df29da1b7c052898f0b8e1e1c1d6935f0a0e0f0428a8dda814f264c3cc85e8814b1b7ca768729180e1cfc3a0935f029e376a051c6df0b8e0f0c505878681331b842e48a252b79024679a89bc80ff158c4b1407d89920244aa787ae80cf1e7c02540558eca015202fd34315d5015602e8af280a3464c030953a809731d4aa1879d2b623392023d5430eae563201ec5c909c100ee01d879500763f0c01d9541040e011401e8687073501162e685cf061900f601d879711d600f41228207060641cc82b86b90cc641bc3ee9074807b3f7c01dc303012e081c4c984d911d6415c1cd803b0d1655042cb860312a23f6c7de821d0b9a00f201dc30311d6081c04b899320ae0e6c26c95410b2e42f48b2803b17c22d24a6b880f04ae180c4a8805f1f7a071c0fe80ca8077025c181916511d6415c1cd92d92fce0d2c33194d70076203c91a82570c0625447ed87b300be3ef40e380cb0b9a018c01780988077535c4b7880f03a2094a01cc8eb1672328c6998b8518aa25545ea40379cd63e7c11a8fa2804b089c3ac94aa801b5f1405e4009a8d223848a3400787665ae2002c3cb2d2900060008005006e01f400390910012424c0068f5701a2425c06d802502363a2405180451dd2134426692191bb6426c84a81190aa610247ce8a94804b172c325400da12e00347448007004a4242006c00d01a63ea4002807d000e00a401380092126424484c80370256039484b861d01b6119484e8039263e427c3318f7b0df2126c81e8889007619143ec8863117e1084bac85670d4100e6002812b04fd00360068fa90316011c8008007212201f401b80050bfa000484b80db00963ba401c815d25ed012ec158e92808f001c848909702563a24012c481008900360039091001a426c012812b1d12425c2688044804b003403e861d0009003601b81a3109a409c84a859d000e424400285fd0856425a004d09700fa42640039091006e00142fe84cf01b6011427585dd1d11001e03e9099000a17f400485c3004a424c00690953032425c84d861d01d2427c298819702323ea43858f571b26033c00382dd110a1bb42784025800a00242e685290f0a1e0402580370802014421f8da908ba0094b52400d806e000400484bd1dd200142e1807d213217f426a83fd008e3a2408d8f57025614d48008443030a0154436800d02ba19e43fd8fa9102e3aac81383d30342423a023c4d5006e000400484bd1dd24c2c3de888f014a425a004c009212d00966fe80fe801301fc849807d213200dc00084cf004a222444287b7001242540238ee926163a2408d812b1eae400429a8185000d011e25b8e92804b01fc8498025014e01f484c84cf009600dc00285fd00ce3a2402380a509d63ba484a84a3261610fc3dc84770ff6228c32b830d0ae614c429a909b1eae26f408c8fa92bc24002053c4cf080642540048889014b00142fe804701aa13aa004c07d213200dc00285fd10d61edcb8088d31d124c2c0048ee8804b01f401b8001014a100c304909526ba3ba425380a3004a3a22052c519212600dc00080251d12029444487b726163ba42178e92814b01f484c84cf000a17f402384eb1dd2128c06240258a32424c03e9099099e00142fe88d30ade11ac44f909d10ce009203fc67b212e01fc7748031000a17f42408909213e1be406c40a3a6161ef444780050bfa03ca03fc03700ce3a2402388890f6e4c1c034903d24961174126406780fa309c0024051806e00142fe800101a2034c7ab8fa900a201bc0c580671dd23a4c03f9096808f00dc84b80011d2600142fe804680ff12dc84a84cd08be1174744909d008e222444287b70f9201a4160818d2d01019e0688f5701a63ea40c5806f00a201f484c80050bfa000422f845d1d12427484b930b00ce1ecc0ae87d52002449484d819d09ca02f484f82c1260901f62cb8004808b00dc00285fd01b64bcc9404037800a17f40ad80451dd205d40b590011f52060c03e9091036a1fe43db9281006e3a2203ec0451dd205d400285cf00fa3a24099861e80fb) (q (ReplayFast.packedGroup 6 0x57bc0d2875d0f3255cc0d9878d0daa58041e7814524b20c444188f73108e327436183a283670acc0c382810116327c0aa8144834b0a0431f876502b601743cc87970566061c0b68207061a00ec58481a5193e189444141a58566061c3ae80d70f1a58040fe83cf028a494c647419f85b2035c3b5871b0e2e51020afc15f114e47520c6c00b00010546159815082df34b410a8c20821f22045d140bfa4fa0afa00dc5792602141439f80f1003615dca9490f301ee039c087818d02de02fc782855718ce1e040cf875b0da5067e0d6875b03ed02fe3c081ad089e0c8418982bf017e1a0a0b7c50501ea4c0407897fd003654a43c08113035a36cc0cf8457089e15e4879810f031a039c07b873f016a06cc3aa961d28221dc4369816f034a07da0d9c8eb073602e42548b1917720c24601419f8a0a15e400d8471023646e20c6c55f2bee11c408d9520821f043c0c682fd05fe16fa0c6c01b021e06cca94410f821e006c07395290f02141407b80f501e215e49808113035a04c408e943b1e3206346cc8a091d2e09ac782832d195a195435c418d81ce141407b81130e7e0e6c3aa961d0da5006e294834700364d02087d20f2195006e21a850501ea1cfc159875b1cba03c4980857912d6109421a850501ea044c39f810f08a6115c00d83b126ba42e416d82df0569006e3ad83e10036054c0d2410f81e24c042bc896b0eb6109428280f50aba043c0cf818d034b00b47529780831b1d6c2828579034a03c498081130e7e1af41d893df3079044ebb38113031a0d4c19283270ec6141439f87cf089e26a20c6c327298603c49809767031a100428281130f9e1cfc3b1832506a606b41a289b6831b4c042be80f102260c943b181ad0a0a1cfc29580f50f023a5c0c6940b1e090d161a283508693019435e41f7869207da1a9c505086a1bfc00443518c7a26a41a4c01d10090c961928510868b1b848654327868a0c9419380f5069200b42049766869306b439f83490a525a521a4c0f5068a0c9419387352c0a00b21a3c1ad0e7e5a521a2cf19136d0d065898a6303622ce219ac18724b26192190c62f2da10c7e5988b2315fe3e5c5764009863e1acc004431fac3a550205fc083017e175c2bc8470863b198499b421783aa3e020ecc1d903ae085c8e3431b8e761d440c0431989ca4c7c35788ee82df04740b7855a83bf45ac0ef982520450c560f88419066a20dc41c88c713d50406187874d107a2334ad3835b0ce613d408094e88037009c00d91d31d990c2610a837f00010bce1bf959485df25b43c642ad8f2a06da10dc1c713cd01de10d807721c202d210dc2ad0ace546c10d80b500ee0ab42b3830b05de1e64be292690eba3cbcab88c7322b2552418680bd03d23b8ca1a85d924e62302177c0b500ee158c4e4421b84360baa156c21b00ee0c2c05a8809055a0bae3cc8842855b49a42b1879918e21a5c4e483548437491c8714077a21e01dc05a407d8ba2182421d86e301ea2bd403e40778ac61d9403b9541085e174436f85471c263e2c35690b1055a1c4203bc765273e07843cb818701ae03c418681e9067220c48f68837118e0c2ca1a807705d633fc91e8cfa80ef1d943cb81e1030e035c078830d03d20ce441b88c7061650d410d8831108e1e542b18321028a0bec177923d14422abc03b8d1085df2acc68b8a2b00ed086e10d923d19810bae18687990f2e1d9417782eb03c50bbe39f85071f9a1d748d542eba9921764bb18c8e85d346fcaa042e58d5a23ca16ec0ad2a9249a47f5848501874df4c1a8467018620b2166c5ef2fb22f9a163c0bd11ae1e32160c7a9069201642b6889f10ce5c041a942b380c20e64a2c42898f3a34b2142c79f195d09de3ce8b0a84e723e461141498b362fd43ce8149184109be5d9830b286900362fb82cf00190986311864103e21a44a20425f8d220bb40f689da84bb1e6c0254257861e25e20c7c1e90211017e58883a51622063c1b7805e8217042c81b405581ae0152129c37f1301093637a8412841f545c107421d886a0e2210dc26f259d0816845928a83fb028c57141e3889a39b20e4c0d72a5d070631586588373035caee41b79faa2f820dac1a1068d06ce3c08710834f1cbc1a8419d8bde139a0cac72d228506362878c8882cb0f2c39141038e9e040a03fc6df0b05017e0ce8af71622017c0c68b2680bf2bac9348b2f033a2bdc588805f16423f842cc94d90bb2067457b874f24d22cbc27f9353061e06545308837106220ec41191ed0f4e459c23d807f0d4e2cf43128b45067e2154a338ad30db20964abb8b1680ff49a459784ff168252b41a78b3c80bf067457b874f00be2bac588943d02ca20e444c91f900fe2cf43119617168106765888799134e2d220cbc4f902821ba4b7987a0832b2c440c79455032a2bdc09989ab164e1d3c9348b2f09fe1d440cb8aeb2caa0c3c0e1868b1e5a2c84afc9617140e2c5c5a090ad1679065e0ca8399026506561cb81939622063e3cc8b48831b16148c983992c8a2bacb0e9645167a59245a086230e9a1e7c59b858115022cbc0b28b20831713e4a2396da814b0294a8a4189ad12308a0c3c85717a656c4a9b41838bee44cc486983482eb0f9448641678d565e4a03bc47d0282216c3d0925d030e20dc418883911b647b442387f122ee16949bd81630e3a1404281825d04be) (ReplayFast.packedGroup 6 0x5840d589e681df02140378073028e1fb43f5883523da03bc04282b3001e272c4c28fe1134e26720a3c00f000601bc036814b028e058c48f414b800601bc03681631235051e1598085000601bc03989a701c2244c48e8915121e4da445588350c72248c923879d124d03beb0f85a481c301bc0368162813325ec17d89b0801f003c159926912f61e7c0c3400f80de01b4070800f0132058c3f68835287a0dfc49d40998f3e003c070859d00de01b41748fe1012a20e2007c099010a1cec9348751001e05144d083c32b8e57143eb94c90b660d22007c099001e0cbc04080850e760f0c9c980ed0f3e2662076d5c70b5a5322070c00324d2027649080030f3e246a04cc0030132027493480d38f3e248204ec09d00de01b415992692706061a04ec79f0131026e159897e8133000c037806d12360acc9c1897a812b1fc40b140899322491c4c5408593ca02141a98003125601bc03691cb00de01cc9b485a5140217649c6400380de01cc00180990b9e022440f91ed108e235404a8351143e26ec9b483c514021cfc04d8a53248e4ea451f9375149d026e001879d13c90226001808912ea27940368071142e294c9238a3f28fe255a044c089012b49a404c40898006034c4f7809d013201cc0368a1f013622b443f88db01da293cb3f826d1e7a28fc070808909621064500858b012903b6001815b05a202649ba83c9147d0386001809913ca01b403880e081a70274001815b05a202644f2806d00e2023c1288a3f01a6287c04d88ad11b64dd4527826d01c335cca5f879d14a5034e047814b23a23e3c7638ec1037a121c346409d800626ec001809906a2213c45783530137000c037807326d2280400d96791421026600189e5010b1e7c5194007941e253a001d5b9010a026404e8007013603bc04280030f3e01bc03989651342061c0408dfb00964da445588352b16252204ec79f1425026e003809901ae026c1cb806f00e601b47e38f0b028e37aa04dc003000e022c04d82750e760c8c3ab94a10d925a64076409b835e001a04cc2b3000e1cec04c4085800e1cec04289cb05660266040898e810b02144cc800312c2001c159806f00e625ec0408dfb13864da445588352b1624ea042c9d100062584003808b0e761d5c1cb8099139603bc04240998646035c1e2806f00e601b42e4945102960f6c1ec8fc71d860ef424a8e5b04ea1b249978f26810b25ec037807300da01c40408dfb13864da445688232a5627549d8879b13c1001ea6c91f30132000c003809b1d82579c3a882b30e7606a404e80d30be257a49b391a9010a4074c0140d380de01c404c8003000e026c760809d1f6a3eec0d495e70ea21cec2fd85c901a6104404284bb017a05e416382db1f1a3eb43808611145d034e207873b00de01c439c80d301ae0d7c7d740d380e201bc7dd93e11f4e1d4c2d497310cde3ec204ec0070006026404d807100de3eec159809d01a6020436640d380de01c4319863b0b525cc47d8866f2d623e9a04ec09b1d82579c159873b0be202046b685d502f64b2a04dd5e70ea21cec037806d0136461c36491f303525d1c7348d9b0b6202142fd8ebf1d96152caa684af1d89026600394d90b6a034c80140078566000c39d8007013247cc0018751056601bc03980711f66461c16f808104f502660b881730445001e8f9875100da01cc0388ef71d8e1cecba382df03424a6c5324003a9b2000c0d491f2800702743a8800700061cec037806d080a026427195f72e3a17ec01494a102a2400c06b8ec306be47ca04cc7510e763b1c0ac93d101c2009c39c81b50bf6006c1598098836b01b403980711dee02ec272978703ea16a2003c9f7000601b403981b500e23bdc134826d1d8e001c8f941b5836a09b404e95e8836b02740018ec1036a3ab4af441b5836a579c39d87510401088e040878683eb3c541118eea813b0f2c39d82b30649000e1e5873b05660c9400182b302d6023c1e5873b00de01cc03880990ba65e34b4a82a72bd23eca04cc06f00e6026450981450096061c9b491f105f5026604e809903831e7c4e5409980de01cc04c9368813b1e7c4e1409981321e7c4bd40999162214417d800f8f3e26c2001c16b0112023c1e582810e76003c001809d00de01cc03895c706ca0dacaf48fb305420a6c04c8fa503823efc31f916b1f5608ac0fa88031051026639d816b06d602641ac922c86d7020c04483cb0b9217d44c78853054e17cc67b83ba86b302241b2808f0e7601bc03980712bd23ecc153978d02f20d621b2d2a1065631421acc06f00e601c4af48fb31f2a0a6c7df83f3137e272c4e1889113b90266047806f00e601c404c86e1129e57a47d9829b0e210d56923879d13210d4e9348a1e851f01b403881ed26ea4e5c147435185f60acc4ca4347a6d60bea1a2c06f00e64da48b489f0865b07cc861432780de01b40258163157a1fb2192c081299d0ba64e5926913a107f617680b081f3142c2848f3d01f200b20fbc64703661d943cc81f703fa1e5c85d95432a82049c20b911883fb01740d9876505d242ea0fbc1f70f325fd20fbc647016a1d940fb81fd2a820c862fb97f9268244cc6b6894f143507f60d990ba83ef02d40d986d50db6598a0d9c797034b1d94aa082b3030e07cc3b295ef034a02d436a8273061e1e647b9847e834b0acc0c381f30eca))))) (q (q (q (ReplayFast.packedGroup 6 0x8540548831020259b20b9cd170f3e325a0a8c1170296491c0b9904f1a3e569436a83ab209e2cc405c82b3179a32640a886c12c022df426b8c4c82a32ccc0a84173822e052c92382b303421adc3568bcd1a3e02e45988073119620ec0d795a51a4a0acc2c8873f2d9a2f3459881f124b231342e595bd16fa05cc7aa41af85665b345e68b3103e202e403988cb1076496462695a5235e33e405496011839068608b814b248e1c34ad886e10dbe1e041598bcd1a4a347c5be81f32b4a06842c889e7271a05cc2f682ef0e25068665f959b19b905ce1598bcd0e5e1d742958c1d082a0c3ca394171a50e524a0b0c4b520cd05461598bcd01722cc409983091839052e0a5816102a205c43cc9247192105c63b282b3071630343cc8bab18720c440b88b650ce207cc64a8f7313a6324a0b8c2b317561d941c5841702e105860a582b302e605440b081a10f3230e20d0c6df0eca0acc1c583110f3232441d5817199263dcc0f88b0682b35f143ae8f2f265a552416e80bc829705640b9815102e2052a0bdc5cd1e7105c63b282b3183e58045998647026605c20b9d24702a105660ac960102e602d40a886b32f2505ceb008151016a1d94159838b0daa0eac103813316660c340b8823f03ee3734b6041719792305c68d8309165905863cc8baa82b3580405a894f02a31e6464b409989220264084872d0c5e437c96b414bac0202d20a3d51902a5045e08b87950f3a326208fc3c30a25045e15981170f3a2eaa08bc79d160e166c5039193127232441cb8c9303e2188c4978bf281df1e7c0a240e1816e1d643a880b90d2a0dfc3ae872d0e4a1cc439782b307360c24c129735041e545c012822520460d74056801d0126038487a82952221038622a86b8816f1d643a880b90eba1d6c3a1872d0e4a1cc439782b300be5a0c6198d0f042a0c3c1cd8309304a5cd4012822520460d7405b80bb0f22009c0158f7d18ba350cb9d811708b20d5c7e290b30c4e3d84878883f0a6e0e82069d595023d026e05c85510312176c04d40a5adea0ce204ec1950f21026e6098bc706122ca204cc4550211025615991f311d5022635980a4810b035c5f58ba306fe2bfa040d259293650ba039c6912aa900165dc8a7900f22d4a001c0030f320012038c323035e0efc0b4939480df18ac10f86a92ee501b62b3876a801f07c40c94005800600143ca89e0800b0204001800f123601cc2e7924713aa0acc4bd806f016a26640368961000a0054c1a406d80da01c4a9592c72c6d01be159897b010201cc92389d500de01c4b0086c113620cb44b040818006035c4cc8387127501ce0408002801f01bc03882b312f601cc042800f056625ec92389d503e224ea042c15b0006017492389d481031e5c4e840738006035c1c08998801f430cb0089b08007000c49d82b3000625ec0398999001e258403680712b1607ac96440738006052c0018085134e27441cb87ed112a5be4a6189c32772271a001c00f000601cc159895a80e7000c00780730f3e2592039c003001e02143ce8971248e25a44d3859912ba47ac49685a90c721a4441b88c72aa9000e039808500da01c40408003035606c44a480890fde208c50b805f248e2534a958293126207a404a408981c201ca001c07300de01b40b0806d00e21fbc41183d5010201c400189350fd6211c8b6893701120dec1be91b1126102263f688350102000c49a82b3287a24c2040c06d00e20bb404480810521022604481eb00e606c404c82b3030d0266042808903d207ac0d581ed012a0d544c540958b320e64b2087852be50226176807300de01b4038828b012a2092040c073104a1fc4037806d02c1000e3ce8003056602044c881eb00bd020604295810566000c04c81f303d62532001c085000601b4038808100be0bb414588250fe2269c8d340818566020404c863f01110266498806d013216a4aeb898a813302140b38395176624c44c582ed051d0206042875700e6269c93d83970eea158c3cf832680e70214001891b00e624544d380d280e7000c007891112360acc489890f06fa0c3c036807105da07ac70f400f800603bc0a380ef001e054400782b301de021404d801b013a01cc040815913a2271c8b488ab115a22c441a887f10a202642c9927b07864d4c4cc8edd127626fc320937313aa1ac44f041598566003c07780850136006c04e806f00e61e7c50184ff0b4e22ac41a859324f64d4c4d089490c72288c3ce86b1145d0276037807300da26144bd8187130606c427f8f4e813703bc159800f000601bc039806d013a26144bd8913030e026c27c81b11e9d05460e08a12813b02740778085001e056406b94c32c0205cc0a883471369056604e80ef001e05640b9815102e2272c1be899c82e727cc02589c3068a229c9b84159813a0acc0778081010a003c39d800300de01b40d685890f0e464c2eb837b02e2012c4e1899b02b24dbc4d9417180de01b40b181510fda267441a943c82b3012c4e1899b26e21fb441a8ab70f3a07a411d89fc82a301bc039806d2aa5027607780030139051e069891a81df02143a882b3001e1cec001806f00e601b404080ef0b964e4c3c585d902a222c42d2891f130a26d417d884f0fe2051a0a8c2b3010203bc042873b0b964e4c001806f0fe6214404c815105f6611c4d3897682a301bc0368917028f) (q (ReplayFast.packedGroup 6 0x4f52070c1bf038e1d7a062c0b7014a1cb406286d50d96038424496c502f5038605b80c50daa1cb436580a5029e100c070414f818a02dc05286d50eb61d6439686cb2e622914c1a80c7306a1b543968c1901c2124c8978e8c81c31cb4b6286d50d9649a40ca84990f2244b426d828d14c903163a8875d05e20a3c052926902021d443ac80b9016e1d0c3968725056603842e690810b2e4d5477c957104220312070c30f2ca242f43118419031502de3ae80b5016e029493487510eb633e43ac82b301c25f9c05a80b9051607bc05a8d1281c31d443ae80b50eb202e405b828b014a49a43ad8cf9051e1d0c39282b3029e173414880e10dce4e4c8bd82d10526040414b80a92b562c4a149cc291a0e347c07d8caa81c30294934814f0ea21d6c3ae80b519f202dc3ac80b905161c9414880e1014a55c4052872524d24c6a148c0b524d20acc0db815d2ae24c6a0a7c7510eba02d43ac80b9016e0a2c05292690566053c5ec8bcd2fc606dc5d98bb908fa0574ab88993000a52220aec0b90dc20e6c475823b02b9053e3a8875d016a02dc1488c29029e07c457c4291814a1d443ae80b524d21d6405c80b705161d6c67c81ef8566569c41888eb2879053e3a8875d016a029493480b70eb633e414781ef1852211460140e19a7a30cc6878cb72b9a2e3a05bd2470ea21d6405c80e11a86189c3a880a5248e49a43ad82b3036e1d6405c8cf90eba30ccad38831016e053c5c740b785661d4492381b7055602da070c0a50ea20acc148829301c25f9c05290d10ea21d6c9348cf90eb202e43ae82b3052a30745ac82d107860a5e5ff88eb07de2faa14ac6270e860c3c3ff88db290611ec96b40e1a48e1d743a882b303de2ecc5c682ab01c22d1a149c7512cae1d4405292690eb633e43ac80b905661d743a18293173a2f345dc864315d90a4e31392691a260c3c47687ff119e236c2198b0129050a463a882b32fce1d443ae8d130ea21d6405c825325b10a3e14792472cb61d4414792472b950a3e052926905661d443ae87590eb6055405c8cf9177e302467580a91645031605e93d504ce0312052c75d014a07dc3a885410ea24922146c72d27010a2e31186271a75029605282b30ea254da052c0a50ea25502052d247014a1d442a040a58ea20acc05288eb05161d44591875b16525bdc59c428b8ea21d6413080b8814b1d443ae875b15f2308c609805103e20294604427f808e1594646427184e22f8a067c207019d01be1599363029a01bcb4d425d8b9616344a593b283ff0acc0ff84a084a31d2c1f5423f830e49640a2423b973a085457641b183620d020bad4af02ea1c420d8c0b9031208545ff81b1150506ee64381bb0476321c3cf959d19f908ee86480b883771e7468441558f32011e02397b9008e31f40dd822318fe281c0aa4223808e596a0aac0472f72011c63e815518f2585c12e415598ee088c5f7804718fa0acc5d38b03061e5bb2023cb03008e31dc86381672a85011e1598ba703e2088c0aa8c79008e1a445814047808e2fbc0aa8c790c46192415988cb27462e9a023c04702cf2c0c9238c7702ce07c41598ba682cf08ec63f816717de002447d88c3248e31dc0aa93eb18f1059e11d8c7f0446059c370924718ee055463c834b00ba186414b8ba68477059c37091fc844701445814167a48e31dc5b082b3174e059c63f815518f22c0ca0e88cb1076562c4d38bee82cf1d940308c7702aa31e4347876516c22e9c27794d714ce23ec004415582aa01840aa8c7f248e31dc5d380eb18f602d4185800911f6230c0b3943482ab56d41598ba70d4a518c63b822301ae0f7461a815518fe002447d883324b2059e0f88b0282ab518c1ee8c3502ce39cc63d86e102aa2d82111c6a518ee1d640fb958d18fd06ee4d3825c834f0acca9b41a580a247da0cfc13b0ee101c685d82d280df484c9b1851680db1cf4315876106461ce403683dd00de4ddc038406d8dae18ac19183dd034e4f1a025d24705663f52004c2d901ae1e643cb960100da088c0cf82b3030e08ec0048c9b034a2d9c00d804b050e1e5c3cc8009193606945b3801b00960b3c2fb82b3030e5f143ae80d70ac62a940dd8c8f032e55ca11dd60100da1e5c0cf82d901ae1e6415981870622088c64187470ed636fc03b86d5020e0eac64d8b09074e32720cfc2230f320b6406b9247235e0acc115876b09661d1ca319493190a2ea40ce819f16c508ae3ae95490566491c2b180770d821b543c6871112da081c022861e84470b643b280d72a8253348d78765044655020cfc1f3033d088e87090e280db1d743cb81451e5e1e6416c80d704465524be280bd038e09fc61b874700d9088e8708c34813f1cfc8d5809e843f1cf417a400380063fb2107c0031eed080600185b883eb000c3e841ed80062d3a00bc003002d07062f685e6837b10640f88051062a1c7c390864d2886108a0dcc6052c7106d621e8374835f414c19b4051835e0e1c1c181a106f60acc028859b176d06be15981a101ae0dec47b8b9d0b3601420d0d135037105ce92382ac82a307cca208ab6822f1d4414685ef0c3a1dbcb2a41018566045c0a581511796349c0b996170b2a26346908d1d0c462cbc0f8810119b649ec4978c1a820305cc1598bcb0ea21654b0b8d212caa1a2ca2a837b131a34745978101134e306a080c6230c82) (ReplayFast.packedGroup 6 0x4d640748679017e5d640b58d488213355c9a48e24818b38ac40e8e1c802b1d0439d88eb02121df439e87250e7e049c01e90db028a052c37a8015060249d44c98ddf018e36dc6a68dd71ade134c06280311bb21834484414b824e1c943be90db2bfd05163a0873b0e7a081c00a9540824f1c94bcd41098e4a5e6c08440138e7a1cec39f874100262c6c5e781f119aa341a084d1e9002a4642062c1350189036639e873b201d031639e873b0e82081c06c40bb8e52046c3e740b78e761d040db81f100bd026601e899280970114b2f939e807b02dc025959f01320acc47b803d0096017400488fb106658043cb925d30c902de3b2804b249102660258765034d00f602587652a82012c04c81f7248e567a003c03d000d02660258765008a0acc00488fb1092026405b97c50f1a58041e780bb141e042416582592a6e1e5c06241098daa034ebcf8174818b4bc40a240bb816e0264b0080890096020a05bc76500965502037c6e12f8a0f2c03740998132002447d88c305b2012c3b287970f324e7c05b959f291a10544178126816f1d94aa08797001223ec41980d70566580474a818f0669026602587652a82491c041d0bb0366567a037c00d0bee0b3c17f8083139e0592025c04b00de173c022868480df0114025806f016a1b6c2e792690386436cafc80bb010f099c6b6406fa35e02dc05a9269008a03143ca80870e7a18b403792690131021e0698087016e04247e140c5816e021c06980c50f2a04263b282b31faa0fc47ec86470f32598c8ad8c6d2c6e509c6ff40c5809602dc05a80c5010e3f0a069c0872cb5031639e86d72d8102de043804b001223ec45480b71b4a53241e295c70bb204fc3ca80c50b46475427c8cd6818b49a43ca814a816f0acc04380b71fa9030e00488fb1066035c08481e9031502de0438765040a002447d883301ae4972043c0450096021c0048799008e240444c926911fe08ac34b851c810f55242e79269016a1e3436a809d0f1635b42f793bf0bce07141d88711078a275a025c04b010e5f142e6804521b5027636c85cd140a0b3416382ef018660aa043c08700ba027415992690f32088c5fb8baf192246bc421942a810f02d404382b3009643441e69269008a124421891af1c96574c516409d8eca0acc04e404b85661d94025809d81ae01741c692470189012e159809d029e02740438045016e49a4159830d03d2002447d804b11861e341f193f91faa0b2c3cc815c816f0114032409d808a02dc03282b324d205cc0aa80d3248e0272069c05d061a07a43cc884301a505ce05b804529ca4c5c2f585f707c23b8c05e40b7a35e0c340439269056602dc9238206816f0acc05b82d9013b1d9404e965a816f065447d90e32999021e15980b701ae002447d817b0fae021c0b98fd5032b0c340f488330315021e93480b702e605ec8d7851f010e002447d88930db6466c20a90e30f32011c34b851a83174964845417b82e602dc00488fb10660b6406b87650566596c7ea828724ba01dc6d2820482e71b8405b80452a923cbc536415d84de2eba05bc045016e050e3c6819d0f1502de02e8fc3056602d419f92470cd21d941cd87950f323f548ad805f061232ba022c2b30e4a1d7405280b70122050c022967d029f01743cc8fd5248e2eba022c14301220acc02292471fa901160a1809105663f540a1814f016e0294934872d0e4a0acc60c86d50d9660d410384db008a0c3424c93a9005636e20a1c2b30ea202445db815d17b2491c0a1415d81220acc3a88bb70eb21d740a180b9056605740c5414f812202dc05282b30ea21d743ac872d0e4a42040a780b902f62f640b98c19140a0a640c5cb53176e08ec57688eb04bd05ce3a8817282f71d449238173856659320a7c0910ea20acc0b9814f11f60244147875d0eb61d443a182b31faa4df434580e30c8e19fc3b5414f8e4a029405b90810db2024414792690eba1cb415988491152053c7ea8c190d9611ec323825905662ebc5cb8bc922da4c945d085d907521e420a7c2b30ea202440b940c58f2a0fc2048c2b30ea21d6c3ae80a524d20a3c04880c5248e0272062c0c501221d743ad86472f960244147875d014a031432387990ace07249348c9128562fda062c091051e0294934875d0eb21d6c3a180c5029e159c08081bb09f20bac347879917e2318418790ac829f031404880b7051e02943ae87590eb61c940bd967d061a07a40a7417b818a024414780a50eba1d643ad82b30f3217a40a7c79901a6053c5f68bf110562fe20a7c79907020c3cac48f73107231a41c281ba81a749a46488bf7061e06ba062c091014a491c147926905661d443ae875b013b1e543cc90e322b60fc4a158c96812302dc062875d0cd2053c36b80a5248e1d443ad926919f20a3c39682b301223664a8a8343082a109cb7e8467032a18741cd88eb0cda08b41048af8812302949348101029e02dc062809d014a1c9405b80c50dae59ec0f4875105665bf417b825901221e441e788eb03d21d443ac80b90eba1d0c0c5817b1062034a0bdc83d108e4bc40bd418b818a02dc159967f2ed105ee57f81a517d5024623d80a50e4a02dc06286d72cf6053c14787510e6217643c48091264a02541dc88ab106a034a04ec6d724d20accb7e829f041a484c04e414f818a02dc052872d056610c422a8e4b24f2))) (q (ReplayFast.packedGroup 6 0x164421785d10a561cbc30490f30dce437c26040b782162fea04cc02b071d01f6290807c811f1b340eb838e80f7000c8c2407782662bf2034c0031701015e16682c7015a05648ae40558006041200ac41921f6108a009c6b90ac1002e1a580b5002a0c3402a801303c200f4103801b0016370202ac34b00ba3f0c1a5805d002a0c343cc81e1016a00f486b86d5001642aa00ac1e1069601743b285410696017400a8fc2806718ec013801d1e7a16f41e6402f8b1a401c31d8027003a173436c93550436084413880bc802b0d2c3cc805d00aa2ebca1e834b0f32017402a8015190a0c3c05a8749106220ec48186d12f26324434584ff0ed61e9c2b1862130565b140704015869601743cc839080270d2c097400b8db645241548710800700bc098873b0e8223ac0018563005e004c0958032800700543bd871100d2000c017801508da39547068e490e02017c02881251c39000e00a877b0e22015c72a80151c1a0b246d0802f0e7a1c9c392877f0e761dec3a0806908ca11ac71f8e351c921c040db86b900be198c34480510006002c0c88dd9018a07ac0f882b7170d01a602b873b1ca61cf459d8e55002a383472986fb005e1c9c392868100163764121805e80af01a402b8925002a1dec387802f0e7a1cec3a0813b167623ac710406988da00ba02bc463005d004e02b8e21002a3804017873b0e7e38740348b1b002608dc0c68dcc80d300bc71080150e7a1cec3bd80bb0e2a2cea02bc02f08da38742328e171c36005470087250e761cfc394812b1b76183408d855d1b2e2c6c6d3853505ce320a029c66b00f500d601e8cd8805f00bc00a97d480671df4958402f805e005404c866301b200d40198d531bee36c46f14033806a036404c8663005e005439e877f0ef61d0401982071fde072c02980571bda241cbd940578e76064c38387410ef600543bf873d040e3fbc0e5801d05760c4ca8c866300d21ecc91a97b300ed014e39d803500ae064a01ac0d90132198c01780150efa1cf43bf873b0e7e1dec3a08051016e081c15d8035011e357c6a78d551aa2014c0a28d65017e03a46ad845708c2359c6b087011e8e3f6cc1140e9882a357c22084cf101611c4435812902722a7c6a381851a9502fe6b287410e7a0c4c39f8d592f52119c6cf92251ab635846ae84a307fa5cfc05f886b1a8e222409091511a95023e3a0877b002a1dfc39e82071fde072c00e82bb0626546412782351bda01de6f082c31be60a04331873d0e761cfc0478de725021ecc3de881510ce223c131880b0d7637a422b84611bea37bc3809257044201dc6798d3d0a7a343a047c73d0e7e1d0404740358e8203643bd80150efe1cf401780b7040e3fbc00e82bb0626546402880990e7e354c6fb8de31c0200d4702808fa44a023c07f4035806a1d04331873b00c61ecc91a97d303a1036606c81d700924d4206cc0150066372c0178de3039a354c05b80990cc64b343d992352f6e0862019c73b005e02dc0c9803300af357c3808d6680671cec01780b7032600cc6f687011be900ce04c873b005e02dc0c980d90066198c02b97b481b3375c3808dde816f02dc06c8d4d046a371a06cc2410a5d02de00a8d531b9608bc6f14099805e005439e873b0d722cec6b28e0f1c9a37cc11a8709032500be00a873d0efe1cec39f877b0e8200bc35c8b3b281e02dc6ee82b7013102de00a873d0efe1dec3a081d501d100be01780b7029500be01780d90e7a1d0433e8d651c9a3964027870100be01441208e211bba055410b87e7024e38e46c38e2d0222368a05bc02f01b2198c00a873d0e4e1dfc39d877b0e5204246b28d5f1ace1c0402f80511aaa053c0aa84671a9a0afc15b8d61016e367cb9a8d3d0d960d9ca1d8076829f357c6ad8d59101621bc45d86f2821300bc39e8741009e042471e8e410e02017c02882411c2e374c0aa82170fce049c7178d7d1c4e3674088c4ab032207b2084c281005e198c39e87410222053c0848e3b006a202c43488710f821ef499b97431b12085c6ef4109899e00bc331870100be014408493491c29042639d87410736133c1b183672fbe133c08487010592133c0278191040207d40f6820f00061eac71b88bb09460fdc71884e310021bba0a7ce4f180a38ca088c0150efe1dec0aa82bf056e367c0888dd71c8600cc89f9742822304446ef8e4700665d0c957929282235cd406b82c90e02017c1208dd51b9a1eac40e83671b9e06446c7402f81b2198c00a877f0ef6383c7058d530cfa381c708802f022235d40a582b72e6a035c700881d06ce380c6ca82d50322000c3d5815d1c09044600a8e0f1c1600bc6e5873d0efe1cec39f877b0e8201d415f8098805f005439e873b0e8205540888217040e38140178d7505020c7206cc0150efa1cf43bf877b0e82053c705816503aa055410b82071c0a13246ba80d91fdd05960b28015029e354c39d8dcb0492064a0b2c015029e1c0c705415d9b3e38220a7c14f0df61c1c7274155809a04420a7c155049e053a0aacd5f0e0e00543be873d0efe1dec3a0805f048635340ea8111042e081c02684c91a8a3fbc6ac80d9ae6a12ac16c80d8829f1cec0c9414b8e7a1cec3a0803a828b005411e82371aa5049e00a873d0efe1dec3a081d506ce5cd4074cfef040d02fe39e87412a32081c00a877f0e7e1dec29a844710da) (q (ReplayFast.packedGroup 6 0x491c004806520f6087401e400980ca00243b28fc30f321504360800a80cb00f4159808f040e0192047c0930dae18b49238491007a41ec024808e812702d401e90e101260024acf4093a48e055c1598fd5016a5804061406580660c3202ec5d7016d0026032800901ae0e4c04980b4801301940ab803d021203e418680091e7a01246e8400980ba0b6400488fb1186055c07c830d03d2192438f883305660cc413740f981e200f202ec03d0212019405a80f900b904260328109056600f40ab812101e20c32090c03d00ca18fc0f4831302423cf4782412185b2002447d88c30c9e105401e86ff286a3bfa084c0b503ee024e0a6805c81071b9c084406580ca18fc0418f2d0079019602e80650c7e020c3cc90e1008d019628c803c801701740058bf680af5f4453c402f8a82276493481012ae22aec02b80450242315c0178065185100beab88abb05662f6465592690202276402b812118ae024c5c4802f199650f441b8823167e26240fe4057826e34ec02b8c5724d204045408d0709fe172c2c68cab05662f648708f5518521d0c3ac95af017104de09b85cb0b1a55c4934802f0566093469e80fd0daa0f349718f55028709746c54137aae22aec93481010126315c4ec8cab05660fbc5ec4057aae22aec934810102822a0468384ff005e332c6559177116221448709847185100be2a085cd005e3cb402290bd0dbe01a4aa48056805f150455d926902022764017812118ae01142e68a1c805f1504934858d005e093469e8307023104861598bd919d601140cb4117808a1e3207fc4ff23aa1d2c8ef4093878609342a08d3d229201140a1405985a21b840914041807a33ca00cc599003100a60f98338803300a404989670082464c1bd9353003249a415987650bfa46bca6c85ef0d6e1ad449c846b0606045402c85192fc200ccba682c1022d016600c82b30126259c9a995b91272045435b830308d61ad401484150082464c1bd9269020203fc090813716ea0a0c02c8ac5158e0824566413785660454181919306f6045c02c801103761e7460883691a0903fe60781588127024c014d5b905661d4449c91af216e00ac00f8769005203fa049c09308e1045e02f80c58546267c13b879d15de095c58640938262464a020c019056626341034019803216641598093131a0c4ca6c85eb063100662cc804108e2024c02693530cae0acc18987510416076c0628019087d0316049804d056616649a98657041649a43a88d77018a0512020c0930b32464c9348751056604dc020861f0c3a172c2f58145131a082a049c5990126045c06480c703321d4415993532a1a312cc15861f0bd6172c49c8163216e05620b1c5cb056655fa08bc09303321d442cc908881830a7414c80b681271d4404982b501821e2c2f781c08183024c0ae85992e0a45c4049c5992326024c3c08785056e045c06080ad0bda5362060c599012617342e585cf2c2e030430e85eb26a64d1c159957f263e0562056ce6923e5024e2cc95711aee1d44a6c85ef0bda058c05685e726a6464c0b28783012604b415c40939272464c0498939181e04dc85840938ea24d1c049801f216e11c20b2d2c32391058e72d861e82bb1e0411c41598d6a11c40aad2bd1b5100460088c8b2b620552008cb0505662ea40ae815902aa585c008415d82aa431c6458159131a05520acc79b190505560aa80f1007a32320aacc8d02aa055e019803c82ab32340ab8c8500ba002447d883311860acc5d481550afe0c340f494c482af323401e923d0ca5055618586990d1e322c07581ba8023321400881f100a25b540dd414fa4d20402001c00303fd0536001967c8297000cba24025800600920a2c003029904ee0018180821b000c086413980061e4a097c0030da504ae00196948253000c84041278006278a092c0031491048e00194ce8237000cb3d411980063d42088c00328710426001917a820f000ca5f4105800649c207ec003275103de00182ae81eb000cbc440e980065d5a070c00302f1036600197088177000cade408580064caa03ec003235501d60018738806700cc2c7948f0e6e10bc98091930262482c18d84708067031407880331536040421785d10b2214ac0ab872f00ea1b8c37386d90dbe41ec58792d307ae046432d91870622050412d97991f6e212c42788350fe20cccb85920706f607cc307919480eb164406280f1017601d406c807d020e41ea03ac03301ee03c40628a9b02024c04042818714f22e8c5e3810f24da22c43f9816300ea3e2c08c408581d22a6c21780e10f5e11ec01980f70ba2164429584f50202265c07a85a1115620d419c970b010903d621785d10b2214ac397960c81d310bc07880f501c203dc2e885910a561ccc03e8b9924ee5bf2070c5d1085e10a42c8852b018a02ecaa08edd1f160eac15282b1231252f206cc1f72b3d02de0018786806703c40198003085e17442c580fd2102392c1e1825480670acc54d842f0ba202dc2c881230066401a05bc2b30b22182405b9540818b00bc07e40bf80064e4a05dc003085e1744980859101e2039c07b852b01ea1cbc399873701761b643a28f63017e49e413581dd08aa1eb4a1090b1067a1d4c01d40bf81761b6407a80e717c502ee05d80bf0b2203c403e80f724f600ea05fc42f01e216442e893011f161b7c1728e128177) (ReplayFast.packedGroup 6 0x6540838c4b03665f14ae681ba813f0acc0d783ef01f605641ee81ba80271464022878d002658343d8868b2fed004e28c80452a92185c16685d90f62404c34590fc801f55c428c8003056618fc0aa800300de021c08084f905661894009809f267a17643d880e12c7e1bdc31f800f17ad027e28c80450c261e2a009c087020211f420c8519008a13e4312878b0c3e17642f695f705de1ec4070963f21b21bdc12181928007146402282b3010e009431f85cd00fe1e2c2f6809f082a3ce405f803b257e000c3018012817f0acc02a803a813f146402285cd0f1617b408084f9056600940fa963b3056225c44d82ef118e20ec9f6809f0e061c1437b90e8813f07f40db83f10dce02fc92e815680ff21f4082982b00fe28f40bb89fe81231e7c0bd405791d64962026c07b0099009601297f90201009602b914726fa46bc01280b9056654dc048868b277623acac84057a35e015caa180250172188c1599537012207b4aac864c80af1d6c3c591af0eb61414159801b0c7e164404f80330b3a00948a3809100ae24a409c940f0266038c000906f01d741c4305818880af46bc2ec803303c60acc01280b92a6e0244043847d00ae4eec46088cb23da20ec47594fd0b41015e01280b90d22015a012d1af228e024431b86ad08ae524ca318c1f010e45ccbfc88d90bb2078c08082e101c2550c2c897bf06da0092070d50f2c6a444a048d1af056654dc0f88056811b011c3ce804081135504934810109f20acc0db83f11f2e082410283dd023101be0cc879d034d015e07c879f235e05ca01cc04d00e20acca9b802d2a8257bc01c9247024a00bc07581c703e602e492c862310620944078954280730acc01c804d82b600b40f182b32a6e550437091bf00b20114aa18057010e0134037850d005d01be15995ef2a8654dc016831103c649340b9405793a602243c5870d0f1a02e401789290d160f3c12c95fb28be4bc2026c79f2a8246fcaa1815b00b2040427c82b32a6e00b418881e3010e07dc20b80b90c4e0134286817b005e569c3a681ed10f606e4994404d810e105c05c8627237e01bc9238011041a00bc72b8e50805b03bc0e2400d8dc20f0c006802d0a1a0f848df90e5009a0adc85082bc809b0f0c3709717056646fc02687370e620cac097404d87860242016c3c30dc2003402682b7057a00b401080bb07c20294486979f02fa175a026c061005a00840f483dd009a021c2868057005d013637083211b8100b6030807b01c2051c1e1850d0146546418981d9021600b4046804d0985051e1e180a3001a1b8415e81470656376a0a3c3c32071038624683c3001a00844f683c30d8a028c7898091828e0ef2006c0e100c200341d98f8f012103860308a43053609b404383b300420f0c006850d005e02440bf85d30b92040472b81e31a62550a048c26d0a1a00bc52188eb16aa09a4010800d07ba105c09992610172000410981b103123fd43cf81f101f10086370871107860f84070890c801b0f3c0cd8a43001a0f0c05d82190042452430980910f15008607182fd05fe0b8c0d586e1141a0ffc286800700d200bc043870d017a1a2c2fb816107ea21640f6802082c3070c07c8047034e00440f8816084330acc1e182fd05fe02f4a9b80e1aa924524022400d9486066c9ef875d001a5524486400d8336290c15993df05fe0b8c0d583cf0dc228340ad83cb237e01ec070805902022374a9b86e10432070c07c8047034e1c3400686b3041a57b4017421981ae1b841fa885901de212441992591f364bc202bd53703da56dcaa140098012015a017c009005d01660048058842f002414541b1801206c2109c0090475083e0048600819f0024067420d801209fa002c0090009082e00488408137002404d420180120c7a087c009021d062600481888073002401c40f3801203ca05cc009017107fe004827c83fb0024b2741f7801226e20fac00924d507be0048ca683db002490b41e1801233e20eec0090c69025e004809683b7002416841d5801253fa0e8c0092349073600485748397002468741c9801231220e3c0091a0107160048c428387002465141c1801232da0dfc009197106ee0048c02836700245b941af80122ee20d3c00918dd06660048cd2832b002454e418f80122b0a0c6c00914dd062e0048bb6830b00245d1418180122e720bdc00917fd05e60048c0882e7002459c416b80122dda0b4c009171d05960048b7082c7002469a4159801231120abc00918b905160048bea826f0024623412180122d6208cc009186504360048a988213002457f410380122dea07cc009162503b60048aaa8187002454140b580122c8a049c009154d021e00480871969023e3ae83dd290e0de4a318323078652ec28680bb02d203b40868152810f0acc5d99231011e580400482b3176648c40478c31012633c4a1e883911321e7c6999269020247e4b6d856327d200249348087248e00bc20c8cd100aa0462049d39f00120acc5d98c31061e48c40478a4d24d22a042e581011a1a13fc3a7879d1a86491c05d802f171a07ccae68a75051620c405c91ed107a524ca3181030bb20f3c5a38133040e16841ab907504261312047c00905662ecc62d808715821e7c699926907de0402043d571273d01962838100807b1b6c043400981f20022005d735044a6094bb540098012)))) (q (q (ReplayFast.packedGroup 6 0xbe435b802a80131b840048053009600b405b40578e660dca016c02d0f161b84c1a81750532138c986404b8012014cb0080d7005a1e2c3c681a9001e1acc370868b00060acc3c2804b00ae60d40c185470bf6122410886cf0c420a6c26184150d6e00bc1008ff32a6d012e0048053005a1b84069804b001200b43c5878d03523cf437080030bae17ec2498f048097014c37080032ff2012a029c009000601ec0c18dc0805b1d74146807a8013003c35986e10d16001400182b300121cc43ae875b014a1d4403d800d01720f0ca5d90232e2e04fc8b5810101c604cc07980010426026c0d88c0a8013002403d800f0f1a1adc006400980125e7c3708174801356c401681010f16176400786b3000a02e410b82b3005e023c06b86e10d16000c0ba85f70011012e08981ad00b900b6001808724f6012a004c03d001200b4a9b83110282479407f97cc807b00b4c209536801f1c3436e86d500a6021c370802f0566003c001807b0eba035c0168071007a54da029c00f14fa01ea015c025005d003ec10802b001e000c2c880a48057003c3ad802b0e26001423b9805015e4c6438c402baf26003c3a880870006029491e8713018e0204180400f800a5804007873701b2000cbc9808b248e1c3436f802b0f5a0acc10380d1012a1dcc06780b9005e029c34881ff1db500ae8c182b3040e04cc048400fa9ca5804bc98005056600ac923800f0e2a0c0491480c70192014c09d80851d0a18f403a80f701ba04f2029d79300560acc923820701a2580400292052306029c099906b20e6014c000400fa48e5e4c0159601000a4814a72800301160acc3c191c11e6e01fcbcf80bd0e26031c0078207012502560cf813280570acc92382072c020014a72822700061e341f087130e1a498c52b86df00563a14049c773012308c4101402b8056001409d852708e502061ef879129ca1d6c8f997c500060acc16b80db040e038c05381332096413203fc15322ea037c03f40138d6e004a03fd1d300e901eead8801280af01ec368403d83e640d492c4035812209ca010c5f10201004e92382b3000600bc009802103e254da010c0030405004e01780050172000c0098837118e4eec34882028027000c1599537005e008402886410025008615980570211004e92c8144800b1ab40028712801f460c09940058eb25634356946329260eac16d8003000a5404063853f05f10016159841700061ab4bc98c1f0d4a518ca49802f05b61d640b885f314ae081c0539275000a461c4758087005e004c0079536802723ac043841508e611e448c81352099003e66283110059001615988eb010e000c60f946302220f740f1813320de3b6c25592910009000e00192690042165c03f4003a4d2040400c8013001e0064923802f0026008400c9269037e165c001400fa48e00bc0108519001d00860108035140a015430d8a3d05fa3c2201ac019248e00bc01086c1067e02e4311814d056646bc0099269020206bcbe4894f034e06540dd84ff02b20c3cb25814107a25172010c6d524d20084bee869d006a55243c68127075235b2010c0452a92027436a80450e1a1a2c3c59269235e00640f08013248e00bc15981af2f9204e40d98127037607cca72874f061e271492880b880270064010926902020064043847d002646bc0f080450f1617642d088ab118a1e34aa49247005e0acc04087b1286a00f452040818d165fdc882403d83e202d2009c03d0daa163400c8087248e00bc9348013013d00f600c803d0042021a01ec03d24d2040423e86bb0946020400c875901721d743979269248e0acc4f3938d0e1a1bfcafb8789040e4624053845d025a0254406904281031e344f393270e2100f69c6913b01661c42010c4a3004246bc2519269248e0acc09c803d008a1e2c3c6812712520f7c1d78275138a08a409d80b900f323ac10380a70266257a01ec6d5094649a4bee803d0f161e341828126807b1b542518035a4d24b8c0a140218daa008439680451832172c0608710804349a44a786c122ba552401e4013a48e00bc0129269020218940098093006a01e402281e10f1a02fc010813680f300d40499247005e009493486bb0202004c04086250b9602ec07740358126056c923802f004a49a435d81010026020423e862509460acc01a85cb01de07941b08079020604840b284ff01c101e692381f300f227e201ad247005e078401a816702f257340b54093a48e00bc01292690d76040400980810c4a030c0f0803502ce05e404995cd020e05aa061d247005e009493486bb0202004c040862501f63cb408680ed0186594c0c640fb83b64522077c2b301de00442bf83ef039103be27f80bf038a0514070c74f2b5502fe188814122ee22ac45888d110a21d0ca30925a813f0094001810100fe003c040808705661894520818116fe1d3c27f8f2d1432027c0c2810f062e584a04fc025010e0404001807f001e11f404082b314823cb42e5836101760794002813311d63c2a040c101295e0f743ae80d70566021c312878b0bb206740409763115a236ca1690e103b902065bf81c9020607cc040400f810e189401281bf034e5f242e5800f21c206ea007c4ff056606bcb2595cd109606cc8df80bb032a61840ac4003804a000c0808087001e004cbe482b3035e069c2b58519008a13e4312878d013e) (q (ReplayFast.packedGroup 6 0x19b400ac47108b2103400a964106761db403a4015800a006c93d90c50eda02140a583af0f190036002801b003e5d9449c8437007e0124021847902ba1adc1238e288017006400240078e6e3c4c22583bc800b0014019800680130084032807c800b000c015802500160a04001802b0082001400380450011002e00680030056063c0e080410016009400a8087000a001c0a791af09f20fbc0e5802302ae5804035402580c206da00ac003005605a40058041001a0cbc016802f03fa00a441b8839118e226400a8199000a00940948027079900b60068005000e46bc2b4402b8f3a00aa013c0070566009a015c00d056601140038003021a00140a791af00f61e2cafc85d90356057c0a08205004f01542b4803a804718943138071005d0036ab880048017014402f400980060acc041814f07e2076c0cb81d0800f009c001800702c655c4003800305660fc40e08163029e002c0db83ef031d001e003800d000a002c0438009005e0acc3ce818b004603e2004c00300de0aac0a782b30016021c01580b90eb223ac004879d021a065cb7480468057002c0a7847d2906237c42886270dd6000c159879d0012043443c89f5079e4c5c03d40238d3600f2003c00d00f2021c0058007005a0162003c2b3000d00360718005006e1b6c0a7800d0eb2518c319949310aa015c1f480f4801b0acc00480370072076c00583110172053c001804b0eba065c02c800d005e147c057808d029e00ac01189e88097002c0ed83110172012c02980598f3a03e2029c0b9001a0874017404b829e05040228197008e05e4a0c80b480731b6c140800302565f74025403780160e7401b80392ae200de005839d0566000c1e680050076023c02d40278bfa0012005c037004e01fc03480e300060acc02c8169036e017c0f5800b031e02c441088350671002e002814f00060acc01d830300b206dc0b4805f03d601a4071805d010e11f4005942900a601b2005d6010172000c02f82b3036e0e6c08c800b06110166159879d03161e740b2805900d3000c04b40598f3a03e402c80b900d2000c181807680db4174867806d073501de07182b328c643541ee839a80d3038c00186fd28c60f7403b40598f3a094cb00817a806f000c01b8205010e01a4b00801b056600241e18003000a01bc03d814f2fba13fc23e86e5005e1894035879d02f60c3c3a793290112176402c406b823203840e0406980d20014043806b0dca00bc03f847d000646bc04081d511562254211808c80d7580402282b3078602dc8d7878b0f1a17b40d4861307be02f4035839b01c9020602291af0f160754b0440378502000c15986db004e00241e18037000a17f402580b6806f1b6c1e197dd0009009e00182048043009c19491c703ae3c4cba4401b95020014795834f0eaa15ec04085050a3214b4019801b2c8a03c4073977f06060064b7c9183019a047409681312c92156c2ae9063022a00842fc845d2e92032c0568091018a081c3d48e712f5e227c45187d50f72035401b97591ea64a047314091840e0c0c02f87a91ce25ebc328889f048a1f5401b97591ea63d247a681cf058a398a040d27b0102491c865408185660202045c0032459020693d8113010101c69e080b880bb017436b80708113189c78e94828097011404982b3012200bc045879d031e01040b183f102d207bc0258197040a022408f4093812200bc0d380930386172c02381bd01f1024e3cd81c081230014047c781056618b404585cb008a087a045c5cf00090176159805d0103000c01d407f800601ba03dc20b002101e63ce816480e30f1408d800480bb001402e83df1f79017602e82650f22045c00285ed1c8a279a034c14f000901761e2960f076d0166a4980b880a7167424e404d8b8a0402025c5c3020100f602891e4806b1d340d2402d80a225ca015c01f0131004e0d08ff2801f0144408400d80a25bb2004c003036e001e3ce818a800b5504001c00f00031adc004800f0d16001400182b30172001c0098001248e00bc06b953700e21e7c0f99583047d0006003800100060132003c00102b6003c345800300d20ffc022802b0d6601640068007005e04043c780870bb2550c3d881e28057000400183ff078a01a400280b90012003c34582b30116580492386d5005e048c311802d0056550a016c02d035d00ae08084f9083257ec46088c92a6e00943cf97ab1132083c67a4009800a0accad880b903160024b00924702f600bc13080f8801356c40008003009a003c00980d72b620714159818b000a02e43458165248e00bc31189de800300d4015807b0002028c00482b3001e1a2c00280030d661adc05c802f014e188c9dd88cb107654dcaba807103c61904409817a806b000cad88202805b06cc0a881ba8003003c35b800f0d6600b40018005017200ac004800f0566609405380e30266081c01a906f000211840754035856601e2016c791005a003c35b802b026500b6016802b00f6000c01a878d1282036c39780a50f0a09d489b4035805a0024159802b00f6000c3c687310eb602943a883bf1b22250c91e937704f2009c47180a7069a00d2016c1a3204d00ae0158009248e003c345800305661adc043802f014e035c15994af07ba00f2015c009248e5f143ae800f00060acc36a96010f1a1e2c13d83cd0352138c07e80bd0b56) (ReplayFast.packedGroup 4 0x3c4bbf40558f36014601382b30032014402f8029001601143458055194230844c3802f02dd0156022805100be1e7c020801b03d60ce441b88c7195201cc029c02f195d01465b7800b0c610136001879f0511012e005800300be01263cd879d1611011e1428d2c805700bc015400582920012022cd150009010eb4b80048083281c002403f9de2001201ed58d000900ee9a9800480731db400240378ea20012017c6af000900b63b780048057603c0024029872e0012013d459000900760028593001a1b9429081b5003a07e41e181fa804b164c0024019800a000c00c90768047401489b4021a416001200fc005008e0064033401ba26a0012008c59b000900360029353000a464c29480051e560d3c00685d124f624e402685cb00361464098812d0466081c0108011003d00861f484708023001435b82070606004482e8e7920be028482c4011840e00840c383f300210086308860f20f1007e7fd8ff71cde02847fc400d8a460032008c01119362c245fa8f7919390036294800c802b0d3c002400d800a464c0068131000a0d3c23c876d01d10036002800d1fa21de2006c0050a561e0475994b7001a1e1474b801b1272007c7499347214e02ac0578014803f001435b852b12721e0475994b7001a1e1474b801b02ba0b5ca84824b048e))) (q (ReplayFast.packedGroup 3 0x8c014826906520f0c01080270d16002400381e70a56188420a80190026000200ec015248e0094499801c802b005401b403f8f362fd201bc2b3006e006201cc00b011500de0108591006e00a402180030016022c00081f10072102c01f8623008d00e63cd879d2d2200e464e40018092000202bc02917f90006000805e80ab487c02a402783be009a00dc01b2215015600d9594802f006c00b405180365c7a01cc01b147500ce01c80268063006c1ad402d805a009a014c029004d004e009808a804b00940988026804b146402a805100162b44181802505660054103816d20c2073445187b91cf200cc03180311db2) (q (ReplayFast.packedGroup 2 0xa400580050006001c3cf8056801b006402586230d2207c402a80a909ee13ec27e821503e21a443a6830f0c46106c179800f003620c4027883f119e00d40288031002e19dc25687d90322074c26e89ae8013004401d40078052002c3ce803e8003007c02280f100160054016800d003a0acc019803d004a) (ReplayFast.packedGroup 1 0x566000c015800100160132000c2b30001000e00080030012014c004800b000200bc3cd8c9c8003010401c8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40418 : (runProg 6 (evenMask 217) (s40418,get4 s40418 0) p40418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h64 h69 h74 h76 h84 h96 h100 h104 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s40418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7413,(R u1 Z3 1)⟩,⟨Z909,Z4583,Z909,Z909⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2460 64),Z6494,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z284,Z3677,Z7574,Z284⟩,⟨Z1076,Z4962,Z1076,Z1076⟩,⟨Z1893,(R Z5617 u96 96),Z1893,Z1893⟩,⟨(R Z2661 u119 119),Z6802,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z493,Z3863,(R Z7754 u104 104),Z493⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5116 u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2100 57),Z5800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2888,Z6982,Z2888,Z2888⟩⟩,⟨⟨Z705,Z4278,Z705,Z705⟩,⟨Z1398,Z5294,Z1398,Z1398⟩,⟨Z2274,(R Z6082 u104 104),Z2274,Z2274⟩,⟨(R u126 Z3207 126),Z7281,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7469 u104 104),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4649,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1738 u36 36),Z5491,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2507,Z6562,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z3727,Z7598,(R u7 Z314 7)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨(R Z1923 u69 69),(R Z5635 u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2687 u36 36),Z6837,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u76 Z578 76),Z4095,(R Z7802 u119 119),(R u76 Z578 76)⟩,⟨(R u121 Z1271 121),(R Z5154 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z5829,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7025,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4343,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1464,Z5334,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),Z6218,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z7308,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7494,(R u65 Z64 65)⟩,⟨Z982,Z4695,Z982,Z982⟩,⟨Z1765,(R Z5518 u96 96),Z1765,Z1765⟩,⟨Z2563,(R Z6650 u119 119),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z362 71),Z3775,(R Z7673 u104 104),(R u71 Z362 71)⟩,⟨Z1129,Z5052,Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5732,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6920,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z609,(R Z4150 u84 84),(R (R Z7826 u104 104) u119 119),Z609⟩,⟨(R u74 Z1322 74),(R Z5184 u84 84),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7197 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4430 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1533 126),Z5383,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2347 u125 125),(R Z6330 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,(R Z7348 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3633,Z7518,(R (R Z162 u8 8) u12 12)⟩,⟨Z1044,(R Z4918 u84 84),Z1044,Z1044⟩,⟨(R u100 Z1852 100),(R Z5599 u96 96),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2612,Z6727,Z2612,Z2612⟩⟩,⟨⟨(R u65 Z431 65),Z3818,Z7716,(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5080 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),(R Z6954 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4203 u96 96),(R Z7851 u119 119),(R (R Z676 u30 30) u46 46)⟩,⟨Z1369,(R Z5237 u96 96),Z1369,Z1369⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z7248,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4459 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1595 127),Z5415,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2425 u63 63),Z6402,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3441,(R Z7387 u119 119),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7441,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z4607,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1698 65),Z5471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2464 64),Z6510,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z290,Z3691,(R Z7583 u104 104),Z290⟩,⟨Z1088,(R Z4980 u96 96),Z1088,Z1088⟩,⟨Z1900,(R Z5621 u96 96),Z1900,Z1900⟩,⟨(R Z2665 u119 119),Z6808,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z517 u12 12),Z3875,(R (R Z7762 u104 104) u119 119),(R Z517 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5120 u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),Z5808,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2898 64),Z6993,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4290,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1405,Z5301,Z1405,Z1405⟩,⟨(R u76 Z2278 76),(R Z6098 u119 119),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3256 127),Z7288,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7478 u119 119),(R u65 Z32 65)⟩,⟨Z969,Z4659,Z969,Z969⟩,⟨Z1743,Z5497,Z1743,Z1743⟩,⟨(R u57 Z2522 57),(R Z6582 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3735,Z7628,(R u71 Z319 71)⟩,⟨Z1113,Z5021,Z1113,Z1113⟩,⟨Z1931,(R Z5640 u96 96),Z1931,Z1931⟩,⟨(R u100 Z2695 100),(R Z6858 u104 104),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u76 Z582 76),Z4114,(R Z7809 u104 104),(R u76 Z582 76)⟩,⟨(R u121 Z1279 121),(R Z5163 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2180 74),Z5840,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2952 121),(R Z7029 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4358,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1475,(R Z5343 u96 96),Z1475,Z1475⟩,⟨(R Z2321 u61 61),Z6238,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3324,Z7322,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3591,Z7498,(R u74 (R u65 Z69 65) 74)⟩,⟨Z986,Z4703,Z986,Z986⟩,⟨(R Z1790 u36 36),Z5557,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6674 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z3782,(R Z7678 u104 104),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R (R Z5060 u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u104 104),Z5736,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,(R Z6927 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z632,(R Z4163 u84 84),(R Z7831 u119 119),Z632⟩,⟨Z1336,(R Z5190 u84 84),Z1336,Z1336⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z7202,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z808 u96 96),(R Z4438 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u126 Z1545 126),Z5391,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),Z6354,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z7358,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3644,Z7523,(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1054,Z4927,Z1054,Z1054⟩,⟨(R u100 Z1859 100),(R Z5603 u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2620,Z6754,Z2620,Z2620⟩⟩,⟨⟨(R u74 Z473 74),Z3830,(R (R Z7726 u104 104) u119 119),(R u74 Z473 74)⟩,⟨Z1189,(R Z5084 u84 84),Z1189,Z1189⟩,⟨Z2044,Z5776,Z2044,Z2044⟩,⟨Z2821,Z6961,Z2821,Z2821⟩⟩,⟨⟨Z680,Z4231,Z680,Z680⟩,⟨Z1378,(R Z5241 u96 96),Z1378,Z1378⟩,⟨Z2248,Z6034,Z2248,Z2248⟩,⟨(R u64 Z3090 64),Z7254,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z864,Z4539,Z864,Z864⟩,⟨Z1611,Z5428,Z1611,Z1611⟩,⟨Z2432,Z6422,Z2432,Z2432⟩,⟨Z3449,(R (R Z7391 u104 104) u119 119),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R Z7456 u104 104),(R u1 Z14 1)⟩,⟨Z917,Z4615,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2474 64),(R Z6530 u119 119),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3707,Z7589,(R Z294 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4985 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,(R Z5626 u96 96),Z1908,Z1908⟩,⟨Z2670,Z6814,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z525 76),Z4055,(R Z7768 u119 119),(R u76 Z525 76)⟩,⟨(R u57 Z1242 57),(R (R Z5124 u84 84) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z7010,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4303,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1415 u12 12),(R Z5314 u96 96),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6182,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7298,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R Z7482 u104 104) u119 119),(R u1 Z36 1)⟩,⟨Z974,Z4666,Z974,Z974⟩,⟨(R u100 Z1750 100),Z5504,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),Z6606,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3741,Z7641,(R u71 Z327 71)⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5645 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2703,Z6903,Z2703,Z2703⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R Z4127 u84 84),(R Z7817 u119 119),(R u76 (R u74 Z586 74) 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5170 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,Z5847,Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7178,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z774,(R Z4371 u96 96),Z774,Z774⟩,⟨Z1485,(R Z5347 u96 96),Z1485,Z1485⟩,⟨Z2332,Z6258,Z2332,Z2332⟩,⟨Z3341,Z7336,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R Z7507 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4722,Z990,Z990⟩,⟨(R u100 Z1794 100),Z5567,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2590,Z6690,Z2590,Z2590⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3795,(R Z7692 u104 104),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1146 7),(R Z5066 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2770 u125 125),(R Z6941 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4178 u84 84),(R (R Z7836 u104 104) u119 119),(R Z646 u69 69)⟩,⟨Z1349,Z5205,Z1349,Z1349⟩,⟨Z2232,Z5982,Z2232,Z2232⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7206,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4443 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1554,Z5399,Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z7376 u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3651,Z7527,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z4939 u96 96),Z1062,Z1062⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5608 u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2635,Z6780,Z2635,Z2635⟩⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z3839,Z7734,(R u76 (R u74 Z479 74) 76)⟩,⟨Z1197,(R Z5093 u84 84),Z1197,Z1197⟩,⟨(R (R Z2055 u8 8) u36 36),Z5784,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2849 u63 63),Z6971,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z686,Z4243,Z686,Z686⟩,⟨Z1386,(R Z5245 u96 96),Z1386,Z1386⟩,⟨(R (R Z2266 u12 12) u36 36),Z6050,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3118 u128 128),Z7265,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z879,Z4555,Z879,Z879⟩,⟨Z1623,(R Z5434 u96 96),Z1623,Z1623⟩,⟨(R u127 Z2439 127),Z6438,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7463 u104 104),(R u65 Z19 65)⟩,⟨Z940,Z4635,Z940,Z940⟩,⟨Z1729,Z5484,Z1729,Z1729⟩,⟨(R Z2503 u128 128),Z6546,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z3713,Z7593,(R Z298 u69 69)⟩,⟨Z1104,(R Z4989 u96 96),Z1104,Z1104⟩,⟨(R Z1919 u69 69),(R Z5630 u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,Z6829,Z2677,Z2677⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z4070 u96 96),(R (R Z7790 u104 104) u119 119),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u57 Z1250 57),(R Z5146 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7020,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4319 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z1436 76),Z5323,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2287 76),Z6198,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7303,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R Z7488 u119 119),(R u1 Z42 1)⟩,⟨Z978,Z4682,Z978,Z978⟩,⟨(R u100 Z1754 100),(R Z5513 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),Z6622,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3754,(R Z7668 u104 104),(R u71 Z331 71)⟩,⟨Z1125,Z5044,Z1125,Z1125⟩,⟨Z1959,Z5715,Z1959,Z1959⟩,⟨(R Z2714 u84 84),Z6910,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4138 u84 84) u96 96),(R Z7822 u119 119),(R u76 Z591 76)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5176 u84 84),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7187 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4414,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R Z1496 u125 125),Z5371,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z6302,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,Z7341,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,Z7514,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z4906 u84 84),Z1023,Z1023⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨Z2607,(R Z6710 u119 119),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z424 65),Z3805,Z7706,(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R Z5075 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2806 126),Z6948,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4190,(R (R Z7845 u104 104) u119 119),(R Z651 u69 69)⟩,⟨Z1364,Z5220,Z1364,Z1364⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7227,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4451 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,Z5406,Z1590,Z1590⟩,⟨Z2401,Z6386,Z2401,Z2401⟩,⟨Z3425,Z7380,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z267,Z3670,(R Z7557 u104 104),Z267⟩,⟨(R Z1072 u69 69),Z4950,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5612 u96 96),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2647,Z6795,Z2647,Z2647⟩⟩,⟨⟨(R u74 Z484 74),Z3858,(R Z7743 u104 104),(R u74 Z484 74)⟩,⟨(R Z1206 u8 8),(R Z5100 u84 84),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u57 Z2089 57),Z5794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2884,(R Z6977 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z693,(R Z4262 u96 96),Z693,Z693⟩,⟨Z1393,Z5282,Z1393,Z1393⟩,⟨(R u100 Z2270 100),Z6066,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3123 u128 128),(R Z7273 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z897,Z4575,Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5438 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2446 127),Z6454,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3471,Z7405,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7428,(R u1 Z4 1)⟩,⟨Z910,Z4595,Z910,Z910⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6498,Z2461,Z2461⟩⟩,⟨⟨Z287,Z3679,Z7578,Z287⟩,⟨Z1077,Z4964,Z1077,Z1077⟩,⟨Z1894,(R Z5618 u96 96),Z1894,Z1894⟩,⟨(R Z2662 u119 119),Z6803,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z512,Z3864,Z7757,Z512⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5117 u84 84) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u57 Z2102 57),Z5802,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2895 64),Z6985,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4279,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1399,Z5295,Z1399,Z1399⟩,⟨(R u76 Z2275 76),Z6086,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3208 126),(R Z7285 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z7472,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z4651,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1739 100),Z5492,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),(R Z6566 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3729,Z7606,(R u7 Z315 7)⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨Z1924,(R Z5636 u96 96),Z1924,Z1924⟩,⟨(R Z2691 u36 36),Z6844,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u76 Z579 76),Z4099,Z7804,(R u76 Z579 76)⟩,⟨(R u121 Z1274 121),(R Z5155 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u74 Z2169 74),Z5830,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7026 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z746 71),Z4353,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5338,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6226,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,Z7309,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3579,Z7495,(R u74 (R u65 Z66 65) 74)⟩,⟨Z983,Z4698,Z983,Z983⟩,⟨(R Z1787 u36 36),(R Z5519 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2570,(R Z6654 u104 104),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z363 71),Z3776,Z7674,(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5054,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u104 104),Z5733,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6922,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z620,(R Z4151 u84 84),Z7827,Z620⟩,⟨(R u74 Z1326 74),(R Z5185 u84 84),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2220,Z5869,Z2220,Z2220⟩,⟨Z3018,Z7199,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z797 76),(R Z4431 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 Z1535 126),Z5384,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6334,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z7349,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3635,Z7519,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1046,(R Z4919 u84 84),Z1046,Z1046⟩,⟨(R u100 Z1853 100),(R Z5600 u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2613,Z6750,Z2613,Z2613⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z3823,(R Z7717 u119 119),(R u76 (R u74 Z467 74) 76)⟩,⟨Z1182,(R Z5081 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6957,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4211,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1372,(R Z5238 u96 96),Z1372,Z1372⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z7250,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4462 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1597 127),(R Z5418 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2426 u63 63),Z6406,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3443,(R Z7388 u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3503,Z7442,(R u1 Z10 1)⟩,⟨(R Z914 u84 84),Z4610,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1700 65),Z5474,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),(R Z6514 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z291,Z3692,Z7584,Z291⟩,⟨(R Z1097 u30 30),(R Z4981 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1902,(R Z5622 u96 96),Z1902,Z1902⟩,⟨Z2666,Z6811,Z2666,Z2666⟩⟩,⟨⟨(R Z518 u12 12),Z3881,Z7763,(R Z518 u12 12)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5121 u84 84) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z5809,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2917,Z6995,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z716 7),Z4291,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨(R u100 Z2279 100),Z6170,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7292 u119 119),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R Z7479 u104 104),(R u65 Z33 65)⟩,⟨Z971,Z4661,Z971,Z971⟩,⟨Z1744,Z5499,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6586,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3737,Z7636,(R u71 Z320 71)⟩,⟨Z1114,Z5027,Z1114,Z1114⟩,⟨Z1937,(R Z5641 u96 96),Z1937,Z1937⟩,⟨Z2697,(R Z6869 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4115,(R (R Z7811 u104 104) u119 119),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u121 Z1280 121),(R Z5165 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z5841,Z2183,Z2183⟩,⟨(R u121 Z2953 121),(R (R Z7030 u104 104) u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z758,Z4359,Z758,Z758⟩,⟨Z1476,(R Z5344 u96 96),Z1476,Z1476⟩,⟨Z2323,Z6242,Z2323,Z2323⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3593,Z7499,(R u74 (R u65 Z70 65) 74)⟩,⟨Z987,Z4711,Z987,Z987⟩,⟨Z1791,Z5559,Z1791,Z1791⟩,⟨(R Z2584 u58 58),(R Z6678 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z386 u104 104),Z3783,Z7683,(R Z386 u104 104)⟩,⟨(R u7 Z1141 7),(R Z5062 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6931 u119 119),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z635,(R Z4166 u84 84),(R Z7832 u119 119),Z635⟩,⟨Z1341,(R Z5195 u96 96),Z1341,Z1341⟩,⟨Z2226,Z5970,Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z7203,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z811,(R Z4439 u96 96),Z811,Z811⟩,⟨(R u126 Z1546 126),Z5394,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z6358,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z7359,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3645,Z7524,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1056,Z4931,Z1056,Z1056⟩,⟨(R u100 Z1860 100),(R Z5604 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2623,Z6765,Z2623,Z2623⟩⟩,⟨⟨(R u74 Z476 74),Z3833,Z7727,(R u74 Z476 74)⟩,⟨Z1191,(R Z5085 u84 84),Z1191,Z1191⟩,⟨(R (R Z2052 u8 8) u36 36),Z5777,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2826,Z6965,Z2826,Z2826⟩⟩,⟨⟨(R u74 Z683 74),Z4235,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1379,(R Z5242 u96 96),Z1379,Z1379⟩,⟨Z2254,Z6038,Z2254,Z2254⟩,⟨(R Z3095 u58 58),Z7255,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z875,Z4543,Z875,Z875⟩,⟨Z1612,Z5429,Z1612,Z1612⟩,⟨(R u127 Z2433 127),Z6426,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3451,Z7392,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,Z7458,(R u1 Z16 1)⟩,⟨Z922,Z4623,Z922,Z922⟩,⟨Z1706,Z5479,Z1706,Z1706⟩,⟨Z2484,Z6534,Z2484,Z2484⟩⟩,⟨⟨(R Z295 u69 69),Z3708,Z7590,(R Z295 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4986 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,(R Z5627 u96 96),Z1909,Z1909⟩,⟨Z2671,Z6816,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z529 76),Z4059,(R Z7777 u104 104),(R u76 Z529 76)⟩,⟨(R u57 Z1244 57),(R (R Z5125 u84 84) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),(R Z7015 u119 119),(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1423 76),Z5317,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2284 76),Z6186,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7300,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z7484,(R u1 Z38 1)⟩,⟨Z975,Z4667,Z975,Z975⟩,⟨(R u100 Z1751 100),Z5506,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),(R Z6610 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3750,Z7643,(R u71 Z328 71)⟩,⟨Z1121,Z5039,Z1121,Z1121⟩,⟨Z1955,(R Z5647 u96 96),Z1955,Z1955⟩,⟨(R u100 Z2704 100),Z6905,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R Z4130 u84 84),(R Z7818 u104 104),(R u76 (R u74 Z587 74) 76)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5172 u84 84),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2196,Z5848,Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z7179,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4383,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1487,(R Z5348 u96 96),Z1487,Z1487⟩,⟨Z2334,(R Z6274 u104 104),Z2334,Z2334⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3609,Z7509,(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4723,Z992,Z992⟩,⟨(R u100 Z1796 100),Z5569,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2596,Z6694,Z2596,Z2596⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3799,Z7695,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1148 7),(R Z5070 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6945 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4179 u84 84),(R Z7839 u119 119),(R Z647 u69 69)⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z7207,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z833,(R Z4446 u96 96),Z833,Z833⟩,⟨Z1558,Z5400,Z1558,Z1558⟩,⟨(R u126 Z2393 126),Z6374,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z7377,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,Z7529,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z4942,Z1064,Z1064⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5609 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2637,Z6782,Z2637,Z2637⟩⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z3840,Z7737,(R u76 (R u74 Z480 74) 76)⟩,⟨Z1200,(R Z5096 u84 84),Z1200,Z1200⟩,⟨(R (R Z2056 u8 8) u36 36),Z5786,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R Z2850 u63 63),Z6974,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z687,Z4246,Z687,Z687⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R (R Z2267 u12 12) u36 36),Z6054,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3119 u128 128),Z7266,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z882,Z4559,Z882,Z882⟩,⟨(R u64 Z1626 64),(R Z5435 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 Z2441 127),Z6442,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3458,Z7400,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7464,(R u65 Z21 65)⟩,⟨Z943,Z4639,Z943,Z943⟩,⟨Z1732,Z5485,Z1732,Z1732⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6550 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z3715,Z7594,(R u7 Z308 7)⟩,⟨Z1105,Z5008,Z1105,Z1105⟩,⟨(R Z1920 u69 69),(R Z5632 u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2679,Z6832,Z2679,Z2679⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4071 u96 96),Z7792,(R u76 (R u74 Z574 74) 76)⟩,⟨(R u121 Z1265 121),(R Z5148 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5823,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),(R Z7021 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4331,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5324,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6202,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7304,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,Z7490,(R u1 Z45 1)⟩,⟨Z979,Z4683,Z979,Z979⟩,⟨Z1755,(R Z5514 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2551 121),(R Z6626 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3756,Z7669,(R u71 Z332 71)⟩,⟨Z1126,Z5045,Z1126,Z1126⟩,⟨Z1960,Z5722,Z1960,Z1960⟩,⟨Z2719,Z6911,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4139 u84 84) u96 96),(R Z7823 u104 104),(R u76 Z592 76)⟩,⟨(R u74 Z1317 74),(R Z5178 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2209,Z5858,Z2209,Z2209⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7191,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4415,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1497 u125 125),Z5373,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),Z6310,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,(R Z7342 u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,Z7515,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z4908 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u100 Z1846 100),Z5582,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2608,Z6723,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R Z7713 u104 104),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5077 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5765,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),Z6949,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z652,Z4191,(R (R Z7847 u104 104) u119 119),Z652⟩,⟨Z1365,(R Z5222 u96 96),Z1365,Z1365⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7236,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4454 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1591,Z5410,Z1591,Z1591⟩,⟨Z2402,Z6390,Z2402,Z2402⟩,⟨Z3427,Z7381,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3671,Z7561,(R Z268 u8 8)⟩,⟨(R Z1073 u69 69),(R Z4953 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1871,(R Z5613 u96 96),Z1871,Z1871⟩,⟨Z2648,Z6796,Z2648,Z2648⟩⟩,⟨⟨(R u74 Z485 74),Z3859,(R Z7749 u104 104),(R u74 Z485 74)⟩,⟨(R Z1207 u8 8),(R (R Z5102 u84 84) u96 96),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u57 Z2091 57),Z5796,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2885,Z6979,Z2885,Z2885⟩⟩,⟨⟨(R u74 Z695 74),(R Z4263 u96 96),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨Z2271,Z6070,Z2271,Z2271⟩,⟨(R u126 Z3204 126),Z7274,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z899,Z4578,Z899,Z899⟩,⟨(R u1 Z1666 1),(R Z5439 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,(R Z6474 u104 104),Z2449,Z2449⟩,⟨Z3472,(R Z7406 u104 104),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7437,(R u1 Z5 1)⟩,⟨(R Z911 u84 84),Z4598,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),Z6502,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z288,Z3689,Z7581,Z288⟩,⟨Z1079,(R Z4966 u96 96),Z1079,Z1079⟩,⟨Z1898,(R Z5619 u96 96),Z1898,Z1898⟩,⟨Z2663,Z6804,Z2663,Z2663⟩⟩,⟨⟨(R Z514 u12 12),Z3866,(R Z7759 u104 104),(R Z514 u12 12)⟩,⟨(R Z1231 u84 84),(R (R Z5118 u84 84) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2112 121),Z5804,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2896 64),Z6986,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4283,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1401,Z5296,Z1401,Z1401⟩,⟨(R u100 Z2276 100),Z6090,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3209 126),(R (R Z7286 u104 104) u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,(R Z7473 u119 119),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4654,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1740 100),Z5495,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2512 57),Z6570,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3732,(R Z7607 u104 104),(R u7 Z316 7)⟩,⟨Z1110,Z5017,Z1110,Z1110⟩,⟨Z1925,(R Z5638 u96 96),Z1925,Z1925⟩,⟨Z2693,Z6846,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z580 76),Z4107,Z7806,(R u76 Z580 76)⟩,⟨(R u121 Z1276 121),(R Z5158 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2171 74),Z5833,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2949 121),(R Z7027 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4354,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5341 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6230 u119 119),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,Z7314,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R Z7496 u104 104),(R u65 Z67 65)⟩,⟨Z984,Z4699,Z984,Z984⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2576,Z6658,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z365 71),Z3778,Z7675,(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5057 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u104 104),Z5734,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6925,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z621,(R Z4154 u84 84),Z7828,Z621⟩,⟨(R u74 Z1328 74),(R Z5187 u84 84),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z799,(R Z4434 u96 96),Z799,Z799⟩,⟨(R u126 Z1536 126),Z5385,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z6338,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,Z7353,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3641,Z7520,(R (R Z164 u8 8) u36 36)⟩,⟨Z1051,Z4921,Z1051,Z1051⟩,⟨(R u100 Z1854 100),(R Z5601 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2616,Z6751,Z2616,Z2616⟩⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z3824,(R Z7723 u104 104),(R u76 (R u74 Z469 74) 76)⟩,⟨Z1183,(R Z5082 u84 84),Z1183,Z1183⟩,⟨(R u71 Z2021 71),Z5771,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),(R Z6958 u119 119),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4227,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1373,(R Z5239 u96 96),Z1373,Z1373⟩,⟨Z2243,Z6022,Z2243,Z2243⟩,⟨Z3071,(R Z7252 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z856 65),(R Z4463 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1598 127),Z5424,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2428,Z6410,Z2428,Z2428⟩,⟨Z3445,(R Z7389 u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7443 u119 119),(R u1 Z12 1)⟩,⟨Z915,Z4611,Z915,Z915⟩,⟨(R u65 Z1701 65),Z5476,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6518,Z2472,Z2472⟩⟩,⟨⟨Z292,Z3694,Z7586,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4982 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1903,(R Z5623 u96 96),Z1903,Z1903⟩,⟨Z2667,Z6812,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z522 76),Z3955,Z7764,(R u76 Z522 76)⟩,⟨Z1235,(R (R Z5122 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),(R Z6996 u104 104),(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4299,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1409,Z5308,Z1409,Z1409⟩,⟨(R u76 Z2281 76),Z6174,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7295,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R Z7480 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4662,Z972,Z972⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6594,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3738,Z7637,(R u71 Z321 71)⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5643 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u100 Z2698 100),Z6878,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),(R Z4123 u84 84),Z7812,(R u76 (R u74 Z584 74) 76)⟩,⟨Z1282,(R Z5166 u84 84),Z1282,Z1282⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z7033 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z761,Z4362,Z761,Z761⟩,⟨Z1481,(R Z5345 u96 96),Z1481,Z1481⟩,⟨Z2325,Z6246,Z2325,Z2325⟩,⟨Z3328,Z7332,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,Z7502,(R u65 Z71 65)⟩,⟨Z988,Z4713,Z988,Z988⟩,⟨(R u100 Z1792 100),Z5564,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6682 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3784,(R Z7684 u119 119),Z387⟩,⟨(R u7 Z1143 7),(R Z5063 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u119 119) u125 125),Z6938,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z641,(R Z4167 u84 84),(R Z7833 u104 104),Z641⟩,⟨Z1346,Z5200,Z1346,Z1346⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z7204,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4441 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1547 u96 96),Z5395,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2388 126),Z6362,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7370,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3647,Z7525,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,Z4933,Z1058,Z1058⟩,⟨(R u100 Z1864 100),(R Z5605 u96 96),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2629,Z6767,Z2629,Z2629⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z3835,Z7728,(R u76 (R u74 Z477 74) 76)⟩,⟨Z1193,(R Z5086 u84 84),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u36 36),Z5780,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2832,Z6967,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z684 74),Z4239,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1384,(R Z5243 u96 96),Z1384,Z1384⟩,⟨(R Z2263 u36 36),Z6042,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3106,Z7258,Z3106,Z3106⟩⟩,⟨⟨Z877,Z4546,Z877,Z877⟩,⟨Z1614,(R Z5432 u96 96),Z1614,Z1614⟩,⟨(R u127 Z2435 127),(R Z6430 u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3454,Z7393,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,Z7459,(R u1 Z17 1)⟩,⟨Z926,Z4627,Z926,Z926⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨Z2487,Z6538,Z2487,Z2487⟩⟩,⟨⟨(R Z296 u69 69),Z3710,Z7591,(R Z296 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4987 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1911,(R Z5628 u96 96),Z1911,Z1911⟩,⟨Z2673,Z6823,Z2673,Z2673⟩⟩,⟨⟨Z535,Z4063,Z7780,Z535⟩,⟨(R u57 Z1245 57),(R Z5141 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7016,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4307,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1424,Z5320,Z1424,Z1424⟩,⟨(R u100 Z2285 100),Z6190,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7301,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7485 u119 119),(R u1 Z39 1)⟩,⟨Z976,Z4675,Z976,Z976⟩,⟨(R u100 Z1752 100),(R Z5511 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z6614,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3752,Z7660,(R u71 Z329 71)⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨Z1956,(R Z5648 u96 96),Z1956,Z1956⟩,⟨(R u100 Z2706 100),Z6906,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),(R Z4131 u84 84),Z7820,(R u76 (R u74 Z588 74) 76)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5173 u84 84),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨(R u121 Z2962 121),(R Z7183 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4391,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1490,(R Z5349 u96 96),Z1490,Z1490⟩,⟨Z2336,Z6278,Z2336,Z2336⟩,⟨Z3352,(R Z7338 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,Z7510,(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,(R Z4904 u84 84),Z994,Z994⟩,⟨(R u100 Z1797 100),Z5570,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2599,(R Z6698 u119 119),Z2599,Z2599⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3801,(R Z7696 u119 119),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2800 126),Z6946,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4182 u84 84),(R Z7843 u104 104),(R Z649 u69 69)⟩,⟨Z1362,(R Z5209 u96 96),Z1362,Z1362⟩,⟨Z2234,Z5990,Z2234,Z2234⟩,⟨(R u121 Z3047 121),Z7216,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4447 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1559,Z5401,Z1559,Z1559⟩,⟨(R u126 Z2394 126),Z6378,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7378 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z247,Z3663,(R Z7530 u119 119),Z247⟩,⟨Z1067,Z4945,Z1067,Z1067⟩,⟨(R u100 Z1868 100),(R Z5610 u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2642,Z6793,Z2642,Z2642⟩⟩,⟨⟨(R u76 (R u74 Z481 74) 76),Z3841,Z7739,(R u76 (R u74 Z481 74) 76)⟩,⟨(R Z1203 u8 8),(R Z5098 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨Z2878,Z6975,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z689 74),Z4247,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1390,Z5268,Z1390,Z1390⟩,⟨(R (R Z2268 u12 12) u36 36),Z6058,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3120 u128 128),(R Z7267 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z887,Z4562,Z887,Z887⟩,⟨(R Z1627 u30 30),(R Z5436 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2443 127),(R Z6446 u119 119),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3469,Z7401,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7465,(R u65 Z22 65)⟩,⟨Z958,Z4642,Z958,Z958⟩,⟨(R Z1734 u36 36),Z5486,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6554,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z3716,Z7595,(R u7 Z309 7)⟩,⟨Z1106,Z5010,Z1106,Z1106⟩,⟨(R Z1921 u69 69),(R Z5633 u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2681,Z6833,Z2681,Z2681⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z4083,(R Z7793 u119 119),(R u76 (R u74 Z575 74) 76)⟩,⟨(R u121 Z1268 121),(R Z5150 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5825,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7023,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4339,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7306 u119 119),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7491,(R u65 Z62 65)⟩,⟨Z980,Z4686,Z980,Z980⟩,⟨Z1758,(R Z5515 u96 96),Z1758,Z1758⟩,⟨Z2556,(R Z6634 u104 104),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3757,Z7671,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1127,Z5047,Z1127,Z1127⟩,⟨Z1968,Z5723,Z1968,Z1968⟩,⟨Z2735,(R Z6912 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z597 76),(R Z4146 u84 84),(R Z7824 u104 104),(R u76 Z597 76)⟩,⟨Z1319,(R Z5180 u84 84),Z1319,Z1319⟩,⟨Z2210,Z5860,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7193,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z788,(R Z4426 u96 96),Z788,Z788⟩,⟨(R Z1498 u125 125),Z5375,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z6314,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z7346,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,Z7516,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R Z4914 u84 84),Z1038,Z1038⟩,⟨(R u100 Z1847 100),Z5584,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2610,Z6725,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z428 65),Z3808,Z7714,(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5078 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),Z6952,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z654,Z4195,Z7849,Z654⟩,⟨Z1366,Z5233,Z1366,Z1366⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7243 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4455 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1592 127),Z5412,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2408,Z6394,Z2408,Z2408⟩,⟨Z3428,(R Z7382 u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3674,Z7562,(R Z269 u8 8)⟩,⟨(R Z1074 u69 69),Z4956,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1879,(R Z5614 u96 96),Z1879,Z1879⟩,⟨Z2649,Z6799,Z2649,Z2649⟩⟩,⟨⟨(R u74 Z486 74),Z3861,Z7752,(R u74 Z486 74)⟩,⟨Z1212,(R Z5108 u84 84),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z5797,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2886 64),Z6980,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u74 Z696 74),Z4271,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1395,Z5290,Z1395,Z1395⟩,⟨(R u76 Z2272 76),Z6074,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3205 126),Z7276,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z907,Z4579,Z907,Z907⟩,⟨(R u1 Z1672 1),(R Z5440 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6478,Z2454,Z2454⟩,⟨Z3475,Z7407,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7439 u104 104),(R u1 Z6 1)⟩,⟨(R Z912 u84 84),Z4603,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1695 65),Z5469,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6506,Z2463,Z2463⟩⟩,⟨⟨Z289,Z3690,Z7582,Z289⟩,⟨Z1082,Z4977,Z1082,Z1082⟩,⟨Z1899,(R Z5620 u96 96),Z1899,Z1899⟩,⟨(R Z2664 u119 119),Z6807,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R Z515 u12 12),Z3868,(R Z7761 u104 104),(R Z515 u12 12)⟩,⟨(R Z1232 u96 96),(R (R Z5119 u84 84) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2115 121),Z5805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2897,Z6990,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z713 7),Z4286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1403,Z5300,Z1403,Z1403⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6094,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7287,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,(R Z7474 u104 104),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4655,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1741 100),Z5496,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2518 57),Z6574,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3733,Z7627,(R (R u7 Z317 7) u8 8)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨Z1928,(R Z5639 u96 96),Z1928,Z1928⟩,⟨Z2694,Z6857,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z581 76),Z4111,(R Z7808 u104 104),(R u76 Z581 76)⟩,⟨(R u121 Z1277 121),(R Z5162 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2177 74),Z5835,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u121 Z2951 121),(R Z7028 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4355,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5342 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6234,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7497,(R u65 Z68 65)⟩,⟨Z985,Z4702,Z985,Z985⟩,⟨(R Z1789 u36 36),Z5549,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6670 u119 119),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3780,Z7676,(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5058 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u104 104),Z5735,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2755,Z6926,Z2755,Z2755⟩⟩,⟨⟨Z628,(R Z4162 u84 84),(R Z7829 u119 119),Z628⟩,⟨(R u74 Z1331 74),(R Z5188 u84 84),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R u57 Z3021 57),(R Z7201 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4435 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u126 Z1544 126),Z5388,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z6350,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z7356,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3642,Z7522,(R (R Z165 u12 12) u36 36)⟩,⟨Z1053,(R Z4924 u96 96),Z1053,Z1053⟩,⟨(R u100 Z1858 100),(R Z5602 u96 96),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2619,Z6753,Z2619,Z2619⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z3825,(R Z7725 u104 104),(R u76 (R u74 Z470 74) 76)⟩,⟨Z1187,(R Z5083 u84 84),Z1187,Z1187⟩,⟨(R (R Z2024 u104 104) u119 119),Z5772,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u126 Z2818 126),Z6960,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z679 74),Z4230,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1375,(R Z5240 u96 96),Z1375,Z1375⟩,⟨Z2245,(R Z6026 u119 119),Z2245,Z2245⟩,⟨(R u64 Z3088 64),Z7253,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z859,Z4531,Z859,Z859⟩,⟨(R Z1600 u96 96),Z5427,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2430 127),Z6418,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3446,(R Z7390 u104 104),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3509,Z7451,(R u1 Z13 1)⟩,⟨(R Z916 u84 84),Z4614,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1703 65),Z5477,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2473 64),Z6526,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z293,Z3696,Z7588,Z293⟩,⟨(R Z1099 u54 54),(R Z4984 u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1905,(R Z5625 u96 96),Z1905,Z1905⟩,⟨Z2668,(R Z6813 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z523 76),(R Z4051 u84 84),(R Z7765 u119 119),(R u76 Z523 76)⟩,⟨(R u57 Z1239 57),(R (R Z5123 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5814,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7003,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4302,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1412,Z5310,Z1412,Z1412⟩,⟨(R u100 Z2282 100),Z6178,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7296,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R Z7481 u104 104),Z35⟩,⟨Z973,Z4663,Z973,Z973⟩,⟨(R u100 Z1749 100),Z5503,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),Z6602,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3739,(R Z7638 u104 104),(R u71 Z322 71)⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5644 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u100 Z2700 100),Z6879,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R Z4126 u84 84),(R Z7814 u119 119),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1288,(R Z5169 u84 84),Z1288,Z1288⟩,⟨Z2191,Z5845,Z2191,Z2191⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z768,(R Z4370 u96 96),Z768,Z768⟩,⟨Z1484,(R Z5346 u96 96),Z1484,Z1484⟩,⟨Z2330,Z6254,Z2330,Z2330⟩,⟨Z3339,Z7333,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,Z4715,Z989,Z989⟩,⟨(R u100 Z1793 100),Z5566,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6686 u104 104) u119 119),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,Z7691,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z5065 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u119 119) u125 125),Z6940,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z644,(R Z4170 u84 84),(R Z7834 u104 104),Z644⟩,⟨Z1347,Z5201,Z1347,Z1347⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z7205,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4442 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,Z5397,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6366,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7372 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3649,(R Z7526 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,Z4935,Z1060,Z1060⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5606 u96 96),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2632,Z6779,Z2632,Z2632⟩⟩,⟨⟨(R u76 (R u74 Z478 74) 76),Z3837,(R Z7729 u119 119),(R u76 (R u74 Z478 74) 76)⟩,⟨Z1195,(R (R Z5089 u84 84) u96 96),Z1195,Z1195⟩,⟨(R Z2054 u8 8),Z5781,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2848,Z6969,Z2848,Z2848⟩⟩,⟨⟨(R u74 Z685 74),Z4242,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1385,(R Z5244 u96 96),Z1385,Z1385⟩,⟨(R (R Z2264 u12 12) u36 36),Z6046,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3117,Z7263,Z3117,Z3117⟩⟩,⟨⟨Z878,Z4547,Z878,Z878⟩,⟨(R u64 Z1616 64),(R Z5433 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2437 127),Z6434,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3455,(R Z7394 u119 119),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7462,(R u1 Z18 1)⟩,⟨Z938,Z4631,Z938,Z938⟩,⟨Z1718,Z5482,Z1718,Z1718⟩,⟨(R (R Z2501 u104 104) u128 128),Z6542,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),Z3712,(R Z7592 u104 104),(R Z297 u69 69)⟩,⟨Z1103,(R Z4988 u96 96),Z1103,Z1103⟩,⟨Z1914,(R Z5629 u96 96),Z1914,Z1914⟩,⟨Z2675,Z6825,Z2675,Z2675⟩⟩,⟨⟨Z545,Z4067,(R Z7789 u104 104),Z545⟩,⟨(R u57 Z1248 57),(R Z5145 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z5820,Z2131,Z2131⟩,⟨(R u57 Z2939 57),(R Z7017 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4318 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u76 Z1430 76),Z5321,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6194,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7302 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R Z7487 u119 119),(R u1 Z41 1)⟩,⟨Z977,Z4679,Z977,Z977⟩,⟨(R u100 Z1753 100),(R Z5512 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3753,Z7665,(R u71 Z330 71)⟩,⟨Z1124,Z5043,Z1124,Z1124⟩,⟨Z1957,(R Z5650 u96 96),Z1957,Z1957⟩,⟨(R u100 Z2709 100),Z6909,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4135 u84 84),Z7821,(R u76 Z589 76)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5175 u84 84),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2204,Z5854,Z2204,Z2204⟩,⟨(R u121 Z2963 121),Z7186,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z782 u8 8),Z4411,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1495 u125 125),(R Z5350 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6294,Z2339,Z2339⟩,⟨Z3353,Z7339,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,Z7512,(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,(R Z4905 u84 84),Z996,Z996⟩,⟨(R u100 Z1799 100),Z5575,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2602,(R Z6706 u119 119),Z2602,Z2602⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3803,(R Z7700 u104 104),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u71 Z1158 71),(R Z5073 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),Z6947,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4183 u84 84),(R Z7844 u104 104),(R Z650 u69 69)⟩,⟨Z1363,Z5218,Z1363,Z1363⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨(R u121 Z3048 121),Z7217,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4450 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1574,Z5405,Z1574,Z1574⟩,⟨Z2396,(R Z6382 u104 104),Z2396,Z2396⟩,⟨Z3424,Z7379,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z265,Z3665,Z7554,Z265⟩,⟨(R Z1070 u69 69),Z4946,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5611 u96 96),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2643,Z6794,Z2643,Z2643⟩⟩,⟨⟨(R u76 (R u74 Z482 74) 76),Z3854,Z7742,(R u76 (R u74 Z482 74) 76)⟩,⟨(R Z1205 u8 8),(R Z5099 u84 84),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u57 Z2086 57),Z5793,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2883 64),Z6976,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z692,Z4255,Z692,Z692⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨Z2269,Z6062,Z2269,Z2269⟩,⟨Z3121,Z7272,Z3121,Z3121⟩⟩,⟨⟨Z895,Z4563,Z895,Z895⟩,⟨Z1659,(R Z5437 u96 96),Z1659,Z1659⟩,⟨(R u127 Z2444 127),Z6450,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3470,Z7403,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7467 u119 119),(R u65 Z23 65)⟩,⟨Z961,Z4643,Z961,Z961⟩,⟨(R Z1735 u36 36),Z5490,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6558,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z3725,(R Z7596 u119 119),(R u7 Z310 7)⟩,⟨Z1107,Z5014,Z1107,Z1107⟩,⟨(R Z1922 u69 69),(R Z5634 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2684,Z6835,Z2684,Z2684⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4091,(R Z7798 u104 104),(R u76 (R u74 Z576 74) 76)⟩,⟨(R u121 Z1270 121),(R Z5152 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z5826,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7024,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4342,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,(R Z5327 u96 96),Z1461,Z1461⟩,⟨Z2310,(R Z6214 u104 104),Z2310,Z2310⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7307,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3574,Z7492,(R u74 (R u65 Z63 65) 74)⟩,⟨Z981,Z4687,Z981,Z981⟩,⟨Z1763,(R Z5517 u96 96),Z1763,Z1763⟩,⟨Z2560,Z6638,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z361 71),Z3763,(R Z7672 u119 119),(R u71 Z361 71)⟩,⟨Z1128,Z5049,Z1128,Z1128⟩,⟨Z1969,Z5730,Z1969,Z1969⟩,⟨(R (R Z2740 u54 54) u61 61),Z6919,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z599,(R Z4147 u84 84),(R Z7825 u104 104),Z599⟩,⟨(R u74 Z1320 74),(R Z5181 u84 84),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2212,Z5864,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7195,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4427 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1499 u125 125),Z5380,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z6318,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7517 u104 104),Z141⟩,⟨Z1041,(R Z4915 u84 84),Z1041,Z1041⟩,⟨(R u100 Z1848 100),(R Z5598 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2611,(R Z6726 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),Z3809,Z7715,(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5079 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),Z6953,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4202 u96 96),(R Z7850 u119 119),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1368,(R Z5236 u96 96),Z1368,Z1368⟩,⟨Z2240,(R Z6010 u104 104),Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z7246,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4458 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1594 127),Z5413,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,(R Z6398 u119 119),Z2423,Z2423⟩,⟨Z3430,(R Z7383 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3675,Z7568,(R Z270 u8 8)⟩,⟨(R Z1075 u69 69),Z4959,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1885,(R Z5615 u96 96),Z1885,Z1885⟩,⟨(R Z2660 u119 119),Z6800,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u74 Z491 74),Z3862,(R Z7753 u119 119),(R u74 Z491 74)⟩,⟨Z1224,(R Z5113 u84 84),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5799,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2887 64),(R Z6981 u119 119),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z702,Z4275,Z702,Z702⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨(R u100 Z2273 100),Z6078,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3206 126),(R Z7278 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z908,Z4582,Z908,Z908⟩,⟨(R u1 Z1675 1),(R Z5441 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,(R Z6490 u119 119),Z2459,Z2459⟩,⟨Z3477,Z7412,Z3477,Z3477⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40418 ok40418)
