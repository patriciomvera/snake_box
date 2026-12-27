import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s15978 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412724216084984234060) (lf 90117) (lf 90117)) (lf 7449731143) (lf 3318163) (lf 1053936877918584872)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 6241869909) (lf 3457381) (lf 11543167020)) (node (node (lf 129754184655018) (lf 1071965570347876360) (lf 129754184655018) (lf 129754184655018)) (lf 57731273498697) (lf 963880280480464968) (lf 1026932871938015286)) (node (node (lf 55531042021381) (lf 8560081975002093977638) (lf 55531042021381) (lf 55531042021381)) (lf 131407411994799) (lf 5637668892) (lf 1026943867054456896))) (node (node (node (lf 4630814725) (lf 1080981565829988436) (lf 4630814725) (lf 4630814725)) (lf 131956429357200) (lf 3277079) (lf 524328)) (node (node (lf 35736342749213) (lf 792724802137096230) (lf 35736342749213) (lf 35736342749213)) (lf 123710025195735) (lf 3482023) (lf 7896125292435443646508)) (node (node (lf 1450033) (lf 5905874966) (lf 1450033) (lf 1450033)) (lf 66527500509225) (lf 1080981567373705302) (lf 1026943867054456886)) (node (node (lf 127007083520195) (lf 891809489148756016) (lf 127007083520195) (lf 127007083520195)) (lf 16175145137) (lf 13422362652) (lf 16107044928))) (node (node (node (lf 1269899) (lf 1080990361923141716) (lf 1269899) (lf 1269899)) (lf 52232775721031) (lf 3408193) (lf 131948912214056)) (node (node (lf 95668720124038) (lf 107756703186952) (lf 95668720124038) (lf 95668720124038)) (lf 15772459235) (lf 3441021) (lf 119858310889516)) (node (node (lf 12819194011) (lf 96760244764704) (lf 12819194011) (lf 12819194011)) (lf 131407546245291) (lf 117653515862044) (lf 1035937872303685696)) (node (node (lf 12101532535098123534404) (lf 8560289157077627813956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16510632146) (lf 128649974677532) (lf 117661166649416))) (node (node (node (lf 1302663) (lf 1080981566367072342) (lf 1302663) (lf 1302663)) (lf 66526963769429) (lf 3424597) (lf 125352379449384)) (node (node (lf 11745468587) (lf 1044926379994693640) (lf 11745468587) (lf 11745468587)) (lf 57731273252903) (lf 9060384808) (lf 5637668918)) (node (node (lf 5033746499) (lf 792724797103849508) (lf 5033746499) (lf 5033746499)) (lf 7315497005) (lf 1053936877918584860) (lf 128649974677568)) (node (lf 12249124504285601103884) (lf 1007707) (lf 1053965465221333020) (lf 131954818023496)))) (node (node (node (node (lf 155659) (lf 8855464088253328293964) (lf 155659) (lf 155659)) (lf 13758963857) (lf 3227913) (lf 4295409704)) (node (node (lf 51129505521677) (lf 1080989262948466788) (lf 51129505521677) (lf 51129505521677)) (lf 6510321741) (lf 3408231) (lf 963864884029161516)) (node (node (lf 3288719403) (lf 1044957166320730120) (lf 3288719403) (lf 3288719403)) (lf 66527500755017) (lf 963882479503720524) (lf 123151745450038)) (node (node (lf 125907840344261) (lf 891803991590617126) (lf 125907840344261) (lf 125907840344261)) (lf 13577312605488510992432) (lf 125351036977180) (lf 123153356161088))) (node (node (node (lf 319495) (lf 119854821228628) (lf 319495) (lf 319495)) (lf 5704933395) (lf 3178785) (lf 109959216431144)) (node (node (lf 10625756967207516225552) (lf 882782497342062600) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1843297) (lf 3375481) (lf 8633995055385167888428)) (node (node (lf 62126769446953) (lf 891809487940616214) (lf 62126769446953) (lf 62126769446953)) (lf 132506789388489) (lf 125353654681700) (lf 15033172022)) (node (node (lf 1035945575462789254) (lf 1044931877553242160) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 958547) (lf 1008918473160097820) (lf 8265060189303468556360))) (node (node (node (lf 42334217805837) (lf 15704342612) (lf 42334217805837) (lf 42334217805837)) (lf 103367511405016791359471638) (lf 3547567) (lf 1080981565829988392)) (node (node (lf 26940786663461) (lf 91262015537160) (lf 26940786663461) (lf 26940786663461)) (lf 15504007363) (lf 3383707) (lf 8855464070661142249516)) (node (node (lf 1392794) (lf 1044926379994693664) (lf 1392794) (lf 1392794)) (lf 1071986469458493610) (lf 131948911853596) (lf 1008918473160097856)) (node (node (lf 1663051) (lf 999907975236354118) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 1026938369496236060) (lf 8634085142770878251080))) (node (node (node (lf 1140957193) (lf 128657491050586) (lf 1140957193) (lf 1140957193)) (lf 52232909840411) (lf 3391835) (lf 15435874344)) (node (node (lf 15772016811) (lf 96762929217544) (lf 15772016811) (lf 15772016811)) (lf 131407277777123) (lf 131950455947304) (lf 126450682822710)) (node (node (lf 15235326147) (lf 891809487940616228) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 4295409692) (lf 981902372551442496)) (node (lf 112713566560397) (lf 893021) (lf 1080989262411497500) (lf 1008918473160163404)))) (node (node (node (node (lf 548883) (lf 1053954471044661324) (lf 548883) (lf 548883)) (lf 16175079625) (lf 3244301) (lf 442408)) (node (node (lf 2214846487) (lf 1080990362460094566) (lf 2214846487) (lf 2214846487)) (lf 6241755165) (lf 3441003) (lf 1053936877918748716)) (node (node (lf 11879702695) (lf 891789697939456012) (lf 11879702695) (lf 11879702695)) (lf 62129454227529) (lf 117657073008724) (lf 8053751862)) (node (node (lf 125358017388738) (lf 7305703380186586021930) (lf 125358017388738) (lf 125358017388738)) (lf 141303419363561) (lf 8053587996) (lf 1080989262411497536))) (node (node (node (lf 9740061023700435124228) (lf 1053965465221333076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 14698569923) (lf 3309863) (lf 1080976068271767592)) (node (node (lf 124256223805603) (lf 96760244649992) (lf 124256223805603) (lf 124256223805603)) (lf 1585320401323098144) (lf 3473785) (lf 963864884029325356)) (node (node (lf 1080961229026328720) (lf 909835981346619414) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 131957033582792) (lf 128652189565034) (lf 15704342582)) (node (node (lf 40136939708425) (lf 891820484265033796) (lf 40136939708425) (lf 40136939708425)) (lf 1007715) (lf 1080976068271767580) (lf 963880277192114248))) (node (node (node (lf 94567664820362) (lf 981902374564741206) (lf 94567664820362) (lf 94567664820362)) (lf 135254830145734) (lf 3260743) (lf 1026943867054456872)) (node (node (lf 57727649128487) (lf 108856349065224) (lf 57727649128487) (lf 57727649128487)) (lf 107598678076773038304280612) (lf 117656804573212) (lf 8855491092258906521644)) (node (node (lf 1564735) (lf 891820483057057824) (lf 1564735) (lf 1564735)) (lf 7315742821) (lf 94562295316508) (lf 1080976068271767616)) (node (node (lf 129207314784459) (lf 1044946171204403274) (lf 129207314784459) (lf 129207314784459)) (lf 7986798647) (lf 14362001436) (lf 8855464086054305038408))) (node (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 122610245066907) (lf 3342687) (lf 131949449314344)) (node (node (lf 26941055131685) (lf 909834881834975240) (lf 26941055131685) (lf 26941055131685)) (lf 9076870068535266394278) (lf 963864887317676076) (lf 963880277192015926)) (node (node (lf 1613893) (lf 909835981346619428) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 117653515976732) (lf 1053959967663112256)) (node (lf 13758931085) (lf 2105581) (lf 128650914381852) (lf 1080976068271833164)))) (node (node (node (node (lf 1597603) (lf 1008923970718318676) (lf 1597603) (lf 1597603)) (lf 131956429390024) (lf 3293455) (lf 123151745286184)) (node (node (lf 6375596055) (lf 131957099724906) (lf 6375596055) (lf 6375596055)) (lf 1826911) (lf 3309935) (lf 7527172396562072010796)) (node (node (lf 16040452267) (lf 108856349032470) (lf 16040452267) (lf 16040452267)) (lf 57731139051561) (lf 1106004) (lf 1035945568885194806)) (node (node (lf 56630687899719) (lf 855780692129726512) (lf 56630687899719) (lf 56630687899719)) (lf 16175177961) (lf 963880277192015900) (lf 15435874368))) (node (node (node (lf 106507) (lf 1053967664244621396) (lf 106507) (lf 106507)) (lf 12544308436063486623812) (lf 3457325) (lf 123151745450024)) (node (node (lf 30239724216359) (lf 122052099096584) (lf 30239724216359) (lf 30239724216359)) (lf 6913040483) (lf 3219847) (lf 94566053740588)) (node (node (lf 30239992635415) (lf 127550328864790) (lf 30239992635415) (lf 30239992635415)) (lf 61030076604459) (lf 94560953106460) (lf 109956800512064)) (node (node (lf 57730333745221) (lf 909834882774548548) (lf 57730333745221) (lf 57730333745221)) (lf 111830139851395718072385586) (lf 119852807913500) (lf 13422461000))) (node (node (node (lf 1187975) (lf 1008923972329013334) (lf 1187975) (lf 1187975)) (lf 53332287348809) (lf 3195211) (lf 15033172008)) (node (node (lf 57727112224777) (lf 792724797103849480) (lf 57727112224777) (lf 57727112224777)) (lf 127558718603460) (lf 1105948) (lf 131952938975276)) (node (node (lf 35738221944865) (lf 999907975236206624) (lf 35738221944865) (lf 35738221944865)) (lf 7584194637) (lf 963864884028997660) (lf 119852807913536)) (node (lf 1053962173263995018) (lf 1693419988264583272) (lf 119854821228572) (lf 126457259802696))) (node (node (node (lf 1450129) (lf 128657893703776) (lf 1450129) (lf 1450129)) (lf 999920078253801626) (lf 3514795) (lf 918828887084285996)) (node (node (lf 90673421238059478307651596) (lf 909835981346619400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 9076870067985174806694) (lf 117656804573248) (lf 112155823800374)) (node (node (lf 55530505183301) (lf 122052099637284) (lf 55530505183301) (lf 55530505183301)) (lf 62129856929895) (lf 126450682740764) (lf 1026940568519524416)) (node (lf 5302214727) (lf 17248952545) (lf 983068) (lf 8855401037858544992332))))) (node (node (node (node (node (lf 155653) (lf 8634085144969901506636) (lf 155653) (lf 155653)) (lf 7449862223) (lf 3482023) (lf 1080958476085461032)) (node (node (lf 14698143899) (lf 8855491123045232099428) (lf 14698143899) (lf 14698143899)) (lf 6241869901) (lf 3506533) (lf 900814488306450476)) (node (node (lf 1062946280693907596) (lf 111056580591624) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 57731273498665) (lf 1008916276754251848) (lf 1080976068271767606)) (node (node (lf 112713432342723) (lf 7305793449980110340134) (lf 112713432342723) (lf 112713432342723)) (lf 131957436268718) (lf 117653516058652) (lf 1035951066443415616))) (node (node (node (lf 1105927) (lf 117655797940308) (lf 1105927) (lf 1105927)) (lf 1728595) (lf 3293463) (lf 1026930672914726952)) (node (node (lf 35736342732817) (lf 882798993707925546) (lf 35736342732817) (lf 35736342732817)) (lf 123710025195679) (lf 3359091) (lf 8265060173910305767468)) (node (node (lf 35737416605737) (lf 792724797103849494) (lf 35737416605737) (lf 35737416605737)) (lf 132506789404901) (lf 117656804851798) (lf 1035951066443415606)) (node (node (lf 127008023060679) (lf 8191246178216592326704) (lf 127008023060679) (lf 127008023060679)) (lf 17248952497) (lf 112155823800348) (lf 983104))) (node (node (node (lf 1400971) (lf 15435874388) (lf 1400971) (lf 1400971)) (lf 52232775720983) (lf 3440961) (lf 8053751848)) (node (node (lf 1035923583015338118) (lf 108856349032456) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15369789635) (lf 3473789) (lf 8634085127377715462188)) (node (node (lf 1556650) (lf 792724797103849504) (lf 1556650) (lf 1556650)) (lf 131407411765419) (lf 123151745089564) (lf 109959216431168)) (node (node (lf 12101532535098123517960) (lf 909835982286176326) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 991349) (lf 131948912214044) (lf 8634058121173113978952))) (node (node (node (lf 1433735) (lf 14362280022) (lf 1433735) (lf 1433735)) (lf 66526426865737) (lf 3490133) (lf 15301640232)) (node (node (lf 11611234467) (lf 891806189405683720) (lf 11611234467) (lf 11611234467)) (lf 61029808136231) (lf 117656804573224) (lf 117653516058678)) (node (node (lf 13356277955) (lf 891803990382395428) (lf 13356277955) (lf 13356277955)) (lf 16175177963) (lf 1080958476085461020) (lf 131948912214080)) (node (lf 13758980293) (lf 1007725) (lf 1080987063388209180) (lf 13422755912)))) (node (node (node (node (lf 286731) (lf 1026932873280389196) (lf 286731) (lf 286731)) (lf 16175079629) (lf 3260681) (lf 117653515976744)) (node (node (lf 10478164998020239958042) (lf 131956697071716) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 6510321693) (lf 3457383) (lf 1008900880973955116)) (node (node (lf 3288719399) (lf 76971719704588) (lf 3288719399) (lf 3288719399)) (lf 66527500754985) (lf 1035940073541779532) (lf 125351037141046)) (node (node (lf 112163609419970) (lf 8191246172719034187814) (lf 112163609419970) (lf 112163609419970)) (lf 1657386792662171696) (lf 126450682822684) (lf 15033172032))) (node (node (node (lf 581639) (lf 14630469716) (lf 581639) (lf 581639)) (lf 6107619411) (lf 3277089) (lf 13422362664)) (node (node (lf 2617548835) (lf 891789696731021320) (lf 2617548835) (lf 2617548835)) (lf 53332690018337) (lf 3408249) (lf 8855355984270085161004)) (node (node (lf 132503030849709) (lf 96762929217558) (lf 132503030849709) (lf 132503030849709)) (lf 131957033582820) (lf 15301959780) (lf 1080989262411497526)) (node (node (lf 1646665) (lf 7305793463174249873470) (lf 1646665) (lf 1646665)) (lf 1007735) (lf 1026932871938015260) (lf 8633995070778330677320))) (node (node (node (lf 81000833945388945089052676) (lf 131949449314388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1108007568553951430) (lf 3162439) (lf 14362001448)) (node (node (lf 22542605918217) (lf 93461307228168) (lf 22542605918217) (lf 22542605918217)) (lf 15504007331) (lf 9060024348) (lf 1026915281094344748)) (node (node (lf 4362575917) (lf 891806189405683744) (lf 4362575917) (lf 4362575917)) (lf 1062978719843958954) (lf 8053391388) (lf 1026932871938015296)) (node (node (lf 58829979623499) (lf 1044943972181147718) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 1035945568885194780) (lf 1008916275747618888))) (node (node (node (lf 2214731789) (lf 14630715482) (lf 2214731789) (lf 2214731789)) (lf 104576584825608357357961290) (lf 3473755) (lf 1080992560946429992)) (node (node (lf 15771984035) (lf 999895880608120840) (lf 15771984035) (lf 15771984035)) (lf 135805726957799) (lf 9060679720) (lf 524342)) (node (node (lf 13624729795) (lf 96762929217572) (lf 13624729795) (lf 13624729795)) (lf 16175177957) (lf 109955995058204) (lf 1008923970718318656)) (node (lf 121509793849485) (lf 892989) (lf 15301640220) (lf 1026932871938080844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128656551526476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 15101141137) (lf 3162383) (lf 112155286831144)) (node (node (lf 6375612447) (lf 131956831289446) (lf 6375612447) (lf 6375612447)) (lf 15101305051) (lf 3457387) (lf 1080958476085624876)) (node (node (lf 12819243183) (lf 999876089399148556) (lf 12819243183) (lf 12819243183)) (lf 62129454227497) (lf 123154631229524) (lf 688182)) (node (node (lf 125358017413317) (lf 7305793452179133595690) (lf 125358017413317) (lf 125358017413317)) (lf 16175194345) (lf 524316) (lf 15301640256))) (node (node (node (lf 9740205138888510980100) (lf 1080987063388209236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 51133264076869) (lf 3244331) (lf 112158239719464)) (node (node (lf 55528088969251) (lf 107756703105032) (lf 55528088969251) (lf 55528088969251)) (lf 15101321437) (lf 3506553) (lf 1008900880974118956)) (node (node (lf 131953275027600) (lf 108857557303318) (lf 131953275027600) (lf 131953275027600)) (lf 131957033566408) (lf 15704580202) (lf 16107044918)) (node (node (lf 57730333745223) (lf 8191246189211708604484) (lf 57730333745223) (lf 57730333745223)) (lf 1007699) (lf 112158239719452) (lf 1008916274136907848))) (node (node (node (lf 112159850864778) (lf 8412724221582542372950) (lf 112159850864778) (lf 112159850864778)) (lf 53332287348821) (lf 3293511) (lf 1035951066443415592)) (node (node (lf 57727112241161) (lf 5905874952) (lf 57727112241161) (lf 57727112241161)) (lf 107598678076771388835266596) (lf 125353386082332) (lf 1053936878858616876)) (node (node (lf 35738356211759) (lf 107758045659168) (lf 35738356211759) (lf 35738356211759)) (lf 7315742797) (lf 900814488306286620) (lf 112158239719488)) (node (node (lf 129207314768067) (lf 1044957166320730200) (lf 129207314768067) (lf 129207314768067)) (lf 16577781975) (lf 1008926169741606940) (lf 1026930674257133640))) (node (node (node (lf 3288604689) (lf 8855473106447699329120) (lf 3288604689) (lf 3288604689)) (lf 122610245001371) (lf 3408225) (lf 16107044904)) (node (node (lf 26941055131661) (lf 107758045659144) (lf 26941055131661) (lf 26941055131661)) (lf 8781695141208057757862) (lf 117656804573238) (lf 1008916274136809526)) (node (node (lf 55530505150531) (lf 108857557303332) (lf 55530505150531) (lf 55530505150531)) (lf 15906676909) (lf 119852807667740) (lf 1080981565829988416)) (node (lf 14832738445) (lf 2105565) (lf 15704342556) (lf 112158239785036)))) (node (node (node (node (lf 106663500660870) (lf 1026938369496236116) (lf 106663500660870) (lf 106663500660870)) (lf 123158994157712) (lf 3326223) (lf 126450682822696)) (node (node (lf 12819095707) (lf 15704457322) (lf 12819095707) (lf 12819095707)) (lf 53332690034775) (lf 3408241) (lf 8633977040986658373676)) (node (node (lf 12819226791) (lf 5905842198) (lf 12819226791) (lf 12819226791)) (lf 66528037642313) (lf 981902375571374166) (lf 1080981565829988406)) (node (node (lf 98530627489893313900199942) (lf 7305793455477668479024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177905) (lf 1008916274136809500) (lf 128650914381888))) (node (node (node (lf 352267) (lf 1080989262411497556) (lf 352267) (lf 352267)) (lf 12544308438262509879364) (lf 3522861) (lf 125351037141032)) (node (node (lf 56628540153895) (lf 2416181256) (lf 56628540153895) (lf 56628540153895)) (lf 7181475939) (lf 3375485) (lf 11543412780)) (node (node (lf 34638307581975) (lf 8560172040397571784730) (lf 34638307581975) (lf 34638307581975)) (lf 109412288176133265261609034) (lf 4295295004) (lf 963880277192015936)) (node (node (lf 48933166948361) (lf 8560199085085080240196) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 123151745450012) (lf 8265105225299742343240))) (node (node (node (lf 1302673) (lf 8855464093750886432854) (lf 1302673) (lf 1302673)) (lf 66526963769431) (lf 3457357) (lf 1035953265466703912)) (node (node (lf 57727649128457) (lf 882796790993436680) (lf 57727649128457) (lf 57727649128457)) (lf 129757741859012) (lf 94567060045864) (lf 11543707692)) (node (node (lf 1441187619047702576) (lf 1071965570347876384) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7584194605) (lf 1008900880973791260) (lf 123151745450048)) (node (lf 1679437) (lf 1693419988264583256) (lf 14630469660) (lf 1053952272021405768))) (node (node (node (lf 1812127763) (lf 15033368672) (lf 1812127763) (lf 1812127763)) (lf 990912328639266970) (lf 3375461) (lf 94563637575724)) (node (node (lf 90673421238059478307602444) (lf 108857557303304) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1908841) (lf 128652189450304) (lf 963882476215304246)) (node (node (lf 55531042054213) (lf 7305703377987562766374) (lf 55531042054213) (lf 55531042054213)) (lf 13503521126143666798638) (lf 442396) (lf 1053962166686400576)) (node (lf 6375989323) (lf 17248944352) (lf 94562295316520) (lf 963882478497087564))))) (node (node (node (node (node (lf 286725) (lf 8855446073854818779212) (lf 286725) (lf 286725)) (lf 15101173961) (lf 3514795) (lf 94566053412904)) (node (node (lf 119857371897994) (lf 1053967665184194660) (lf 119857371897994) (lf 119857371897994)) (lf 6241869853) (lf 3539301) (lf 918828887084367916)) (node (node (lf 129753983303820) (lf 122052099637256) (lf 129753983303820) (lf 129753983303820)) (lf 66528037642343) (lf 13422878792) (lf 13690830902)) (node (node (lf 125907571876035) (lf 882796792335859750) (lf 125907571876035) (lf 125907571876035)) (lf 131957436235950) (lf 119852807749660) (lf 1053965465221333056))) (node (node (node (lf 73735) (lf 14362001492) (lf 73735) (lf 73735)) (lf 5839167571) (lf 3391773) (lf 1035937872303685672)) (node (node (lf 53330676293661) (lf 96765278355504) (lf 53330676293661) (lf 53330676293661)) (lf 123160269373598) (lf 3391859) (lf 8412634126500250615852)) (node (node (lf 62125695672361) (lf 891803990382395414) (lf 62125695672361) (lf 62125695672361)) (lf 128108608659657) (lf 14362402902) (lf 1080987063388209206)) (node (node (lf 963880284776317062) (lf 8781541988576371720240) (lf 963880284776317062) (lf 963880284776317062)) (lf 9445818464107210014896) (lf 963882476215304220) (lf 918844280784126024))) (node (node (node (lf 1663115) (lf 1080992560946430036) (lf 1663115) (lf 1663115)) (lf 48934106488855) (lf 3506497) (lf 688168)) (node (node (lf 126455045701766) (lf 5905842184) (lf 126455045701766) (lf 126455045701766)) (lf 15369789603) (lf 3506557) (lf 123156845821996)) (node (node (lf 1556634) (lf 891803990382395424) (lf 1556634) (lf 1556634)) (lf 1071986469458690250) (lf 126450682626076) (lf 13422362688)) (node (node (lf 13490512069) (lf 8191264204709729747014) (lf 13490512069) (lf 13490512069)) (lf 958565) (lf 688156) (lf 981894677983346760))) (node (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (lf 66526963769417) (lf 3359063) (lf 1080990361923141672)) (node (node (lf 129204227498147) (lf 882802288551657480) (lf 129204227498147) (lf 129204227498147)) (lf 108203214782563847118798886) (lf 125353386082344) (lf 123151745286198)) (node (node (lf 13624713411) (lf 91265370996772) (lf 13624713411) (lf 13624713411)) (lf 15906726117) (lf 94566053412892) (lf 8053751872)) (node (lf 14832738507) (lf 1007709) (lf 15033171996) (lf 963882476215369804)))) (node (node (node (node (lf 548875) (lf 125358016593996) (lf 548875) (lf 548875)) (lf 15101173905) (lf 3293449) (lf 125351036895272)) (node (node (lf 10478164998020239958028) (lf 15301804132) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 6241820749) (lf 3359083) (lf 1026915279751872556)) (node (node (lf 7449485359) (lf 7305793435686459179020) (lf 7449485359) (lf 7449485359)) (lf 57731273269289) (lf 112159246712908) (lf 126450682986550)) (node (node (lf 1026932878649893058) (lf 999890383050309670) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1657386792662138928) (lf 128649974513692) (lf 1035953265466703936))) (node (node (node (lf 1368199) (lf 1026943867054456916) (lf 1368199) (lf 1368199)) (lf 14698602707) (lf 3162407) (lf 112155823800360)) (node (node (lf 2885984291) (lf 909804095508938760) (lf 2885984291) (lf 2885984291)) (lf 1585320401457348696) (lf 3424633) (lf 918828890037256236)) (node (node (lf 132503030833297) (lf 891820483057057814) (lf 132503030833297) (lf 132503030833297)) (lf 1080992019110461640) (lf 126452897874022) (lf 15301640246)) (node (node (lf 48933166964805) (lf 891817185730150462) (lf 48933166964805) (lf 48933166964805)) (lf 974947) (lf 1035940071326973980) (lf 918844283200045128))) (node (node (node (lf 81000834017446539126980612) (lf 16107044948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 122060220809414) (lf 3211591) (lf 119854821228584)) (node (node (lf 57727112241189) (lf 96760244764680) (lf 57727112241189) (lf 57727112241189)) (lf 1876069) (lf 112155286536203) (lf 125355869110316)) (node (node (lf 4362575901) (lf 891809487940616224) (lf 4362575901) (lf 4362575901)) (lf 1941613) (lf 327708) (lf 1035940071326974016)) (node (node (lf 99739700883462732043010058) (lf 8560289158177139441734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447) (lf 1053959967663112220) (lf 123158724870216))) (node (node (node (lf 3288473613) (lf 8634103170363527299168) (lf 3288473613) (lf 3288473613)) (lf 104576584816600607743361050) (lf 3277151) (lf 128650914381864)) (node (node (lf 8633859947400709554314) (lf 1044931877552914440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 131407277777063) (lf 8053391371) (lf 918844280247222326)) (node (node (lf 15235342531) (lf 1044931877552914468) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 112155286749212) (lf 1026938369496236096)) (node (lf 14832738501) (lf 761917) (lf 1080990361923141660) (lf 1035940071327039564)))) (node (node (node (node (lf 1335431) (lf 1080976068808933452) (lf 1335431) (lf 1335431)) (lf 16174882961) (lf 3244303) (lf 5637668904)) (node (node (lf 2080595991) (lf 15436021862) (lf 2080595991) (lf 2080595991)) (lf 14832853197) (lf 3506539) (lf 94566053576748)) (node (node (lf 11745452199) (lf 1044912086343942156) (lf 11745452199) (lf 11745452199)) (lf 66527500738633) (lf 126452897726548) (lf 1008923970718318646)) (node (node (lf 1630279) (lf 882798991359115306) (lf 1630279) (lf 1630279)) (lf 17248952559) (lf 918844280247222300) (lf 1053968763756265536))) (node (node (node (lf 9740205152082650513412) (lf 123153356161108) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 102762974726248130400632900) (lf 3391789) (lf 13690830888)) (node (node (lf 55528357437477) (lf 108856348950536) (lf 55528357437477) (lf 55528357437477)) (lf 17248821471) (lf 3539321) (lf 1053936877918912556)) (node (node (lf 131953275011216) (lf 1044943972181000214) (lf 131953275011216) (lf 131953275011216)) (lf 61030211084363) (lf 16107233392) (lf 983094)) (node (node (lf 48933166964745) (lf 8560181070686570725444) (lf 48933166964745) (lf 48933166964745)) (lf 811091) (lf 13690830876) (lf 1053952271081701448))) (node (node (node (lf 112161729912970) (lf 8486511197877514797142) (lf 112161729912970) (lf 112161729912970)) (lf 48934106603593) (lf 3408201) (lf 1053965465221333032)) (node (node (lf 26940786647049) (lf 127550328438792) (lf 26940786647049) (lf 26940786647049)) (lf 1062977070778040516) (lf 126452897726492) (lf 128654404042796)) (node (node (lf 12819218590) (lf 909835981346619424) (lf 12819218590) (lf 12819218590)) (lf 7315742765) (lf 918828887084204060) (lf 13690830912)) (node (node (lf 981896882577490058) (lf 1071984262045827160) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577773782) (lf 1026940568519524380) (lf 125357748158536))) (node (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 999920078253867210) (lf 3440993) (lf 983080)) (node (node (lf 26941055082509) (lf 999906875724562440) (lf 26941055082509) (lf 26941055082509)) (lf 9076843046387410583718) (lf 1105974) (lf 109959216431158)) (node (node (lf 55531042021443) (lf 999907975236206628) (lf 55531042021443) (lf 55531042021443)) (lf 15906480301) (lf 123151745204252) (lf 14362001472)) (node (lf 15906480269) (lf 1941725) (lf 131949449314332) (lf 13690896460)))) (node (node (node (node (lf 872488965) (lf 1035945568885194836) (lf 872488965) (lf 872488965)) (lf 131955087179920) (lf 3162391) (lf 128649974513704)) (node (node (lf 14966579355) (lf 16107110512) (lf 14966579355) (lf 14966579355)) (lf 12913153249393756454942) (lf 3441009) (lf 109962706092076)) (node (node (lf 16040452263) (lf 96760244764694) (lf 16040452263) (lf 16040452263)) (lf 66528037642281) (lf 1008923973335646294) (lf 14362001462)) (node (node (lf 98531217821735768159698950) (lf 882802289893998640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17248952553) (lf 1026930672914726940) (lf 15704342592))) (node (node (node (lf 614411) (lf 125352379449428) (lf 614411) (lf 614411)) (lf 12544308438262711230532) (lf 3359031) (lf 126450682986536)) (node (node (lf 88858040197222780681601030) (lf 91262015504392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7181492323) (lf 3391869) (lf 8265105209906579554348)) (node (node (lf 11437512784544503578662) (lf 891797394520850458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 109412288176133265261609002) (lf 112155286634524) (lf 1008916274136809536)) (node (node (lf 57729259970569) (lf 999906875724726340) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 125351037141020) (lf 8634040106774604464200))) (node (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 66526426882121) (lf 3490125) (lf 1053967664244621352)) (node (node (lf 1400875) (lf 891803990382395400) (lf 1400875) (lf 1400875)) (lf 129757943210180) (lf 9060220968) (lf 109955995140150)) (node (node (lf 1441187619047702560) (lf 122052099637280) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7315693645) (lf 1026915279751708700) (lf 125351037141056)) (node (lf 12249124504285601153092) (lf 1693419988130267224) (lf 1026943867054456860) (lf 128656283091016))) (node (node (node (lf 10256632915856606773254) (lf 8855473108646722584676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1810525) (lf 3391845) (lf 1008900880973873196)) (node (node (lf 97318390292621) (lf 999907975236206600) (lf 97318390292621) (lf 97318390292621)) (lf 62129454243941) (lf 9060679744) (lf 981896874993221686)) (node (node (lf 55531042086981) (lf 792724799788285990) (lf 55531042086981) (lf 55531042086981)) (lf 132507192090855) (lf 109955995140124) (lf 119854821228608)) (node (lf 7449731147) (lf 3227907) (lf 94563637493800) (lf 8855419052257054507084))))) (node (node (node (node (node (lf 548869) (lf 8634103159368411021388) (lf 548869) (lf 548869)) (lf 16174915785) (lf 3178761) (lf 11543085096)) (node (node (lf 18143888236557) (lf 128658162139236) (lf 18143888236557) (lf 18143888236557)) (lf 6510321749) (lf 3359079) (lf 94563637657644)) (node (node (lf 129754184654988) (lf 127550328864776) (lf 129754184654988) (lf 129754184654988)) (lf 62129454243881) (lf 13422911560) (lf 117653516222518)) (node (node (lf 125907840311491) (lf 7453376409769309945894) (lf 125907840311491) (lf 125907840311491)) (lf 1974385) (lf 123151745286172) (lf 1080987063388209216))) (node (node (node (lf 188423) (lf 1008926169741606996) (lf 188423) (lf 188423)) (lf 6107603027) (lf 3490077) (lf 1080973869248479272)) (node (node (lf 10625756950164884652048) (lf 107760394633284) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 123160269340830) (lf 3252619) (lf 8486421102795223040044)) (node (node (lf 62126769446957) (lf 91265370996758) (lf 62126769446957) (lf 62126769446957)) (lf 132506789404873) (lf 15033491552) (lf 123153356161078)) (node (node (lf 1035937878814244998) (lf 999895880608448560) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 958563) (lf 981896874993221660) (lf 7896125307828606435400))) (node (node (node (lf 1155085) (lf 128650914381908) (lf 1155085) (lf 1155085)) (lf 52232641372183) (lf 3522881) (lf 1008923970718318632)) (node (node (lf 126455515504774) (lf 127550328406024) (lf 126455515504774) (lf 126455515504774)) (lf 15772475619) (lf 3539325) (lf 8634103141776224976940)) (node (node (lf 12752076954) (lf 91265370996768) (lf 12752076954) (lf 12752076954)) (lf 1071986469458690218) (lf 128649974317084) (lf 112155823800384)) (node (node (lf 127556839325892) (lf 8781560015069509140550) (lf 127556839325892) (lf 127556839325892)) (lf 958549) (lf 1008923970718318620) (lf 119860189937736))) (node (node (node (lf 783713206245867654) (lf 1053962167626055770) (lf 783713206245867654) (lf 783713206245867654)) (lf 1794139) (lf 3359067) (lf 126451891093544)) (node (node (lf 15772000427) (lf 891809487940616200) (lf 15772000427) (lf 15772000427)) (lf 108203214755541699262988326) (lf 126452897726504) (lf 125351036977206)) (node (node (lf 14161584323) (lf 1044926379994693668) (lf 14161584323) (lf 14161584323)) (lf 15906726093) (lf 11543085084) (lf 688192)) (node (lf 15906480331) (lf 1007677) (lf 1053967664244621340) (lf 981896874993287244)))) (node (node (node (node (lf 286739) (lf 8855491109851092566092) (lf 286739) (lf 286739)) (lf 16174915729) (lf 3178765) (lf 131948911968296)) (node (node (lf 1302559) (lf 128658296356966) (lf 1302559) (lf 1302559)) (lf 6241820701) (lf 3391851) (lf 1035922479140831276)) (node (node (lf 7449468971) (lf 882782498684698636) (lf 7449468971) (lf 7449468971)) (lf 66528037642341) (lf 117656804573268) (lf 131948912214070)) (node (node (lf 125357748953282) (lf 1044926379995103270) (lf 125357748953282) (lf 125357748953282)) (lf 1657386792527921200) (lf 131948912050204) (lf 1053967664244621376))) (node (node (node (lf 1630343) (lf 1035951066443415636) (lf 1630343) (lf 1630343)) (lf 14430134467) (lf 3227943) (lf 963882476215304232)) (node (node (lf 11476983971) (lf 76971719622664) (lf 11476983971) (lf 11476983971)) (lf 12986944728738600517664) (lf 3449251) (lf 112161729380396)) (node (node (lf 131953275027628) (lf 107758045659158) (lf 131953275027628) (lf 131953275027628)) (lf 128108541542600) (lf 15436144742) (lf 15435874358)) (node (node (lf 57729259987013) (lf 7453376426261984362564) (lf 57729259987013) (lf 57729259987013)) (lf 974931) (lf 1053954470104891420) (lf 112163608428616))) (node (node (node (lf 112711552868493) (lf 983124) (lf 112711552868493) (lf 112711552868493)) (lf 135254360342726) (lf 3227975) (lf 14630469672)) (node (node (lf 26940786663433) (lf 107756703219720) (lf 26940786663433) (lf 26940786663433)) (lf 107598678076773038304280644) (lf 5637373959) (lf 126455380754476)) (node (node (lf 4094009373) (lf 1044931877552914464) (lf 4094009373) (lf 4094009373)) (lf 7584194667) (lf 94561624227868) (lf 1053954470104891456)) (node (node (lf 120410282221763) (lf 8781650087062056714310) (lf 120410282221763) (lf 120410282221763)) (lf 7986798679) (lf 1080981565829988380) (lf 8486529204579442917448))) (node (node (node (lf 2214731785) (lf 8855464099248444571744) (lf 2214731785) (lf 2214731785)) (lf 122610379350171) (lf 3318163) (lf 15704342568)) (node (node (lf 1417261) (lf 891820483057057800) (lf 1417261) (lf 1417261)) (lf 9076870068535266394310) (lf 1105960) (lf 109956800512054)) (node (node (lf 14161633475) (lf 107758045659172) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 5637586972) (lf 1035945568885194816)) (node (lf 15906480325) (lf 14020074998952721350716) (lf 15435874332) (lf 1053954470104957004)))) (node (node (node (node (lf 1597575) (lf 13691191372) (lf 1597575) (lf 1597575)) (lf 16175079569) (lf 3260687) (lf 117653516058664)) (node (node (lf 4228112407) (lf 1080992561483350122) (lf 4228112407) (lf 4228112407)) (lf 15101305037) (lf 3285391) (lf 11543248940)) (node (node (lf 12819226795) (lf 96760244731926) (lf 12819226795) (lf 12819226795)) (lf 66527500738601) (lf 9060679764) (lf 1026938369496236086)) (node (node (lf 56630151028807) (lf 7453376411968333201450) (lf 56630151028807) (lf 56630151028807)) (lf 16175194289) (lf 109956800512028) (lf 1080990361923141696))) (node (node (node (lf 9740205152083120300038) (lf 15033172052) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12544308438262711230546) (lf 3440941) (lf 117653516222504)) (node (node (lf 55528088969221) (lf 5905760264) (lf 55528088969221) (lf 55528088969221)) (lf 140752589668572) (lf 3187075) (lf 1080958476085788716)) (node (node (lf 3691405331) (lf 122052099637270) (lf 3691405331) (lf 3691405331)) (lf 61030076801099) (lf 1106040) (lf 918844280247222336)) (node (node (lf 57729259986953) (lf 8781541999571487998020) (lf 57729259986953) (lf 57729259986953)) (lf 679987) (lf 117653516222492) (lf 109959216529480))) (node (node (node (lf 81605370723245044590002182) (lf 8855446079352376918102) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 66526426882133) (lf 3457353) (lf 1080987063388209192)) (node (node (lf 57727649128485) (lf 765703198936973320) (lf 57727649128485) (lf 57727649128485)) (lf 129757943210210) (lf 9060679708) (lf 1080958476622889004)) (node (node (lf 35738356162593) (lf 108857557303328) (lf 35738356162593) (lf 35738356162593)) (lf 7584194661) (lf 94563637493788) (lf 117653516222528)) (node (lf 1053954476615417994) (lf 13872496543863466164312) (lf 1053962166686400540) (lf 1035937873511891016))) (node (node (node (lf 1187981) (lf 8855491120846208843872) (lf 1187981) (lf 1187981)) (lf 999920078253867162) (lf 3490145) (lf 94562295398444)) (node (node (lf 90673421238059478307651620) (lf 1044942872669356040) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076870068535266164902) (lf 9328820288) (lf 13422362678)) (node (node (lf 46734412161093) (lf 1071965570347876388) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 125351036895260) (lf 1008926169741606976)) (node (lf 8707854107422429315212) (lf 17181802716) (lf 16107044892) (lf 8412679180088710447180)))) (node (node (node (node (lf 2483101701) (lf 1053959967663112276) (lf 2483101701) (lf 2483101701)) (lf 131956429389968) (lf 3227927) (lf 8053588008)) (node (node (lf 14966841503) (lf 76974069055500) (lf 14966841503) (lf 14966841503)) (lf 12913153249393488019486) (lf 3457393) (lf 918828887621337132)) (node (node (lf 16040583343) (lf 108856349065238) (lf 16040583343) (lf 16040583343)) (lf 62129453998121) (lf 1008923973604081750) (lf 14630469686)) (node (node (lf 118210990497987) (lf 7453376415266868084784) (lf 118210990497987) (lf 118210990497987)) (lf 141303419314353) (lf 109959216431132) (lf 131949449314368))) (node (node (node (lf 1155211) (lf 15301640276) (lf 1155211) (lf 1155211)) (lf 1761367) (lf 3350935) (lf 128649974677544)) (node (node (lf 88859811084653856798556166) (lf 96760244731912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15504023779) (lf 3416479) (lf 8855401020266358947884)) (node (node (lf 11437512780695877238806) (lf 91262015537184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 109412288167125515646877738) (lf 5637472284) (lf 1026930672914726976)) (node (node (lf 57730333745161) (lf 1044942872669519940) (lf 57730333745161) (lf 57730333745161)) (lf 1859795) (lf 126450682986524) (lf 963880279473832008))) (node (node (node (lf 1302667) (lf 1053959968602800214) (lf 1302667) (lf 1302667)) (lf 53332287332425) (lf 3391829) (lf 1080989262411497512)) (node (node (lf 10994466657705893576714) (lf 91265370996744) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1892455) (lf 112159246352424) (lf 112155286831158)) (node (node (lf 1441187618913386528) (lf 127550328864800) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7315693613) (lf 1035922479140667420) (lf 126450682986560)) (node (lf 100344827939107644646129676) (lf 1007723) (lf 1035951066443415580) (lf 1080973869785677896))) (node (node (node (lf 10256777031044682629126) (lf 1035953266674679908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6510321755) (lf 3424613) (lf 1080958476085542956)) (node (node (lf 96768634470540) (lf 1044943972181000200) (lf 96768634470540) (lf 96768634470540)) (lf 66527500755045) (lf 1105984) (lf 1008918473160097846)) (node (node (lf 55530505150469) (lf 8191147093527231856678) (lf 55530505150469) (lf 55530505150469)) (lf 132507192090799) (lf 112155286831132) (lf 14630469696)) (node (lf 6375989319) (lf 3260675) (lf 963864884028997672) (lf 981896877006602316))))))
set_option maxRecDepth 524288 in
private def p15978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250a540c2bf05e9002e085800a881b042c206494f8b92096c2ee4949929e033c4a4448d83d205940ea446b891a11aa53fc4ab08fa0b3a53cc35d14f129f60bd8a7b85760b3a53cc179062a0b3a53ac14f14e929de0e881f694db0afc5364a7586c20124251845b03c129ce1bc82bd067506160c2801a94e30d7c0a580b5024603ea262c04500861312537c3c304ca0a2c5304a6d864a0b52535c463046929a61468a6094cf0dac1fb4a65857e0b5a531c03f00860dcc0824a61940a0ffa02fc05f008a010422782a704f1284e1e18a1294bf0aec1684a139426297618e83d894b7089c11b42e985d20f0224fc49f094529662518481059d295e23184b313b9113e0228041089d2956202823688c311841ff4a2f945e08d2529c3c307ae12ac528c47d08920ec41684a4f822a02bc0614a4d807a07ec2114a4b861227544c782e3139529264f083d8948f0f0c4ee814b142529160a5812713c91246248833c94870e24520c403096100ce019819a947f00bc1264a3d86720dea209c027082511ce14382ad08e611d422f84ad047a08dc0d783af07ad28ee0a8813581ba050a097c13500ba04ba51cc2b905a128de1128253046d28d608b815494670d8c1fb4a318946100c1c74a2f88c61302516c1d1097d281e1a88a069457117c23e82cf076a08d2514c4a3091a0cfa513c2c10689289614a81d104e9109e21384c094470b1400d446188c208da510c47308ea117c2568237075e0f6a50bc2c50586006a20ac12b08291006140840082bb285c0ae4a1f895a277250ec0e7068d283e50983d69413039c0a14a07807a00ec2294491895a1242502c4ad07b5114e15d833e8803089c136400b8052114c5058401141a002c05f4a03807a07f421149db852a09ea225c2c7068900ce2258032933726744d081bb133526760d881b51339275e1ba81f684e309c404244bf845a0a4c1508274885b0d9425f4035836e0b8401a842d017d158e03c8a1c89930d9c1a544c785820b521cdc3a307360fda25cc09f09711316163834a89870a341f744bf85820d2a25ec3630695004e2108012896f0e741cc83f6814f108c05344af823e0e12253c3ef088e05720b4c16902ce0f02250c11f02a9126626084770559113601c844c881b00a4206449783f62822002c091000900c60128030806b009401a4033804a00ca01bc025006d0cfe1ef833e867b0f7c19e433b87be0cea135c3e104d50b4e1e282d2809b00e4026419b8056066a0cec02b033902fe01480be80ff009c03f407d804e01f20e6c03d0399012e01c804a84730f1c11c423d878e08f211dc3c7047508de1e3823687b30f0c1ec426d87c209b21eec3c307b908d61e382348927276c2b1447f8296275a167c3c5059d0b461e282d088f312bc23f4449897e12f221ac4bf0869109625f842487fb129c1fe4423896e108a223c449088d10ee224843a88ef11e423b446388f2118a22ec47908b9109e23c8426891b1284249448b8942122a22dc4a108b5115e25084568903128424043b989920ee2243c4c9091911c62648486887f10fc238446f88de1262236c49708d910ae24b842a87df131c1f744c1898a0fba25ec4bd07dd12ee25d83ee8947130c1f743ff89820fba1dcc4a30771004e1ff801287fb0ff400949f7808627da02ac03f00a9030601680c083af01140eb40c5805a0312061c02d0185031e01680c681db010c07641a7805e069a029c03f00a5014601f8050810b010404241a9805e06a20d2c16b034912e608f8066894b0dd40804459854a0a9c227c22d04f5040e1b48102882f068c1274057882e015a226ca0f0099112e22584068863113425c845883b301140ec4415825a019a209c057140a01fa003c0570826105425b84a7080e113c01980070335000e09d80028837106c02b44238826015a206ca03017d02f625f84a50771003e01280cb003e00c2002c06f019e042c001c025000611bc21880bd001e00145034003804a10342118002943b0e840994a0f941e015a50dca1702bd037e01d80de9433052c091815e942f12b42214a1587b2284e1f784ab097e12f2202c40508c50abe4f982ae88d312fc2344a118252056a256c4af0959106620c805688bf12fc22f442f894e10ba204c4a70811283e20984b7081d283620a80569417129c2274a0982c2091c0ce40038062000c03e441f894e107a502c41f094e1052500c03100ae2804203442d940a10b2225c4b70895029e21480a6940f01f4018841d883a281625b840688031004218448f897e123a501c43100ae100420c4a01896e104a24fc3890807100c24f4405880a12ca4ffc3c906120f5a4fec12102b527ee04f82a6887b132421e43db87860f6a4fcc29507ed1186257846088cf13242334465899211924fbc11501d927d615689f3895a12bc23a49f1878e0954112823493df0fe41994421892e10824f6c3ef08fe12bc26041a5805e0692128c37507ed075602281d4849b09441de824c93d70ad415983f693cf01140b289e693d300bc0e28163034d279e0f181d493cb0fbc0ad84bd097e11024f1c3c307b20b444f0c4ab08fb12fc23e49df81ee10e61f784390942130a42bc29707ed2086410883304ae215a410c25b04c220824eec3c3079a0f6a4edc14d029e1a4a2b1c58f0296158a4ecc35b024e0e3a4ebc12706b603da1ebc3c307ad) (ReplayFast.packedGroup 6 0xb40018989002a2492001c005001e002c0d58059005e008c0018933125206ec0df8071019e042c4968935096e087448f891903c6007c0498931006229342034003800a003c14c8a3f005e000c4d0801584861492001c10b0016033c038800501320a6451f8003002a00bc4d6806300c2055200ac24309c5002e0078005053228fc025800b002a090400e4015805e0052005c1ab00b2086c017802d004623a447d88b711be07fc04c82a7120e06bc17080d111e6078c0f88903115e125c036800a8097001414c802f009623ec45b824700d728fc292404b800a003c14c804b07f20ada025c299147e00bc03588e7116a090c025406b853228fc12085248097140c271401d8a3a09942914015916a230c12182ab0a39003e0318059073604ca002c1ab010e01ac00281b1036a005400781ab036206d400a81b701ea06cc0318059137e0e84098821c802b03cc15989bc801f01ac002808701ea06d40db81b10356018c02c802d004600541fb818d125e26fc4c2899d096e079c038810b12a608744dc809103b60dd41b381f503f203b4487801d13290016043806b032e03d40d5802f0566001400789cb037a06cc4d8400f80d600bc002895700de00b44c4804b02ae003c4b94157805e24cc4ab809100de018c030840b085602a42b189a102ae05544d6400580d606fc0dd8087032e0acc07a81ab005e00144da81b387ee063602c81ef031a0872002c06b010e065c15984b700d606ec0438197056603d40d5806300b200bc10e81b312a200144cd813184a204c2002c02f125a0244037802d1306001409d89ab005e00b44c1810b00b208740ed806300c2008c00a84a1136e0fdc0f3837506ce07d44d780ed121a07f44c9801d803a0e620d9c05903560874043806b032e0acc07a81ef07ed06b612e82550a2d065e07a81ab00b200bc4e481bb037e26cc4e68421077503d6031802f01ea065c15a89c9134606fc2b189cc832f018c0db81b5056a22e207ac3f903560164016802300e203d40d881b5032e033c15a89bd126e08744bc895d03b607c400f8091009a244a0cbc2b5131903d6017802d01ea0ad44c540f5819e13ba079c017052e062a035c087048a06ac02c802f00d6087407980f5036606e40cb88ee81eb03cc02c81ab043a03d40d58059043a065e0c689ea81eb03d401788ff035a23da07ac2b3096d03ce02c81ab043a0acc15a802f11f606ac25b83f7120e06340d788f2817f0dbc1fb406b810e091420f806a809b042c05580f5089a01340cb8411085e02fa035c20b03b60ad415981ab00c601640178023002a0cb447d88b7118a234c4798091004206bc48383f703ce0dd41b381f5120604c407688af03f223a4211806b01e61132196c20b056a0acc19689eb005e234401688dd00c6016400a837506ce07d409880ed1156239c07980c909b50cb60d5806300b200b40d681b311b622cc46088cf11ee02ac04883f703ce0dc41ba81f511e20cb409888a9007a07e416f88e500d603242064423805a042c08488d6883f07bc04389eb048903ce07980f5119509160d5806300b200bc48288fd147e09140d981ad121223d4210841f07e20fe42b184f9043a148447581f1024e041c2784421802e07b40c5441f805e23f448281ad11ea06cc48481ab00b20eee25b83f703de08721ccc0f308990e56031805902650b8e1408a5a83cf01641cc81e70439021e02585268073021c01c40b9880a0f5a004c45114161084506800900fd012e17182a9017200bc47d82e3009602e446942f785760d44168404b8172012c17188c4809702e40d58059005a0884545804b072a0e5c17b88e111da03242758265120d0bde0d983bb019a0bdc275831514ca13921ddc02d11bd0bde17082f6872b0e540e6424f877e0eec127440f951223821cac02d005e0bcc1328a4b120e237c17bc0cd09cd012e02c81ab017208841d082e3005a237c47480c90095073626b80a509f905861998331057e0b6a05cc16105f606ac05c81b5039a0f742598477055a09f4153c4b700b208820e6c1ab00b2088405c81b502c200b4275819d833a032c06a83a112f906764b280cf074225aa05cc2e302c206ac02c802f005a262411083a1017226820b0c19d039a058417182a682c306ac02c81b1036a26fc4e9821b03b6078c0b089d0839b00b401782f3035606fc0de81b703990a9e030802f13920a9c1e989a6839b016401789b10442086c5458395150d06760ce81cd037e00bc016898901a6132a0e6c1cd05c7099412f8516839b00bc4e5419d836206dc0da89bf036a06ac0db8059043607b45458221005a263c0ce82e305ee27520cec52d08e614520b0c16103f2018416f82a7054a08fc13381cd03390bde1ca83f685e70bdc1dd82f28173033c17d84eb07ba12cc23b82ad04fa12da03ec1e5096d012e275847309c100e601c801d009610442078409083e108c01880b900f910c60e88344831b005c1b6836b0319073621881cc952301840424a8f844a08d24b1c12902bd140e27c81290a4114064b180d512f5137626e825304be140226ec50304aa1472265c4dd005e132c0528956934f018401782a7151e0a9245cc9d30ac6269a122c02f120a22e412288fc951f08b41274a8d80b2086c4fc8a8b80b208841b6821a951303244764a8783da0fda542c8bd01a222fa541c0d301b6)) (q (ReplayFast.packedGroup 6 0xa0c3f947ff90520a343ff48ed82f61eb2475c20d00cd23a60b881c691cb1e4c470c14b0d99237e1aa86cc9037096c40d42c99476056a079c3d307820b2407944f1879a13c246dc3170cb1233e1a880b5119d13c615d835109e11ac612d82610d61232e1a888ca89e30c5c27848d7862e181a08fc155023e046c17948d3845e0b2429046d386be0d4436948cf862e232e1eb89e114bd1a96352834f06aa0d44364433d85760cf2462c3df13da29ea242c43b0909125e15e83d106f20b9605d82e483bb072c0ee447388e6125a460c281044e0c7e18f82da917305440a148b782460fbc4f2843b01ef054409a80f683630c7409481b0916b049c09286149167110450c48af94820e3a455c20707f522a61b582d690d3117c11b449f824e127a433c18505a921660e581e6906b052451a814490470f7c44d443382ee27c21fec3df0891075e15f881881bf075c08e80c0815b02b41fe843301bd0b6615f82d89033068c0eb439987960e62211c36b0845200e4fa83da8f971f2c1b083530d691f2e3f783550d3d1c861ef87208d471f2c1a983550d451f2e40183610d85124624883d8835b06b41a783550d6d1eee41b82650f711c9e393825f0de90b86170875a8f67048c0ad42e184ca1ce212cc70904c61bca123c7b3048e0b8412c42cb850e0b2a3d9c7b30f761f2a3d9c819106a09743d947bb84ae098c3dd47cb8f96095442c4259904609643db472f879a0f243974827878629820a3c0410086051a407c3cd07961b8a3e4c3e107be219a368c6d106a61efe1aa86ae8da31b541b088128d571b441aa834f0db11aa6354835306aa0d3c355467f86aa0d3c33f439f86e20e7a3d8c11d07051c861f088688da322641ad86d48d531aa440783610da11aa61ac835b0d511a96352835b06ae1b1a352c88306be1b422e9c48505a1092614582488b8f161413f85868b4f0f0c5074563862e15322aec9e107ad14961b582bf06460b52290c3d30781136e1a884da8a3b14743a482910b0d1476144828b0afd146e41686b3000e18e228bc82b05061fd228ac35306a21faa287c50f04fe0a142dd450f904e0a2c2dc450986a2292453d450586be1122281c48314f514060bd81ef090729ac24144f9851e13e227ec2c505b513e614082870ba511e623c8442896f089c25b44f382fa28aa278c0b513c5138610581d889bb098439044db86aa1a32268c2870ae911c623884a88997288c16b44bb82a227f225bc3c7145d011e023808c84970f4c0d1824a894f0c540f7442187921082250c25704c2214a239c35108e5125e24b835f06ba1aa224bc6c706c2201a239c35506a61a920efc049098211740ef446b85b60b5c194818a88cf119c23585a3051216ea235c28b05221fa2233c28d050e0a3c2d444538e8e0a442c04451814a129a226c121020111161a8874a887f0d4c1a8880a887301dc029442f86a60d442d5442b864e0bca211c2bf06460b5a210c2ff07b1075e1e982ee82d705ac0eb441f84ae171a20dc9ed05a1104619083090cb51036001850484130824033440b845e006a203ca1b07b50ea61a88452874f0c5c337433f87a6092a159c3df057a0f2405e839084db08ec2318482837706ec1d383a9067e11ac13641bb89760acc23381ba8777098413187c8873f0624536439b82e20b6a1ccc25714c10e261878388872312ac1ec432d889212ac1ee431f82e208ea03cc07902650b8612d82650f610b2e130823c856b0ac44f983dc85670f7c51442ab86ae0fba153c34f111109c625583d684930294045424784be098412987be848b0d3c1a8886e84830d3c1a8883a8437225c1ab888483f304641c141f5852229d201ac0d3006901b617f806c83e72a0c4a441ab879606aa048c369012107be1a88a7c83db0a5453b41e7869e29ca0f2c09f0941078e1438a36837f0d9451341bd813a09c20ddc3b504d906e625683d8806710e407c4007860602d41af8a388003001c000800d006506de1ab82ce83670b041b282d683630e3c52083dc832f0a040cb41af835e06c41ac8357100d06c60d7888306ba203a0d7c34f06a60d4440441ad8d6a0d6c42241ab84ae08941244197851e0a342d341578622055a0c6c1570fa60c743114157863e0c6c33041318aaa15740be855681eb0f040b480f38596006a076c0af13ed007628080cf003902fe1fc80be8123039c080408786ba0b3a036c3c9057229fc1ec406b8502089c11a404d82be0ac423b844480970e7c0994039824e052c0af401d819625a2007c39107ed002e017802d07a60bd2002c41b087e0a7a001c519000a0a6451f800304fa002c14982970356005c0c5800f003a00b4112823708c612cc011850d09d605dc4798985019625ba011c3cb07b50076287851b0a4613cc284822713ba05dc2028234801f06b428782630a45002e00181ab00b2086c1f98a8d152207940f981ed03b609f40028299147e003c005801d048e22dc0d8892e803b147428784d10a4613e45108015814a0ac2007c1ab09ba06b4287400b805e00b401188fb126626244ab8911138624f404c806f03f601ec01c4003801e00140d580590046002c00181b1036e06d400a801d125624bc49c8071019e12dc490821d1236007c0ed81f101260134485401d800a000c123829900d5005614c8a3f005a249c12385248007001414c8a3f005e) (ReplayFast.packedGroup 6 0xa2c21346d38da6202c1b086ca8da70d7c1ae86ac88ab1b4c36583551109070612a89f108aa0702263c3c5118906260c484c6930b09841714983864a2992422c84506a61fc24c0c5e504c217122b1c5630bd525e62e282630b41112e1c0844a90cf0b1443349738a760c742c7445185161142209c3c9082525be44e867502521e8a4b6c5c512d70a2c41b492192420a3c143858692d31fbc1a787f092cf20b41a8883091ff22641a8888a8e3b0f3438e44f386ba13ca20bc3d3082d196e1ba89f8898f0d94263450386c6196a1ccc3c7073106ee1f081ba88230d44281426f862a104204ec09d04dd0ad6144817d04c223fa0acc15905690136052804c8f6302ec17342af855e008a23cc00708f22862177c2bf15021ec41774461878e11824b2ca4307b125860b8823c89e70a3427942e585720b923dac14d0f690e1644a889d06f2226a1a2c35106be1a4208cc34b068a04641c2495d86660cc4290c2bf0a41125e183849692af03ac058411b815e050c0a4811b013605524a9c3650de923ce46383bf02390c46188830f0fc50bb61a888f2818f0bb4063468b829e0534345410b804a033c0858a0092a30ffc1d882ce92930d741a988869287285c47d49418c560c5c3ea493f87f228ca246c34b091a0412218c367086122f613085a6917722ec45e88bf0196250a45ec0d5019222f245dc9411176033c49f493d86d2039c082485786da0fe442b493986fa1e2249bc37f00cd24d60be808692670ec44f14931879a1c7a497c1a31501077e0a7836103bd23ee1b982da91b7095c112817d051a08d246cc14b0a09233646d887091930da4073834a918f074426441f787e60fc40fb878b80ee014220ec25b04c21d5a137c26f010907ce1b386f4833707f40f940098012066a01bc41d006d00c6038803085d30bac174455386be0d7435744718f0209843ae442184c219ea209c42108e20ae447d440f8ece1e2c13087a2854b181c18586ce83e7043c51e404d829a0a2c02640d981060512008c413001200440cd40d78292026c0a140d383e62a1446340d1854a017c03340cd881e033406980d1081e033406988cc819b103c06b80d9019a2362068c0d11191147e0a5814d0aa5145e13080148a270f2c28b44bd808a010c25e45118a22095c130851e8a23144412d8512925b089412b82368a630a4c1fb452986ae0d3c29489130a6107861ad8a4481b701240f040d381a6036c06c8960924f010c020814889970dc426542d586e20b52492c3df06a60a4422449218eb60a2c2c0455d8aba217a48fc31510f903f607e81130292026c033477785160a1c2de45c78b8e0a2c14287769237006c07181429227010c022842c9223039c048890f820a01d4029490d87be0d3c413490b829e0a2c224448582fa217a1c4c35707110b4e1af80fb090a0b4a484c0e1028524160e381f180ee07c402948c586a22312172c3d105c9124615e8379060a124225dc1010976050a226c0dd0899240e05a82f691ff28ac13848d586e62992457c37305ad070e04e81c282df08b40b7440f915e103c46a48af915e033c065896c915f259c06a8980912317f409486b690fb129c131855c8a1f0b1c287466586e20b7232dc37d08950d1e1e3828f08910bf632d83470cc219c417e8666871f22bc1c7465b90fa199432f83050cb5199617f830f0cc921f61858317063a21f21a3c34711120c1c43f434786060c4c448426786322222018c01f006104fe18b8548822b099c042403181aa00c2060c3cd07961bc2057c0af022a0302014c365068d009e0138029027d23f61f8810091f70bfc173409786de0402009c13f012e009c009411d83a2276a063c11d018d10162028022827b0c3c1ab83c514a60eb41d5841a812f04f409f809700fd074e0e98274865b0f0c148814d065923de442835d10210d1e160834688ab117c22a4789858e1e22156c289055923d613282af13fd22be52083d8912f29541eb478986d22872124c14d0491143e1b1878886770d4419d433d86a20cf227cc4f90a1d217e1a88a7a83db0d9c0f642c586e60b12004c027001114161e2850490a30f14528481f85060ffa40ac129115e29723dac12913c910ce146843282bb05741ec43bb87761ed4132883087070e0c44b835910210e0e1a783531029019603283828ff70104022827a8fb3218c3f18255109d0b8616e82d70586062a12cc25905c10b1616282d683ab0b140ea474d81761d323ddc8f504ae098c39d47b38332218a3c4c37d068d07561b581d482cb01140b241c3813e05120cec19d03850ac614382b08de70bcc47881a486130c84184866888d721443fd885e82cb059400d41d5803211aa0b7c16f03a9096612c82650de51d960a587b28e870f0c19646f585820b6a379c6ef0de6098437a473d8fb20c2c315472787861cbc53042b387860aca388c30b0cdd00ae40f802b0f750b86393871084bf0b843a1876504be1e22170c2e104c6098439e481f8fc6213c12f887a8057098c13087cc800300ac00045178786095c5344191832e145a00bc017005e06440e347bd903e098c12b87bc903f1ed412e881e91eb1ce412e875691e705ec46248f187a60bc2477c2bb14f123b61e6873280b7017402d815486770aec19d4627862a0c5c18786268ff7072c3fd4769844e08943b4482982fa23b23ffc7ff0502))) (q (q (ReplayFast.packedGroup 6 0x1b742b586ef04e305341a3422f845e03ca127c6f700b61f543f085a1049e1d141ab814d01420a3c3dc4269815e1bca127c7d506221f82104c2090b2d08761e28a588267096c099421986161f3a104c59f04ae1662100c3cb02110006000898c83ff00044c941f380020b720f2c00110cd076e000894283a7000420540f3800203ca07ec00101f90736000891a836f000450b40d1800203420b2c00102c9062e00088ea830b0004104416f8002132a07ac00101e9054e0008184827b000420a40678002019a00dc001003504ee052803882670a6c157411d8a3e15f40a7868281a71cdc46d873a81970c3c1f6817d01460eb41d78483036d02ae1b689f8810f0a340be82b5075a0ebc2418086814713cc13840a1879a0422045c31705fe189203dc225082101864e089bb04d224ea02dc3e10f8e01ec14987b907be1f7403082c100b60d8c1f282d705f61f8c015802e80f7016c03083df0fba0d8c3dc82c107ca0b5c17d87e3005e24fc015406180020f7c3ee805b07c21f1c283806100f60efc11684310116020c107893681170f843e383df0fba074414a805b04f2051449f89fa80f7141c1f087c707be1f7402d8061000204740418a2503a20a541b1820b041e05bc49b80e9069101a6000811d144a07441b181410692083c25c406187c21f1c03483df0fba016c49f806080d30a4c030c02b00d1016e00083df0fba0f843e3850700c20b0402d81d1099203ac0f981870035016e02d821880c3016c3f087d50f721f8c015807a80b700041ef87dd07c21f1c283808b054602841b2805b03a2109c475405b8fc60f843e3808b05421f043dc82570f5e0f7c3ee80a10e8a016c50485a10d3a012403087e1024e0f7c3ee83e307ce10b406e80f90dee287c21b40a187c21f1c04582a10f821ee43f087d50fc6095c03d408b80021f841ef87dd07c21f1c28380a10582022c0e88a2509920ef4075899481171f8405083df0fba0f843e3808b0fc60f7c3ee82c106ca1ee41f282d705f600bc12b895d0f81028600083e10f8e0a4c1ef87dd0a0e1f5405081d1144a09e41df8083099203a447540a18f721ebc1d583b10fc60c445248934812b02340a0811c811b0d9c0e888c706920b1c25740698faa1ee43d7819302fa229a031c7c104ae1ee202dc06300561ee41f087c700c61f8c1ef87dd04ae1f04516805b0439018e03487e100c61ee404f82990f9a1f8c1ef87dd07c21f1c1d58a0500f611d43ea82ad05821ebc14a81d1118e050422c40638f720f843e383df0fba01a43f187e100f61f541608063043101a63dc8069013e1f8c3f083df0fba01ec3ea81e5005203a40aa406987c21f1c14987e100d21ee41f087c707be1f743f1807b0faa0b0401480630282022c13b406987c21f1c14987b907c21f1c1ef87dd0fc61f8403483f100f61f54160806301160f0416b82eb095d022e118818b12a501ee1f28311005d01a61f283ab140a12741bb83df0fba0f843e383e7006a0fdc3d7836506d20d043ea81930d3a04f41c4817d01e2228a031c29503a2231c0a0827880c309cc0a240598f6e20a43e94037800226340e9801a806b0d9c4fc402f87560ecc44b402d844a118200fc29314cd005e149893e80130c14004400b8656071a004c3c9069e0de44b2400180021032001c3e1103d000628c84f5002e14dc0e6806109b2018c02c813303b613fc1e6814d0002057c22184ad07b20bec2208425051e000c016808b011a245c45f80d3012a01ec03480368003098429383cd00c60164017802d026600041ec82fb019a13a42718305049e002c273400180c6016409984ff0142028c0a68003005e00b425584b1096a100c223815b02a60004450892312f60d1c004834d03fe27ac4bf4001805e04ec4588929123a000406580ab003e080427480350719076e27f814d00c6016401689dd096a111c0ad813312fa04ec49540618a6e13d412b81cd002e0e540318061005a25f4495813b02aa26620e6c01709de13fc0948534802f14dc26c84f5002e07340ed82610422149a0edc28f13ba12ac22f81db064e081c28541db805e25840e341cd802e13d426c81cd09fe00b410882070a4e137c13080a509a5073600b82070a19005e27f8017029a136200bc1db0422149c1e384f5039a0f4400b852d04c20c3200bc3270846005a1e8c02f09ae1354202832711d10c364ee84ab124a00bc01685330a5e0df421541cd89ea0f440ed802f005a0844293830d038e005c4548171049e101429181cd09d6094c269c0bb128d10161308a5705950c361088527005a0bec19483a1061a22ec27582b509c90c3627f80a5039a134c15ac35d05690c0612b8405034b0a3c0d2426788620efc51241a584ae2a3a0c6c18d034a21fc18c87d6834b0c3418187d2831b18a433083010ccd05be10780d082af1ac435e82570d6500460088627031a1f44190865e802300443ef82670ce100460ab818d062618a2006c16f03490026008800d0011267609181290dad266e1e283c710791c761e5871c8eb308ac3ac4995931a0f024c9c40b082d2636118801a9317098432048c58b4616cc2d281970731191e12b82610c8d22163388605024e187a248c2990559109e160844b023101fe1e48490806f00dc03f410381ce040a084c3c3142900ee01d810914190b761b9832905ba0b140c242498492) (ReplayFast.packedGroup 6 0x17ca0fac757068e160a0d0c7590ead019638e81088047019401181a103ea0bec46a8405029a0c2a0fac0230342124c18e84750a72052c4b940df8b8605343b1406580ca037a0e2c74b029a16aa09fc5e3029a1e1a09dc5dd029a1e0207ac15303b5008e07a831d060a008c33440f580460684205867281bf068426c8672808f0f6c20384ab0242109402381068047068415683c305f6008c46a839f0d5204ec07a831d07ea0de41f7843b05de04fc29f862d0bfa012445a80df03c104fe1e183ef08760e642a085ff0c5e049c0f0804901bd04d609a80f881eb0ab40d0802302760bec46a839f11da107c1f886a907860fbc4138447087603d209dc2fb07a6071207ac6a9083a04ec12b85c30ec61fc407a86b682771aa42e787730ff21afc07ac0490eca048c06fca3b01f1008e0118065863a0c3c33140238342008c09f828f10760c5c32040238342008c20f80df055a068c0d0841f00ca068415683c305f6071c102817106360c5c0fa4065855a068c0d0821300c9037e0d088ed01be128441340df834223fa011c2ad124e0bec06f88d501ea068415680df07e609cc18e839f05f62354354821f0786008c22183ff07be19542a3861d02761802011c4ad004627743054273855a037c17d88d5124e09cc07ac3d303460e9c07682d901ea09340de814884e706841798821055a037c1cf82fb11aa1aa410f841f104d037e10f81a101be0c7418786510cba09cc306826109c5037e10f81a109b60f3427483df01be0bd441340df81be103413083171075037e06f886e89d3068444183170cd50bd60d084db079a087c15682fb069a1a94274827310de13ac13083d303460bd419f8299100513ae0d084db09d221bc139882110b62774255845f03c513a60d0831706a219aa185c30b060a0c742a2421589d2085438444e984c2096c38344e78862098443b83531009132639282610e1d04fe09f85e88657065c1958291050a1f9a10fc1a1055a119c10f84c9073e0c3c13b44e589ca0a1c14785de89cb20bc14585be893b12742e0828d0b5d127614782910fdd0cae1f283ed032e0cac46243f1893a0fc2271c3cd121907d640485e903ea1b22185c549061617b226fc3530ff1136e39583170c1d128620e83170941136618b888a89af16f449685c8860305f418044d590de00542f444c98992170c145883289930a1c14785e2894320ec12b885a885b0f2c1e6871685e70f2c1e6871a823f1dbc0a685ca81bf0c5c32b406783460b1415f80df074d019617d806700ca0bca033c92705f6047c484806687e31fc414885c2872f050c06b8154842b095c38a41a1855a08540d04309924e07ca152c083038609e213dc08304f5068615282ad124e07cc13782a5055a06841b7820700a6041a0d0c92705f604f406b80e3003606841cb82f285eb0efc17a80af120a0412179c2f3015e035a17fc30905fd0d8e1b1842d105d0bae25082ea874b0f2426442a5855a084415242ff85fe16f2157c83f04c221c2152c2a5055e0e921dec4750a76052c29c42a5855e0ab41f883bd0516081c15244d3884e157c0a5858a884f05340a7868e87a31c8c130870c854b0fc41e8814f05490f46368872f0e4e0f443888426874b0ef413083a485130a2437f828d0e110a2614482870df1134639482610e25116622c85c5051a16d222cc28f05221fd2229c453051e0a342bf430d88b21c24145856e855f0abc15682070422119a184c28f051a16aa157c423055d0ad60a6814b0acd0abe2b182ad0422134c18482af119a0ad41868261014a13441e18449148e110450c861089a7053c0a68475062e1a321a2c34509b61e3a268c35f06aa221a20ac4150df20a442b74415851e0a342b64379882a0a3c1bc43a787a624ba13bc77704ee20b2184c3df074e0a8a156c2ad0611132e0528a1889930f2c1e6871887a30f0c1ed83d1095512e63ca83550d1d0c86190869906a61a6a190c35506c21eaa18dc6310c0607d42a442ad855a0c6c3f0831d0c550c6e156831b064219ca24ec28f051a16c211ac3b30469120e14782870a8511d60a7814d0bf5118614782870bc9116614784d0855b108c15644378eba098c39f42d5830e0b52061ca4f018510c64b4835910891016202831d06161e5a216c25710a910ae0008274884f0f7c447441f87be226220ec64104ae192220ac62d052214fa1bcc28d0a790bbe30e86130c2a0de430b41c585b206cc0e282ee88230dcc083440d9316195a205c30b1125101633983050c350fd61ef866e8187030c0888100843f087c18e830b10820a1c439421f843e0c1432982870c79087e32b82870c81017602e821e87e7208418e82dd8c8e0b721f8c54d061617ba1e8c3df089224943df43bd90ea0c2c32c43a590860c2c3224395883a1dac12b875a871b1a8c13087ca8713107c2dd420f841e019a184c3090e790de61ef851286c7096c130881c85ff0a443f5426f8432198c185888084330bfc18b8668811709bc045826f0432188a1a0c5eb0d9a0124406432b850616e2188c14d12490c363228317107d0bae40d882c85bb18dc12d8638856b235c36642af8c420c5c3c942ad92820c8418a86628007249400185b884ff0fd41f983a4826709fc099429b85360c5c187867285470f7c443429b91160c7433142778eee0a3c2ee427390760c7431d405b80b6)) (q (ReplayFast.packedGroup 6 0x7ca05ec077079a034c01183d909560f7c05e81af0212053406582f307b6028c2d240cb81a6008c1e683df035e0424065833a817b03bc01184f3017a0f3401183d90956117c1ef83c3026e0534492827102ff0d44406413789ae24b4051818c817b0f341ec84ab091e0f7c1e185150212053417785bd0b6e133c2dc82bb0aba232c11581cb017a05cc0bf8111826e02b203bc0d303c6044423080770046012c1e683d909560f0c35d85c5081620da088c02301a6078c03b804b06e20f341ec84ab08be0f7c15a810906aa1aec058c927047a06dc1cd404b94c60dc40b781cd036e061c00d80e30a16129408280b10cb601d4088804a80ef01dc011822107da0fa413b839509060a3c14384f10ab50e561ef837909d618e427886b286f314fc278855684430f3401183df043e238446f8108843f0f341ec84ab07be0d4446c80a1029a07d41ed855880ef0dd41e6802307b212d42238927043e0fb413e827709f215740b884bb01c2038c00d81cf13ae0a9403b8185041e088219dc3df048216f40a680a0864b0f7c12080a1057b05342e2421f86ea0f3401183d90956117c1ef821f02120d4426b8047014a259c4968852843f0f341ec84ab029a17140f9c3db0ba1078e069821f03e6119c1e6802307b212ac22f83df03c61b4408441e3829a052c0fa855b03c615620f9ca6308ce0f3401183d90956117c1ef81cd02e208f40f982bd05670fac0d8c14d0a7e06c415941f383e6108c0cc42bd87be0f340118109094210c203dc2bd00f6042210fc0d300460c9419d41598276056410f433b88ce0f7c19d823901410cee0a685ea864b119c1e680d300460f7c1a88109029a0c12087c91f11de168a056ca0706760ea408780ac86170fac0ac42bd804611cc470810884730d4c40642378b6e0974104422580460f7c22c80a083cb0d4c1964199879a0f64258848b07be06941a9832d0b7e14fc0cc8526834b1fb43d287e5034a0af41bc41998b6e16fc0cc8596834b1fb405d862c82b305641c7411d9002096c3fb40d3879a034c08e83df00460f6425581a509d2164c3b3830b068d06ae1928518834b06943dd83cd07b212ac22f83730356079415f82db02e21d9c147823c83cb12c4245852d046d06ae1b987bb079a0f6425484650962122c255845f0b0616042918225057e0b6c0b88238834b0f341ec84b1091612ac22f83df034a079427481ab064a0e7c2298109125a0e9a192c4e907be06841a3849308ea125c21341e586e6260c0d0828f03ca08de3b984f50c2d06962c185810b1e14ec28c8257064a23542a8812f024a26a20d0c7630ebe125c30a411d879a0e5406982110f76008c1eb84ab023a14940b887670eea117c0d28592823b0f343dd802307ae12ac1ef8593034204743448355035504761e6802307ae12a423284b109160f7c277828f046e169c08e813909a508de0118355097204e434141a1879a1eec1eb84ab08be13cc0d0852d0eae0a3c11b452d8962122c255845f079a13bc147892c8a4f0af43d840d38f260f3401183d909560e5429380d30416093c48f876681a7117c23e80d30a25149e3ba83cd072a081401183d90956117c229892d0ecd06863b481a08a030b2c0b881cc89df1ce43af84ef0c29079649681e488270ad408443958eea0e5449083cd00460f6428084aa838f02ec209410786de071c1d08439020d102e1ef840a8a4715f42c185810272162a222c3df0892249422245198a76163c24b858a8a17038c0f7c14901ae0212069c50b03de034a289c5070eb905861b881610cc914360a988fa83cb0dcc27b81b703e607943b18615064a125c3af450b8eba1db439f84330e95141e3a388ef0e7114061ed876689ff131c39644f5892e1dba279c293017d019e192806689df0af405d837983320b9a098c379016a04c4138832d0d3d13ae1458742889b185405186128013113400444e986aa0d3c34944e389f20fec32d44df86aa0d4c34244db91ca0d141a3858889b3028c48f8736827308941e6813889432774255845f079a0f7c48680a1151e137a212c3530e0510761ef841508920fbe1aa83530cf10ace2e1832d0fe107d60a6814b0aad06ae1f781f482730af4159819905ce04e40d5440d829a052c2a7440b86aa242a1b4c8570d4d063642b85a4810f0984043408b8116063216ac3ab06d101fe1a7807e82df0b540b741d7864a075a16ac2c305a910161e1899a87eb0f144a8415987da0562085c0710215077e14881de81fb0a1c45e403f807e03f21b4c3e31265076e1b48910839b298c0ed4147828e07321c4c38904c2096c2db43af87da21f41d7850087e715a40a7867687e31a2c2c343ef8d12053c2c143e78b8224b42e643db844a21a203dc31d00f6203c05183a78d0e053c2c0407b859a0fb40a5814d0ab204c403d8556863b0c6c2bf814f0d090c6e0a5814d0aa90ad615a85930617053c34b42f585ea1a440a7858c85eb052c0a6856085df168c0a687468197008c17780cb0a12037c0be82f481970c140a6876701961d52182c5b501461712177c02305de0c140a6874f01461d9a182c0230b5e028c2e042f58ea205342d842f38bd605343c942ef87d60f9c01188070bce0cb43c7421f8f2220ec13885e880c7087c03142d9889e08b407942ad90620a2c2e04273851e17aa10fc25d04c62092109c849068e) (ReplayFast.packedGroup 6 0x1de411381cb04d6079c14c878d03460932051c4ab08fa01e4258848b091e12fc150822d039205ac19f81e7034212143c6407b8422004a03cc7630f2212143a840218eaa1dfc3d088590f31004e1ef80230026008403c838d017901e603c814d0296156c13081f480f30fc413083a68043004c1ef80230042119c0508351069e0d4c273807910021fa418482630f5101e61a9826504c21e9418485148043004c00083cd004600840a683d9095612c423e848b00f216ec2d48263090a166c09d85430612019c09f84970bbd01e61e683d90962122c0a6826504c2165c29f805d0b7a0c2403380b701bd01760a6853f079a0fac284817100ba041c40a80de80bb06540d181c70b7d00861e6825f07b212ac258847d091600841308749090a1864238830900ce04fc24b878280430f341ec84b10916097c01084710612019c0d040218c2a13dc1e683d90962122c284807b02e2041c02e80790872068407f80e303fd004e1ef83cd0046004c15a84670da2169a009c02113ba12c422b84ab08be0f7c1e6802300260dcc23380a30b4e0d4c05980cb014a030a065c0b10fd1030e2338373079a011a059c0b10b45028e2338373029a02cc0a6837300460c2c05180b101bd02ce05885ba81470dcc21181d501860c241b980b105c214fc2cb81cd02e20672009c3df079a008c00984670b4e0d4411c4013800200844ee84a9087a12ac1ef83cd00460fac0a6801301960acc051815880270f3449383ed047e0714266853d05de157446580b310d206040ba8223076e08a400980bb01e616b2065c3cd029a2774255845f08fa032c07880d30baa0b8c2de40d3879a0c12065c14d0196034c09d40f1845a17ac49383cd0aba028c0b8853f01e6041c2df8195038d034e06585bd0b3a05dc16540cb821e028c2cb408f87be0d4c14680a080430f7c1e680230042137c28e82b50b4d01de1a98754804300841e6802307ae12ac22f83730ece14740584021879a008c28e80770002008c01087928113117c1714021879a0f5c254843d0956123c28e823f0aba232c5038021089a02cc04484d9014605d44348223076e08a420b874d002502261e683d7096611dc255847d0eb60bbc283807b0922093203dc1950346071c3af407787be0f0c1eb85a709561114217405187be0d44284823302110006069805100ee0004102806280030f3401183d9096a111c258848b095610d41ef800100f6055c0a5835505ba02843b28123143205441c4808902690006175808f079a0bac1a88511048e0f6425a84470956123c1ef837507120534050827d09f212ec06e80e101c60ea400081c904f6061203bc05100ee032c1aa83530f96095c35040cb81a6014403b8225029a052c0fa82570ab102f623380a0811f055c27882dc80ef01441e680d300460f6425583df078601dc04780bd04ae032c0a6892504e20d3c3fc40cb80a202f4131825701a601dc1e6802307b212c4245808f06e6173c1048541069e260c24b811f044902f6069805100ee0f3401183d90962122c0478373086208940a680df046e14fc4c180b7892e16fa047c3cd00460f6425583c30612108c047825704c6082418887a6811f0f341ec84b1091612ac1e182370622069203dc373048e0c244c1882105ba125c1b1407780a20f34069802307b212ac23e8077035e08940a682bd04ae023c2d2407781de0144069802300ee13cc03d83e9065501ee1e683d9095611f41ef83c300f6095c05b814d124a09c41a887f6816f0634047c4850b9101ee1e683d90956123c25483df07861454084814d05de133c2db85bd0a7e16e415d850913c602dc11581cb02e604441dc407788ce01441e680d300460f6425583df00ee0d44084814d071101de1e1894f029a249408e405181a6008c047807b00a201dc14783cd07b212c4201856713b217da03bc08f00a201ec1e680d300460f6425a8447095610d401cc5c50d7621341f483ed0072049c04480fb01e203e2028c07b00a201dc1fc827d14cd01ee04783cd01a6008c1ec84ab08be01ec05e8355069e06b449686be817b0f7c1e68109148e05342b3407b80a2023c03b80d30422215c1e6802307b212a423284b1091612ac22f83df00f602f41aa835306421a844f8813902e214941b440bd879a0f64255845f0212291c138831b0a3e10cc2ac407b80461f2c0fa810880a3023c03b83cd01a6008c03d86a5017a032c0288273026f247c098c205049d0146065802301a6023c03d86a5017a01dc41f8379040a0834199805112be022448a40f181ba050c0a8815b01e22242065c02301a6023c03d86a508b202f61ef83cd0212087c470407b80ee082c03d83e9011e0f34069802307b212ac1ef82ff0aba04c4465407b811e01dc1e680d310ae0f7c011847300f5023e069808f017a032c025845881970f3401183d90956117c085804b0195042e1b980b081970f3401183df086206c408440bd81a6008c04780770612032c211804b079a0f64255837308be02c40cc408f80ee0f340698023017a0fb413e80cb08b2042c147808f0bd5042e1e6883f011f0944493837507b212d422384ab091e15744658a07004212ec06e80af01c20cf41d481fd040a062c03c89ef011e26a44c7810b120d032e13e80be817b01dc0698023017a215c19280cb06a20d3c44540cb879a0f6425583df04e2)))) (q (q (q (ReplayFast.packedGroup 6 0x8c1ec84ad002a0f0c1ff801f0e4100e605282b0802b004c000801505ea00e42f38047051e20e2023c04700460a8c05040398026000400a800305ea0f3401183d9096a111c2558435008e00e402e80770eca048c05a80f680ef151c147863e80bb158414786b4808f11cc42b86a480730f3401183d90956214436a80b50cdd00561e6800300460f6425a84470026000400a85e70d8e21b40528a190cb9005617a83cd00460f642558039002a0f941568271050e178201cc35f0da900560118851007202d432a80150c7d00e601186c3002a1ad2017c3d9095612b423e83f48027004c02580130002002c00185f31092221c147814d10ae0f3401183d9095611f4256889906ae0fd40bd81308017000c00085f310f20f34052802307b212cc23b800b10910056130802f01f9004e1e68001002a1274009802307b212ac1b984b5088e117c01c8047029a298c25d80e3036e07340a9805d0162230413187bd00f61f0a02ec0011091011e0a68a6306e6008c1ec84b5088e12ac22f84bb01c607340a983bb0216011c05288308073298c1b9849d0b8214042f083e7036e01ec46085d68027004c0008812802725240008813002a008c00083cd07b212ac009814d093a02841d8847d110e24d44244013893a16bc2f385c106ba05f4009401580020f342c6874f0522005401c876100ba1dc403d877b0ec213ec1b9802307b212ac22f808e80bb0f34011805184ae013e05c892c80730054000858d0e9e0a441e680230f0a1d8413083d70956009e22f810a802b00042c6874f05221e3c1ae876102fa0f3401183d90956004e23e845f059e0ed411d400b84c20ac2001c79d00030f3401183df004e0f6425584b10806004c000800300160d3c13889d90acd002e01380130002000c1e6802307b212ac1ef85f70d5609c2001c3cd00460f6425a8447095610d41ef81f5035a00e405040018006012c001800100260f34013802307b212ac00a800b026e013c1a788fe809f0f7c13885ea80170f341ec84b308ee0f7c005804f09c60422027c3e906a20d3c122826109a9002e49383cd07f60bcc32d8509123e05c4127850b003607fc0cf800a802b000c1ba800100260f34013802307b212d422384ab091e0f7c12080150b8a05340508285107e12ec06e83a9039212fc415401584820f7c00a84e30141005612083cd029a037c40a853e8027000c1e6802700460f7c009820b009e118415a810906aa1b1401183cd07be04241aa83d9096611dc13080150acd013e10583cd00460f7c0fa8837009e04241aa86ba809f0a2c2e240138006012c01380030002004c011820b009e0d4446f404f87be013c02888e104ee0282028c3cd07b212ac1ef8271123e017405080fd00a2120c467855a80bb081c28f404f879a0f64255847d07be07d4050827d04ee13e41bc82d90516146c27240138006082c01180010006009c1e683d9096611dc027801307d20d442f5851710e1004e02783cd00460f6425583df04e2004c07e85e480270bcc1e683d909560f7c13884a9087a14240b8818102ea0fb422f83cd0bca26044c280130bb5013e011804f06a220fa027c3df0b8a05344b580a0804f000c02780270002008c02e8371079a0f6425584b108be122c0d583d3073e0afc1e08223045a05840b8876704762304147858480bb009c0018023079a215c49083df056a04241aa8696809f009c1ef83cd00460f64255804f09b61d72027c3cd0006017442b804e80bb009c1e68921068a0f7c02e40278006012c001802704161e4c1e6804f826e1d9a013c0230006009c3b383cd12420fec32d877f044e103c44b40278002000c01187670f260f341ec84a9087a12ac2848171030205d42078921002621a4113877e802708b414a844f052a11f417b848f01de21a41db8229004e02b40e489d704ea09ec02780d1027a038425240038006004c22c86a907be0f3402ec0230825004e009800100060fe401082b50322008c1ef86d10141008614982a1056d000e000801307be0f34011802107b212ac22f805d06e6298c03d800308b201dc050834f06a610c43fe808f836e230203bc3cd00460f64255807b091e117c0a685c50b6a0dcc2fb85db00ee072c03381e70bdd000e1e6802100460f64255800100ba0dcc009807b08be12b41e183090146000c04781970f5e02ce13180b08007000c3fa40a3879a0f64255845f07da05342e2807792f202c2001c353000501761e6802100460f64255847d00020f7c03b81af08b202840a6805d05e612142da40778042008c00983df09e601dc0cb80a30142023c0bf40a3879a0f64255847d029a084405181c5094e1652051c45f08fa12142ce85d50113098c17140778002004c279802100460f7c28a805d0322028202ec3cd07b212ac23e814d0b7a017408785968043114c01083df004601dc050407994c60dcc170850b03a603cc1984021804201e41b983cd00460f641f684ab08be1d9c05882630e89008603c800100260f34011806706120f64255848f004201ee25f82a102d6093203cc01300020f3401180790112093c1ec83cd004612ac23e807b0a26028c48f874a811301e400983cd004613cc1c8807b88fa144c03d891f090a1cda03dc47d0a2610dc044877880f3004c00083cd004601ec1ec8755095611f403c848f08d20fb40518767090a) (ReplayFast.packedGroup 6 0x1fa047c0a9005f02d4017408d86be0422034c1d1119228241df80688117039c0468a0880d7039c3c48381072d00de0bd806a805f0f843274021801e00bc406802f001e023c01b8021000210b43c985eb0cc6217443880a504b6101c0ed81230d9900de000802f001e0bfc007802f004210b442e803705f609bc14d82c70422007a01bc3d90956117c496883e8043000407d80ff001e00bc17f81db11ca008402a872d055e0d041e6889f104d00860078037124e03f40f780eb0042022a01bc00f005e239417f80f10e5a14ac33186cd01421d941f0815110ca050c14980eb006d03fe1b081db005e003c36640fd845a0a8404582c704960042045c2fd0422022a07dc00f005e1e4a07cc17d047503c61e18441088603c4224403f927a282401f809081a30124538402f805e023e00081db056900be22c802f01a20c5c000800f03b6023c07c86ae805f00bc14682910b8900be1ae80d1062e0004054802f016a05f40ed86ba81a318d407d830f062a0004007867304de18ac04a80d081f703ec148854c81f70d74017817d0c8900be1e1802f075a0eac52c409d86060b9204ac327013901d60a6824880d301a404a403f80ea00fa07cc0b501530b54054810881eb0f0c07a844880830104022827881ef059421540f587c21b0206fc45f01bd032600e80c911a103ce073848c81e30eac0dc40ef83a2046206fc2350891034e1fc853080f71d9c35d85c5099620da009c39313ce06fa007c0d300020b044a981b306ca004c4ab81650036054c0df816902ce058c17483d5049a0cc403d800e80d7098c03540d392260002068c6450cc6153431a83010c95004617d801f002102f605e88848193007446e80c911cd032e0a68450818f09c424440bd933a1e7c4ce80bc81871d4c3cd81cb0ef9030621f88f6817b049434a40b986de04ac08b8100809f02d402740b784360d44153405d8f661f8a02cc05d00b102ce0e581ba815b298c0db408f8aa6023a051c0a3097902a61d6804e80f311844b6400380060a3c03c40a3877e1fea04ec37d058e2062047c80d06c21b3203bc3e110d50146028869500a201da044c7db0f5a072c3e2408782fa09b449a407f87b212ac084850506ae1b6203dc1c3013a20d2019c291009200ca03cc2810bb500e601c86d706ae1b2a01bc2a1006d01de0a6856480cf0f8438f4065921e040202ec05d107a05dc0bd880a80bb05e40bd87f280b707d41d34051829e052c2c8404f878a106a01cc35b06be2222014c36b05b5009e2628020804700243364021845e006a00fc37d0a0609a42874013815e031c014400b80de02a2004c63303961932001c5c5050a20aa000c00300021cc2001c00100260004010800907be008c00580030096011c33f80268007000c102800b80720004010801f07be008c0058047004d002e01c80210006002c004807b00f100e60008021003e002c00483df00460f0c01c8047021223b439786eb0d02075c1bb849e8073000c005800914c601ec28580f4804f1d0c38982630ded008600180010042082c20a40218006002400583f90002008c1e180270416011c20e802109560f7c1e183d90e5e24c434087050af614940e5817103bd009e00080030012008c18484f308461cbc10583df07b2009c255835308be1be437e80890dd9009e1ec84ab0786112401c805c80170004009800900060f7c00080230016011c013867f00c9009e01180010006002400582110416011c1ef83ef004e0e6437185710df61bc4131832c8017013c025837307be007c02d800b00a215c437d814d065a042413183a513060302028c3cb00a1002e407800a80b71c1c02e8200809f082c21183a50612009c1ec84ab08be00e41a9892d0df500e61ec84ab08be0dcc059805a8017002c02786e2804f0f7c37087070df215bc377825d03c9007e1a784248013000400480138e260a3c2bd400b8dc2095c37140098002008c004800b0e5a000c000802307861c4c17682050ded002e000800a8013002c004871280171bac0a6857a801313fc396817d0e09000e000830d000600041ef80230012012c023800b04b20e7c1e883c902120d5400f400b8002008c00180090096011c1ef83dd0e8612cc1aa84770cf619dc33e80390a9d0026004800107be008c013801306a2002a013c00900020f7c011874306a21cb2004c0030002008c023800900ba0984372814d0ae900261ee84ab00ba1bac0a6857710d20ebc113856b0ae622ac32d400380020a24001800109a1000e0118001000600241ef874307ba0d4c1f784ab004e1be2004c003000201dc10a8259008e0dcc184806709920f44004807e80ef008c1ee83eb00020f7c25580770e121b94138857480ef12ac22f80030002011c280805d8dc205342b7400380020a24001401f884219f2001c3df0002000c011800b0002008c00f4047881a0fca00fc01f029a15d42b68577010e15ba00fc6e50dbe1b9c04386e080271374385400b89a21d0a001c35106a61c02000c00100060f3401183d909560f941f483ed0425000e00980010006002c17a86d50d560f3401183d90962100c25683c307fe276420f401581762282005c0150416002a00ac3cd0006008c1ec84b5088e12ac21a801300020bd400a86a90daa204c2f988990092049c16480f8802b004c368800b07f2004c00082f5079a)) (q (ReplayFast.packedGroup 6 0x41e6805300e2222c17e83d9096a111c023807e80e3014c00185eb05e6005c16f83cd0002011c137808502b9014e00185eb002e0b7c1e686cd00a601c425a84470cc62864042c0a510ae21c2038c3cd04de0f62029c88b05fa049c1ad838e802f000c000801705f6014c2f5802105360b1c281850f06fa082c0e8887100e20294099885d015e23c2029c0031101005e1e6800307b212d422384b1080612ac234800100a60bcc2f5888102b6057c0a88047014a051436688710102005c4ec888a802f140c00b81c900e2100441f40538006000433188810252048c44589390d9900661b7814901ae0404082812d010a0064029405792c6111c02b4041808202243f1409386d6022e01480828113000c3ea40878cea02d44464083858a0b5c161801a80530e8401481f1082100a601482c3006a298c00d4071801e01c2039c07300e301c44324073801e21aa038c00310d501be457850d066101a606080050705019e1e384c280bf0d3c1fe4057878a0aaa003c2b90606001a006c2c7001a0d0c17c4051851a03e201ec019011500c61488030804b0a0c012403b878e037a018c36101b500961a981dc80470a34043401d86460042009c1bd0781002e194818880130a5c128400586d6034c007820b102e004c44d80090416020c3ff80130f920014191821106a6213c43585f902ee072c3d1814d042e0e8425b8069036a015436d804909c222b2004c2110fc50016002821101060c8c1b58050800b020c02f820b002600140ec839301310016041839301060c8c00782fb0422017c105801309c20e840048005133e0224011800b149e0072005c9a50ffe264419c8070800b00240128083074201bc00984e1001e0c8c02f820b070e00144aa895912b600f40118093021a033c20c894508de293c0cd894a800b002400984e1001e017c1058005138a008c06a8974800b00240128083074201bc00984e10416003c3ff832305f608441c382a90126002c4e3810d0062261c067864309da18a4319817703820012018c025149e265c01d8409006225c2005c89505f60aa401180d5019e25dc01e80250f920434501841900ae019c214846f08da002c14e829f079e0dec19b833503960b9c06387f28013020c1d0801309c2003c19182fb0422017c105890111f2022403980090672238c52780c880e71ffc038c811108e05dc0e0824d08d501be03788c300e6239a037c07100de253204cc09903f6080c4e34099938a07f44e740938126026448c408f8be217640e585b281070844105836b05c1017e1b589ea80a3069c4f4816d05b5011616182da8083003c3f1401386d60b041fc83f705260b5c00982da8033006402080ab03ee07441ce811b074600040668674803302ac1fc829500be00640e88083054a03a41074019813a011400c808e808b02ac04e829507f2017c00d80f7030602ac02083f905321014000805108aa011204ec09d01560fe414a805f02dd02761ce80aa811f081c0c7408386da0a540e880a311e60d24041837f041d0116411807910f600ac24c40418cb60fe40228041052a017c152813d094902363d1887b014a17e2022c041052a0fe402f82a501c2083a020c36d052a0fdc0208045011a04f404f80d8811b073c022808d11f9010614a8041011e0a5413c82750462051c0a0809d02560e5a04ec29504f209d4118836d013a0fda047c1cf0cb6023c041813d013b051c0a088fc811f073c0a4808d81c6006a03fca110cc501ee0a684c680db07e4178406b86b6078451d89de80d30cbc029841080cf01bc053406386e60b04073895301e6231c0ed404f80c61f6201bc14302260e5a01ac37309f900be30f814d0a95007e40b817d109d0046163801e800f0d7c0274003859a004414d801100020084003806b056a00d40f780dd005e00dc1e683d90142000c2554037878a1ccc308857b00ce1c7c340835702520a1405a89de805f00840088007006a000403582b50efe0f84017403580020d9c262829503a200d422582a503160fea017c0110dd60f3403640078022008400083670e5e001c1fd83f7006a00dc15a807e800f000401f802100020044397806907b212ac23e8007056a0284001c003005e03d2036c7a10c42164c3bf8357050a284a034c36701de0efc4f58a24806f282407380a9095e0d2408981eb0205004601b802100020b3410c82c7040e0042023c151141100de000803f0042081c01b40078f3218840038696806f01a4010820b00da0ad402384f907b212ac25a845f088e00dc017c35f11b200bc428406d856a171c3bf8697008e0f8404640378d3a1b04303803700f501a601082070002008414a80a300d2000401081d10a061cbc1ec84ab08fa01b407d83bd000e134a036c0f1000200840e8850304161cbc1ec84b109161a5c34e86070d8a1b3c000802100da0fa42b3809d014a0ddc04788f481f70744281820b07b212d422384ab08fa0d7c07d806d0bde19a4265887480db01b40b8878b03d903ee1af8621016a001c16a87410b1629bc3c140f1800200840e8850304161cbc1ec84ab08fa03c4340872f07b212d422384ab08fa18440038a190af2029439140f18dd219dc00386088153039c1cb408f8532099a023c3ad07560f3434087290af6011c308835f0516013a03fc0a107b212ac27c80f5011e01fa050c3e307d2) (ReplayFast.packedGroup 5 0x540444023817a03a4055800f056a0c1c518400d801a1484017809700460d9407580268047000405e82b5001a0afc290802f012e0f841e9800f0d5603b403682fb0146004651883c701090036000800f01de101401c8011008a035415a84a3001a120401e80ab00330c4c481401191a60f4c16383c1005e025c07589270035003633980a7019a02d445b4001806200041e98503012a0b1c28783c1002202bc03e800c800300c40268001007a03bc07480ab014a001e0468478800303a4018800510ae000449f80ef080a010c1f0800f0046128c260848108c6006402980070151006615c8019044e0c0c028807680470ae41de830300b6089c011831c8063027c002885700d2084402280ef0576101406a800f00b20ad410e84a30082116c03880c7006201da04fc0450156027c1aa803c813f0ad406a808d010a01fc01e80a5068e22ca00cc93505a20064064409b820a07a41a5409781ae04540a4408f824e111c21d82c908fd01ee004814480e7021c01e4017802e00b2030c03d06b6028a026c06101560014194891301260132030c2c11151013601e809900fe029401581230099010618c804080af07440394043852601ca017c22d00e5009614180b2803302d403b400f80fe0a3c04240098032039c02283df008600240a8809301de0f141a88099014a032c03f4009801e0dbc0698073000a03bc05f83f90012025c06e80e7008a084402c802f05f609fc1bb833d092a117401280a0805f01140c8885f08f6121c1d4808f00f6030a007c00f013e026c090836f01a601cc1f08005080a0fe4004819101de054401f806903b20844020805903260e840308319005e279402b400f81720552000c001001d03be000888c8007000400140878002021a034c00100d1023e000808e811b000404640e98002225200fc001003d00be000802e81870004061405d8002017202cc00100b100e60008038817b000405e40e1800225ba06fc0010709036e000852881b300041c140d58002208a05bc001016d033e0008860819b00043cf40c980021ab2063c0010a95030600085f48157000433a40a980021ae2053c0010dad029600087a28147000444e40a18002205a04ec00110c50266000887a8113000439a40858002213a03fc0010bf101de000863280e3000430240578002187a029c0010c85011e000884a808b000444d403d80021b6a010c371030e011200bc2550081003e01c88570da5000e01e87a30bf219d41e2807300ee0a140018297127e22741ab80470f69000e3d1808d0bf201cc14280770cea053402b889d01ce0062000c00f00061cb400187930042000c179801705be))) (q (q (ReplayFast.packedGroup 4 0x360468a18800b0ad405580030142029401e808500fe01240008055013a00340028099011a094c50c8441113e0d1a006c0a1009202940918085000603bc043801f01a20b4c21d83b100cd000e006800306c200f2001c00301410036001800d0142028c1ae835301de011401481b28007007400d80ef06a2000c022401d803603bc1af803c8037007400d834d124e022c0004021802a000200dc34d003601141aa801d124e022c01e401d801a028a00dc00d0146001400582470016046c00e80ab01d206a400d89890176022200dc00b00b900361ac80a1069a036c1ab80ef069e0114010800d003500861c380608037008400d400d858200d4072809a801300540048027008602fa004c023010200fc022801500120034077814301ba00bc00880a106a20092017c01510ae009e00680ef078a008c040803f008a0d4406a809900fe01d4052402380f6005600a8091002a039c01b40158022003405b800f01aa03bc1e280a3015603841898a30802301fc0a680a4801b003c1b9892700c60354049804b00ca073406c80ad01c6054c00d806f11a600340608047019a033c0a68016801b249c049804b06e6020c17d8063001e029403f80d901aa053405581290021000600080a30002003405e812f010a0f1c00a80610045005607480ab0236) (ReplayFast.packedGroup 3 0xc02788a5002d001e1b28982800302141e38003008a0f7c0078005002a0ad42608463094612040008007001200f406f80a101560064077839f06e2013c0584009800a003c04283c7008a005415a805f0936000c05e838a800f02140028003008a0f7c007801100fe02941e38015007a049c01980dd078e22e40f040058012001442b803d000e035405282b500f2000c04280ab078e1124220800c800f01e40528005056a000c01e808501560f1c09180070a06143c02b80dd07c2277c2118086800f02ac01e80a5000a0ad4074800b000e03ba005c085007a01e41b680030016006c0158441007605c437a401b8156)) (q (ReplayFast.packedGroup 2 0x53400a8021017a001c05587b514220ecc220800b08be0b041b2831e800f054405581450002050c0758005002a02f4097814d078e003c001809d00160b0400380e9018a02241ea80bb00262284491897f048600b2003c005002a02f4097800f000e0022005c03d01de01cc189806b011e0ec42e94009813a) (ReplayFast.packedGroup 0 0x50146021403f80a5078e000400780050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15978 : (runProg 6 (evenMask 217) (s15978,get4 s15978 0) p15978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h93 h94 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u75 := (R u92 (R u76 (R u74 Z575 74) 76) 92)
  have u80 := (R u92 (R u76 (R u74 Z584 74) 76) 92)
  have u68 := (R u92 (R u76 (R u74 Z586 74) 76) 92)
  have u108 := (R u92 (R u76 (R u74 Z588 74) 76) 92)
  have good : Claims4 f s15978 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5732,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1996 7),Z3326,(R Z5069 u84 84)⟩,⟨⟨Z599,(R (R Z5856 u63 63) u127 127),Z599,Z599⟩,(R u62 Z2354 62),Z3780,(R (R (R Z5221 u63 63) u91 91) u127 127)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z6868 u68 68),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2669,Z4478,(R Z5458 u91 91)⟩,⟨⟨Z1732,Z7586,Z1732,Z1732⟩,Z2864,(R (R (R Z4981 u78 78) u96 96) u106 106),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5758 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u104 (R Z2081 u103 103) 104),Z3427,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127)⟩,⟨⟨Z761,Z6407,Z761,Z761⟩,Z2428,Z3830,Z5259⟩,⟨⟨Z1182,(R (R (R Z7211 u75 75) u82 82) u108 108),Z1182,Z1182⟩,Z2686,Z4610,(R Z5488 u91 91)⟩,⟨⟨Z1794,(R Z7714 u108 108),Z1794,Z1794⟩,(R u104 Z2923 104),(R (R (R Z5001 u63 63) u78 78) u127 127),(R (R (R Z5651 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5780 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z2194,Z3615,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z6785 u68 68) u80 80),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u121 Z2538 121),Z3876,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u93 Z1487 93),(R (R Z7400 u80 80) u82 82),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2749,(R (R Z4912 u78 78) u84 84),(R Z5593 u96 96)⟩,⟨⟨(R Z1839 u40 40),Z7815,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z5017 u78 78) u106 106),(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5814 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z2254,Z3710,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u93 Z1051 93),(R Z6816 u68 68),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2623,(R (R Z4150 u84 84) u106 106),(R (R (R Z5433 u91 91) u96 96) u106 106)⟩,⟨⟨(R u1 Z1672 1),(R Z7490 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2792 62),(R Z4933 u78 78),(R (R Z5613 u96 96) u106 106)⟩,⟨(R Z1950 u40 40),(R u62 (R u57 Z3130 57) 62),(R Z5038 u78 78),(R (R Z5706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5740,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u104 Z2069 104),Z3353,(R (R (R Z5089 u84 84) u91 91) u96 96)⟩,⟨⟨Z667,(R Z5860 u124 124),Z667,Z667⟩,(R u62 Z2362 62),Z3786,(R Z5238 u96 96)⟩,⟨⟨(R u7 Z1132 7),(R Z6881 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2674,Z4518,(R (R Z5466 u91 91) u106 106)⟩,⟨⟨Z1750,(R Z7614 u108 108),Z1750,Z1750⟩,(R Z2900 u64 64),(R (R Z4985 u78 78) u96 96),(R (R Z5636 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5766 u106 106) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z2093 57),Z3469,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z6723 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2454,Z3858,Z5264⟩,⟨⟨Z1200,(R Z7241 u75 75),Z1200,Z1200⟩,Z2704,(R Z4688 u124 124),(R (R (R Z5493 u63 63) u91 91) u127 127)⟩,⟨⟨(R Z1816 u103 103),(R Z7728 u108 108),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z2936 57),(R Z5005 u78 78),Z5656⟩⟩,⟨⟨⟨Z267,(R (R (R Z5785 u63 63) u106 106) u127 127),Z267,Z267⟩,Z2213,Z3620,(R Z5162 u84 84)⟩,⟨⟨Z971,(R (R Z6793 u68 68) u82 82),Z971,Z971⟩,(R u121 Z2547 121),Z3881,Z5300⟩,⟨⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z7421 u80 80),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R Z2769 u125 125),(R (R Z4918 u78 78) u84 84),(R Z5601 u96 96)⟩,⟨⟨Z1871,(R Z7827 u108 108),Z1871,Z1871⟩,(R u57 Z3020 57),(R Z5023 u78 78),Z5689⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5834 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z2310,Z3735,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1064 93),(R (R Z6835 u68 68) u108 108),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2640,(R Z4178 u84 84),(R (R Z5438 u91 91) u96 96)⟩,⟨⟨(R u65 Z1695 65),(R Z7515 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),(R (R (R Z4953 u78 78) u91 91) u96 96),(R Z5617 u96 96)⟩,⟨Z1957,(R u62 Z3191 62),(R Z5044 u78 78),(R Z5710 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5748 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u104 Z2073 104),Z3375,(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5866 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u62 Z2368 62),Z3805,(R Z5243 u96 96)⟩,⟨⟨(R u71 Z1161 71),(R Z7018 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2678,(R Z4556 u106 106),(R (R (R Z5471 u91 91) u106 106) u124 124)⟩,⟨⟨(R (R Z1763 u66 66) u106 106),Z7636,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2909,(R (R (R Z4989 u78 78) u96 96) u124 124),(R Z5640 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5770 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z2126 121),Z3505,(R Z5145 u84 84)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R (R Z6753 u68 68) u75 75),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R (R Z2480 u40 40) u64 64),Z3862,(R Z5268 u106 106)⟩,⟨⟨(R Z1231 u84 84),(R Z7272 u75 75),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2717 u84 84) u124 124),(R Z4716 u124 124),(R (R (R Z5505 u63 63) u91 91) u127 127)⟩,⟨⟨Z1822,(R Z7799 u108 108),Z1822,Z1822⟩,(R u57 Z2942 57),(R Z5009 u78 78),(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z5794 u124 124),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,(R (R Z2240 u75 75) u108 108),Z3647,(R Z5172 u84 84)⟩,⟨⟨Z977,(R (R Z6799 u68 68) u82 82),Z977,Z977⟩,Z2582,(R Z4086 u78 78),Z5307⟩,⟨⟨Z1553,(R Z7461 u80 80),Z1553,Z1553⟩,(R u62 Z2777 62),(R (R Z4924 u78 78) u96 96),(R Z5605 u96 96)⟩,⟨⟨Z1905,(R Z7838 u108 108),Z1905,Z1905⟩,(R u57 Z3033 57),(R (R (R Z5028 u63 63) u78 78) u127 127),Z5695⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5842 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2334,Z3757,(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z1077,(R Z6857 u68 68),Z1077,Z1077⟩,Z2661,Z4218,(R Z5445 u91 91)⟩,⟨⟨Z1712,(R Z7546 u82 82),Z1712,Z1712⟩,(R u126 Z2815 126),(R (R Z4957 u78 78) u91 91),(R Z5621 u96 96)⟩,⟨(R u104 Z1963 104),(R u126 Z3201 126),(R (R Z5052 u78 78) u124 124),(R Z5714 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5754 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u104 (R Z2077 u103 103) 104),Z3388,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5870 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2401,Z3824,Z5247⟩,⟨⟨(R u71 Z1171 71),(R (R Z7195 u75 75) u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2682,(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z5476 u91 91)⟩,⟨⟨Z1773,(R Z7701 u108 108),Z1773,Z1773⟩,(R u104 Z2916 104),(R Z4993 u78 78),(R (R (R Z5646 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5775 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z2160 u10 10),Z3531,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨Z922,(R (R Z6761 u68 68) u75 75),Z922,Z922⟩,(R u57 Z2509 57),Z3868,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z1355,(R (R Z7288 u75 75) u108 108),Z1355,Z1355⟩,Z2735,(R (R Z4904 u78 78) u84 84),(R (R Z5588 u96 96) u106 106)⟩,⟨⟨Z1832,(R Z7804 u108 108),Z1832,Z1832⟩,(R u57 Z2948 57),(R (R Z5013 u78 78) u106 106),(R (R (R Z5671 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5800 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z2247,Z3663,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z986,(R Z6807 u68 68),Z986,Z986⟩,(R (R Z2610 u82 82) u122 122),(R (R (R Z4118 u63 63) u78 78) u127 127),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨Z1620,(R Z7471 u80 80),Z1620,Z1620⟩,(R u62 Z2786 62),(R Z4928 u78 78),(R (R Z5609 u96 96) u106 106)⟩,⟨(R Z1921 u103 103),(R (R Z3093 u28 28) u64 64),(R (R Z5034 u78 78) u124 124),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5849 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R Z2345 u125 125),Z3763,(R Z5211 u91 91)⟩,⟨⟨Z1100,(R Z6863 u68 68),Z1100,Z1100⟩,Z2665,(R Z4434 u96 96),(R (R Z5454 u91 91) u106 106)⟩,⟨⟨Z1724,(R (R Z7561 u82 82) u108 108),Z1724,Z1724⟩,Z2826,(R (R Z4961 u78 78) u91 91),(R Z5626 u96 96)⟩,⟨(R u7 Z1990 7),(R u126 Z3304 126),(R (R (R (R Z5056 u63 63) u78 78) u124 124) u127 127),Z5722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5734,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1997 7),Z3335,(R Z5070 u84 84)⟩,⟨⟨(R u93 Z641 93),Z5857,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u62 Z2356 62),Z3782,(R Z5235 u96 96)⟩,⟨⟨(R Z1126 u94 94),(R (R Z6870 u68 68) u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2670,Z4486,(R Z5461 u91 91)⟩,⟨⟨Z1739,Z7605,Z1739,Z1739⟩,(R (R Z2875 u103 103) u127 127),(R (R Z4982 u78 78) u96 96),(R Z5633 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5759 u106 106) u124 124),Z88,Z88⟩,Z2083,Z3428,(R Z5132 u84 84)⟩,⟨⟨Z772,Z6463,Z772,Z772⟩,Z2431,Z3833,Z5261⟩,⟨⟨Z1193,(R Z7216 u75 75),Z1193,Z1193⟩,Z2693,(R Z4614 u124 124),(R Z5489 u91 91)⟩,⟨⟨Z1799,Z7715,Z1799,Z1799⟩,(R u104 Z2924 104),(R (R Z5002 u78 78) u106 106),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z2196,Z3616,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R Z966 u84 84),(R (R Z6786 u68 68) u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2541 121),Z3877,Z5294⟩,⟨⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z7412 u80 80),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2761,(R (R Z4914 u78 78) u84 84),(R (R Z5596 u96 96) u124 124)⟩,⟨⟨(R Z1844 u40 40),(R Z7819 u108 108),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5018 u78 78) u106 106),Z5683⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z2256,Z3713,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1054 93),(R Z6822 u68 68),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2632,(R Z4154 u84 84),(R (R Z5434 u91 91) u96 96)⟩,⟨⟨(R u65 Z1689 65),(R Z7494 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2800 126),(R Z4934 u78 78),(R (R Z5614 u96 96) u106 106)⟩,⟨(R u104 Z1951 104),(R u62 Z3181 62),(R Z5039 u78 78),(R (R (R Z5707 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5741 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u104 Z2070 104),Z3355,(R (R Z5093 u84 84) u91 91)⟩,⟨⟨(R Z675 u10 10),(R (R Z5861 u63 63) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,(R u62 Z2364 62),Z3789,(R Z5240 u96 96)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6913 u75 75) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2675,Z4534,(R (R Z5467 u91 91) u106 106)⟩,⟨⟨(R (R Z1760 u66 66) u106 106),Z7615,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R (R Z2902 u40 40) u64 64),(R (R Z4986 u78 78) u96 96),(R (R (R Z5637 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z2095 57),Z3472,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6724 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2461,Z3859,Z5265⟩,⟨⟨Z1212,(R (R Z7244 u75 75) u108 108),Z1212,Z1212⟩,(R (R Z2714 u84 84) u124 124),(R (R Z4692 u63 63) u127 127),(R Z5496 u91 91)⟩,⟨⟨Z1818,Z7769,Z1818,Z1818⟩,(R u57 Z2938 57),(R Z5006 u78 78),Z5659⟩⟩,⟨⟨⟨Z269,(R (R Z5786 u106 106) u124 124),Z269,Z269⟩,(R Z2236 u108 108),Z3642,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨Z973,(R (R Z6794 u68 68) u82 82),Z973,Z973⟩,(R u121 Z2548 121),(R (R Z4050 u78 78) u84 84),(R Z5301 u124 124)⟩,⟨⟨(R u62 Z1515 62),(R Z7427 u80 80),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2770 u125 125),(R (R (R Z4919 u78 78) u84 84) u124 124),(R Z5602 u96 96)⟩,⟨⟨Z1879,(R Z7828 u108 108),Z1879,Z1879⟩,(R u57 Z3021 57),(R Z5024 u78 78),(R Z5691 u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,Z2316,Z3738,(R Z5187 u84 84)⟩,⟨⟨(R u93 Z1067 93),(R Z6836 u68 68),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2644,(R (R Z4182 u84 84) u124 124),(R (R (R (R Z5442 u63 63) u91 91) u96 96) u127 127)⟩,⟨⟨(R u65 Z1698 65),(R (R Z7518 u82 82) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2809 126),(R (R Z4954 u78 78) u91 91),(R Z5618 u96 96)⟩,⟨Z1959,(R u62 Z3192 62),(R (R (R Z5046 u63 63) u78 78) u127 127),(R Z5711 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5749 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u104 Z2074 104),Z3382,(R (R Z5116 u84 84) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5867 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z2377 126),Z3806,(R Z5244 u96 96)⟩,⟨⟨(R u71 Z1163 71),(R Z7031 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2679,(R Z4564 u106 106),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127)⟩,⟨⟨(R (R Z1764 u66 66) u106 106),Z7660,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u104 Z2910 104),(R (R (R (R Z4990 u63 63) u78 78) u96 96) u127 127),(R (R (R Z5642 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5771 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,Z2147,Z3521,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z868,(R (R Z6756 u68 68) u75 75),Z868,Z868⟩,(R u104 Z2482 104),Z3863,(R Z5270 u106 106)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),(R (R Z7274 u75 75) u108 108),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R (R Z2718 u84 84) u124 124),(R (R Z4718 u63 63) u127 127),(R (R (R Z5507 u63 63) u91 91) u127 127)⟩,⟨⟨Z1826,Z7800,Z1826,Z1826⟩,(R u57 Z2943 57),(R (R Z5010 u78 78) u124 124),(R Z5665 u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z5796,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,Z2243,Z3649,(R Z5173 u84 84)⟩,⟨⟨Z980,(R (R (R Z6802 u68 68) u82 82) u108 108),Z980,Z980⟩,Z2585,(R Z4098 u78 78),(R Z5308 u124 124)⟩,⟨⟨Z1558,(R (R Z7464 u80 80) u108 108),Z1558,Z1558⟩,(R u62 Z2780 62),(R Z4925 u78 78),(R (R Z5606 u96 96) u124 124)⟩,⟨⟨Z1914,(R Z7849 u108 108),Z1914,Z1914⟩,(R u121 Z3058 121),(R Z5029 u78 78),(R Z5696 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5844,(R u7 Z342 7),(R u7 Z342 7)⟩,Z2336,Z3759,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨Z1079,(R (R Z6859 u68 68) u108 108),Z1079,Z1079⟩,Z2662,(R Z4334 u91 91),(R Z5447 u91 91)⟩,⟨⟨Z1718,(R (R Z7548 u82 82) u108 108),Z1718,Z1718⟩,(R u126 Z2816 126),(R (R Z4958 u78 78) u91 91),(R Z5622 u96 96)⟩,⟨(R u104 Z1965 104),(R u126 Z3202 126),(R (R (R Z5053 u63 63) u78 78) u127 127),(R (R Z5715 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5755 u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u104 (R Z2078 u103 103) 104),Z3390,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2402,Z3827,Z5254⟩,⟨⟨(R u71 Z1172 71),(R (R (R Z7198 u75 75) u80 80) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2683,Z4590,(R Z5478 u91 91)⟩,⟨⟨Z1787,Z7705,Z1787,Z1787⟩,(R u104 Z2920 104),(R Z4995 u78 78),(R (R Z5648 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5776 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z2161 u10 10),Z3534,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z926,(R (R (R Z6779 u68 68) u80 80) u82 82),Z926,Z926⟩,(R u57 Z2512 57),Z3873,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨⟨Z1358,Z7375,Z1358,Z1358⟩,Z2740,(R (R (R Z4908 u78 78) u84 84) u96 96),(R Z5589 u96 96)⟩,⟨⟨Z1833,Z7806,Z1833,Z1833⟩,(R u121 Z2955 121),(R (R Z5014 u78 78) u106 106),Z5673⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5804,(R u71 Z320 71),(R u71 Z320 71)⟩,Z2248,Z3675,(R Z5178 u84 84)⟩,⟨⟨Z989,(R Z6810 u68 68),Z989,Z989⟩,(R (R Z2611 u82 82) u122 122),(R Z4122 u84 84),(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),(R Z7473 u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u62 Z2787 62),(R Z4930 u78 78),(R (R Z5610 u96 96) u106 106)⟩,⟨Z1924,(R (R Z3094 u28 28) u64 64),(R (R (R Z5035 u63 63) u78 78) u127 127),(R Z5703 u124 124)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2346 u125 125),Z3775,(R (R Z5212 u91 91) u106 106)⟩,⟨⟨Z1102,(R (R Z6865 u68 68) u108 108),Z1102,Z1102⟩,Z2666,(R Z4456 u96 96),(R Z5455 u91 91)⟩,⟨⟨Z1726,Z7581,Z1726,Z1726⟩,(R Z2849 u63 63),(R (R (R (R Z4965 u63 63) u78 78) u91 91) u127 127),(R Z5628 u96 96)⟩,⟨(R u7 Z1992 7),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5060 u84 84) u96 96),(R Z5723 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5735,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u104 Z2067 104),Z3337,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z5858 u124 124),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,(R u62 Z2358 62),Z3783,(R Z5236 u96 96)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z6878 u68 68) u108 108),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2671,(R (R Z4510 u63 63) u127 127),(R (R (R Z5463 u63 63) u91 91) u127 127)⟩,⟨⟨Z1741,(R Z7608 u108 108),Z1741,Z1741⟩,(R (R Z2876 u103 103) u127 127),(R (R Z4983 u78 78) u96 96),(R Z5634 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z2086 57),Z3452,(R Z5133 u84 84)⟩,⟨⟨Z774,(R Z6519 u108 108),Z774,Z774⟩,(R (R Z2451 u103 103) u127 127),Z3835,Z5262⟩,⟨⟨Z1195,(R Z7220 u75 75),Z1195,Z1195⟩,Z2695,(R (R Z4618 u63 63) u127 127),(R Z5491 u91 91)⟩,⟨⟨(R Z1813 u103 103),Z7717,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2926,(R Z5003 u78 78),(R Z5653 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5783 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z2198,Z3618,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z6789 u68 68) u80 80) u108 108),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u121 Z2542 121),Z3878,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7416 u80 80),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R Z2766 u125 125),(R (R Z4916 u78 78) u84 84),(R (R (R Z5597 u63 63) u96 96) u127 127)⟩,⟨⟨(R u104 Z1845 104),Z7820,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127),(R Z5685 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5827 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z2259,Z3716,(R Z5184 u84 84)⟩,⟨⟨Z1056,(R Z6831 u68 68),Z1056,Z1056⟩,Z2635,(R Z4166 u84 84),(R (R Z5436 u91 91) u96 96)⟩,⟨⟨(R u65 Z1692 65),(R (R Z7497 u82 82) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2803 126),(R (R Z4935 u78 78) u124 124),(R (R (R Z5615 u96 96) u106 106) u124 124)⟩,⟨(R u104 Z1952 104),(R u62 Z3182 62),(R (R (R Z5041 u63 63) u78 78) u127 127),(R Z5708 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5742 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u104 Z2071 104),Z3357,(R (R Z5096 u84 84) u91 91)⟩,⟨⟨(R Z678 u10 10),(R (R (R Z5862 u63 63) u124 124) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,(R u62 Z2365 62),Z3801,(R Z5241 u96 96)⟩,⟨⟨(R u7 Z1139 7),Z7009,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2676,(R Z4546 u124 124),(R (R Z5468 u91 91) u106 106)⟩,⟨⟨(R Z1761 u66 66),(R Z7627 u108 108),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z2903 u40 40) u64 64),(R (R Z4987 u78 78) u96 96),(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5768 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z2121 121),Z3498,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z6725 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2475 u40 40) u64 64),Z3860,(R Z5266 u124 124)⟩,⟨⟨Z1224,(R Z7265 u75 75),Z1224,Z1224⟩,(R Z2715 u84 84),(R Z4702 u124 124),(R (R (R Z5498 u63 63) u91 91) u127 127)⟩,⟨⟨Z1820,(R Z7778 u108 108),Z1820,Z1820⟩,(R u57 Z2939 57),(R Z5007 u78 78),(R Z5661 u124 124)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5787 u63 63) u106 106) u127 127),Z270,Z270⟩,(R (R Z2237 u75 75) u108 108),Z3644,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨Z974,(R (R Z6795 u68 68) u82 82),Z974,Z974⟩,Z2560,(R Z4079 u78 78),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u62 Z1516 62),(R Z7437 u80 80),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2772,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),(R Z5603 u96 96)⟩,⟨⟨Z1893,Z7830,Z1893,Z1893⟩,(R u57 Z3022 57),(R Z5025 u78 78),(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5839,(R u7 Z337 7),(R u7 Z337 7)⟩,Z2320,Z3754,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1072,(R Z6837 u68 68),Z1072,Z1072⟩,Z2646,(R (R Z4183 u84 84) u124 124),(R Z5443 u91 91)⟩,⟨⟨(R u65 Z1701 65),(R Z7520 u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),(R (R Z4955 u78 78) u91 91),(R Z5619 u96 96)⟩,⟨(R u104 Z1961 104),(R u62 Z3193 62),(R Z5048 u78 78),(R Z5712 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5750 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u104 Z2075 104),Z3385,(R (R (R Z5117 u84 84) u96 96) u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u126 Z2382 126),Z3808,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u71 Z1167 71),(R Z7032 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2680,(R Z4570 u106 106),(R Z5474 u91 91)⟩,⟨⟨Z1765,(R Z7663 u108 108),Z1765,Z1765⟩,(R u104 Z2912 104),(R Z4991 u78 78),(R Z5643 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5772 u106 106) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,Z2157,Z3528,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z877,(R (R Z6757 u68 68) u75 75),Z877,Z877⟩,(R u104 Z2488 104),Z3864,(R Z5273 u106 106)⟩,⟨⟨(R (R Z1234 u84 84) u96 96),(R Z7276 u75 75),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2722,(R (R Z4726 u63 63) u127 127),(R (R (R (R Z5508 u63 63) u91 91) u124 124) u127 127)⟩,⟨⟨Z1827,Z7801,Z1827,Z1827⟩,(R u57 Z2945 57),(R (R (R Z5011 u63 63) u78 78) u127 127),(R Z5668 u106 106)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z5797,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z2244,Z3653,(R Z5174 u84 84)⟩,⟨⟨Z982,(R (R Z6804 u68 68) u82 82),Z982,Z982⟩,(R Z2607 u122 122),(R Z4102 u78 78),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7468 u80 80),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u62 Z2781 62),(R Z4926 u78 78),(R (R (R Z5607 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z1919 u103 103),(R Z7851 u108 108),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z5030 u78 78),(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5846 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z2342 u125 125),Z3760,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127)⟩,⟨⟨Z1088,(R Z6860 u68 68),Z1088,Z1088⟩,Z2663,(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R Z5452 u91 91) u124 124)⟩,⟨⟨Z1720,(R Z7549 u82 82),Z1720,Z1720⟩,(R u126 Z2818 126),(R (R Z4959 u78 78) u91 91),(R (R (R Z5624 u63 63) u96 96) u127 127)⟩,⟨(R u104 Z1966 104),(R u126 Z3207 126),(R (R Z5054 u78 78) u124 124),(R (R (R Z5716 u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5756 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u104 (R Z2079 u103 103) 104),Z3422,(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2425 u63 63),Z3828,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7204 u75 75) u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2684,Z4594,(R (R (R Z5480 u63 63) u91 91) u127 127)⟩,⟨⟨Z1791,(R Z7708 u108 108),Z1791,Z1791⟩,(R u104 Z2921 104),(R Z4996 u78 78),(R (R (R Z5649 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5777 u106 106) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z2162 u10 10),Z3572,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨Z938,(R (R Z6780 u68 68) u80 80),Z938,Z938⟩,(R u57 Z2518 57),Z3874,Z5278⟩,⟨⟨(R Z1363 u28 28),(R Z7379 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2741,(R (R Z4910 u78 78) u84 84),(R Z5591 u96 96)⟩,⟨⟨Z1834,(R Z7812 u108 108),Z1834,Z1834⟩,(R u121 Z2956 121),(R (R Z5015 u78 78) u106 106),Z5676⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5806 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,Z2250,Z3677,(R Z5179 u84 84)⟩,⟨⟨Z1023,(R Z6811 u68 68),Z1023,Z1023⟩,(R (R Z2612 u82 82) u122 122),(R (R Z4138 u84 84) u96 96),(R (R Z5431 u91 91) u96 96)⟩,⟨⟨(R (R Z1629 u28 28) u64 64),(R (R Z7483 u80 80) u108 108),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u62 Z2789 62),(R Z4931 u78 78),(R (R Z5611 u96 96) u106 106)⟩,⟨(R Z1945 u40 40),(R (R Z3097 u28 28) u64 64),(R Z5036 u78 78),(R (R Z5704 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z514 u12 12),Z5854,(R Z514 u12 12),(R Z514 u12 12)⟩,Z2348,Z3776,(R Z5215 u91 91)⟩,⟨⟨Z1105,(R Z6866 u68 68),Z1105,Z1105⟩,Z2667,(R (R Z4462 u96 96) u124 124),(R Z5456 u91 91)⟩,⟨⟨Z1729,(R Z7584 u108 108),Z1729,Z1729⟩,Z2852,(R (R Z4979 u78 78) u96 96),(R (R Z5630 u96 96) u124 124)⟩,⟨(R u7 Z1993 7),Z3321,(R (R Z5063 u84 84) u106 106),Z5729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5739,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u104 Z2068 104),Z3351,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z654,(R (R Z5859 u63 63) u127 127),Z654,Z654⟩,(R u62 Z2360 62),Z3784,(R (R Z5237 u96 96) u106 106)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z6879 u68 68) u108 108),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2673,(R (R Z4512 u63 63) u127 127),(R (R Z5464 u91 91) u106 106)⟩,⟨⟨Z1744,Z7612,Z1744,Z1744⟩,Z2878,(R (R Z4984 u78 78) u96 96),(R Z5635 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5761 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z2089 57),Z3456,(R Z5135 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6615 u108 108),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z2452 u103 103) u127 127),Z3854,Z5263⟩,⟨⟨Z1197,(R (R Z7223 u75 75) u108 108),Z1197,Z1197⟩,Z2698,(R (R Z4670 u63 63) u127 127),(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R Z1814 u103 103),(R Z7727 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z2935 57),(R Z5004 u78 78),Z5654⟩⟩,⟨⟨⟨Z247,(R (R Z5784 u106 106) u124 124),Z247,Z247⟩,Z2207,Z3619,(R Z5158 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z6791 u68 68) u80 80),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u121 Z2544 121),Z3879,Z5299⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z7419 u80 80) u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2767 u125 125),(R (R Z4917 u78 78) u84 84),(R (R Z5598 u96 96) u106 106)⟩,⟨⟨(R (R Z1868 u68 68) u108 108),Z7822,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u62 (R u57 Z2971 57) 62),(R Z5022 u78 78),(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u103 103),(R Z5833 u124 124),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,Z2295,Z3733,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R u93 Z1058 93),(R Z6832 u68 68),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2637,(R Z4170 u84 84),(R (R Z5437 u91 91) u96 96)⟩,⟨⟨(R u65 Z1694 65),(R Z7499 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2806 126),(R (R (R Z4936 u63 63) u78 78) u127 127),(R (R (R (R Z5616 u63 63) u96 96) u106 106) u127 127)⟩,⟨(R u104 Z1953 104),(R u62 Z3183 62),(R Z5043 u78 78),(R Z5709 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5747,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u104 Z2072 104),Z3372,(R (R Z5099 u84 84) u91 91)⟩,⟨⟨Z705,(R (R Z5865 u63 63) u127 127),Z705,Z705⟩,(R u62 Z2367 62),Z3803,(R Z5242 u96 96)⟩,⟨⟨(R u7 Z1145 7),(R Z7012 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2677,(R Z4554 u106 106),(R (R Z5470 u91 91) u106 106)⟩,⟨⟨(R (R Z1762 u66 66) u106 106),(R Z7628 u108 108),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R (R Z2904 u40 40) u64 64),(R (R Z4988 u78 78) u96 96),(R Z5639 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5769 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z2123 121),Z3501,(R Z5139 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z6727 u68 68) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2477 u64 64),Z3861,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R (R Z1230 u84 84) u96 96),(R (R Z7268 u75 75) u108 108),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4706 u63 63) u127 127),(R (R (R Z5502 u63 63) u91 91) u127 127)⟩,⟨⟨Z1821,Z7797,Z1821,Z1821⟩,(R u57 Z2940 57),(R Z5008 u78 78),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),Z289,Z289⟩,(R (R Z2239 u75 75) u108 108),Z3645,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z976,(R (R Z6798 u68 68) u82 82),Z976,Z976⟩,Z2581,(R (R Z4081 u78 78) u106 106),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u62 Z1520 62),(R Z7442 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2774 62),(R (R Z4922 u78 78) u91 91),(R Z5604 u96 96)⟩,⟨⟨Z1902,Z7831,Z1902,Z1902⟩,(R u57 Z3032 57),(R Z5026 u78 78),Z5693⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5840,(R u7 Z339 7),(R u7 Z339 7)⟩,Z2325,Z3756,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z1076,(R Z6856 u68 68),Z1076,Z1076⟩,Z2660,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z5444 u91 91) u106 106)⟩,⟨⟨(R u65 Z1703 65),(R (R Z7542 u82 82) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2813 126),(R (R (R Z4956 u78 78) u91 91) u106 106),(R Z5620 u96 96)⟩,⟨(R u104 Z1962 104),(R (R u62 Z3194 62) u64 64),(R (R (R Z5050 u63 63) u78 78) u127 127),(R Z5713 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u104 Z2076 104),Z3386,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5869 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 Z2388 126),Z3823,(R (R (R Z5246 u63 63) u96 96) u127 127)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7191 u75 75) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2681,(R (R Z4582 u106 106) u124 124),(R Z5475 u91 91)⟩,⟨⟨Z1771,Z7667,Z1771,Z1771⟩,(R u104 Z2914 104),(R (R Z4992 u78 78) u106 106),(R Z5644 u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,(R Z2159 u10 10),Z3530,(R (R Z5148 u84 84) u106 106)⟩,⟨⟨Z880,(R (R (R Z6760 u68 68) u75 75) u108 108),Z880,Z880⟩,(R (R Z2503 u80 80) u108 108),Z3866,(R Z5274 u106 106)⟩,⟨⟨(R u57 Z1251 57),(R (R Z7287 u75 75) u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2731,(R (R (R Z4730 u63 63) u124 124) u127 127),(R Z5587 u96 96)⟩,⟨⟨Z1828,Z7802,Z1828,Z1828⟩,(R u57 Z2947 57),(R (R Z5012 u78 78) u106 106),(R (R Z5670 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5799,(R u7 Z317 7),(R u7 Z317 7)⟩,Z2245,Z3656,(R Z5175 u84 84)⟩,⟨⟨Z983,(R Z6806 u68 68),Z983,Z983⟩,(R (R Z2608 u82 82) u122 122),(R (R Z4114 u78 78) u124 124),(R Z5310 u124 124)⟩,⟨⟨Z1614,(R (R Z7470 u80 80) u108 108),Z1614,Z1614⟩,(R u62 Z2783 62),(R (R Z4927 u78 78) u106 106),(R (R Z5608 u96 96) u106 106)⟩,⟨(R Z1920 u103 103),(R Z3092 u64 64),(R Z5032 u78 78),(R Z5700 u124 124)⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),Z5847,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R Z2344 u125 125),Z3762,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z1098,(R Z6861 u68 68),Z1098,Z1098⟩,Z2664,(R (R Z4432 u96 96) u106 106),(R (R (R Z5453 u63 63) u91 91) u127 127)⟩,⟨⟨Z1723,(R Z7551 u82 82),Z1723,Z1723⟩,Z2825,(R (R Z4960 u78 78) u91 91),(R Z5625 u96 96)⟩,⟨Z1975,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5055 u63 63) u78 78) u127 127),Z5719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5757 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u104 (R Z2080 u103 103) 104),Z3425,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z6087 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2426 u63 63),Z3829,(R Z5258 u106 106)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7208 u75 75) u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2685,Z4596,(R (R (R Z5487 u63 63) u91 91) u127 127)⟩,⟨⟨Z1793,Z7712,Z1793,Z1793⟩,Z2922,(R (R Z5000 u78 78) u124 124),(R (R Z5650 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z2189,Z3613,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨Z940,(R (R Z6782 u68 68) u80 80),Z940,Z940⟩,(R u121 Z2535 121),Z3875,Z5282⟩,⟨⟨(R Z1365 u28 28),(R (R Z7398 u80 80) u82 82),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2744,(R (R (R Z4911 u78 78) u84 84) u106 106),(R Z5592 u96 96)⟩,⟨⟨Z1838,(R Z7813 u108 108),Z1838,Z1838⟩,(R u121 Z2961 121),(R (R Z5016 u78 78) u106 106),(R Z5678 u124 124)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5812 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,Z2253,Z3708,(R Z5180 u84 84)⟩,⟨⟨(R Z1044 u29 29),(R (R Z6814 u68 68) u108 108),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2613,(R Z4146 u84 84),(R (R Z5432 u91 91) u96 96)⟩,⟨⟨(R (R Z1632 u28 28) u64 64),(R (R Z7484 u80 80) u108 108),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2790 62),(R Z4932 u78 78),(R (R Z5612 u96 96) u106 106)⟩,⟨Z1949,(R u62 (R u57 Z3129 57) 62),(R Z5037 u78 78),(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z5855 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u62 Z2351 62),Z3778,(R Z5219 u91 91)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z6867 u68 68),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2668,(R (R (R Z4466 u63 63) u96 96) u127 127),(R Z5457 u91 91)⟩,⟨⟨Z1731,Z7585,Z1731,Z1731⟩,Z2855,(R (R Z4980 u78 78) u96 96),(R (R (R Z5631 u63 63) u96 96) u127 127)⟩,⟨(R u7 Z1995 7),Z3323,(R Z5064 u84 84),(R Z5730 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15978 ok15978)
