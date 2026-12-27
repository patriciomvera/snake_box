import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s11129 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12819284126) (lf 3482023) (lf 8855446079352376918102)) (node (lf 9731940489) (lf 14698602707) (lf 123151745286184) (lf 8191183122324250886182)) (node (lf 2617548835) (lf 128108608643271) (lf 8412670159695316156468) (lf 2617548835)) (node (lf 11879678096) (lf 1040497) (lf 981896874993221696) (lf 11879678096))) (node (node (lf 9463472261) (lf 7822338331541218279556) (lf 136347495432203) (lf 1117018060370149476)) (node (lf 7822230220957683957892) (lf 1843415) (lf 1117010363385823272) (lf 122058139484216)) (node (lf 125906229436549) (lf 136905372803303) (lf 8412553067204515938358) (lf 125906229436549)) (node (lf 1387137825643986964) (lf 3178761) (lf 1080981565829988416) (lf 1387137825643986964))) (node (node (lf 40134925950981) (lf 57729259970569) (lf 819740898383806492) (lf 7231871351402665394188)) (node (lf 1269787) (lf 120410617757850) (lf 1026915279751872556) (lf 1269787)) (node (lf 31339370061863) (lf 1080992568731861164) (lf 8265105215404137693238) (lf 31339370061863)) (node (lf 7010591510958326464662) (lf 3440941) (lf 1117019159478976576) (lf 7010591510958326464662))) (node (node (lf 7527046286980976582794) (lf 182524098199620) (lf 1026906485403975708) (lf 7010483408616565243930)) (node (lf 6375612447) (lf 15504007363) (lf 918833285130879028) (lf 6375612447)) (node (lf 1351104630041640972) (lf 8523800679) (lf 1035930175722225722) (lf 1351104630041640972)) (node (lf 12416639157) (lf 3490133) (lf 1008918475173527628) (lf 12416639157)))) (node (node (node (lf 1335435) (lf 14161584323) (lf 3252619) (lf 1008926171754922074)) (node (lf 11879456905) (lf 14698569875) (lf 8456241192) (lf 8191210143922015158310)) (node (lf 12013854883) (lf 135805189808295) (lf 8265105214304626065460) (lf 12013854883)) (node (lf 3691421747) (lf 991329) (lf 1117004865827602496) (lf 3691421747))) (node (node (lf 10000375941) (lf 1630279) (lf 123154363039840) (lf 1117021358905032810)) (node (lf 14429905047) (lf 16711852233) (lf 1035953265466703912) (lf 127556503011396)) (node (lf 1026919682161262724) (lf 1117020816129425608) (lf 918834384642506806) (lf 1026919682161262724)) (node (lf 828761849185206420) (lf 3195149) (lf 1080983764853276736) (lf 828761849185206420))) (node (node (lf 106507) (lf 110514274869385) (lf 837755296893321244) (lf 6789095454835348815892)) (node (lf 8043492070650799079562) (lf 69825364451415) (lf 94566456229932) (lf 8043492070650799079562)) (node (lf 57727649128485) (lf 1974385) (lf 8486511180285328752694) (lf 57727649128485)) (node (lf 9076653869361651826838) (lf 3522869) (lf 128651317035072) (lf 9076653869361651826838))) (node (node (lf 1695889) (lf 1695823) (lf 1008900880973791272) (lf 7231889378995314442276)) (node (lf 12819112095) (lf 57731139018789) (lf 1008905279020466228) (lf 12819112095)) (node (lf 11879686285) (lf 16712130791) (lf 963872583295090746) (lf 11879686285)) (node (lf 1414164371814629418) (lf 3514795) (lf 1053954471447314508) (lf 1414164371814629418)))) (node (node (node (lf 1597603) (lf 15235342531) (lf 3539321) (lf 8634103170363527299168)) (node (lf 14161207443) (lf 1531270608053633044) (lf 1026930672914726952) (lf 7305766438277950718008)) (node (lf 1351717) (lf 57731273498697) (lf 1008905281033994292) (lf 1351717)) (node (lf 12550840499) (lf 794689) (lf 1008922871206674496) (lf 12550840499))) (node (node (lf 13221798021) (lf 56630687899719) (lf 136348771008632) (lf 6789068428839538032652)) (node (lf 1319063) (lf 2040033) (lf 810742495222071340) (lf 1319063)) (node (lf 30239724216359) (lf 1630361895557480490) (lf 1008906378532094006) (lf 30239724216359)) (node (lf 34638441930791) (lf 3244303) (lf 1035951066443415616) (lf 34638441930791))) (node (node (lf 1269899) (lf 120410416455883) (lf 1008892084880932892) (lf 101165002326036)) (node (lf 18143888187405) (lf 1008928926708973774) (lf 8855473077860397006892) (lf 18143888187405)) (node (lf 58827831877675) (lf 811059) (lf 1035927978309894198) (lf 58827831877675)) (node (lf 66524279136309) (lf 3375437) (lf 918844283602698312) (lf 66524279136309))) (node (node (lf 1695903) (lf 14966972619) (lf 98964502642728) (lf 7305793448880598712356)) (node (lf 14966841503) (lf 1603338648727093284) (lf 98964502741044) (lf 14966841503)) (node (lf 7449468967) (lf 2039929) (lf 918844280247222336) (lf 7449468967)) (node (lf 102816283967642) (lf 3457381) (lf 9150566961834990714964) (lf 102816283967642)))) (node (node (node (lf 4630585349) (lf 55530505183301) (lf 3383707) (lf 1080987064327864416)) (node (lf 12147925139) (lf 118211661586583) (lf 1008922871206674472) (lf 108863999754296)) (node (lf 55528894341157) (lf 66527500738633) (lf 1116991672091082804) (lf 55528894341157)) (node (lf 12282388643) (lf 3219847) (lf 1080980466318344256) (lf 12282388643))) (node (node (lf 1122439) (lf 8486466157489772093574) (lf 810733699129049116) (lf 7010456379322219577356)) (node (lf 1515669) (lf 1558297154224275482) (lf 819749694476828716) (lf 1515669)) (node (lf 126455045701766) (lf 1974477) (lf 100064014368822) (lf 126455045701766)) (node (lf 34638307581975) (lf 3195163) (lf 123153758814272) (lf 34638307581975))) (node (node (lf 80999653353768227677749252) (lf 8634058123378647646346) (lf 85770363207708) (lf 8191183113528157863958)) (node (lf 86321998758028) (lf 6913040483) (lf 1116987274044571692) (lf 86321998758028)) (node (lf 26941055131685) (lf 2023603) (lf 900822184887844922) (lf 26941055131685)) (node (lf 35737953542185) (lf 3539277) (lf 1026930674659786824) (lf 35737953542185))) (node (node (lf 2214731789) (lf 1728595) (lf 100064014286888) (lf 8191264186018032074788)) (node (lf 10805813393) (lf 61029942616103) (lf 7822338320538517733428) (lf 10805813393)) (node (lf 62126769446957) (lf 136905708339384) (lf 1080973869248479296) (lf 62126769446957)) (node (lf 69823216705591) (lf 3457383) (lf 1053958869493825620) (lf 69823216705591))))) (node (node (node (node (lf 1335429) (lf 4765294659) (lf 3359091) (lf 1008923972731666518)) (node (lf 10805715085) (lf 14430134467) (lf 125351036977192) (lf 8560118003799113007142)) (node (lf 11208532131) (lf 135805324288199) (lf 8634031088580233429044) (lf 11208532131)) (node (lf 16107577516) (lf 1040481) (lf 1008918473160097856) (lf 16107577516))) (node (node (lf 10000343173) (lf 8412670170696942895236) (lf 136348770959424) (lf 1080990362862747750)) (node (lf 10256632915856606773254) (lf 16711868617) (lf 1026943867054456872) (lf 127555697705016)) (node (lf 810742502000967812) (lf 136905372803301) (lf 8486340043499488362550) (lf 810742502000967812)) (node (lf 1387139475112755220) (lf 3227913) (lf 1117010363385823296) (lf 1387139475112755220))) (node (node (lf 40134926016521) (lf 1477237857281687620) (lf 7896026204447548293148) (lf 101164465455116)) (node (lf 85232590831888008332066826) (lf 53332690034775) (lf 1035922479140831276) (lf 85232590831888008332066826)) (node (lf 26940786663433) (lf 69826438324327) (lf 9150548930943806783542) (lf 26940786663433)) (node (lf 9076653869361651925158) (lf 3522861) (lf 126452293746752) (lf 9076653869361651925158))) (node (node (lf 7527046286980775231620) (lf 182524098199564) (lf 1053928083168247836) (lf 7010591495007622332442)) (node (lf 6375596059) (lf 15504007331) (lf 954862082686713908) (lf 6375596059)) (node (lf 1351106279510409228) (lf 8523800663) (lf 1116994970222854202) (lf 1351106279510409228)) (node (lf 136901614297269) (lf 3539285) (lf 8634103159368411021388) (lf 136901614297269)))) (node (node (node (lf 1597579) (lf 15235326147) (lf 3375481) (lf 9150639022727563657306)) (node (lf 1543675923) (lf 8043744303020015894674) (lf 918844280247222312) (lf 101166478721066)) (node (lf 15235080355) (lf 9076870068535266394310) (lf 8486484157588052852788) (lf 15235080355)) (node (lf 3959857203) (lf 991297) (lf 112158642372672) (lf 3959857203))) (node (node (lf 11074117765) (lf 43435608825923) (lf 123153758814219) (lf 1117024657439916144)) (node (lf 7896026205551422750854) (lf 2040021) (lf 1117024657037197352) (lf 8781650087062056714310)) (node (lf 8412526040113556504708) (lf 1117024664621465800) (lf 954863182198341686) (lf 8412526040113556504708)) (node (lf 99517749035156) (lf 3244301) (lf 1117012562409111616) (lf 99517749035156))) (node (node (lf 221195) (lf 128106595147913) (lf 837755301054070812) (lf 7010456383720266088468)) (node (lf 18143888236565) (lf 123710025195735) (lf 954857687458938924) (lf 18143888236565)) (node (lf 57727112224777) (lf 16175145137) (lf 8855446061760190873654) (lf 57727112224777)) (node (lf 1515577) (lf 3440955) (lf 1117024657037197376) (lf 1515577))) (node (node (lf 1302667) (lf 7449731147) (lf 1116987273641295912) (lf 7231916400593078714404)) (node (lf 10671579287) (lf 1603338648727339076) (lf 1026919677798383668) (lf 10671579287)) (node (lf 792728653582860428) (lf 16712130743) (lf 1026922978078392378) (lf 792728653582860428)) (node (lf 104466155454634) (lf 3375461) (lf 1117004866230616140) (lf 104466155454634)))) (node (node (node (lf 7158066364012550996100) (lf 14161633475) (lf 3187075) (lf 1026943868799320160)) (node (lf 12013756563) (lf 186922681532436) (lf 1035937872303685672) (lf 104465953177656)) (node (lf 29140078370853) (lf 57731273498665) (lf 1026919679543509044) (lf 29140078370853)) (node (lf 12148170915) (lf 3162371) (lf 1026937269984591936) (lf 12148170915))) (node (node (lf 73735) (lf 7896134315035445444742) (lf 819740897712603164) (lf 7010429357724455305228)) (node (lf 1237129) (lf 2040009) (lf 7822230229749414133804) (lf 1237129)) (node (lf 56628540153895) (lf 1974507) (lf 1026920777310011446) (lf 56628540153895)) (node (lf 34638441930775) (lf 3162391) (lf 1053965465221333056) (lf 34638441930775))) (node (node (lf 1400971) (lf 120410416439491) (lf 1026906483658850332) (lf 8191102048734865047574)) (node (lf 1279038238836817932) (lf 1008928926708973726) (lf 9150638997438796218412) (lf 1279038238836817932)) (node (lf 1053936882281627786) (lf 679987) (lf 9150639002936354357302) (lf 1053936882281627786)) (node (lf 35737953558569) (lf 3440973) (lf 954873080621727816) (lf 35737953558569))) (node (node (lf 927828394321723526) (lf 16040714443) (lf 837769590141796392) (lf 107763145932836)) (node (lf 10625612834976808796176) (lf 128108474179749) (lf 7822320306140008218676) (lf 10625612834976808796176)) (node (lf 1450033) (lf 1693419988264484920) (lf 954873077803057216) (lf 1450033)) (node (lf 35738356244535) (lf 3506533) (lf 1008922873220038740) (lf 35738356244535)))) (node (node (node (lf 1409392645) (lf 55531042054213) (lf 123154362794048) (lf 1117015861346893920)) (node (lf 12147990677) (lf 16711868629) (lf 1026937269984591912) (lf 8560181064089500958776)) (node (lf 99517413499043) (lf 66527500738601) (lf 7379535399074901999670) (lf 99517413499043)) (node (lf 12282388627) (lf 3252619) (lf 1117009263874179136) (lf 12282388627))) (node (node (lf 1237127) (lf 1646665) (lf 7822230220953321111580) (lf 6789122472035066576908)) (node (lf 1319049) (lf 1558295504352788506) (lf 954857684640202796) (lf 1319049)) (node (lf 126456052375686) (lf 1974445) (lf 8265042165009354391606) (lf 126456052375686)) (node (lf 101717107957927) (lf 3522845) (lf 1117018059967332416) (lf 101717107957927))) (node (node (lf 81000834017446539126980612) (lf 8634058124478159274122) (lf 918820094346887196) (lf 7305766419586253045782)) (node (lf 87971467526284) (lf 7181475939) (lf 819754092523339828) (lf 87971467526284)) (node (lf 26941055131661) (lf 1728691) (lf 954865381221597242) (lf 26941055131661)) (node (lf 66524816023605) (lf 3375445) (lf 1080973870188331080) (lf 66524816023605))) (node (node (lf 3288473613) (lf 5839167571) (lf 102258876825640) (lf 8560199067492894195748)) (node (lf 15100813469) (lf 57731273252903) (lf 8265060178308352278580) (lf 15100813469)) (node (lf 62126769446953) (lf 8523735135) (lf 1117002666804314176) (lf 62126769446953)) (node (lf 105015911309471) (lf 3359083) (lf 1080980467258097748) (lf 105015911309471))))) (node (node (node (node (lf 1597573) (lf 13356277955) (lf 3424627) (lf 1026938371241181270)) (node (lf 11879456909) (lf 14430134419) (lf 131948912050216) (lf 8781478932684030279718)) (node (lf 11476967587) (lf 128108608413863) (lf 9150539922645040398388) (lf 11476967587)) (node (lf 16107577488) (lf 1040449) (lf 1026932871938015296) (lf 16107577488))) (node (node (lf 11074084997) (lf 8412670172895966150788) (lf 9060728896) (lf 1117019159881777254)) (node (lf 10256777031044682629126) (lf 2040023) (lf 1035951066443415592) (lf 130854232637496)) (node (lf 1026919682631049378) (lf 136905372803273) (lf 9150422830154240180278) (lf 1026919682631049378)) (node (lf 101167217918116) (lf 3293449) (lf 117656200593472) (lf 101167217918116))) (node (node (lf 9740061023700435124228) (lf 12101532526851584983048) (lf 8264961085922410414108) (lf 8191237151226128269324)) (node (lf 120409073885339) (lf 69825498701915) (lf 1053936877918748716) (lf 120409073885339)) (node (lf 57727112241161) (lf 131957436235982) (lf 963870384271835190) (lf 57727112241161)) (node (lf 9076653869361651925142) (lf 3309873) (lf 1080992560946430016) (lf 9076653869361651925142))) (node (node (lf 81605370723245044590002182) (lf 1495237412451287052) (lf 1116978477951549468) (lf 7010591498306157215776)) (node (lf 4228112407) (lf 1876069) (lf 963869282075672628) (lf 4228112407)) (node (lf 11611234469) (lf 7986798679) (lf 900822188511789114) (lf 11611234469)) (node (lf 16711622839) (lf 3359067) (lf 1026932873683042380) (lf 16711622839)))) (node (node (node (lf 1335443) (lf 13624729795) (lf 3408249) (lf 1080983765792981082)) (node (lf 1812127763) (lf 186922681647172) (lf 954873077803057192) (lf 8781532978078582079530)) (node (lf 12013887651) (lf 1908841) (lf 8412724202890844700724) (lf 12013887651)) (node (lf 3959873587) (lf 925793) (lf 963886874261880896) (lf 3959873587))) (node (node (lf 11074183301) (lf 47833655337027) (lf 136348502573176) (lf 91268592222216)) (node (lf 10805764245) (lf 16711950537) (lf 131949851967528) (lf 10805764245)) (node (lf 1026919682631049348) (lf 1117024664621449416) (lf 963870381587300406) (lf 1026919682631049348)) (node (lf 101167217803412) (lf 3162383) (lf 119855223881792) (lf 101167217803412))) (node (node (lf 614411) (lf 1663051) (lf 918820090991345692) (lf 6789122476433113088020)) (node (lf 18143888236557) (lf 123710025195727) (lf 8412724198492798189612) (lf 18143888236557)) (node (lf 31339370061833) (lf 132507124957360) (lf 1008906380545622070) (lf 31339370061833)) (node (lf 35737953558581) (lf 3547567) (lf 131949851967552) (lf 35737953558581))) (node (node (lf 1695883) (lf 6375989319) (lf 98960341893160) (lf 7453277329477995986980)) (node (lf 12819095707) (lf 13134550210374361710628) (lf 1053941275965259828) (lf 12819095707)) (node (lf 3288719403) (lf 16577781943) (lf 1035930177333149754) (lf 3288719403)) (node (lf 104466155454618) (lf 3391845) (lf 9150548947436481200212) (lf 104466155454618)))) (node (node (node (lf 872488965) (lf 15235375299) (lf 3219847) (lf 1035951068054077536)) (node (lf 1220629) (lf 14430134471) (lf 954875276826345512) (lf 8191210153817619808312)) (node (lf 55528357437477) (lf 62129454243913) (lf 1035926878798266420) (lf 55528357437477)) (node (lf 12148170899) (lf 3187075) (lf 1035944469373550656) (lf 12148170899))) (node (node (lf 188423) (lf 8486430125394151096454) (lf 1008892084880736284) (lf 7231799293808627335180)) (node (lf 12416458901) (lf 1794139) (lf 8264952087519248678956) (lf 12416458901)) (node (lf 127005875298467) (lf 1925349) (lf 1035927976698970166) (lf 127005875298467)) (node (lf 31339772698647) (lf 3227927) (lf 1080987063388209216) (lf 31339772698647))) (node (node (lf 1663115) (lf 8634004080183119200394) (lf 1053928081825726492) (lf 7010591492808599076886)) (node (lf 87971467575444) (lf 1008928926440472734) (lf 1053936879261270060) (lf 87971467575444)) (node (lf 8633913990596238000266) (lf 1666396739890462770) (lf 1080963974583681078) (lf 8633913990596238000266)) (node (lf 66524816023607) (lf 3457357) (lf 1008916276150272072) (lf 66524816023607))) (node (node (lf 1187857) (lf 14966972615) (lf 100059853537320) (lf 8560172045895129923620)) (node (lf 10625756950164884652048) (lf 1892455) (lf 8265042163909842763828) (lf 10625756950164884652048)) (node (lf 35737416605737) (lf 16712130793) (lf 1008916274136809536) (lf 35737416605737)) (node (lf 69823350956091) (lf 3539301) (lf 1026937271729553492) (lf 69823350956091)))) (node (node (node (lf 2483134469) (lf 55531042086981) (lf 123151745286155) (lf 9150639028225121796196)) (node (lf 12147925125) (lf 1761493) (lf 1117009263874179112) (lf 8781541992974418231352)) (node (lf 125906229436579) (lf 57731139051561) (lf 7822257256844736544822) (lf 125906229436579)) (node (lf 12550824099) (lf 3260675) (lf 116556688949312) (lf 12550824099))) (node (node (lf 1368199) (lf 40136939708425) (lf 810733703289798684) (lf 7010483400919983849484)) (node (lf 1515657) (lf 122060489244826) (lf 981879282807078956) (lf 1515657)) (node (lf 26940786663461) (lf 1876173) (lf 900819989488533558) (lf 26940786663461)) (node (lf 105015777091751) (lf 3178785) (lf 125352782102592) (lf 105015777091751))) (node (node (lf 112710479126669) (lf 1679437) (lf 954848891365916700) (lf 8191210135125922136086)) (node (lf 2214846487) (lf 7181492323) (lf 819754096684089396) (lf 2214846487)) (node (lf 24741897609229) (lf 135255098540210) (lf 963872580610555962) (lf 24741897609229)) (node (lf 66524279119913) (lf 3424597) (lf 1117002667207360584) (lf 66524279119913))) (node (node (lf 3288473609) (lf 6107603027) (lf 102263037575208) (lf 7305739406784581795878)) (node (lf 123705863938193) (lf 61029808136231) (lf 918833288486420532) (lf 123705863938193)) (node (lf 91882494582086001678942224) (lf 69826438225983) (lf 109959619084352) (lf 91882494582086001678942224)) (node (lf 12819316918) (lf 3457387) (lf 1117009264277127252) (lf 12819316918))))) (node (node (node (node (lf 1335431) (lf 13624713411) (lf 3506547) (lf 1117010363788755030)) (node (lf 10805715081) (lf 14698569923) (lf 136347495432232) (lf 7305766428382346068006)) (node (lf 11476983971) (lf 127008828350631) (lf 954862085505450036) (lf 11476983971)) (node (lf 1466419) (lf 991345) (lf 1053954470104891456) (lf 1466419))) (node (node (lf 13221568645) (lf 8412670172896167501956) (lf 8456241163) (lf 1080992561886003306)) (node (lf 12282159251) (lf 1843413) (lf 123153758814248) (lf 8781695115361749106744)) (node (lf 1026915284114751620) (lf 1080992019110461640) (lf 900819985864589366) (lf 1026915284114751620)) (node (lf 101167217918100) (lf 3178765) (lf 1008926169741606976) (lf 101167217918100))) (node (node (lf 900799099506311300) (lf 128106595147973) (lf 819740902544556060) (lf 8781532961585907662860)) (node (lf 6862900449933387776138) (lf 69825498701911) (lf 1116987273641459756) (lf 6862900449933387776138)) (node (lf 26940786647049) (lf 131407344877774) (lf 8412724203990356328502) (lf 26940786647049)) (node (lf 9076626847213796245654) (lf 3375413) (lf 1117021358502264896) (lf 9076626847213796245654))) (node (node (lf 1302673) (lf 13758980237) (lf 94562295316520) (lf 101165807632416)) (node (lf 6375596055) (lf 57731139264581) (lf 981883680853590068) (lf 6375596055)) (node (lf 97318390243469) (lf 7986667575) (lf 954865384040333370) (lf 97318390243469)) (node (lf 16711622837) (lf 3440987) (lf 9150639015030982262860) (lf 16711622837)))) (node (node (node (lf 1597587) (lf 14161600707) (lf 3449251) (lf 1117012562812010586)) (node (lf 10403111059) (lf 186922681647124) (lf 1008916274136809512) (lf 101166881374256)) (node (lf 15235113123) (lf 62129454243941) (lf 8486511179185817124916) (lf 15235113123)) (node (lf 12282405043) (lf 925761) (lf 981901273039798336) (lf 12282405043))) (node (node (lf 13221666949) (lf 47834058006599) (lf 136347898544139) (lf 101164197019656)) (node (lf 1237141) (lf 1843401) (lf 136347898544168) (lf 1237141)) (node (lf 30239321546787) (lf 1630363545429098570) (lf 981884780365217846) (lf 30239321546787)) (node (lf 1499191) (lf 3211535) (lf 1026943867054456896) (lf 1499191))) (node (node (lf 1155211) (lf 58829979623499) (lf 954848888547180572) (lf 7010483405318030360596)) (node (lf 15944730714125) (lf 123710025195679) (lf 1008900882987483180) (lf 15944730714125)) (node (lf 1400875) (lf 811091) (lf 1026920779055136822) (lf 1400875)) (node (lf 31339772813353) (lf 3457353) (lf 136347898544192) (lf 31339772813353))) (node (node (lf 1695879) (lf 13893198023) (lf 1008905279020367912) (lf 101166076067876)) (node (lf 12819095703) (lf 1603336999258325028) (lf 1116991671687970868) (lf 12819095703)) (node (lf 3288719399) (lf 16577650871) (lf 1116994970625966138) (lf 3288719399)) (node (lf 104466155389082) (lf 3424613) (lf 963886876946251860) (lf 104466155389082)))) (node (node (node (lf 2483101701) (lf 46734412161093) (lf 3416479) (lf 1053965466563592288)) (node (lf 46732801187861) (lf 14430036119) (lf 1026932871938015272) (lf 107764488110136)) (node (lf 55528894308389) (lf 62129454227529) (lf 1053941277307781172) (lf 55528894308389)) (node (lf 12550856883) (lf 3195139) (lf 1053958868151468096) (lf 12550856883))) (node (node (lf 319495) (lf 8486466154191170060422) (lf 85770363011100) (lf 6789095450437302304780)) (node (lf 1220745) (lf 1558297154224275530) (lf 810742499382820908) (lf 1220745)) (node (lf 100066766635142) (lf 1974501) (lf 1116992771199598646) (lf 100066766635142)) (node (lf 30239992635415) (lf 3277079) (lf 1117015860944044096) (lf 30239992635415))) (node (node (lf 42334217805837) (lf 8634058124478226456714) (lf 1116978477548437532) (lf 101165136543766)) (node (lf 87971467575436) (lf 15101313184) (lf 9150666019036560490540) (lf 87971467575436)) (node (lf 1417261) (lf 2023635) (lf 1116992771602710582) (lf 1417261)) (node (lf 66524279136297) (lf 3490125) (lf 8634103157169387765832) (lf 66524279136297))) (node (node (lf 1140957193) (lf 16040714439) (lf 963870381587218472) (lf 8781532974780047196196)) (node (lf 10805829789) (lf 61029942616135) (lf 900818889976905780) (lf 10805829789)) (node (lf 62125695672361) (lf 16712016057) (lf 1026930672914726976) (lf 62125695672361)) (node (lf 69823350956087) (lf 3359079) (lf 1035944470984310868) (lf 69823350956087)))) (node (node (node (lf 4630683653) (lf 8412670172896167502018) (lf 136348502523968) (lf 1053967665586847844)) (node (lf 14295670933) (lf 16711950551) (lf 1008923970718318632) (lf 111063023042616)) (node (lf 125906229502117) (lf 136904835916005) (lf 7896044233139708969014) (lf 125906229502117)) (node (lf 1387139475112869924) (lf 3318163) (lf 1008923970718318656) (lf 1387139475112869924))) (node (node (lf 1630343) (lf 57729259986953) (lf 6863008536317934354460) (lf 7231862344203410636812)) (node (lf 828750302433935496) (lf 122060489179290) (lf 1008900880973955116) (lf 828750302433935496)) (node (lf 22542605918217) (lf 1876141) (lf 954863185017077814) (lf 22542605918217)) (node (lf 135802505322663) (lf 3211553) (lf 1080990361923141696) (lf 135802505322663))) (node (node (lf 7527046280383705464964) (lf 42336231399437) (lf 1008892086894460956) (lf 6789122479731647971354)) (node (lf 4228128799) (lf 15504023779) (lf 900818886352961588) (lf 4228128799)) (node (lf 1351106279510458404) (lf 8121147447) (lf 1026922976333267002) (lf 1351106279510458404)) (node (lf 66524816023593) (lf 3473749) (lf 954875279644983372) (lf 66524816023593))) (node (node (lf 3288604689) (lf 6107619411) (lf 117653516058664) (lf 101166210285606)) (node (lf 1335331) (lf 108203214755541699262988326) (lf 8265096207105371308084) (lf 1335331)) (node (lf 132503030833297) (lf 1040505) (lf 954875276826345536) (lf 132503030833297)) (node (lf 12819316894) (lf 3285391) (lf 9150566962934502342742) (lf 12819316894))))))
set_option maxRecDepth 524288 in
private def p11129 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0c27d46bd8a260e0c28646b7801a02aa2fdc38b0bf51ab61f983f507920f5c0d0835305211aae2d382c504c90a4e1c8838308b2162c04b821d05251a262c483850bd50c2e190830a8603032418046618b5a1ab42d2465d87220e0c213463d868618f21e6c3cd07d1192603882008b5719241c2837f0b5519262d6838b0c1d186e1d883850c910ec62ce838b0bf90ea61d48385076116de2db838987120e2c1bf85b88b6f16dc1c283910c3516de2e783830b6d18a632e838b0c51197628c838509dd193e00281288c9b0f5c1f9463d859218f2185c369061518f611886aa8c3307640e68478856f09f415b4285850a0d72079c27d01e60f961f2828c8bf70dfc22c45f98bf20e141c886128bf316f42d7c3830b5d17ce1c2838b0add16662f9859d070216622f9c385071e17ea2e6c5c9070a0e442f945c98b220e0c2ce45978bf20e142cb44e38a0e0e1427145b58b6a0e3c1c886188b6b17241c183810b6917262e6838d0b7117162d283830b3d13a631e8511070a13a21dec21b07fd0ed61de838507690ef61de85c4877317241c283b88b9316cc1c185c88c3318641c285b48c971674324c37f0b3518fe1bf85bc8c7b0e441c184f08c7313bc314c37f09e1031e03c80c687ab08641ea40f5803603d2024c0770091020604d848c80430084040404786760ccc19c82130c5201a4023805f0c5600140a9462986760ccc19c821304ae05543158005009d084e314863300bd018612b81550022084c13580608c67000c0554631818a0afa315c0c5057a0d6c0f8462980d202ac00881548c4f065c0e1461786b6071a2d3c21d07d1145e1b7836d046d122e10e821b09150416082812689db0b8c00944d5820e02aa084c10902710e560a1816f072901fe13e828c80cb037403f806480b3034403c8058898b04fc337449b847a1a5a1d9c117076510a611886708837106c21483910849106e1c18385083510461b58378868f01a41a343c7821200f2040c08100710b9e1e383c9026e10441738372892b086c175c2db05d512360f086b287ab0c4416c82eb04c20b161ea83f2856f0b1415b447384b20cba218c11502ea058a1f3c3e707e9108e1b4837888331a5432e81b50d11104e08a863e881f0874203c235080b0f5c14640cd8c9a1924066863088070f241f1440188460e1421843fd85a20baa1fdc3fd07f6193c067863c87fb198432580d10c710fee06580cd0c650fe6083813887ef126c24a82190919043e086810f06b9040601b810100c50fc61c383f107020e142e543f18c560e3c2e743ef8bfa0e142cd4387870e0dfc1c585cc85030a0413543e985b60bba032c03500c90c8e17080eb86da0d72047c0690272000c01c403b81d6023c01d428f84f60a3a113c36b06460de210fc21f000a089a1f3c3c9033d0eae0c881f087330dbc0e2433187ba0a3215dc18f035109ae06282bc81a7025c069424785b60cc2079c27d05750136026826b07550166079824700b1028e00d803500f203d40518399074d03d60688058818f016412380f48127024c0c880c6877f0844107835c875b0f9c15b43a1831e0692180c201032e07c2123c3a1077d082e0e08222802b005402240a5802204a2000c0a506020002104c137078d0726102824704450706105820906b9038e0e0835903910236071808c8237027408d40a381ba028a024c04907590116019804480b7012402d405980920162052c03501490f862078404879b103c1f743ab88260eaa031c41300c50f261e683c887870f341e143bb879a0eea1ebc3e907c10f561f483d6879f10041fe439d88020fe21c9c40107a90d5620083ce85a310041f84137883204da12cc41907f5095620c83f6846b101c1aa413788060d52000c39d0001018e1c98000809f013c031405f809e017a01ec03d026d055602a825482a7015412c4139807a04e209dc03d027502ae029815280c3014c0aa403f807e08d201dc03b0155011e0278060807300e402340c980a20322063c051018d08de01f8236847300fc11c4233807e08ca106c20d05a1028e04580a2889318241c285a6887f040c09341858112061220ac039004a011a1cfc43f03ee112212bc05504ad0196032839f014910260348184875b005402d43ab875a01921cbc1f508e503a6000806501d20e5a1d1c3a307550f1626a83850989059e28b838509d90216042816703010ef61c085c887730e4430b43b5871e189a1d9c18b033d0ec61c58628875f1adc26c43a388120e8a1d4c5c706fe17221d0c41507510e7e1da840907610e6e1cf83c48733104c1d9408d806a02321cac04500ca1af41d040e9882a0eba061c0e903fd02360468065075a0ebc1d8839507320e6c1de83b9076a03d406182c3014904b60f08125824a000c09646bd88260eb235dc03d020604e235cc06703fd1ade1c584c8821701c40ff41098212042c1ae46b58152071a359c18f034d1ac604d81910d5f079c0d344178322027c0d34405880a0d521eec40f07b90f961ed819d88320f9207ec1ed03de06740a9405d80ba03f406b43ff84f60a321dbc1f104df014c082815284b70154137820d04b50c061ff83b685a70c04181835c80df06440d2406d80da01bc00942d1807e09bc119411b8132046c009412185a601c4168411d8242047400943ed882e0fb2356c2c304fe0ada121c2310485) (ReplayFast.packedGroup 6 0x1832004c5ad070216a2003c009008e0314055805d000e01cc12882cd0c61082610d8311029d081e13e827f0bd9074617084ec82570d7c09541cd840e004a0c4c31b0911011e02385b682c308742d3864d00fd04ae0c481d1026e101c173840b033e0ba41b9412186d2139206ac367031208d202fc64d0b4d011e12385f9054a1ac410480d5048e05841a0805f077209c4224812109d2093c02382a9024a09641c284cf0256129c0e685d484b3167c2dc80c9059219e20e6c175063a19b41a5867a82c31ac410480d500be0ee42e68271089209f41278161032e03ca0b0c2db09d211240e683850b3e14c41648160839b07342dc419d8c9a0fa206ac24707060e4406a82090682017c2d6858b0772093c358829b07060e4426484f1023216b42e281210586011c092867881ab0e441c182090b9a096435885ad0b1613c41dc84c901aa087412782db023215f417782a3033a0faa12cc05f04130ce42da405f854a017a0b0c1610759073630484cf05b6153430185110232062413f8367041207320b0c18906ce0f8206bc3690aed02b61b581e309c9017e062816106ae0d6c05581f10006135404180b504b60b540f6806903ca017c0e380ad01ad02d606280b5057d0586062826b0582096c12c410d82c203de1e183f481e3031400481ed01ee03c415f826701ad03ce127821d00fe03cc1ef80c1079e04340f8410f815607c400680110516043a13cc64d05e109ce10e814e84e3160c1c285e084cb01a416a426385060d72130c35906f106f626a81bd03d507b610081ec81fb03f425f817b08d103f60bc81770901036610080fc81ab09f41278217051a09841c983de8107035406c808300bd03ae16f80ea84b701ac078425984e20b52004c051001202aa12bc4f103be11c2126c38f0a61091e19b85b484330c7c21140f181e203f20aec36b032e07ac26a8218808f011c155815c843307943134215823209e2103c36d05c60d72055c0ab03e107be0a1862e833b0674330415d81a6011a0a9c1db03ba1222095c4cf0226129a069c2a70b6d011e023859706720cdc069825702ba054c10a827304b60c2c10380050022011c19d812b054a138c13281ef070a17d42ef84cb0bee17bc10c8119085107be2c7859d0b2a18f42c6415d808e186a0a7c14f05d5056e13d821b092a053e20283f281f709ec2ff40c98232045c233404781a60cec19c804705ae095c0a980110156003c03880fb0191011e1dc80d30672054c10a825704e6096c2db830b067600440558005066e04ac1038047049a053c0ad8385070617e42d884bf0b060d0c08c821d0ced056e0f783eb07061af435f84fb08c608742d3868d02ba191a0a7c33902a6085412b827304b60c2c19d80110156001419b812b040e093412385f906720cec0a7811904b2178430a821d065e19c433b866902b60bdc33542598722162c10e8672848f0acc12341ef833a09640f742478a2613f428a83d509ed084e31083850b75053e2648391099d0326064814e83df0b7428582b70a1d053e18081ee81a7034c2cb833b067218ac069844f029e034c126821305b6091c08c826300ae0b1410c82658b9a186c15685d3070a15ca131c3390bbe0e142bf42478676132c1c284ba84270cdc2fa83850b25053e19d83390c56034c19b8047049a12cc27c85030876141c280805705b60dfc282838309fe0ab410f84f30432099432283d106f611ca086c14f048d034e19c833b049a18ac086844d0672059c10980d308b617a41c2858681a70ce419b85e30c3e015c1bf838301a618743088217055a175a109c33b0789043619d83390c56043410983dd04c6046410e85a707a60fcc1eb8293070a0dfc1c1845705621142149c28f06720ac4149845e851f17ec232426386760ce4315833704c611841c2845284c70f740868213066e093402b80d3042e098c1c2837f0579098e086821307ba093402b80d3042e025c19b85d907ce18841518605051e098c1ef43e7866e0e2c2de43dd86760ce431583e7021a084c19c833707ba104c08c83d304360e141c1843906fe1a2221cc3390ae20ab42c14413870a16121eec339066e179408c82530bd60f4c10d85d1055a17841c8858a87a7025c35683e884a70e2c2c5421384260e0c1bf8385067618cc26342138676132419d83910716133c15884d8821b094c19d83390c56011c126810d04260874209843909e2015c132862906fe13a41e982ad07ba137a209c21d06720cdc19d83850c5213a421e82ad00ae0494238821f0825084e19c8212821b0cdc08642538676094a315c0b50c5519ae33a834b0cd51aae1b681c68c670ac425f44e586420de226fc4df09de086c1ff82a509c915de19084b783ca0de218cc3190929118e28883430a1d07360c481cd033d11760c481cd0232067a162c265058a0bba22dc21d00ae034a227c45d070a113a22ac3710c351136231838508a90f9e22d838508990f660e883e70b4d0eee1b883a8857b17e42dd82ad0aed098e1c9826284f3045c23440d3812e09941e983d907ba0eec14880d304f2030415e432f8232087435542dd85ba0d0c1974253896e0e14258421389fa0e14270410d89d60e1428940b58d6e18cc10984d500aa018406280d700e2094c03682bd01b203f40868357015a02d40e3820083430f240d046bf896e0e0c25a44fb89fa)) (q (ReplayFast.packedGroup 6 0x97a144c38b0c7d0a1e1bf85c2824f0044002812684cb019c132424786e2091a142c37f0716122212fc37f0716122418d85bc8237063c24681e1023606920f9c0ab039b0dfc1c5857c832b06542938195039a15620cac2a303e6065429e42498c861a7c12f869684430f341e5405380a60a1a067c053019d06c602981b083a3014c0e840f980a603e2095c05302550576029815c8237014c08d411d80a60472009c0530025001e19d8333000d03362d380cd07e907b610d82d90509014e029829f03d906ce0d9865a83db07b41bf842483db014c20f41b585b20c7415a40db836a07b203dc64300f61a3a066c3c301b5009e1248027019a0814110829d0465088611181d5867a0882035c06b00a207fa0afc17502f6135a067c15f019d073e0e781d50b46075c23f41d583aa074c25041cf88ee150c0ef852c817b040c0e780b7017a069c0c7803c838b063c0f081c4850f0a241438012856f172c1c085ce82f312ac2358179090d0ad61688355073a0bb4122813f05fd023e0478305002204e212dc53b0a9208c42a0407784b601dc22542ad85b2045c156416b8d4e05ac34140b18162199a156c31305d90aa60ec83b2854706542b2429f870a0e2c21641c980620bcc0e4429b8a720dfc29b425b873e01de12d807708b101fe1bf807e80ef07e4220401580ee0052149c2a1054a16da12dc1f503e6111a12cc25904b5066e15382ab0b6d02460cd809085170d5c30b4133863a0d9c11882d902660bfa142c3bd07fa0f7a0d8c1e10362027435941098212071a141c1e3074105360a6862c84ff1acc1d0809d087d085e13f8217092d0a061df8232842f0fdc13f82170921082e017820a84ff122c1fb41cd83e607e42be403380660e5207cc18f01f2073213ec1e30d6509ce062852c84e309c41878315092109c62498317095106a60c781e1013a06a2079c18f03c203ca135c06f0d71099e0c881aa82db0814119415982da05640be424b860e0c241ae401780fa005a047c24b060a023c01f426380d20d12066c0690071011602280cc8197032c2b681f30aa1096e2a785bd03e615aa12cc2590a6607e42af425983ee07d42904257819607dc0fa852284a3166c22b809709dd093e0188224848f0abc2db40f5839603d420c423587220e0c244421589020e14253419583ee0652104c53f0ace07cc2ce42078ad215140f985a483f711b4064848283b7076c2be83910ba9076e1c283830ae9022604480270071058e00180110445014e158841a80a3014c02883aa81ef058c07b82ee80930e8c024418986fe16920c3c18903b6061a0f6c46f0a1a045425a40a58062029411141b5842a133408984a282ab0e1430340cf82aa004a022c1b5008a033c32f41b581a2011206cc35701b1032e2e1856103f214d2022c63b019618da00bc017028e01120d9c1b30cfa06e434841b3836a06cc34341cf804a04a419f8122820f041c01e41b182ba004c04c81a68317078c208416b85fa0be434d406180c205ac0e781d90a7105ae27881d309b903d60d981b10ca502360c5813680f301e407a404b809602320b0c02102d505560aa816083d3030c05f41dd854216da0afc36f04c503e60c7832281b705440af409b813603e406d419d82a207a20ccc191034d065e0ef81d508f103ee10380fb0be104ae1b6815506b901fe03f812a832b07d428d419388f211f40f9848882a7054c1cb8474831312840ec85a2830f077423f4091838e02441ae410f821e1a820b0c36f050905760c98195002505560cc819b0025054e0fb81f908f504ae2b181f90a6d043e352837d0d2501ce0398153095e07642e740b98172166a079c36f0d6903c604d81ac81b30d6c0e140c583ea07dc28f40c18ab607e429540b9893a0764282407f83ee07d4292407384ae1462038c36b096d01862388619091101761bb869680ab14dc1c28556808f081411b4007800e0a9c0234009881a0dca003c00706e20ea400481970322061c00382db00c20e2c1c3833900aa01c4039827d00ba12e4294811902c101ce25e852f0b0204641ec407189ce136c270827d06be103a004c00706e20ea4003838b0012001c030833900e20dc41bf85ab01e6162a038c04701720dfc2d2858b04f60624139406188aa001a02ec2db025500261c38007800e01740308339032e064402a83ef0c5200242d580b5023201cc10e86888013134c2f3860b0aa6171c10e800880c301741f84055832e0d6c02380c504d60b04167805501b1002622e840300fd001e00380610752001c00480610182011c05c80710b5603cc1c285888183001c030861a81730b2c1404009800e018400440b5898e0e1426c40ab8bba020e1c2857a80e7067403f4061853e011a003c00700ba0182038c60f01e617aa030c61b00c216ac1d480f30d11018606281f100c207b402380c50156000c04181f109aa004405a82cd02aa02bc05c82c106ae071a030c04700e20b3c030863080bb0ac40234007800e002619c83f0800f0ce41da8007008e0ce4004827d00e60da4156805d01820e142bc82090b7d03062ed82090c4501ce004827d056a011c19c810f01820ab402e8073070a16842bc82c904360f9415c40738bb6086c0a7831d095901761c783810afa086c18b814e80130ce42cc4007867201740ae81fb000e002202ec0f1067200260048385071e) (ReplayFast.packedGroup 6 0x69a005c00b001e1ae4027805303c200341b6836b00120a7c0bc8328801f0784071800d06da0dac004818f00a6069414080bd053d002e006836d03c2002c007813901c5003e006836b06da078403782810236002402981bf02be003c02780890092098a007c1e10012014c14f400b8022002a006c1e1031e07140e3806b001a01bc0e08103036100360e281e1031e1ae4061804f017e027c017820b03820752004c009040a145c0068027001e00c40f081c500d6004c0f44031801e00241028517031e02a4053806d006206a2007c009001e00341028517031e0784054816d008e042c14e400f840a003c00682050a2e042c0e2400f807e08cc09a80f2801b014410281b1040a002e006800300a20784040841703320284111400980120844002818f00160044067800f041e04ac11c8069009e0efc1b5805303c2074405680d2801307840044091850a02e2004c5170012013c034803f0466024413580bd01e502460c78399021a070a004c18f00a60744004809105a60c1406c828b01de04740ff4091812202b619b83288123145c0c780ad046e0a5c14a8108801307ac02981d10a2e063c195832d05be03ac182811f012203640c1806b0d1e002407c40d386d60c0c195405580aa074c0eb813301a60ada099c0d303d50476057819881a7034c157813281a70474069805503ae074c08e857b0b3605ac08e8193066e01540eb81d30b760c740ad83330b8d05ae15081338b6e047619b82b10bf2072c158812100aa074c0a982a5056201540e985c500aa0ac415581d30b92015415882b303b604cc12a83bc80ab05ac02a81df023a014c123852682d70acc08e805302d614f208ec11d030e0dfc02a4187856206d208ec1b500a6061c158811c836b073c0dc80530aaa0cdc02981bd039e0aac29f81cb0372155409085510a9e0a9410d81b50a89073e0de81b90476014c0e582ab0706152c2e681210a920d8419b8547054a086c2a0825b057106f602a837f030e01520dcc053071a0932082c10504dd043614c824a81b704342d3404f882a036a014c029009d05360a6838b037106ee0dd81bc837305341bf8426829b05342108385085d0536158865d083a0e14215411b823607dc0f1828304fa084c08d81eb03ed046e1c5811b0b620a1c15881f6810706440414141829a05040f7414d829a19fa0cbc4c50c5d047e08f81a482bb0e040f840a1814205720c9c053039d01860298060830f014c0cb416b870a149a078c1e701e100ae12985ea805300a4015826682bf06e40b5405580a6015208ec55703a6173a050c11d0141016e0ab805a801304740044105866a041206dc1a90071032606d80c8822702cc07140c9819207ec27581130981054e2d8811b8706170a083c31305b20bfa07dc153032502661c884888107041c07640538132014c0fa82b1010502761038436813302641588256813316dc0e58083044e16d2041c5f900a7014c0ee81ed0801014e15182a1010607b40ee81cb02be061c359811b012a026404e809f07420044088805301f60ab4199833900bf186c1d4805f0d11061e0af8083031e0b940e586b304fe02bc355415f82be0a8c0f681dd02220a9c157825f0c35057e04181cb074102e60af8486810707b431482a3055e07b403981dd057a0a8c0f6807303ba0a9c05c81ed03ba0e140418487022e09041508186857b0e14041831d090d0ab60f683f0854716dc0f6c2b103d907c62568385090907b60e581ed0d6607c42da821386d6035c057818f042507b615981ec83b316e40ec84a683db0dac0e582ab0b6a035c1bc82a5061a0a8c15e81ed055a13d40ec8574855b086c15685090a1e06d61de823106ca06d2156c21b03b216c42cf82ad0c9a0ef20f6c4a5093e07b424742bd857a1262151c1db058208d427481cb06d60de418682a503b20afc15142c18556173215fc11704810af627f81d90b210ae61de81b5836a0f7a151c3830b49036e1c880da84e70e341c184ac840f0e0c21a405f80be081a12fc1f702aa09cc12f808282ab05542d142738bba181c312825f86220902127c60107221682112c5eb043a17f20eec37103ba089412f837106fe0e2c2db82850b4a132408a82a70c36090415e40c985ca0322112c33b070d084e35d81c680fb01f431742098022193a103c21d0521080602b843083f308741784049869a0ccc1a34015809200520cac0c5032a08c40654009801207c60f083a082f30cdc1954009866a00220afc385095d03e60af817880a7014c07c415f82be172c0af81f08027026404e80128357089412781aa83e305dc26341eb856216d2076c1eb040207ac07681f0818b081c13981f9018a15720fbc5c1070a1892041c37f010507d614482128183082406081f503ee1472140c2f3065106e60dc82f905f61a720dcc67d05ee1a1207ac0f5083219640dc868080db0efc0368280853f0a7c35142798d32126c317425584aa0f6a120c21b04f20ef20e8c6a30c5e090434b412b86460744095400985460eec1c3833700120dfc0cb400985120e2415c835f04be115400483ed06320af615781cc85730a9c1c442b5866e0e1a0aec15d0349032606481fb022a12c2019c07d00650896017822484af0cdc1f840cb84ae032a0cbc1970912075c29c42a387160dfc29c429f8c5e08fc34c429d826a070a12fc387066e))) (q (q (ReplayFast.packedGroup 6 0x134351808503020e9c0e486430492016a005c0070006000403484150c5e04441558009045203cc07c810b00160292000c00700060a94007804504721a64000810b05e603ca000c007054a0014007804504721a6419b867f006e02cc05b80210176061432b86510c8601ec333868f0116006c06e816f002600040808109004d004e05986570176199c06e80b70ca20084321801b01a2000c01280050cfe002407f812302ae028c063812f0075000601781030001003e00380050cfe00dc00182a5055600240528209024a1a5c11981570d32042c10180b3016e008405d80250cae194432186670252022c00f807901fe003a008c0e501be00360588656800b001c001810d0d75000e0018337000a008c3474005800e0034002800304320cdc3378149027a051c00886a30cfe18bc054808f006a1a62008c007000a000c10c866f02e604f40a3867f0c5e0fe40b0400d800e000c00682a5066e0ac4127400d800e0a94035400580060cdc19f800703e20ac40c1868f046a03f2001c0070cde0ac400480c90cde055c001868f000a190c00e800d0c5e02cc05b80bb0cae194433380d101ba0124063400d828e0052002c157004218bc0a38005001a0434003400d83e20c9c13886a2800b001c3178017074a0e6c0a3807d069204840ac817d0d1605bc1fc867e8007000c0b486428007001c0ab866f054a0074014812102fe003405980b70176022401c86570ca2199c34b8003000a022c03c8139046e0e9c33f86990406004a006c007054a0aac3178015032e19fc09c801102c60032014c00702ae19bc15581850c5e00540a581970d4619fc19383050216035c0144015800e0aac01e825d0029013e015804e80970e442da83370c26012c07784a68097001c155803f09d207642da83370c26173402c84a7022e0ce42f081f907e60fd41eb83c9033e0d4c146403f800e079c004403d843e085c34b403b866e09ca006c23702150026003802b001a00ec004838300aa026201dc00900aa00ac10a4009800e0acc0044029800e00f410c8162801300a40048692805300a40fe4009800e0024015800d807e16d2004c007001a086400683370012008e19f81828013008c07d8009007604ec02a867f02861a3a004c00705660022022c219000d00ee01180fb00aa18ba006c007004600ac00680cb024216d2006c007054a001c016802304b203ec15580c506ca0bd40ca82d901de030402c827b051a0f7c1688355073a0bb4006813f020d00b615980068047001c1598028801300240f380068013001c010800901e2026c20a40098012105401c80230359002600382a5000e021c03a8067005a0dd405b82b104ca00ec0d38007056202dc00480b3004200a40fe835b01260f1c02283fb00a203d40d9826d013a015433f86630cca1954098804a80a3002401481fd08861114219844700aa018a022c029001203ec03b8055008900ee0038069015e08e2016c007016e0984357800680570ac40034029800e079c0c881a5033200b400480ed02ca0412003c5b7054e0fc401d802b005218a430d838500a20cdc03983e303ea0f2402985f30142001c05a809700d9014e19b81f50552024201dc02b005200cc05e86390076033c14980e304f60d8c19b81f500a20f6c04682db013d014614983ff01c500ee01980a10526019413d80bf005218e4015833703ea001c08c80d30d5a03ac148402b8c3616dc19b81f5055e0162014c33b0672024403f802b066e07d40298051018602fc056821d00ae045414980e306c609ec040802903220ccc1d4805f05b6169c04a83eb04ce066409b8127076e020c09681ab00760a6c32081b70c69020608a8057019e020404fc333075102060a880da80a30e14015c07f01220ebc147802b00ae0ec405e8175066e07d402880e9040203dc1e0834f066101fe048811300fe00ac05e83af076202e40ba833703ea014419980cd075101fe19b861b03ea020408981af00fe02d41c280d9014e0ccc067821d0752063404f4081870a020414d4113866e001a086c423064207aa06bc0d703d503ce35180f30c5d020e0dd808282171a5c31780f90d3102be19085b4800f07d400383f0812f02bc04b828e801f003c1d3400d848a0032084c22d0019040e117800c820308ac00640f9847a0032020c0410019010e021800c81e708fc00640ef863a003201ac2310019000601a800081d70bbc1f183510341029e08a809080a3029c02840e9814e089205ac0a70169017e053805e81c7029c0aa40d9814e1a22069c0a704a1033e05385628187029c2c440bf814e131a05ec0a70b9d02e6053856e815f029c28c40ad814e115a055c311001902a605484d102f6130a054c17502ee16fa053c2b503ba0a22050c33b07e1027e110819c80df090c006406d8232068a035c38f00cb171415881890b45018e163869480b3086c0064053870a00ca022c0b701760084022400d801a07ca028c4af022a1882027c099094d012600d839100b1011e1c28060807f062c19280088067192c15885cc800305340004031829a00ca017c14d01d1009e0a6806480270534080400f829a018a005c69705e619ba004c00b0012003615881da8017002405581cd00130784029800b001209e4027800d017a02dc0cc86b90225003615d80b70016002402982788017002c0f0818f015e) (ReplayFast.packedGroup 3 0x9ec1ff83d7000a059c23680ef029d001606a82db070616ca000c00108e9000e00480048003000c000400983960002003c02b0b69001602e80068007079400340018006000400480468007000c000800900aa05740304003800e0cdc15981210526019400382ab056200cc2fc805907fe0f7c1aa8153015601ba000c0070566000400586988003001c00780050cfe000c155800100d209a413a84150d4218bc03881c90d2e006400680310d1e0d2c204400d81ce0384006400f800e001433f803700060a94155800100d21054317800b0d32083413a82770d3e1a940b886490d26043c008804f0282010c02081450d1e)) (q (ReplayFast.packedGroup 1 0x2c019805900061aa40778001000a013a001c19b043e002c01980590005002e2de802b0b5d002619b8006800b066c0158333005a0a4c032803300b2) (ReplayFast.packedGroup 0 0xb401f8009005600041c2804a8003000419c8006800300b4003819b043e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11129 : (runProg 5 (evenMask 217) (s11129,get4 s11129 0) p11129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h104 h108 h118 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have good : Claims4 f s11129 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z1604 u87 87) u96 96) u127 127),Z3830,Z5799⟩,⟨(R u71 Z361 71),(R u121 Z2121 121),(R (R Z5120 u84 84) u96 96),Z7594⟩,⟨(R u1 Z814 1),Z2642,Z5376,(R u1 Z814 1)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R u64 (R u62 Z3266 62) 64),(R Z5600 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z62 65),Z1760,(R Z4463 u96 96),(R Z5862 u127 127)⟩,⟨Z491,(R u108 (R u76 Z2275 76) 108),(R Z5163 u84 84),(R (R Z7760 u40 40) u104 104)⟩,⟨Z910,Z2697,Z5425,Z910⟩,⟨(R (R Z1313 u30 30) u58 58),Z3351,(R Z5622 u96 96),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z157,Z1834,(R Z4953 u96 96),Z6963⟩,⟨Z599,(R (R Z2346 u110 110) u125 125),(R Z5241 u96 96),Z599⟩,⟨Z975,(R u118 Z2821 118),Z5474,Z975⟩,⟨Z1388,Z3530,(R Z5645 u96 96),Z1388⟩⟩,⟨⟨Z297,(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5046 u127 127),Z7298⟩,⟨(R u7 Z714 7),(R u121 Z2547 121),(R Z5341 u96 96),(R u7 Z714 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u57 Z3029 57),(R Z5516 u96 96),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u76 Z1423 76),Z3713,(R Z5737 u127 127),(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u65 Z1694 65),Z3854,(R Z5822 u127 127)⟩,⟨(R u71 Z366 71),(R u121 Z2128 121),(R (R (R Z5126 u84 84) u96 96) u127 127),Z7602⟩,⟨(R u65 Z851 65),Z2659,Z5383,(R u65 Z851 65)⟩,⟨(R u57 Z1239 57),(R u64 (R u62 Z3276 62) 64),(R Z5606 u96 96),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z66 65),Z1765,(R Z4670 u127 127),(R Z5871 u127 127)⟩,⟨(R u76 Z529 76),(R u108 Z2282 108),(R Z5178 u84 84),(R (R Z7810 u40 40) u104 104)⟩,⟨(R Z914 u84 84),(R Z2716 u84 84),(R Z5432 u96 96),(R Z914 u84 84)⟩,⟨(R Z1338 u122 122),Z3373,(R Z5629 u96 96),(R Z1338 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1848,(R Z4966 u96 96),Z7058⟩,⟨Z647,Z2413,(R (R Z5246 u96 96) u127 127),Z647⟩,⟨Z983,Z2878,Z5489,Z983⟩,⟨Z1392,Z3570,(R (R Z5649 u96 96) u127 127),Z1392⟩⟩,⟨⟨(R u71 Z322 71),Z1977,(R Z5066 u84 84),Z7504⟩,⟨(R u71 Z739 71),Z2576,(R Z5345 u96 96),(R u71 Z739 71)⟩,⟨(R u118 Z1118 118),(R u121 Z3046 121),(R Z5558 u127 127),(R u118 Z1118 118)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3763,(R Z5749 u127 127),(R (R Z1469 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1701 65),Z3864,Z5839⟩,⟨(R u65 Z428 65),(R (R Z2161 u46 46) u58 58),(R Z5132 u84 84),Z7734⟩,⟨Z864,Z2669,(R Z5402 u127 127),Z864⟩,⟨(R u121 Z1268 121),(R u64 (R u62 Z3280 62) 64),(R Z5610 u96 96),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z71 65),Z1773,(R Z4732 u127 127),Z6891⟩,⟨(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z2287 76) 108),(R Z5195 u96 96),(R u108 (R u76 Z579 76) 108)⟩,⟨Z922,(R (R Z2744 u54 54) u61 61),(R Z5436 u96 96),Z922⟩,⟨Z1346,Z3385,(R Z5633 u96 96),Z1346⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1899,(R Z4984 u96 96),(R (R Z7132 u40 40) u104 104)⟩,⟨Z663,(R Z2448 u127 127),Z5304,Z663⟩,⟨Z1032,(R u57 Z2946 57),(R Z5502 u127 127),Z1032⟩,⟨Z1398,Z3671,(R Z5662 u127 127),Z1398⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z2018 71),(R (R Z5087 u84 84) u127 127),Z7539⟩,⟨(R u71 Z751 71),(R (R Z2586 u54 54) u58 58),(R (R Z5351 u96 96) u127 127),(R u71 Z751 71)⟩,⟨(R u7 Z1148 7),Z3071,(R Z5587 u96 96),(R u7 Z1148 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3780,Z5766,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1724,Z3881,(R Z5851 u127 127)⟩,⟨(R u76 Z469 76),Z2230,(R Z5150 u84 84),(R (R Z7749 u40 40) u104 104)⟩,⟨Z882,Z2680,(R Z5417 u127 127),Z882⟩,⟨(R u121 Z1276 121),Z3320,(R Z5614 u96 96),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1816,(R Z4939 u96 96),Z6923⟩,⟨(R u108 (R u76 Z588 76) 108),(R (R Z2318 u46 46) u61 61),(R Z5209 u96 96),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z966 u84 84) u87 87),(R u126 (R u118 Z2812 118) 126),(R (R Z5442 u96 96) u127 127),(R (R Z966 u84 84) u87 87)⟩,⟨Z1358,Z3443,(R (R Z5637 u96 96) u127 127),Z1358⟩⟩,⟨⟨Z268,Z1922,(R (R Z4990 u96 96) u127 127),Z7254⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2509 57),(R Z5312 u127 127),(R (R Z703 u94 94) u110 110)⟩,⟨Z1077,(R u121 Z2957 121),(R Z5509 u96 96),Z1077⟩,⟨Z1405,Z3679,(R Z5697 u127 127),Z1405⟩⟩,⟨⟨(R u7 Z336 7),Z2083,(R (R Z5101 u84 84) u127 127),Z7554⟩,⟨(R u76 Z795 76),Z2620,Z5363,(R u76 Z795 76)⟩,⟨Z1197,(R (R Z3119 u122 122) u128 128),(R Z5595 u96 96),Z1197⟩,⟨Z1566,Z3789,(R Z5785 u127 127),Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u1 Z1663 1),Z3833,(R Z5801 u127 127)⟩,⟨(R u71 Z362 71),(R u121 Z2123 121),(R (R Z5121 u84 84) u96 96),Z7595⟩,⟨(R u65 Z840 65),Z2647,Z5378,(R u65 Z840 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R u64 (R u62 Z3267 62) 64),(R Z5601 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z63 65),Z1762,(R Z4464 u96 96),(R Z5867 u127 127)⟩,⟨(R Z514 u12 12),(R u108 Z2276 108),(R Z5172 u84 84),(R (R Z7761 u40 40) u104 104)⟩,⟨(R Z911 u84 84),Z2703,Z5426,(R Z911 u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3353,(R Z5623 u96 96),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨Z160,(R (R Z1839 u40 40) u44 44),Z4957,(R (R Z6996 u40 40) u104 104)⟩,⟨Z621,Z2402,(R Z5242 u96 96),Z621⟩,⟨Z976,Z2836,Z5479,Z976⟩,⟨Z1389,Z3534,(R (R Z5646 u96 96) u127 127),Z1389⟩⟩,⟨⟨Z298,(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5053 u127 127),Z7353⟩,⟨(R u7 Z720 7),(R u121 Z2548 121),(R Z5342 u96 96),(R u7 Z720 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u57 Z3030 57),(R Z5519 u96 96),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1424,Z3715,Z5739,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u65 Z1695 65),Z3858,Z5833⟩,⟨(R u1 Z389 1),Z2131,(R Z5127 u84 84),(R (R Z7647 u40 40) u104 104)⟩,⟨(R u65 Z853 65),Z2660,Z5392,(R u65 Z853 65)⟩,⟨(R u57 Z1242 57),(R u64 (R u62 Z3277 62) 64),(R (R Z5607 u96 96) u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z67 65),Z1766,(R Z4671 u127 127),(R Z5872 u127 127)⟩,⟨Z545,(R u108 (R u76 Z2284 76) 108),(R Z5190 u84 84),Z7831⟩,⟨Z915,(R Z2717 u84 84),(R Z5433 u96 96),Z915⟩,⟨(R (R Z1339 u94 94) u122 122),Z3375,(R Z5630 u96 96),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1854,(R Z4978 u127 127),Z7059⟩,⟨Z653,Z2428,(R Z5276 u127 127),Z653⟩,⟨Z986,(R u118 Z2917 118),Z5491,Z986⟩,⟨Z1394,Z3593,(R Z5650 u96 96),Z1394⟩⟩,⟨⟨(R u71 Z324 71),(R u7 Z1993 7),(R Z5071 u84 84),Z7514⟩,⟨(R u71 Z742 71),(R (R Z2581 u54 54) u58 58),(R Z5346 u96 96),(R u71 Z742 71)⟩,⟨(R Z1123 u94 94),(R u121 Z3048 121),(R Z5576 u127 127),(R Z1123 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3775,(R Z5752 u127 127),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u65 Z1703 65),Z3866,(R Z5842 u127 127)⟩,⟨(R u65 Z430 65),(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5133 u84 84),(R (R Z7736 u40 40) u104 104)⟩,⟨Z875,Z2670,(R Z5407 u127 127),Z875⟩,⟨(R u121 Z1270 121),Z3317,(R Z5611 u96 96),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1813,(R Z4906 u84 84),Z6892⟩,⟨(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z2288 76) 108),Z5198,(R u108 (R u76 Z581 76) 108)⟩,⟨Z926,(R u126 (R u118 Z2800 118) 126),(R Z5437 u96 96),Z926⟩,⟨Z1347,Z3422,(R Z5634 u96 96),Z1347⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1908,(R Z4985 u96 96),Z7224⟩,⟨(R (R Z677 u30 30) u46 46),(R Z2450 u127 127),Z5308,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1072 u87 87),(R u57 Z2947 57),Z5504,(R Z1072 u87 87)⟩,⟨Z1399,Z3674,(R Z5671 u127 127),Z1399⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R u71 Z2019 71),(R Z5088 u84 84),(R (R Z7541 u40 40) u104 104)⟩,⟨(R Z779 u12 12),Z2602,Z5353,(R Z779 u12 12)⟩,⟨Z1182,(R (R Z3095 u44 44) u58 58),(R Z5588 u96 96),Z1182⟩,⟨Z1554,Z3782,(R Z5773 u127 127),Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1726,(R Z4442 u96 96),(R Z5852 u127 127)⟩,⟨(R u76 Z478 76),(R u108 Z2271 108),(R Z5151 u84 84),Z7752⟩,⟨Z895,Z2681,Z5419,Z895⟩,⟨(R u121 Z1277 121),Z3322,(R Z5615 u96 96),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1818,Z4942,Z6936⟩,⟨(R u108 (R u76 Z590 76) 108),(R (R Z2320 u46 46) u61 61),(R Z5237 u96 96),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z968 u84 84) u87 87),(R u126 (R u118 Z2813 118) 126),Z5447,(R (R Z968 u84 84) u87 87)⟩,⟨Z1369,Z3458,(R Z5641 u96 96),Z1369⟩⟩,⟨⟨Z270,Z1923,(R Z5011 u127 127),Z7258⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2512 57),(R Z5314 u96 96),(R (R Z704 u94 94) u110 110)⟩,⟨Z1079,(R u121 Z2963 121),(R Z5511 u96 96),Z1079⟩,⟨Z1407,Z3707,(R Z5706 u127 127),Z1407⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z2086 57),(R (R Z5102 u84 84) u96 96),Z7555⟩,⟨(R u76 Z797 76),Z2623,Z5366,(R u76 Z797 76)⟩,⟨Z1200,(R u64 Z3219 64),(R Z5596 u96 96),Z1200⟩,⟨Z1591,Z3801,(R Z5787 u127 127),Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u65 Z1689 65),Z3837,(R Z5806 u127 127)⟩,⟨(R u71 Z363 71),(R u121 Z2125 121),(R (R Z5124 u84 84) u96 96),Z7596⟩,⟨(R u65 Z843 65),Z2649,Z5380,(R u65 Z843 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R u64 (R u62 Z3268 62) 64),(R Z5602 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z64 65),Z1763,(R (R Z4466 u96 96) u127 127),(R Z5868 u127 127)⟩,⟨(R Z515 u12 12),(R u108 (R u76 Z2278 76) 108),(R Z5173 u84 84),(R (R Z7762 u40 40) u104 104)⟩,⟨(R Z912 u84 84),Z2709,Z5429,(R Z912 u84 84)⟩,⟨(R (R Z1336 u94 94) u122 122),Z3357,(R (R Z5624 u96 96) u127 127),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1842 u44 44),Z4959,Z7013⟩,⟨Z635,Z2404,(R Z5243 u96 96),Z635⟩,⟨Z980,(R (R Z2876 u87 87) u127 127),(R Z5480 u127 127),Z980⟩,⟨Z1390,Z3550,(R Z5647 u96 96),Z1390⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1949 u46 46) u54 54),(R Z5056 u127 127),Z7444⟩,⟨(R u7 Z722 7),Z2560,(R Z5343 u96 96),(R u7 Z722 7)⟩,⟨(R u118 Z1109 118),(R u57 Z3032 57),(R Z5531 u127 127),(R u118 Z1109 118)⟩,⟨(R u76 Z1430 76),Z3733,(R Z5742 u127 127),(R u76 Z1430 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1698 65),Z3859,(R Z5836 u127 127)⟩,⟨(R u1 Z398 1),(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5128 u84 84),Z7666⟩,⟨(R u65 Z854 65),Z2666,Z5397,(R u65 Z854 65)⟩,⟨(R u57 Z1248 57),(R u64 (R u62 Z3278 62) 64),(R Z5608 u96 96),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z69 65),Z1767,(R Z4730 u127 127),(R (R Z6813 u40 40) u104 104)⟩,⟨(R u76 Z573 76),(R u108 Z2285 108),(R (R Z5191 u84 84) u127 127),(R u76 Z573 76)⟩,⟨(R Z916 u84 84),(R Z2718 u84 84),(R Z5434 u96 96),(R Z916 u84 84)⟩,⟨(R (R Z1340 u94 94) u122 122),Z3382,(R (R Z5631 u96 96) u127 127),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1871,(R Z4980 u96 96),Z7072⟩,⟨Z654,Z2429,Z5292,Z654⟩,⟨Z987,(R (R Z2929 u104 104) u128 128),(R Z5493 u127 127),Z987⟩,⟨Z1395,Z3620,(R (R Z5651 u96 96) u127 127),Z1395⟩⟩,⟨⟨(R u71 Z326 71),(R u7 Z1995 7),(R (R Z5075 u84 84) u96 96),Z7516⟩,⟨(R u71 Z745 71),(R Z2584 u58 58),(R Z5348 u96 96),(R u71 Z745 71)⟩,⟨(R u7 Z1132 7),(R u121 Z3059 121),(R Z5580 u127 127),(R u7 Z1132 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3776,Z5759,(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z1704 65),Z3868,(R Z5846 u127 127)⟩,⟨Z440,(R u108 Z2217 108),(R Z5138 u84 84),Z7738⟩,⟨Z877,Z2672,(R Z5411 u127 127),Z877⟩,⟨(R u121 Z1271 121),Z3318,(R Z5612 u96 96),(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1814,(R Z4914 u84 84),Z6909⟩,⟨(R u76 Z584 76),Z2295,Z5201,(R u76 Z584 76)⟩,⟨Z958,(R u126 (R u118 Z2803 118) 126),(R Z5438 u96 96),Z958⟩,⟨Z1349,Z3425,(R Z5635 u96 96),Z1349⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1920,(R Z4987 u96 96),Z7248⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2452 u127 127),(R Z5309 u127 127),(R (R Z701 u94 94) u110 110)⟩,⟨Z1074,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5507 u127 127),Z1074⟩,⟨Z1401,Z3675,(R Z5692 u127 127),Z1401⟩⟩,⟨⟨Z334,(R u71 Z2021 71),(R (R Z5089 u84 84) u96 96),Z7544⟩,⟨(R Z780 u12 12),Z2613,Z5356,(R Z780 u12 12)⟩,⟨Z1193,(R u108 Z3105 108),(R Z5591 u96 96),Z1193⟩,⟨Z1557,Z3783,(R Z5778 u127 127),Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1729,(R Z4443 u96 96),Z5858⟩,⟨(R u76 Z480 76),(R u108 (R u76 Z2272 76) 108),(R Z5155 u84 84),Z7753⟩,⟨Z899,Z2682,Z5421,Z899⟩,⟨(R u121 Z1279 121),Z3323,(R (R Z5616 u96 96) u127 127),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1822,(R Z4951 u127 127),Z6937⟩,⟨(R u108 (R u76 Z592 76) 108),(R (R Z2344 u110 110) u125 125),(R Z5239 u96 96),(R u108 (R u76 Z592 76) 108)⟩,⟨Z971,(R u126 (R u118 Z2815 118) 126),(R Z5453 u127 127),Z971⟩,⟨Z1372,Z3469,(R (R Z5642 u96 96) u127 127),Z1372⟩⟩,⟨⟨Z288,Z1924,(R Z5020 u127 127),Z7262⟩,⟨(R u7 Z710 7),(R u57 Z2518 57),(R Z5326 u127 127),(R u7 Z710 7)⟩,⟨Z1082,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5512 u96 96),Z1082⟩,⟨Z1409,Z3710,(R Z5707 u127 127),Z1409⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z2089 57),(R (R Z5114 u84 84) u127 127),Z7590⟩,⟨Z799,Z2632,(R Z5372 u127 127),Z799⟩,⟨Z1205,Z3231,(R (R Z5597 u96 96) u127 127),Z1205⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z3806,(R Z5788 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u65 Z1692 65),Z3840,(R Z5816 u127 127)⟩,⟨(R u71 Z365 71),(R u121 Z2126 121),(R (R Z5125 u84 84) u96 96),Z7598⟩,⟨(R u65 Z849 65),Z2655,(R Z5381 u127 127),(R u65 Z849 65)⟩,⟨Z1235,(R u64 (R u62 Z3275 62) 64),(R Z5604 u96 96),Z1235⟩⟩,⟨⟨(R u65 Z65 65),Z1764,(R (R Z4467 u96 96) u127 127),(R Z5870 u127 127)⟩,⟨(R u76 Z522 76),(R u108 (R u76 Z2281 76) 108),(R (R Z5177 u84 84) u127 127),Z7768⟩,⟨(R Z913 u84 84),(R Z2715 u84 84),(R Z5431 u96 96),(R Z913 u84 84)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3372,(R Z5625 u96 96),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z1847,(R Z4965 u127 127),Z7015⟩,⟨Z646,Z2407,(R Z5245 u96 96),Z646⟩,⟨Z982,(R (R Z2877 u87 87) u127 127),Z5488,Z982⟩,⟨Z1391,Z3563,(R Z5648 u96 96),Z1391⟩⟩,⟨⟨(R u71 Z320 71),(R u118 Z1960 118),(R (R Z5060 u84 84) u96 96),(R (R Z7448 u40 40) u104 104)⟩,⟨(R u7 Z723 7),Z2563,(R Z5344 u96 96),(R u7 Z723 7)⟩,⟨Z1114,(R u57 Z3034 57),(R Z5550 u127 127),Z1114⟩,⟨(R u76 Z1436 76),Z3737,Z5748,(R u76 Z1436 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1700 65),Z3861,(R Z5837 u127 127)⟩,⟨(R u65 Z424 65),(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5131 u84 84),(R (R Z7692 u40 40) u104 104)⟩,⟨(R u65 Z856 65),Z2667,Z5398,(R u65 Z856 65)⟩,⟨(R u121 Z1265 121),(R u64 (R u62 Z3279 62) 64),(R Z5609 u96 96),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z70 65),Z1770,(R Z4731 u127 127),(R (R Z6843 u40 40) u104 104)⟩,⟨(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z2286 76) 108),(R (R Z5192 u84 84) u127 127),(R u108 (R u76 Z576 76) 108)⟩,⟨Z919,(R (R Z2740 u54 54) u61 61),(R Z5435 u96 96),Z919⟩,⟨Z1341,Z3384,(R Z5632 u96 96),Z1341⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1879,(R Z4981 u96 96),Z7073⟩,⟨Z657,Z2431,(R Z5297 u127 127),Z657⟩,⟨Z1023,(R u57 Z2945 57),(R Z5498 u127 127),Z1023⟩,⟨Z1396,Z3656,(R (R Z5652 u96 96) u127 127),Z1396⟩⟩,⟨⟨(R u71 Z329 71),(R u71 Z2016 71),(R Z5081 u84 84),(R (R Z7526 u40 40) u104 104)⟩,⟨(R u71 Z748 71),(R (R Z2585 u54 54) u58 58),(R Z5350 u96 96),(R u71 Z748 71)⟩,⟨(R u7 Z1135 7),(R u121 Z3060 121),(R Z5586 u127 127),(R u7 Z1135 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3778,(R Z5760 u127 127),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1723,Z3875,(R Z5849 u127 127)⟩,⟨Z459,(R u108 Z2224 108),(R Z5142 u84 84),(R (R Z7743 u40 40) u104 104)⟩,⟨Z879,Z2678,(R Z5414 u127 127),Z879⟩,⟨(R u121 Z1274 121),Z3319,(R Z5613 u96 96),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1815,(R (R Z4920 u84 84) u127 127),Z6922⟩,⟨(R u108 (R u76 Z587 76) 108),(R (R Z2316 u46 46) u61 61),(R Z5207 u127 127),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z964 u84 84) u87 87),(R u126 (R u118 Z2809 118) 126),(R Z5441 u96 96),(R (R Z964 u84 84) u87 87)⟩,⟨Z1355,Z3427,(R Z5636 u96 96),Z1355⟩⟩,⟨⟨Z267,Z1921,(R Z4989 u96 96),(R (R Z7252 u40 40) u104 104)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2504 u104 104) u110 110) u128 128),Z5310,(R (R Z702 u94 94) u110 110)⟩,⟨Z1076,(R u121 Z2956 121),(R Z5508 u127 127),Z1076⟩,⟨Z1403,Z3677,Z5694,Z1403⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z2022 71),(R Z5093 u84 84),Z7545⟩,⟨(R u76 Z785 76),Z2619,(R Z5362 u127 127),(R u76 Z785 76)⟩,⟨Z1195,(R u108 Z3117 108),(R Z5592 u96 96),Z1195⟩,⟨Z1560,Z3784,(R Z5782 u127 127),Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1759,(R Z4462 u96 96),(R Z5859 u127 127)⟩,⟨(R u76 Z482 76),(R u108 Z2274 108),(R Z5158 u84 84),(R (R Z7754 u40 40) u104 104)⟩,⟨Z908,Z2694,Z5422,Z908⟩,⟨(R (R Z1310 u30 30) u58 58),Z3326,(R Z5618 u96 96),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1828,Z4952,Z6951⟩,⟨(R u76 Z593 76),(R (R Z2345 u110 110) u125 125),(R Z5240 u96 96),(R u76 Z593 76)⟩,⟨Z973,(R u126 (R u118 Z2816 118) 126),(R Z5472 u127 127),Z973⟩,⟨Z1385,Z3470,(R Z5644 u96 96),Z1385⟩⟩,⟨⟨Z296,Z1931,(R Z5041 u127 127),Z7297⟩,⟨(R u7 Z713 7),(R u121 Z2535 121),(R Z5340 u96 96),(R u7 Z713 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u57 Z3022 57),(R Z5515 u96 96),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1412,Z3712,(R Z5716 u127 127),Z1412⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z2095 57),(R (R Z5118 u84 84) u96 96),(R (R Z7592 u40 40) u104 104)⟩,⟨Z811,Z2637,Z5375,Z811⟩,⟨Z1224,(R u64 (R u62 Z3265 62) 64),(R Z5598 u96 96),Z1224⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z3823,Z5794,(R (R (R Z1603 u87 87) u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11129 ok11129)
