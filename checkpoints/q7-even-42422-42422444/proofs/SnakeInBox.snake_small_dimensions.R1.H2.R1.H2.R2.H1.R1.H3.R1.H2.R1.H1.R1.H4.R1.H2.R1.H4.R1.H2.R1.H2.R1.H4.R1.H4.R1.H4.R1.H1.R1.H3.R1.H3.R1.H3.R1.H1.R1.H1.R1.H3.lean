import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 8191102054232423186464) (lf 90117)) (node (lf 1053944578930204834) (lf 918828887084433452) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15906480325) (lf 1117010363788755030) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 1130531064717836382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112161730035853) (lf 7822194192156302082076) (lf 8560181053094384680996) (lf 112161730035853)) (node (lf 1387139475112869924) (lf 7896044233139708969014) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571270) (lf 1130488178260787212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 7969885227341442498568) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1116978477951549468) (lf 8781559999676346351658) (lf 1269787)) (node (lf 12685107357) (lf 9150593969139103825978) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701911) (lf 1103483074513403936) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8781478918390379118604) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 15704342600) (lf 8191327250706466537534) (lf 15100813469)) (node (lf 1026937276964839556) (lf 1117009263874179144) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277113) (lf 7305766418486741418004) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3342703) (lf 7305766425083811184672) (lf 1597603)) (node (lf 103915728511117) (lf 9150611975841031946284) (lf 103915728511117) (lf 103915728511117)) (node (lf 1966284) (lf 1026943868799320160) (lf 1966284) (lf 1966284)) (node (lf 16175194343) (lf 6789095448238279049224) (lf 16175194343) (lf 16175194343))) (node (node (lf 221203) (lf 837755296893321244) (lf 8191147093527231856678) (lf 221203)) (node (lf 4228325431) (lf 1080963973643763766) (lf 4228325431) (lf 4228325431)) (node (lf 66526963769417) (lf 1130514566540247052) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 119859250946194) (lf 12080185396) (lf 7305793455477668479024) (lf 119859250946194)) (node (lf 12819325111) (lf 136347495497792) (lf 12819325111) (lf 12819325111)) (node (lf 14967062742) (lf 1103478676735262756) (lf 14967062742) (lf 14967062742)) (node (lf 3293463) (lf 7969903243938975268876) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 123159664394326) (lf 8191327257303536304202) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1117018059967332424) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1130525564609478712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 8781559987581718446100) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 524299) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 1958059) (lf 981883680853590068) (lf 1958059) (lf 1958059)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 6789149491433807593480) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 85770363207708) (lf 7969876236634862157862) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 1008906380545622070) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 1103486372243030036) (lf 1794139) (lf 1794139)) (node (lf 1040497) (lf 6051252709085342334988) (lf 1040497) (lf 1040497))) (node (node (lf 88521223348365) (lf 125356540198966) (lf 8191210153817619808312) (lf 88521223348365)) (node (lf 14161584323) (lf 1080981565829988416) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 1103489671985922086) (lf 6913024067) (lf 6913024067)) (node (lf 3293473) (lf 7010483405318030360596) (lf 3293473) (lf 3293473))) (node (node (lf 810742502000967812) (lf 131956697071716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527523827993837576) (lf 1053954471447314508) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642313) (lf 1103492972534120516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 7453232287984164061210) (lf 3457357) (lf 3457357)))) (node (node (node (lf 352267) (lf 131949851967499) (lf 7969822192339821985828) (lf 352267)) (node (lf 3959857203) (lf 954862085505450036) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056518695862450) (lf 7969822176946659196936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805747849) (lf 9150548916650155622428) (lf 7969786166841337839658) (lf 10805747849)) (node (lf 1414164371814629418) (lf 1080966172667019322) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224362949183415074970) (lf 1130500273828397082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391))) (node (node (lf 253979) (lf 14227767360) (lf 8560262128882793775160) (lf 253979)) (node (lf 55531042086981) (lf 125352782102592) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1130511270018580522) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522861) (lf 8560036929110215540756) (lf 3522861) (lf 3522861))) (node (node (lf 126456052375714) (lf 6863008545114027376684) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491853515) (lf 1053958869493825620) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407546245323) (lf 1103509465343000646) (lf 131407546245323) (lf 131407546245323)) (node (lf 3277145) (lf 7969903251635556663322) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 8191120068630932701216) (lf 155659)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1008926171754922074) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929871) (lf 5460866824533992112136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 8855211860285916020764) (lf 8191327236412815376420) (lf 647185)) (node (lf 103916265447603) (lf 8486340043499488362550) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108007568621101254) (lf 1130493675819008012) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66527500640313) (lf 8781559980984648679432) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707987) (lf 11543314476) (lf 7231952435987167510576) (lf 50031738707987)) (node (lf 851282596235411612) (lf 1035930177333149754) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 69825364451359) (lf 1130512368859136032) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 7969849200743446724620) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 116561923440716) (lf 8781650082664010203198) (lf 2885984291)) (node (lf 47834058006599) (lf 1053959967663112264) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 1130525564072607792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506491) (lf 8781505944386189901844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 7969876233336327274528) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1053936879261270060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1080987064327864416) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 6125039683181291503624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 8633913981795782049820) (lf 7453313359374526644262) (lf 14161191059)) (node (lf 4228309031) (lf 100064014434358) (lf 4228309031) (lf 4228309031)) (node (lf 12691900407449987498056) (lf 1103509461450686476) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007277) (lf 7969660049559096819724) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 119858847760436) (lf 7969885249331675054128) (lf 15944730714125)) (node (lf 35738356162593) (lf 1026932871938015296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1103490771363348516) (lf 15101321437) (lf 15101321437)) (node (lf 3244315) (lf 8781650055176219508748) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 136353804124246) (lf 8781695132953935151192) (lf 55528894341157)) (node (lf 126458200121538) (lf 1117021358502264904) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 1130511271360757822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260743) (lf 8781695095570539806740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 1026919677798285323) (lf 8191102056431446442020) (lf 11074183301)) (node (lf 1071961176731369638) (lf 1080962874132135988) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 46734814781461) (lf 1130488177992351752) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8560036922513145774088) (lf 2007251) (lf 2007251))) (node (node (lf 14295474325) (lf 1008892084880998428) (lf 8560181054193896308774) (lf 14295474325)) (node (lf 66524816023607) (lf 1053942376819408950) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224209946) (lf 1130514567077117972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 991329) (lf 7305631306099873546252) (lf 991329) (lf 991329))) (node (node (lf 103914386137229) (lf 12214845494) (lf 7969876246530466807864) (lf 103914386137229)) (node (lf 15235342531) (lf 1080983764853276736) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 6493992585651732906004) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 131956831289446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 8855401042256591503444) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 1103503967650562116) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457359) (lf 7010555466210603302938) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217805837) (lf 102265050841116) (lf 7305766427282834440228) (lf 42334217805837)) (node (lf 12550840499) (lf 8634085131775761973300) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1130514566271811592) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 7231979435594699227144) (lf 2007221) (lf 2007221))) (node (node (lf 14563844233) (lf 8634085118581622439964) (lf 7231979454286396899370) (lf 14563844233)) (node (lf 105016045559987) (lf 1008908577555415098) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853149) (lf 1130511268944838682) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567))) (node (node (lf 778271) (lf 15301640256) (lf 7453367415764194721854) (lf 778271)) (node (lf 97926681115943859833552900) (lf 1080992560946430016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 1103500667370799146) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260721) (lf 7969759133148945661972) (lf 3260721) (lf 3260721))) (node (node (lf 10994736873683535806474) (lf 837764093523214380) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 8412697199984778100822) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 1103500669518282826) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3473755) (lf 6125057710773940551712) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 7969786161343779700768) (lf 548883)) (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1035947769519194202) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 7969624018563054534664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 7822230220953321111580) (lf 6789167522324991524902) (lf 2214731789)) (node (lf 101716973625493) (lf 100060390490166) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 1103478675124649996) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 8781695088973470040072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897410068490) (lf 125355869110316) (lf 8560118009296671146032) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1116994970625966138) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1103503965234642976) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 7453367388276404027404) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 117661971955796) (lf 8560181070686570725444) (lf 11208532131)) (node (lf 56630151012419) (lf 1008926169741606984) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777063) (lf 1103486374658949176) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 8191237155624174780436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8560181050895361425440) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 8043600170231632674868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1117018060370149476) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 6125057697579801018376) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 918820090991345692) (lf 8781478932684030279718) (lf 1220629)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 1130491477332590612) (lf 136904298930391) (lf 136904298930391)) (node (lf 1941693) (lf 6051225687487578062860) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 136351522422836) (lf 8560199074089963962416) (lf 1279038238836817932)) (node (lf 4362477601) (lf 1008922871206674496) (lf 4362477601) (lf 4362477601)) (node (lf 15101305049) (lf 1103503965503078436) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 6789095454835348815892) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 128657491050586) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 9150539935839179931724) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1103500668712976446) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490121) (lf 7231844337501482516506) (lf 3490121) (lf 3490121)))) (node (node (node (lf 145136608681988) (lf 126450682822667) (lf 7453250307880231714852) (lf 145136608681988)) (node (lf 1369129474381414416) (lf 1008905279020531764) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531270608053633044) (lf 1130494775062216712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 6789194527430081380360) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 8560199068592405823526) (lf 99516339626117)) (node (lf 12416639157) (lf 918836583665762362) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 1103509461987557396) (lf 121510733373595) (lf 121510733373595)) (node (lf 794689) (lf 7010501415318493364236) (lf 794689) (lf 794689))) (node (node (lf 8117414157133615939732) (lf 119859250413626) (lf 7453376419664914595896) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1035951066443415616) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130525563401519142) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 7453223277486374420500) (lf 3309863) (lf 3309863))) (node (node (lf 161631833481250) (lf 136355146301546) (lf 161631833481250) (lf 161631833481250)) (node (lf 99740291233317385855918090) (lf 8634085149367948017748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549880550) (lf 1103512763743715396) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473749) (lf 7969822186842263846938) (lf 3473749) (lf 3473749)))) (node (node (node (lf 81000834017453136398098442) (lf 125354795368476) (lf 8560145024297365651492) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 1026919679543509044) (lf 12282388643) (lf 12282388643)) (node (lf 6376054855) (lf 1130525561388253192) (lf 6376054855) (lf 6376054855)) (node (lf 8523800631) (lf 8191210127429340741640) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139169) (lf 8855464061865049227292) (lf 8191210146121038413866) (lf 14564139169)) (node (lf 103916399583387) (lf 8633995063081749282874) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 1130525562596212762) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8560054939110678544396) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 16643981376) (lf 7453376422963449479230) (lf 53328528793629)) (node (lf 125908377247941) (lf 131949851967552) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 1130534359763107882) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 7969786154746709934100) (lf 3424565) (lf 3424565))) (node (node (lf 11611234467) (lf 94562832351276) (lf 11611234467) (lf 11611234467)) (node (lf 13758980293) (lf 8634085150467459645526) (lf 13758980293) (lf 13758980293)) (node (lf 15906726093) (lf 1103509465611436106) (lf 15906726093) (lf 15906726093)) (node (lf 3211615) (lf 7969732118148251156512) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 7969822190140798730272) (lf 1335429)) (node (lf 130303739125901) (lf 8486484153190006341676) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339946054) (lf 1117012562812010586) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13503584177088541540430) (lf 7010429355525432049672) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 3288604689) (lf 819740898383806492) (lf 6789194543922755797030) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1008906378532094006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 1103489670241091596) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 6124985642184786214924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102265051635858) (lf 136350985551916) (lf 7453340386469849055280) (lf 102265051635858)) (node (lf 11732417495893935570974) (lf 119852807815232) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123160269373654) (lf 1130534359092019232) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162391) (lf 7969885229540465754124) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 126458065109076) (lf 8191327255104513048646) (lf 12013854883)) (node (lf 12027736546106405347394) (lf 1053965465221333064) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526599) (lf 1103492971728814136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457347) (lf 8781541973183208931348) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8560262115688654241824) (lf 4630814725)) (node (lf 1564849) (lf 8264979113515059462196) (lf 1564849) (lf 1564849)) (node (lf 14698602707) (lf 1080992561886003306) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 8191093033839028895752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981059645083369476) (lf 1026906483658850332) (lf 7969849215037097885734) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 9150566945342316298294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130496974890811412) (lf 15101272277) (lf 15101272277)) (node (lf 8523735103) (lf 7231817308207136849932) (lf 8523735103) (lf 8523735103))) (node (node (lf 86322065875085) (lf 12214403126) (lf 7231979461982978293816) (lf 86322065875085)) (node (lf 5033746499) (lf 1117009263874179136) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 99517413499013) (lf 128657893703776) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 1008918475173527628) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 1130531062570352702) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293515) (lf 6789140494130157486106) (lf 3293515) (lf 3293515)))) (node (node (node (lf 145140366835721) (lf 1035945568885194763) (lf 8560081973902582349860) (lf 145140366835721)) (node (lf 16174686381) (lf 8265096207105371308084) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 1103483072902791176) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 7010591485112017682440) (lf 2056371) (lf 2056371))) (node (node (lf 152837887868946) (lf 8486457122796149047324) (lf 8781623047872106397734) (lf 152837887868946)) (node (lf 136351858475188) (lf 1008908577555349562) (lf 136351858475188) (lf 136351858475188)) (node (lf 120410684874907) (lf 1103469879971020826) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 8191093036038052151308) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 136351925076026) (lf 8781541992974418231352) (lf 2214846491)) (node (lf 55531042021443) (lf 123153758814272) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 1130500274902138922) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 6789149498030877360148) (lf 3244331) (lf 3244331))) (node (node (lf 1324114369164140578) (lf 16644030584) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129207314784459) (lf 9150611997831264501844) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 1103500669249847366) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408215) (lf 7969849208440028119066) (lf 3408215) (lf 3408215)))) (node (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 8191237164420267802660) (lf 112711552966797)) (node (lf 6863008549520194945170) (lf 1116991672091082804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 1130534357481406472) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605141652) (lf 9150638988642703196188) (lf 7453376411968333201450) (lf 118759605141652)) (node (lf 9224218816401005428890) (lf 8486484160886587736122) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7305739392490930634764) (lf 3178765) (lf 3178765))) (node (node (lf 10625612834976808796176) (lf 14362001480) (lf 8781541996272953114686) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 963886874261880904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041038983332) (lf 1130511270421233712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 8191183112428646236180) (lf 3359031) (lf 3359031))) (node (node (lf 129204227498147) (lf 1026915279751872556) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 1026938371241181270) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 1103509466550960216) (lf 16175177901) (lf 16175177901)) (node (lf 3342687) (lf 7231871362397781671968) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 7010528447911373914144) (lf 155653)) (node (lf 1417261) (lf 1026915279751938092) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 8412724223781565628506) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 1103512765488545886) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707908) (lf 8412490002516081475612) (lf 8781541981979301953572) (lf 918828892453707908)) (node (lf 1387139475112869908) (lf 8043618185729653817398) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 999917878962176198) (lf 1103469879031496716) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16577650871) (lf 8560181037701221892104) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437539397651) (lf 98967589650476) (lf 8191327239711350259754) (lf 32437539397651)) (node (lf 12685058221) (lf 1008908579568877626) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1130507970812559392) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 7231979437793722482700) (lf 3162383) (lf 3162383))) (node (node (lf 15033704604) (lf 16107044936) (lf 8560262132181328658494) (lf 15033704604)) (node (lf 1630279) (lf 116556688949320) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 7453340371076686266388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106663500726404) (lf 3482023) (lf 7453340377673756033056) (lf 106663500726404)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962572) (lf 1035951068054077536) (lf 16107962572) (lf 16107962572)) (node (lf 16040943847) (lf 7453178234893030866952) (lf 16040943847) (lf 16040943847))) (node (node (lf 679955) (lf 837755297430192156) (lf 7010591501604692099110) (lf 679955)) (node (lf 3825655847) (lf 1116992771199598646) (lf 3825655847) (lf 3825655847)) (node (lf 12691792317210438565960) (lf 1103500665357533196) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 112162266251316) (lf 7453367408067613327408) (lf 1286173)) (node (lf 12819316918) (lf 8456306752) (lf 12819316918) (lf 12819316918)) (node (lf 1843297) (lf 1103483074781839396) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8560199054298754662412) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 125358687682646) (lf 8560262138778398425162) (lf 1351717)) (node (lf 14362927298) (lf 125352782102600) (lf 14362927298) (lf 14362927298)) (node (lf 9076870068535266394310) (lf 1103509464403476536) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 8191327227616722354196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 1032203) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 1564839) (lf 1008905279020466228) (lf 1564839) (lf 1564839)) (node (lf 8043744303020015894674) (lf 1103463281693196296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 7010510420318724866056) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 918820090991411228) (lf 8191237165519779430438) (lf 117108525670547)) (node (lf 1515577) (lf 1026920779055136822) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040481) (lf 6789122472035066576908) (lf 1040481) (lf 1040481))) (node (node (lf 103914654638229) (lf 126456051843126) (lf 8560145035292481929272) (lf 103914654638229)) (node (lf 15235326147) (lf 1117010363385823296) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1130511269750145062) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 7305631310497920057364) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682631049378) (lf 136354743648356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 1117004866230616140) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 1130514570298343492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490125) (lf 7969741122048971030554) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 94568469331996) (lf 8560118002699601379364) (lf 614411)) (node (lf 3557187619) (lf 8265123228703135580212) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834291348) (lf 1103490769484300296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040053) (lf 8191183105831576469512) (lf 2040053) (lf 2040053))) (node (node (lf 12416458901) (lf 963856090620674076) (lf 8560081977201117233194) (lf 12416458901)) (node (lf 1414164371814629402) (lf 1116994970222854202) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1130504671874973722) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 7969741114352389636108) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 14362001472) (lf 8560289150480558047288) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1080990361923141696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727093284) (lf 1130512369530224682) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178801) (lf 8781397857995132813332) (lf 3178801) (lf 3178801))) (node (node (lf 1400875) (lf 819749694476828716) (lf 1400875) (lf 1400875)) (node (lf 1053962173263995074) (lf 9150666041026793046100) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9224444023324234498250) (lf 1130531063107223622) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342681) (lf 8191264180520473935898) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 8560054950105794822176) (lf 286731)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1026940570264436826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 5903588682303826657288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647199) (lf 9150359765465805717532) (lf 8560262117887677497380) (lf 647199)) (node (lf 101716973740197) (lf 8633913996089433210934) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 1130494775330652172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456473) (lf 8191327221019652587528) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 7305739412282139934768) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8855491099955487916090) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1103492970118201376) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 8560145011103226118156) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 125358016593996) (lf 8781695118660283990078) (lf 2886000675)) (node (lf 56630151028807) (lf 1080981565829988424) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 1103509463866605616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522875) (lf 7305793440084505690132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3473779) (lf 7453376406470775062560) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1116987274044571692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1117015861346893920) (lf 6107603027) (lf 6107603027)) (node (lf 7584210993) (lf 6789122469836043321352) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 8855274910680699322396) (lf 7969822193439333613606) (lf 12013756563)) (node (lf 7986405415) (lf 8265060179407863906358) (lf 7986405415) (lf 7986405415)) (node (lf 123709622509781) (lf 1130534357749841932) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007261) (lf 8191020978444014092300) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 123157382692916) (lf 8191246178216592326704) (lf 18143888187405)) (node (lf 4362592305) (lf 1053954470104891456) (lf 4362592305) (lf 4362592305)) (node (lf 15101321433) (lf 1130512369127571492) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 8781695091172493295628) (lf 3277083) (lf 3277083))) (node (node (lf 55528894275589) (lf 14362329174) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 128651317035080) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1130512370872401982) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 6051252716781923729434) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 1053941275965161483) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 1450033) (lf 1116991671687970868) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1103469878763061256) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 8781397851398063046664) (lf 2007219) (lf 2007219))) (node (node (lf 12147925125) (lf 1080949679992668188) (lf 8781541983078813581350) (lf 12147925125)) (node (lf 66524816023605) (lf 1080963974583681078) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 1103500665894404116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 991297) (lf 7453205258689818394636) (lf 991297) (lf 991297))) (node (node (lf 121506572181645) (lf 12482773050) (lf 8191237175415384080440) (lf 121506572181645)) (node (lf 14161633475) (lf 1117012562409111616) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1103500667102363686) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 7010501419716539875348) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682631049348) (lf 136354877866086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 9150548947436481200212) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905372803301) (lf 1130525565414785092) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375445) (lf 7453277323980437848090) (lf 3375445) (lf 3375445)))) (node (node (node (lf 80999653353768227677749252) (lf 10469507100) (lf 7453340379872779288612) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 6376071255) (lf 1103500665089097736) (lf 6376071255) (lf 6376071255)) (node (lf 2023543) (lf 7305766411889671651336) (lf 2023543) (lf 2023543))) (node (node (lf 14564139157) (lf 8855446047466539712540) (lf 7305766430581369323562) (lf 14564139157)) (node (lf 105016045559963) (lf 1080966172667084858) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1130512368456482842) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 15435874368) (lf 7969876249829001691198) (lf 6375858207)) (node (lf 117111747289283) (lf 1117021358502264896) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132933) (lf 1130522265135022122) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 8191120062033862934548) (lf 3309873) (lf 3309873))) (node (node (lf 10994736881380184383498) (lf 8043618180232095678508) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 182524098199620) (lf 9150566962934502342742) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224444022773874507946) (lf 1130522267282505802) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3490139) (lf 6789140497428692369440) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 7231952427191074488352) (lf 548899)) (node (lf 103915460059301) (lf 954857687458938924) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 8855491117547673960538) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 8781280757807751200776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 8264952078723155656732) (lf 7305676356389798494246) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 954863182198341686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 1130500272888872972) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 5682263784414951669772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120407060603027) (lf 126455380754476) (lf 8781478938181588418608) (lf 120407060603027)) (node (lf 69823350956063) (lf 112155286896704) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424395685918) (lf 1130525562998865952) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 7969876222341210996748) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 119860995244116) (lf 8781541999571487998020) (lf 11476967587)) (node (lf 56630687883331) (lf 1117012562409111624) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 1130507972423172152) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309887) (lf 7453376399873705295892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 8781541979780278698016) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 8264961099116549947444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 1080990362862747750) (lf 14698586323) (lf 14698586323)) (node (lf 16175177961) (lf 7010501413119470108680) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801187861) (lf 954848888547180572) (lf 7231979452087373643814) (lf 46732801187861)) (node (lf 105015777091751) (lf 963870384271835190) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 1103472078591655956) (lf 15101272279) (lf 15101272279)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397525) (lf 12080627764) (lf 8781560002974881234992) (lf 88521223397525)) (node (lf 1597507) (lf 1026937269984591936) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1103509463061299236) (lf 15101304993) (lf 15101304993)) (node (lf 3473693) (lf 7010456383720266088468) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499043) (lf 14630764634) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 954875279644983372) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 1130522266477199422) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 7305631313796454940698) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188989885118226436) (lf 131948912050187) (lf 7969759141945038684196) (lf 1188989885118226436)) (node (lf 1369155862660481040) (lf 1116991671688036404) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531272257522401300) (lf 1130496974085505032) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 7453277314084833198088) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 8781559997477323096102) (lf 117108525670533)) (node (lf 136901614297269) (lf 954865381221597242) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 1130531059751780372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 7969885253729721565240) (lf 8117414157133615939724)) (node (lf 42336097181763) (lf 1053965465221333056) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442787) (lf 1103509463195516966) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 7969732111551181389844) (lf 3326247) (lf 3326247))) (node (node (lf 161635054706722) (lf 15704506474) (lf 161635054706722) (lf 161635054706722)) (node (lf 99740291233317385788735498) (lf 8855446078252865290324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880548) (lf 1130534361507938372) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490133) (lf 8560117997202043240474) (lf 3490133) (lf 3490133)))) (node (node (node (lf 81000834017453136196747268) (lf 128653330300956) (lf 7305793448880598712356) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103509461182251016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 8560145008904202862600) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139145) (lf 1026906485403975708) (lf 8560145027595900534826) (lf 14564139145)) (node (lf 9224227824150620029098) (lf 8265096210403906191418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 1130531060154433562) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 7453277316283856453644) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732817) (lf 1032256) (lf 7969885257028256448574) (lf 35736342732817)) (node (lf 117111747289221) (lf 136347898544192) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229092) (lf 1103483075587145776) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 7010591491709087449108) (lf 3473717) (lf 3473717))) (node (node (lf 12550774955) (lf 918828887084367916) (lf 12550774955) (lf 12550774955)) (node (lf 14832738507) (lf 8855446079352376918102) (lf 14832738507) (lf 14832738507)) (node (lf 15906726061) (lf 1130531063375659082) (lf 15906726061) (lf 15906726061)) (node (lf 3244383) (lf 8191093047033168429088) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 8191183119025716002848) (lf 1597573)) (node (lf 103915728511141) (lf 9150593961442522431532) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079629) (lf 8486529217773582450784) (lf 16175079629) (lf 16175079629)) (node (lf 13503584176538450182222) (lf 7305577260705321746440) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 7896026204447548293148) (lf 7231916401692590342182) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1026920777310011446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1103490769752735756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121530463204868280) (lf 6272559594774731063308) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119857237680274) (lf 11543756844) (lf 7969849220534656024624) (lf 119857237680274)) (node (lf 11732696719620923932702) (lf 123151745351744) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 123160269373654) (lf 1130494776941264932) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211543) (lf 8191246158425383026700) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 136353669906516) (lf 8560262136579375169606) (lf 15235080355)) (node (lf 12027736550504451858498) (lf 1117015860944044104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 127008828350631) (lf 1130514569493037112) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 7969903248337021779988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8560289137286418513952) (lf 9463472261)) (node (lf 1958065) (lf 98960878862388) (lf 1958065) (lf 1958065)) (node (lf 14430134467) (lf 1117021358905032810) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8560027915313891016712) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 1053928081825726492) (lf 8560145025396877279270) (lf 10537312403)) (node (lf 1107989974287311026) (lf 981884782781349942) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885013) (lf 1103478675661520916) (lf 16711885013) (lf 16711885013)) (node (lf 8523604031) (lf 7305604284502109274124) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914386186389) (lf 116560447045686) (lf 7305766438277950718008) (lf 103914386186389)) (node (lf 97322144410151951708749891) (lf 116556688949312) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913040483) (lf 1103483074916057126) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 6051252713483388846100) (lf 3211553) (lf 3211553))) (node (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 8634103159368411021388) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 1130534361105285182) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342667) (lf 7453223280784909303834) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122436) (lf 1026943867054456843) (lf 7010591500505180471332) (lf 1122436)) (node (lf 16107577516) (lf 8412670159695316156468) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834406084) (lf 1130504670667014152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 7231952413996934955016) (lf 1859795) (lf 1859795))) (node (node (lf 152837888065554) (lf 9150539909450900865052) (lf 8560289140584953397286) (lf 152837888065554)) (node (lf 1531963) (lf 1026922976333267002) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1130491477735243802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907))) (node (node (lf 270367) (lf 12483280954) (lf 7969903268128231079992) (lf 270367)) (node (lf 46734412161093) (lf 1053967664244621376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339076) (lf 1103483075184492586) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260715) (lf 7010510426915794632724) (lf 3260715) (lf 3260715))) (node (node (lf 12282290339) (lf 810742495222071340) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 1026937271729553492) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 1130522267014070342) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490135) (lf 8191210137324945391642) (lf 3490135) (lf 3490135)))) (node (node (node (lf 94568470126724) (lf 774704902110019612) (lf 7453376408669798318116) (lf 94568470126724)) (node (lf 1482805) (lf 837769590544482358) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1103463281961631756) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 7969876220142187741192) (lf 16712130775) (lf 16712130775))) (node (node (lf 118759605043336) (lf 1053928083168247836) (lf 7969903260431649685546) (lf 118759605043336)) (node (lf 9224227823600260169882) (lf 8634058113476532584506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 1130496975696117792) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 7453313345080875483148) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884652048) (lf 15033172040) (lf 7969903271426765963326) (lf 10625756950164884652048)) (node (lf 1026932878448541828) (lf 1008922871206674504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1103490772168654896) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 8560117993903508357140) (lf 3408183) (lf 3408183))) (node (node (lf 129205167038635) (lf 1053936877918748716) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 8634112172065223917654) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1103512765085892696) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 7305658338692754096160) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7453250305681208459296) (lf 286725)) (node (lf 26941055131685) (lf 1116987273641525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 8855446081551400173658) (lf 14832738445) (lf 14832738445)) (node (lf 62129856929895) (lf 1130534363252768862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139275) (lf 8486276978811053899804) (lf 7969903257133114802212) (lf 139275)) (node (lf 1387137825643986964) (lf 8264979114614571089974) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101266) (lf 1130491476795719692) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2039929) (lf 7969903241739952013320) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 100067101294636) (lf 8560262121186212380714) (lf 50031738724379)) (node (lf 12685058205) (lf 1026922978078392378) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 1103489671583268896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 7305766414088694906892) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 16643981384) (lf 8781623061066245931070) (lf 1335331)) (node (lf 43435608825923) (lf 981902372551442504) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029808136231) (lf 1130522265537675312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 7969849205141493235732) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3359091) (lf 7969849211738563002400) (lf 1089541)) (node (lf 103915460010125) (lf 9150620983040286703660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1966304) (lf 9150639026026098540640) (lf 1966304) (lf 1966304)) (node (lf 131957436268774) (lf 7969687068957837836296) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10403094675) (lf 7527109337371195686940) (lf 7231952430489609371686) (lf 10403094675)) (node (lf 34638307680295) (lf 100064014368822) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900407449987498068) (lf 1103503963892465676) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056413) (lf 7305577262904345001996) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236565) (lf 116560312827956) (lf 7969876242132420296752) (lf 18143888236565)) (node (lf 35738356228145) (lf 954875276826345536) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690018337) (lf 1130507971080994852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 8191327223218675843084) (lf 3162395) (lf 3162395))) (node (node (lf 29140078338083) (lf 126458199326806) (lf 8781623067663315697738) (lf 29140078338083)) (node (lf 15436669122) (lf 1053968763756265544) (lf 15436669122) (lf 15436669122)) (node (lf 9076870068535266394278) (lf 1103512762938409016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 8560289130689348747284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 837768490630152203) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 1958055) (lf 1026919677798383668) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 7305658325498614562824) (lf 2056437) (lf 2056437))) (node (node (lf 10537312389) (lf 954848888547246108) (lf 7453376409769309945894) (lf 10537312389)) (node (lf 35737953558581) (lf 1035927978309894198) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 1103489670777962516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040449) (lf 7010483400919983849484) (lf 1040449) (lf 1040449))) (node (node (lf 103914654638221) (lf 128655075131446) (lf 8781505964177399201848) (lf 103914654638221)) (node (lf 13624729795) (lf 117656200593472) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 1130512369261789222) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 7453205263087864905748) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284114751620) (lf 15301853284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 8265105231896812109908) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404901) (lf 1103500669115629636) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539277) (lf 7453250302382673575962) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 8781478931584518651940) (lf 1155085)) (node (lf 3959873587) (lf 9150566944242804670516) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 8560117987306438590472) (lf 2007269) (lf 2007269))) (node (node (lf 14563942549) (lf 9150566931048665137180) (lf 7453313361573549899818) (lf 14563942549)) (node (lf 1414164371814563866) (lf 102263037624378) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 1130507970409906202) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 14630469696) (lf 8781695115361749106744) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1117019159478976576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 1103492970789290026) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211569) (lf 7010528441314304147476) (lf 3211569) (lf 3211569))) (node (node (lf 58827831877675) (lf 819749698637578284) (lf 58827831877675) (lf 58827831877675)) (node (lf 128657491845314) (lf 1080980467258097748) (lf 128657491845314) (lf 128657491845314)) (node (lf 9224444023324234498218) (lf 1103512763877933126) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359067) (lf 8191327230915257237530) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 7305703374689027883040) (lf 548875)) (node (lf 1351104630041640972) (lf 8486421102795223040044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 8634112174264247173210) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 6789032397843495747592) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1216014782356914186) (lf 774704906270769180) (lf 8781623046772594769956) (lf 1216014782356914186)) (node (lf 103915996995733) (lf 9150422830154240180278) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1103475376589717516) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 8560262102494514708488) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 117659287601196) (lf 7453313364872084783152) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1053944575842664506) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418591) (lf 1130514567882424352) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326223) (lf 8781505939988143390732) (lf 3326223) (lf 3326223))) (node (node (lf 6644097059) (lf 136353133035596) (lf 7453376426261984362564) (lf 6644097059)) (node (lf 56630687899719) (lf 1117010363385823304) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 1130531061630828592) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211583) (lf 7453367392674450538516) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 7969885240535582031904) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 819754092523339828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 1053967665586847844) (lf 5704933443) (lf 5704933443)) (node (lf 16175194349) (lf 7453205256490795139080) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 837755301054070812) (lf 8191183122324250886182) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 918834387998048310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043093) (lf 1130488178797658132) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007229) (lf 8559955859918876213260) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 125356405981236) (lf 7969903263730184568880) (lf 1279039888305635348)) (node (lf 4362592289) (lf 1117004865827602496) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 1103492970386636836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 6051225691885624573972) (lf 3293467) (lf 3293467))) (node (node (lf 10773132750418740527108) (lf 123159932829786) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 131949851967560) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 1103492972131467326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 6789122479731647971354) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 1008908577555300363) (lf 6789167521225479897124) (lf 13221798021)) (node (lf 62126769446957) (lf 98964502741044) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 1130491476527284232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056439) (lf 7453250292487068925960) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 1116978477548503068) (lf 7969903258232626429990) (lf 14295408773)) (node (lf 1405158271937331252) (lf 1116992771602710582) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 122610379350219) (lf 1103503964429336596) (lf 122610379350219) (lf 122610379350219)) (node (lf 925793) (lf 7969714092754625363980) (lf 925793) (lf 925793))) (node (node (lf 6936696433977169445004) (lf 12482838586) (lf 8560172056890246201400) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 119855223881792) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1130522264866586662) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 7231862348601457147924) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 15436071014) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 981901275455766612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 1103509465208782916) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391829) (lf 7969786158045244817434) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000833945388945089052676) (lf 10469572636) (lf 7969849213937586257956) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 5973401671) (lf 1130522262853320712) (lf 5973401671) (lf 5973401671)) (node (lf 8523800679) (lf 7453340364479616499720) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458889) (lf 9150593952646429409308) (lf 7453340383171314171946) (lf 12416458889)) (node (lf 103916399648939) (lf 1116994970222919738) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 1103492969715548186) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 15704342592) (lf 8560172060188781084734) (lf 1318945)) (node (lf 125907840311491) (lf 128651317035072) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 1130525563669954602) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375413) (lf 7010555462912068419604) (lf 3375413) (lf 3375413))) (node (node (lf 90068884532266470469812234) (lf 8633913990591875072044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495237412451287052) (lf 981902374967394390) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177963) (lf 1103503968053215306) (lf 16175177963) (lf 16175177963)) (node (lf 3539291) (lf 7305649331493499338784) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506539) (lf 7305739403486046912544) (lf 9518817198302440800260)) (node (lf 95119232770189) (lf 8412679162496524402732) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1053962168028708954) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143666995278) (lf 6124985639985762959368) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2214731785) (lf 810733703289798684) (lf 7453250308979743342630) (lf 2214731785)) (node (lf 9002857885867424759956) (lf 963870381587300406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1103483073171226636) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933496) (lf 5903624713299868942348) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073885339) (lf 128654404042796) (lf 7231979457584931782704) (lf 120409073885339)) (node (lf 34638576148511) (lf 116553870278720) (lf 34638576148511) (lf 34638576148511)) (node (lf 105785658223678075989245982) (lf 1103509462792863776) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293461) (lf 8191237151226128269324) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 123159530176596) (lf 8560262135479863541828) (lf 12013838499)) (node (lf 56630687948871) (lf 119855223881800) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1103489673193881656) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7969903254934091546656) (lf 2483200005)) (node (lf 1450155) (lf 819754096684089396) (lf 1450155) (lf 1450155)) (node (lf 14295916739) (lf 1117019159881777254) (lf 14295916739) (lf 14295916739)) (node (lf 16175177905) (lf 7453223270889304653832) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182836931262867980292) (lf 981870486714056732) (lf 7305766428382346068006) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 8265123229802647207990) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 1130494775867523092) (lf 16711885015) (lf 16711885015)) (node (lf 1126034063100707004) (lf 6789095450437302304780) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 88521223397517) (lf 102266795671606) (lf 8191327243009885143088) (lf 88521223397517)) (node (lf 4765294659) (lf 1053958868151468096) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1130534359360454692) (lf 15101272225) (lf 15101272225)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 8412724216084984234060) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 1130525565012131902) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195211) (lf 7453205266386399789082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989885118226436) (lf 8456241163) (lf 8560054952304818077732) (lf 1188989885118226436)) (node (lf 11216124835161333661712) (lf 7822338320538517733428) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 117112149942421) (lf 1103478674856214536) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957683957892) (lf 7896161312436369653788) (lf 8191327237512327004198) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 963872580610555962) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1103512760522489876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8191246182614638837816) (lf 8117414155484147122316)) (node (lf 55530236715075) (lf 1080987063388209216) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 1130534359494672422) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162411) (lf 8191093040436098662420) (lf 3162411) (lf 3162411))) (node (node (lf 1324114369164140578) (lf 136355548954736) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410282221763) (lf 9150593983432754987092) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 1103492972668338246) (lf 1925227) (lf 1925227)) (node (lf 3539285) (lf 7231979445490303877146) (lf 3539285) (lf 3539285)))) (node (node (node (lf 95118293049477) (lf 136349911810076) (lf 7453367401470543560740) (lf 95118293049477)) (node (lf 12550824099) (lf 1053941277307781172) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130531058946473992) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 8781505937789120135176) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808386184) (lf 8634112140179386712092) (lf 7453367404769078444074) (lf 101165808386184)) (node (lf 9224227824150620029082) (lf 954865384040333370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 1130534358689366042) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 13690830920) (lf 8191246185913173721150) (lf 53328528777233)) (node (lf 125907840311429) (lf 1008918473160097864) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 1130507971886301232) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506485) (lf 7453313349478921994260) (lf 3506485) (lf 3506485))) (node (node (lf 15772000427) (lf 954857684640202796) (lf 15772000427) (lf 15772000427)) (node (lf 15906480331) (lf 9150593984532266614870) (lf 15906480331) (lf 15906480331)) (node (lf 16175177957) (lf 1130534361910591562) (lf 16175177957) (lf 16175177957)) (node (lf 3277151) (lf 8560027928508030550048) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 8560118000500578123808) (lf 1335443)) (node (lf 97318390243469) (lf 1008900882987483180) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962572) (lf 8634103170363527299168) (lf 16107962572) (lf 16107962572)) (node (lf 132507192090855) (lf 7453151213295266594824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 172051) (lf 8633895967397272535068) (lf 7305703377987562766374) (lf 172051)) (node (lf 1499191) (lf 1035927976698970166) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427))) (node (node (lf 119859250954395) (lf 100067638165556) (lf 8191210149419573297200) (lf 119859250954395)) (node (lf 11732696719620923899934) (lf 125351037042752) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15034212570) (lf 1103475378200330276) (lf 15034212570) (lf 15034212570)) (node (lf 3227927) (lf 8560181039900245147660) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 14228111444) (lf 8560289158177139441734) (lf 12013887651)) (node (lf 12027736550504854519879) (lf 123153758814280) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135805726941383) (lf 1103500668310323256) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 8191264177221939052564) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 810733698323546123) (lf 8781650066171335786528) (lf 10000343173)) (node (lf 1400999) (lf 918833285130879028) (lf 1400999) (lf 1400999)) (node (lf 14430134419) (lf 1117024657439916144) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8781388844198808289288) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1080949679992602652) (lf 7305793449980110340134) (lf 12147925139)) (node (lf 1107986675685277862) (lf 8486511180285328752694) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711950553) (lf 1103483073708097556) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 7453178237092054122508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230805) (lf 117659958689846) (lf 7453340390867895566392) (lf 121506572230805)) (node (lf 13356277955) (lf 1008923970718318656) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1130504672680280102) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 6272613642368306118676) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565637) (lf 15033417824) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 9150611993433217990732) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 1103490773510832196) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375437) (lf 7969732114849716273178) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 1053965465221333003) (lf 7305739405685070168100) (lf 106507)) (node (lf 1466419) (lf 8634031088580233429044) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1130507969201946632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 7305739390291907379208) (lf 1859763) (lf 1859763))) (node (node (lf 152837888065566) (lf 954848891365916700) (lf 8781650069469870669862) (lf 152837888065566)) (node (lf 34638576050203) (lf 1035930175722225722) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 1130494776270176282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 6789149493632830849036) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 589888) (lf 8560199078488010473528) (lf 4228128799)) (node (lf 55530505183301) (lf 1080989262411497536) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339044) (lf 1130504672948715562) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309867) (lf 7453232284685629177876) (lf 3309867) (lf 3309867))) (node (node (lf 15503515811) (lf 7822230229749414133804) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 1035944470984310868) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630361895557480490) (lf 1103503967784779846) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3178841) (lf 8560145018799807512602) (lf 3178841) (lf 3178841)))) (node (node (node (lf 112160656171140) (lf 774704902646890524) (lf 7969885242734605287460) (lf 112160656171140)) (node (lf 29140480991253) (lf 837769591081353270) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631495) (lf 1130484879725854732) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 8560172030501967134728) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605141640) (lf 9150666010240467468316) (lf 8191264189316566958122) (lf 118759605141640)) (node (lf 12685107381) (lf 981886981804605498) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 1103478676466827296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7969822179145682452492) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 15301640264) (lf 8560199081786545356862) (lf 87046201075363972919820304)) (node (lf 1026937276495052932) (lf 1026937269984591944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273482279) (lf 1130512369932877872) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522871) (lf 8781478922788425629716) (lf 3522871) (lf 3522871))) (node (node (lf 12550758563) (lf 1116987273641459756) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1035945570495938646) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 1130534362850115672) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 7453232291282698944544) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 7969759139746015428640) (lf 548869)) (node (lf 26941055131661) (lf 94566456295468) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 9150593986731289870426) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574827) (lf 1103512766159634536) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 8633850931400998748188) (lf 8191264186018032074788) (lf 253969)) (node (lf 1387139475112755220) (lf 8412553067204515938358) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108004270019068102) (lf 1103472078054785036) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121032793) (lf 8191264170624869285896) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738740763) (lf 11543248940) (lf 7010591507102250238000) (lf 50031738740763)) (node (lf 12684992669) (lf 8634112156672061128762) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 1103490771094913056) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 7453340366678639755276) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1032264) (lf 8560289153779092930622) (lf 2617548835)) (node (lf 56629748359235) (lf 1008923970718318664) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 1103503966308384816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 8560145015501272629268) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3391859) (lf 8560145022098342395936) (lf 872488965)) (node (lf 130303739076749) (lf 1035922480751755308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1053965466563592288) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6051252706886319079432) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 7305739406784581795878) (lf 12013707411)) (node (lf 3691405351) (lf 1008906378532159542) (lf 3691405351) (lf 3691405351)) (node (lf 12691900403601495457864) (lf 1130525561656688652) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056381) (lf 7453151215494289850380) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236557) (lf 117659824472116) (lf 7453376415266868084784) (lf 18143888236557)) (node (lf 35738356228129) (lf 1008918473160097856) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338081) (lf 1103489671851704356) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 8560289126291302236172) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275619) (lf 131955757547606) (lf 8781650096957661364312) (lf 55528894275619)) (node (lf 15436792007) (lf 126452293746760) (lf 15436792007) (lf 15436792007)) (node (lf 8781695141208057757862) (lf 1130534360702631992) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227975) (lf 8781650059574266019860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 98960341893131) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 1958079) (lf 1053941275965259828) (lf 1958079) (lf 1958079)) (node (lf 48933972369429) (lf 1103466580228128776) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 7453232278088559411208) (lf 2007267) (lf 2007267))) (node (node (lf 12147990677) (lf 981870486714122268) (lf 8191246172719034187814) (lf 12147990677)) (node (lf 66524279136309) (lf 9150639002936354357302) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275482) (lf 1103492969312894996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 991345) (lf 7231844329804901122060) (lf 991345) (lf 991345))) (node (node (lf 121506840682637) (lf 136351656640566) (lf 7305793459875714990136) (lf 121506840682637)) (node (lf 14161600707) (lf 1008926169741606976) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (node (lf 3309861) (lf 7969714097152671875092) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682161262724) (lf 128658296356966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 8634040113371674230868) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 1130522266879852612) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440975) (lf 7969759136447480545306) (lf 3440975) (lf 3440975)))) (node (node (node (lf 24740152582149) (lf 100066027552796) (lf 7231979450987862016036) (lf 24740152582149)) (node (lf 12282405043) (lf 8412724202890844700724) (lf 12282405043) (lf 12282405043)) (node (lf 5973401683) (lf 1103492968507588616) (lf 5973401683) (lf 5973401683)) (node (lf 2007253) (lf 8781478916191355863048) (lf 2007253) (lf 2007253))) (node (node (lf 12416360585) (lf 981870489130188828) (lf 8560118005998136262698) (lf 12416360585)) (node (lf 1414162721943142426) (lf 954865381221662778) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1103489671180615706) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 8781397853597086302220) (lf 3326211) (lf 3326211))) (node (node (lf 516127) (lf 15033172032) (lf 7305793463174249873470) (lf 516127)) (node (lf 97926681115941660810297348) (lf 126452293746752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 1130514568553513002) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244337) (lf 7453250299084138692628) (lf 3244337) (lf 3244337))) (node (node (lf 10994520700901422022666) (lf 837764092986343468) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679437) (lf 1117009264277127252) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130534361642156102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 8781623041275036631066) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7453277327278972731424) (lf 286739)) (node (lf 97318390292645) (lf 918828890439909420) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8855473103149164445786) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 7453115184498247565320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 810733699129049116) (lf 8560289139485441769508) (lf 1140957193)) (node (lf 99517816152213) (lf 837769594705231926) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1130496974353940492) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 8560289124092278980616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897477251082) (lf 123156845821996) (lf 7969822198936891752496) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 1080966173606936634) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 1103500666699710496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))) (node (node (lf 6644129827) (lf 13691240524) (lf 7969885260326791331908) (lf 6644129827)) (node (lf 47834057990211) (lf 117656200593480) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777095) (lf 1130534360165761072) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 7969876226739257507860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 8191246169420499304480) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 7822239241346715402292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1080989263351119972) (lf 6107619411) (lf 6107619411)) (node (lf 16175194345) (lf 7969714090555602108424) (lf 16175194345) (lf 16175194345))) (node (node (lf 945853788618653843) (lf 85766739329052) (lf 8560118003799113007142) (lf 945853788618653843)) (node (lf 105015777091763) (lf 954863185017077814) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 1103469879568367636) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 8781316788803793485836) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635340) (lf 126455917625396) (lf 8191264192615101841456) (lf 1279039888305635340)) (node (lf 35737953509409) (lf 112158642372672) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321377) (lf 1103500666968145956) (lf 15101321377) (lf 15101321377)) (node (lf 3375389) (lf 6272586620770541846548) (lf 3375389) (lf 3375389))) (node (node (lf 10773348923200854310916) (lf 126458467762266) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 136347898544200) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1130514569895690302) (lf 1908841) (lf 1908841)) (node (lf 3408201) (lf 7010483408616565243930) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 1053944574500093963) (lf 7305676355290286866468) (lf 1122313)) (node (lf 62125695672337) (lf 954862082686779444) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522515988) (lf 1103472077786349576) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 7969759126551875895304) (lf 2023651) (lf 2023651))) (node (node (lf 14295670933) (lf 85770363273244) (lf 8191264187117543702566) (lf 14295670933)) (node (lf 1405189058732695606) (lf 102259413745722) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 122610379350171) (lf 1130525562193559572) (lf 122610379350171) (lf 122610379350171)) (node (lf 925761) (lf 6789140486433576091660) (lf 925761) (lf 925761))) (node (node (lf 8117288054694580748428) (lf 117660227125306) (lf 8781532985775163473976) (lf 8117288054694580748428)) (node (lf 8338874188302428700867) (lf 1026943867054456896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1103503965637296166) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 7305649324896429572116) (lf 3260711) (lf 3260711))) (node (node (lf 56628540137507) (lf 131957099724906) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 1130531062973005892) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 7453313352777456877594) (lf 3424597) (lf 3424597)))) (node (node (node (lf 81000834017446539126980612) (lf 123155772080156) (lf 8191210142822503530532) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1008905281033994292) (lf 12550856883) (lf 12550856883)) (node (lf 6376054867) (lf 1103503963624030216) (lf 6376054867) (lf 6376054867)) (node (lf 8523800663) (lf 7969849198544423469064) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942537) (lf 1008892086894460956) (lf 7969849217236121141290) (lf 14563942537)) (node (lf 103916399648923) (lf 102263037689914) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 1130514567479771162) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8191120057635816423436) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749213) (lf 16107044928) (lf 8781532989073698357310) (lf 35736342749213)) (node (lf 125908377182403) (lf 1117024657037197376) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 1130531061228175402) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 7453277320681902964756) (lf 3391797) (lf 3391797))) (node (node (lf 10994736881380117200906) (lf 837764097147093036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 182524098150412) (lf 8412724221582542372950) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906726117) (lf 1130525565817438282) (lf 15906726117) (lf 15906726117)) (node (lf 3162463) (lf 7453223284083444187168) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 7453313356075991760928) (lf 1204357)) (node (lf 103915460059277) (lf 963864886713696300) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1080983765792981082) (lf 7449862223) (lf 7449862223)) (node (lf 13503584177088541573198) (lf 6789068426640514777096) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3288473609) (lf 6863008536317934354460) (lf 8191120071929467584550) (lf 3288473609)) (node (lf 9002839869819446395028) (lf 981884780365217846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1130507969470382092) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 6051198665889813790732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 131952938975276) (lf 7305766433879904206896) (lf 120409073868947)) (node (lf 69823216705591) (lf 117653516124224) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 1103512761327796256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326229) (lf 7453376395475658784780) (lf 3326229) (lf 3326229))) (node (node (lf 15235063971) (lf 125358553464916) (lf 8191264204709729747014) (lf 15235063971)) (node (lf 12027664488512367419458) (lf 1026943867054456904) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608413863) (lf 1103490772705525816) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 8781559994178788212768) (lf 4630683653)) (node (lf 1450151) (lf 837768491032854580) (lf 1450151) (lf 1450151)) (node (lf 14295916691) (lf 9150666053121420951658) (lf 14295916691) (lf 14295916691)) (node (lf 16175145137) (lf 7969732104954111623176) (lf 16175145137) (lf 16175145137))) (node (node (lf 10182981046450943836164) (lf 1008892084880932892) (lf 7453340380972290916390) (lf 10182981046450943836164)) (node (lf 855785096552530086) (lf 8634058111277509328950) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136904298930389) (lf 1103475377126588436) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523735135) (lf 7010456379322219577356) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914654638235) (lf 12214337590) (lf 8560262124484747264048) (lf 103914654638235)) (node (lf 5033730115) (lf 1080980466318344256) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 1130496976098770982) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 7453178241490100633620) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 8634085144969901506636) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 1103509464806129726) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244363) (lf 7969714100451206758426) (lf 3244363) (lf 3244363)))) (node (node (node (lf 145140366778372) (lf 1053958868151468043) (lf 7969786163542802956324) (lf 145140366778372)) (node (lf 1369155863667154960) (lf 918833288486420532) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 119311307415701) (lf 1130500272620437512) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403))) (node (node (lf 152835740385298) (lf 8412670146501176623132) (lf 8560262118987189125158) (lf 152835740385298)) (node (lf 16711622837) (lf 981886979388473402) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615890572) (lf 128655343566906) (lf 8560181064089500958776) (lf 8117414157133615890572)) (node (lf 46734412128323) (lf 1117015860944044096) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 1103478677137915946) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 8560027921910960783380) (lf 3195179) (lf 3195179))) (node (node (lf 161635054829607) (lf 16107159664) (lf 161635054829607) (lf 161635054829607)) (node (lf 129206375243971) (lf 1008922873220038740) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 1130514570432561222) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359063) (lf 7453340374375221149722) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112710479093893) (lf 10470015004) (lf 7969876235535350530084) (lf 112710479093893)) (node (lf 12550824083) (lf 1080962875072053300) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1103512759717183496) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994430600) (lf 1035913684658733084) (lf 7969876238833885413418) (lf 118757994430600)) (node (lf 9224227824150619963546) (lf 963872583295090746) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1103472079396962336) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560081960708442816524) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 14227767368) (lf 8560181067388035842110) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 112158642372680) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 1103489672657010736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 7969822183543728963604) (lf 3522869) (lf 3522869))) (node (node (lf 102815948431523) (lf 1008900880973955116) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980237) (lf 1008923972731666518) (lf 13758980237) (lf 13758980237)) (node (lf 16175177933) (lf 1103503968992739416) (lf 16175177933) (lf 16175177933)) (node (lf 3318163) (lf 6789149504627947126816) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 7231979448788838760480) (lf 1597587)) (node (lf 130304007577765) (lf 8486529189186280128556) (lf 130304007577765) (lf 130304007577765)) (node (lf 1835212) (lf 9150612004428334268512) (lf 1835212) (lf 1835212)) (node (lf 16175194347) (lf 8781316786604770230280) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 819740902544556060) (lf 7453277330577507614758) (lf 1812111379)) (node (lf 34638441930791) (lf 1053942375476887606) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 1103492968776024076) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 6789068428839538032652) (lf 2056411) (lf 2056411))) (node (node (lf 981886983818403986) (lf 12080119860) (lf 8560145030894435418160) (lf 981886983818403986)) (node (lf 11732696719070832541726) (lf 131948912115776) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15034212566) (lf 1130496975964553252) (lf 15034212566) (lf 15034212566)) (node (lf 3277079) (lf 8781541968785162420236) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 119861129461846) (lf 8781695123058330501190) (lf 15235113123)) (node (lf 12027736550504854511682) (lf 1053967664244621384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143297191) (lf 1103503966845255736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 8560199058696801173524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 8781695102167609573408) (lf 11074084997)) (node (lf 1564843) (lf 954862082686713908) (lf 1564843) (lf 1564843)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 6494001586253917896712) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 1116978477548437532) (lf 7453367402570055188518) (lf 14295408787)) (node (lf 1107989974287311014) (lf 8855446061760190873654) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1117015867454570708) (lf 1130504671472320532) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1040505) (lf 7969687071156861091852) (lf 1040505) (lf 1040505))) (node (node (lf 103914386186381) (lf 123157516910646) (lf 7969849224932702535736) (lf 103914386186381)) (node (lf 13624713411) (lf 1035945568885194816) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 6789122476433113088020) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098123534404) (lf 1026932873683042380) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500738633) (lf 1130512371275055172) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440973) (lf 6789149501329412243482) (lf 3440973) (lf 3440973)))) (node (node (node (lf 221195) (lf 126452293746699) (lf 7453313358275015016484) (lf 221195)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 1103489669972656136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 7453313342881852227592) (lf 1728691) (lf 1728691))) (node (node (lf 1252047979033116690) (lf 8265105201110486532124) (lf 7453277332776530870314) (lf 1252047979033116690)) (node (lf 32439015923739) (lf 1053944574500143162) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1130496975293464602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 7305658327697637818380) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 13690830912) (lf 8191327247407931654200) (lf 6375612447)) (node (lf 55531042054213) (lf 1117018059967332416) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134550210374361710628) (lf 1130507971483648042) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3326251) (lf 8191102047635353419796) (lf 3326251) (lf 3326251))) (node (node (lf 15503646887) (lf 810742499382820908) (lf 15503646887) (lf 15503646887)) (node (lf 128656552321218) (lf 9150639019429028773972) (lf 128656552321218) (lf 128656552321218)) (node (lf 13355938164155175485482) (lf 1130525565549002822) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3227993) (lf 7453376403172240179226) (lf 3227993) (lf 3227993)))) (node (node (node (lf 112161729912964) (lf 7527046286976412385308) (lf 8191246171619522560036) (lf 112161729912964)) (node (lf 31339638464533) (lf 7822257256844736544822) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1103466580496564236) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 7453376393276635529224) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878685320413320) (lf 1080949680932519964) (lf 8560199070791429079082) (lf 972878685320413320)) (node (lf 12685107373) (lf 8634085135074296856634) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1130500274231050272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 8560117989505461846028) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225552) (lf 15435874376) (lf 8781560010671462629438) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 1053958868151468104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 1103492971191943216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178809) (lf 7231979442191768993812) (lf 3178809) (lf 3178809))) (node (node (lf 15772115115) (lf 94566456229932) (lf 15772115115) (lf 15772115115)) (node (lf 14832738501) (lf 1080981566769725526) (lf 14832738501) (lf 14832738501)) (node (lf 15906480301) (lf 1103509466953613406) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 7969741125347505913888) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p36833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c9788da726021a846fe53018d3e1a74208841525ff35248f78d44a5fb46f46a852fb811a4a6406f52f9812e03b462852f18136028497852f78d3e119423885211aa14bd6140921505c51e0e41d8782a5e7025c04992b518814bc69148cdc993b1a7c34e91ef07c20fdc64e52ef8132025c62652ed96d61afc5b652eb81da314a974c15b02c2336a950c7572542094a644c20519114b9e6a485851bad4b96951806ea5c720dc37d523da47a094a970d2b519154b7e34f869d19ba33bc2c291ef19d54b763818755011a041c0f7524f8c82493c3fe4c158d6e305236ec04500f51b6610180630e0a1c1c36c86dd0e4e1ed43a681d3001e004c08683cd02460f9c0348081191d4b6e030818b256e4b660f4874b25af20dc3ab5297a52e1d3296ac60718214b4e6a48c69256e025c8f652d1811a01b4967c703106a1be2966c0930416094a965c03b00f54b26350869d1612181c58352c78d4e1a94962c03b007a0552372c411082a375a36ac7490ea21b5437286ed0f564a4a961c6dd25831c1c04652bf811a1c0c38386d50dba1bb43d39293a526015295ec8310f4d4aee3a492b6a5731d443fb87aaa56f062c0e952b58d3e1a7492652b3a50a33fa958c69f0d3a104420a92af9b0247bc6be52ada3de377a955c097011a1c0c38386d50dba1bb438e92a980a2000c06b5295a52a0232953c03f00b54a96035825125471bec950c8370ec94a7e34f91bca53b4a6404646e18dc2023294dc8310e394a6638e929790621c1a370c6e10e114a5638582550ed71b943b55293800e0e62948c05f00c2337a947c16119bd4a360a09238859b09fc16680d70efe4a2e41a8718a51300ac04a923b80a2023491d86eca50711c406f4dfd811a1c1c36e871d1bfa0c8a93dc81d0e55255635081e512b6183c4aa52678d3a245448d860f1225369e6d382391b1d49163a786e18dc21c7c06b4da79b4e491435386a3049608fc115524b8d42023438386dd06461d3414e81d0a4570a741914dfd853a035a6d3c2431b4e048c9308cf524f6491410a8d710d3e49049158d1901e205849258dfd08ca11ac941522ba456499c63c5259a4b21d22915cda70246498467a922b2483196432682bd0ef948ae07680e71a32049466b4da7a4f6369c68c928519ea1df414e92410daa1c64915928782c2035a920c77d24f6491410e8d8f248231e404b8da71a32196432686ed00a200a466b80e324d14a1609a9260a50300a40285241a4f6011402d4da7a4f6491410e8d8f042a35c434f815b0132090c6aa818b250231e43be829d24de369c0798dfd2456035c38c86d50e7205ec291852524814a0e2908e04a503090c933cd550d420c8c93d9245043a363c10a8d7103160a74933527f865e094293ec8350e9149ee922823924ed49e641b8726a4ef1a9c351823f045d1e8e41a87a2a4eb20dc38252738e0a0232938c73902f549b6030832f013249b2937c32f03a205e43a488350e7149b60bc926b811a48ec39c5245a48a1df432c864d24d3090c15e52638076016a930c6a10d3e047292bc18b24c149163508323047e35c492282391b1e081469a82071956090c6aa818b24ae0a74931526783a21d2436a86ed012e056c930926580060142931c045038200749148cf502c20284930c0d703a2497e38f881d0e9d497606b805124b71c6492cc8350dd9495e168877ca4ab1cec929c8370e2149461f383cca49f20ec412524d87ee0f82925d24b2457026c050922aa4971a84191829d0486037c6aa92498e42062c0e892478dca1d42922c91b0d8a241a0e5c751011a1b9438541c3838600640e5524383160742920c51d1c0948fe128923d811a1d8c91dc8350e0548e6021807aa46f1a7c34e8413081e48d66f391ef1be948ce48c92318d7e1b2c4ff522f803600840e0522d8082016a915ccf524531a8434f8120a44f46fc243477d8d420c8a374c6e90ef9485690a8782a44b199c2568696833706640cd8660a44704140965221816203da3b7c8390edd487e339838d08e548768ed8022a4370c0406392188ef320ec3bc52198cc609a416b8294a42f199c21884af09e6032422e521590761db2909c66704d2033c14a52118856113a414c8290c811f9639887cf90661f3a375c6eb0fca1312907c049038948363f587fb0f11482e3e5920990761f92903c6630b921a4a902c4730f961f5e41d87d6a4071cc43b8c8330ee1480600e801f0aa947fe24891fd885211328fdc017003e0de28fccf13041644928fbc195032647a28fac2f5047e47a28f9c47d015d47c61a283dca3df0d141f251ed84a61d248f5c8350ec50be635082ff05f147a635082f8a3cf0e9433f83a2a3cb1ea48f1c81d0e3d47861d291df8b16164c33051dd85fa09a414951db832a065c33044838cfe0e9424151d98d3a0f928ebc64f0cb612128eac6790d311fbe41a87eea3a727fc17f8ae4a3a327f417f8ae28d37198c34d51cf8a5e10928e6c69d0d422c328e5c5d30b9a19e434b51c9817a06cc01144898912194424151c78a661ad28e2c5290d69470e63484c318e1470624284830cfe46fa8ddc33f237546fe19e83a4a37b14bc28e51bb87e20f720dbc1bf036e008a8dcc5ff0cae192427a91b7860e1ad28dac4f50d691ffe41c87fea36713b435a51b1878e132a8d7c0ad023546b621a8437004546ae27c842f0989) (ReplayFast.packedGroup 6 0x4c947004df38d3a10340e5857b0b0618943178e009bc71d8ca034dcf80be1a7c34e8165098608ec12282470482373c6af93e51b5e35d469f83e107e20f9404b93cf0666503c6dc857b0c5e18926e7c241048a08ec261816525a2017c34f869d1be647bc1f092b507e20f94199940b28225034317841b280a373c6df83bb1bc5373e1da83af1b9d503634e86250af6503c6a2940d1af9503e20992c3281d504604b808f1925503e3d3874d07320ebc95b8d42a817130c0b2805f272a4c2c6b0808f004e104ca054df38482091411d8d671b02352404b940d0c4e18843178df3279e375c8df8dc3005a0eec02a86f110621d9ca0353cf812e104c2c193cea81b062c34e86a10c4a15ec0e981cb0e9a141c4188b0f0eb21e3c0f3824d0635502e1d793fda7fa0232a04c3af257d501e1958256a80b1a8457784fd15d1500e11c8d80a803328411793c5840e4f129ffc00300a54b46968824727fe36d2968c105020e017c968823b048e09049e38d5f277635d40478027040e4b3c03553ff85ba09046b652d185ba4b4412093e2a5a30b742618105020e017c34f869d082609046b3939507c2023c01383e725a14ff638392f900a94fee23280d8a7f311c47024bed8cae19341c1848b0d3e357c6b68d7108e21af45f653f7a56a329a9e3cdb5192e130c9e353959ada323c2619394a69300ac0c4934903dd4fd660a8daea7e71b445a653f181420b7408853e79a124f9c37253efa7a24f729f6c523083d4c8635e93208e1b1c3404653d385ba1a7435093d2a7d711941d153e9a61610446b853e7824e327291ac69f0d3a48d29f2c69f0d3a36ac6da91ef098636ba9f1d30b098635b29f0c47101b14f7e1f383e0a63b4cec98e8cf4a7bb175c1e953db861a05e2473c69f0d7a130c47353d9805a0ebc02953d788ca4f5605080d89147049c45153d38bae1ae458653d185ba00440098111079607ba9e7c3b5257d4f368f78deea797175c99946e58dca379c2068df4a7931c0c04653c7a56a36ba9e2c32905ba279a9e1c08d247a1c0c41a8763271a357c1028d24a78311c41978962a77f4a4466f93bd8316072a6c6cd8d0b1e35f29ddc69f0d3a103c2098daf277347bc6d553b7a56a32aa956d2ad1bdd4ed61d384250c6e16929d9c5d715f5072e0e581d2982b175c60a53858d3e1a74208841527094e0e16e893490734e0c04648279072209c32053b1861e24d29d7c8310e3a4d829d6c53509094e2634f86a127120c341888afca7571a7c3508a97169a0c5c56b53a988060cf422b8378a74f0b7418c53a58056094402893a3a5f21d9a9d0c33d07454e7e201841ea73b11942918518a7370364247817aa73300ac0285397812a49729b3cd7126ce34d29cad2b51acd4e4e368817aa643175c6f74cb5804e00a4645932119694bfe34f869d25fd4e4604a8050a71f357c1508d5ca71b0ca412b538b9b5e0a846cd525da5521fdc3a881d1001e001492e52a98dea1c849545237882e48da94bd29703ad4e2634f86a115760c3c54153878c6e38029c2cd0d23de34229c1c709270320743c8537f855235d29bec0a102c2018416e82a902164d849bdd29b0e514de68f58adea6ef1c2c0f393758fee1d729b3c19326cd4dbe0b1805f26dd4dce0c9822ea6e308d469b47ad8f2a1eb29b7c31902161e4c3fb872ca59f4b3c046536d832607029b5c71101694da66ac82dd1ae94d9e34e86a1041e08029b2d2fd02f14d8e97c86fca6c3028406b535f85ba079a9aec4f918414d1603081e694534d1404649fb94521b144fd4a758d4e1a8c11982350461291e53a86c5148d4d6e04a815b02f2035c9acd29b0e794d5e40e875aa6ab1d743fb8700a6a7165c1d353518d822db29a7c21d0db94d3611c8ce0a6970c3c97a53498eba00543fb86e2a68f005c01d8157023d49ae935817ca68b20743844dfd9bfa34e29a1c6c116d14d063688c26a67f4a6c3ac533b8d3a4cec4e9533d8e16023299dc6c512d91f3641c87cca6730984141533784c20b8a999c3e51b5d47ae34e86a1153e4ccc8e647558eaa47ac128533583164b6696c9242953f1a7454f830d062e2db254fc69d15920c3c54f4c398d9e30e2999c31115154cc60f787590eae20c441b874d0eca490c95b83110af64cbe12b86270c494cb63638c38a657098414053299b5e10446dd53278d3a1a84100801d24514c961dd802d00a94c8e3658c3aa6431a7c35080a50272047a98fc265062e0b8a98dc40300fd1c4638888370ddd245e1238da70486246c48b931aa63b337c2eb8ceea387470c6244509820e1424678531b8d7e246297fc413081e4bfa658c0a5245132b66588cad18fa04946404cad8256049c6564cb19962336c0948c849117223435f888aa6331a8416a8322a62f0a440e0531582b6343297ac26125e94c4e0ad8cfaa4eb023493a87569a3f20d43aa4c899a3e322464753118a56121a987c415082232749318ca0a61b009c028530b8d3e1a746b391ef1ac5492e0c5924aa6131a7c34e83e1193a0f9c013806ca60f062c2c281d8a60b490c0eb85851ac54c0e418874ca4cf025c0498c40922f1a7432a864d1236499c48a85a50b92181c48b4d1f8416081c68f52fd8e7a4be641886f0a5e31a7c34e8c6923de31926fec24325f24bc434f8dfd02b605a497e8cf8a5f3018411f8d36a5e3026497c8cf89bfb)) (q (ReplayFast.packedGroup 6 0x17c34f869d0d4247ac8f783e107ca0f9c010833f1a56350c1208201046a080c6b58d7d1b7e00b464e92e527bd35ae34e869f23de10546e993b7266200b49b1806e9a871a7c34e83e5067e0f0c08086a70d4a4c2c6b08415075e35c495a91bd191e054c11d8cfb024e356419488ae9a571a7c29084650d3a0f9419f833323de35ac11e8241046a02343818707106a20c437687a7266234ac1cb839f075e16146a14d6b8d3e1a741f2833307864c2c6b592c30f4d47ae0b181090d3e4a4c8f59407082a10449f4823d237a4c0415493971a1935ae34f85210a3a11941cb83b31ad5501e084816300be5016046870710621c74a01c69f27ae14829fbc57b07494f969bf80dc9a571c0c41a87630dda1a743508d7d27be080c1008193273234aa9efc69f04a20ca48de8d08a7b3074c9e3c00500a135362958d4ca70f0ce4046870710621e9c34f858526b74b441cf51eb82124a4c185869f0cb2193434e86a11ae237d411e8d55270e0f2416091bd23d602841548d19151604149ad53879ae208f46aa816300be1a7c29080a105524d9e23292faa61314ac28e52d188ca148295fc703106a1bb49cc9366a52709140b182411a6e378e154925c9b9f1a7c290846502c6017c120862b1a6d35ae2958d6a9b9709046b3462b81420c6e15492fa82131a7c34e8dcf02120c6c8f78ddf1b96378c5838db502c23814315841500be492e0c5858503952c1e6f1805f02c62c1a6f1c08f27ed2c1e702869d0d3e47bc6ef8415011a1c0c41a86f9160e362495a92e1194d2c1e34e869f23de2c1c7028ddf082a023438188350dda1c1c41887a7046e38146ef84151aa216149494dcb9b9e0424702869d0d3e0c6c8f78ddf082a017c6b6823d1aa216146f1823f1b6a058c6e54de3821235b404b82351b11372e583869d0d3e47bc95f8dde960f1a7434f91ef1bbe0ebc8dd8dca8637373c0848e0500be37bc18d80971b1208e46da82351ada175c16e82370d3a1a8458680971b1208d46b68e051aa2062c0f7875910621d3495b860b0b024e1c58545098b0a2c1a18dcdcf021238146f78411063636d411f8d6d0bae1424315c2431aa11426084823f1ada017c080869d0d42274c925850912ad0c6e6e781091c0a0c6c11e93d31ad90cae0f7800f02150c6e6e781091c0a104402f8163011a1c1441b87571aa20c6c6b685d705ba062c0f7431b8212373c702841100be058c11a8d890c56023438188351bc504266e7810906564b4418d9309011e090c9e353098656373c08492d1063648dc0b2805f0d3e1a740468703106a1be498482431aea4b849e35309846e4b4218dc16500be0b7411b93090d3e1a741f2833f0666008411b81e323de48dc35386a30d4202349ec87070e121c2c35e8831103a1fdc3d38791103e0c7c18d92b5045e27bc9f2861927be09346be53e5853a15ec0f053df8c320e6412683af1af14f6691b808d0e0620d437c8d8f0d3e1a749db92e1840e4f7c6e152d1865604246e792d125c2023c9e3823926114b866e7810906564b446dd869f0d3a0f9419f833323de48dc0b2805f011a1c0c41a86ed27ca503c2c293d91a854b4634f869d07ca0cfc199864d23de19542d6923702ca017c35082dd25a202340478c9d276e1af4584858525c14b4635092d10d7a256a968c70710621e9c91b8de71ba64b441d78505072d4f966d5924b1a894b46350895a86570cac968823d0486357a968cdcf065636ec084923702ca017c34f869d25a208fc11a83e527ca34fc6ba833f0b0a025ca048da891eb1a74303860b2592041447a4dbb9b4e36ea968c1090d3e1a741f2833f28150cae0848dcf246e059402f86a70d3e1a8c34e83e107ca0f9c010801b06660cfc195823d046e4f8c6b08d59005a0ebc04b9395011a0194381822f106a1be43cd806f06ca32242ab81c48657042434f869d07ca0084350832b046a08049689309a56a5042968c2031b9e193434e869f021247bc32a85ad07ca0cfc1f0923702ca017c3508657011a1c0c41a86ed26621af495a92d1161a2c243028b0f08362c0c27c848b15ed4b4602f808d0e0620d437c869d0d3e0f841f3810500e24c246458c930b0a4b42998cde727b2374a195cdcf1ae20cac04793949b87009c037432b8d7a373c91b805f02ca023438188350df2193434e869f021247bc32a85ad0d424f8c69b8585161204149ca802727be01b2084c4c31b9e48dc0b2805f0212359c1958daf048647346f9432b898604246b38dcf1bea48dc0b2805f05ba1af46e182371b02025c0468709103a1e44195831a9b87373c2618df50d7a04246b382dd1a920aa418586590c9a1a841608a8e8213373c2618df5246e059402f823f047a08d46d78d491b021af404b808d0e1220743c8810905520c7a084cdcf246e017c0b284c3046a360404b808d0e0a20dc36b823d1a9237d411f8daf0d7a0424968857b25ce46fc6e1802d074e0e942328333002a073c97d52d1811a1c2c3fb881f0c5618628e6c097280537ce9258d489b9f017c34f869d25a2373c6f991ef04820f946ef8d6d067e372c01683af256a329c047823b048a36246a882070316079c02a8e01a5f21d626f9cdcf25a2017c34e8def0476091412382411b1235446da8d6d012e062c0b18df31bbe38041e493312399380634e808d03961c0c2bd88350c4a46fc376862f1b96) (q (ReplayFast.packedGroup 6 0x2864084869f0d3a35f49618d8f26124abc9b4c23f1ab2175c4d85309848634e46c7869f0caa19341c185850b5a26ba961c2471afb2864084805f1aea058c9b48d8f011a1c1438387090e1620dc418881d0fee1c9c3ab87b50e3a1fd440f92c31afa4abc984823d27de3562984cd751b1e058c0848d3927723624288c5150d7a11942888523084a189c30c857b074d4b0e50c8d7502c6017c9b4808d0e0e20c43d38705106e1ed4084869f26f208f46ac92c327660ecc58393091b094de66c78aeb276d4da61228a191aea058c084805f0d3e1a8469c808d0e0e20c438e824127724da49bc8d88a55f1a7c34e92aea7731a7c290846527c94b5696a8c0ca76f0e0c32686550b5a1a7c6ba8d391b1e362435e858518214b0e02f8a19011a1c1441b87270e0620d437681e302124da496153b580be023438388310e9a1c1441b87270e0620d43b186ed02121a7469b8d5f23b201542bd8003000a189408881d10c4e0c3412b4c1388e23622607c69f0d3a305c609860f181d4ece6ba92971b1d286611b8a18a52f1a7c35082dd0d7a2bf26efc69f0d3a1a846ef8d6d1c0a47bc16e93b31bdd2c1e084805f1c0a35b458392351bdd49069ac817ea46b0ce49ee4ddb82c605946da4a198472286260ad29701192866084869f0d3a376c60a823b265228649dc4c159bb6017c34f8c151b6a34240ac852108ca4eda60acddb02121a7c34e823b1b7628646d591ef1b5e08d460a4a199b7634fc34f86550c9a1a7435083830b0a16b46068af91822181c11a8c0f1abe09640f28a189bb7042434f86590c9a1a740b192352482147411d852305824e246ed930105522aec3098ab69bb71a7ca0191bd0e32346441a94069b7f1a7c28e810902021a9c35286e5256a46ec8de852b02a636fc9f38ddb0772231a920c69f0d3a08ec91b8e05082a10449e69240a46b058c02f940524694dc6290932188ca18aa91ac1090d3e1a8411d92351aa2355435e8afd05ba4dc291ac16300be08ec0468709103a1fd4084869f0d3a1a849ff838323de48d49da82dd15f64c8457e53b5a816058c11d81090caa193435e85150a22119429193b4a57f049c473523582c6017c0468705106e1ed43ab872702124afc91a82dd03164f441e6810f03ce0f9c03481230406020465553ff82121a7c32a864d0d4216b492093ff0b0a2be460882dd0d7a502e11a8d6ca8131af428a8c11071a2e529ffc1090d3e1a8470292bf27bf0b749bcc6bb15f94bf63d292e9906e1ed2961d3ff0221490634f86a11bbe379c35e8afd05ba08d46b151d9811a1c0c41a86ed00aa00140e54c15982a357a28ac6bd0a2937f635e89b2993b08d46af43c582c6042402f80110672044416e8dca821304241e28c9d012a025c684823911e932766fe82431bfa32741e2869f0d3a36ac8f78245265247626fec69f0212148423281010d424b0c30192fd26f246f497492411bfa4f7c9c2922b272d501e39c817ea7bf017c9dbc08d0e0e20c438e93d4a6f308e497ed2c30c0632741e2869f0d3a36ac8ec91ef26514b0e1e28dbb2586091c6dd52c382120f1434f85210a3a3274291846500be1a7469f8dab1a1247bc12081591b5e357c8ec83c90142062c06c87190e3e20d440e87390eb605ec08281eea53312cc24351d982121a7c29084651ba7017c05081611a9b023494c80d89a5702343818707106a20c437687a700a6001c1cb4d098d3e46f46814c9d8706042434f851d0a42193432b931095d710541c1869f0a42119428e8aeb06660ce458592e71a860e72585c69f23b12bae20a869f0a42119428e8397073e0ecc2c28d4c93d327244e7860f13ad14264e389c90c0e27321e2c1090d3e1964326869d0d420c2c1e28095012e023c47a88ab05ba142411b8c9d237a343467c823b0582346415485d71515142608483c5012a023c4f4809711ea22ac16e8237256a14224f4c69f237a3212284c3830d3e1954326869d0d4208ec2d691bd1a1a346467c85d70a1123d634f91bd19fd22ae34f91bd046a33ea43cc2351ae10f1608486a70d3e1a8c34e86a11a56078c16e83c5078647bca0389e910f208dc6be8c9d048a4b0c0328207246a184c11789ee90f31a7c34e810923de14740f181010d4e1a9435186a1115608ec6be8c9d00ca081c8de822f1a12054c093887891571a7434f83e123de0f0c08086a70d4a195432686a1246a16b464e8065237a106c9f38153115623d445649e9a80e04241e28d2b05ba105458588a38d3e1a741f2833f0a3a0f8416e81e30d4e1a8c350823b256a46f4295841b045e228c6e38aeb13d209345674dc787660ebc6e348a38d4e1a9408081530d4235e46498cff075e228a585c69f0d3a04241f2833f07c2040435386a50d42374c1fb93b7075e46f468c815311450f160b181090d3e148428e84650a460f1405080d90e3220d439c8af1237a34340bf8329046e3602578cde31a910f160848d2b280e1a7c28e852305ba058c02f869d0d4210441e283c915e24bf412294030e321c7c8de841b106a207468c8b0b0e721d6c11b817f03d609346c752fd86161964326869d0d424b961609378a5871a7c34e86a11afa46f468491eb86522b7a6f5c69f0a3a148c0b18383081a1b946a191bd1a1a08ec6c0832900b24bf40bf4d6b8af6072a315c16300be18aa6a1c3b30a5637aa695c1630212) (ReplayFast.packedGroup 6 0x1b6604a808f0db1254611a88f582124c72463c06125f522ae2388bfc878b193432a83830b5a35b428883c49147355443cc2a901ad1b6668c9285195514466b885851a6d0f166b88d370d7a0aa4562410f8f461bb2084c69f0d3a04240878097078a1444a0892b5239a091c9b48da68a2308e41e2c10f012e025408483c50a221b6447a93b31b111b6611b85110212043c04783c5012a1a7c34e8c111a12325c6dd8db5256a4fd2288c109021e025c1e280950d3e144447a8d751b1e37f46c44511993a043c04a88ab078a21e4084869f1bfa502a1e2c10f012e042434f86a104760f146ba82dd12a1043e0848a19021e14444518da704861c2c20a823f0db24fa2451c2470a23043c50c81090d3e1a743508511114648dc38588c705ba2bec57e86131c0a46f468c832915ad231e08788a3246e1a7c34e93291b7636d48f784151b7d228e1228511021e022c34f88a318224eec69f8db51b56148423280a101b21c6438f8835103a1bb43a78051256e00b42bd8af89147346c288810f0212040435386a50d3e103420988a31b6a36bc28e8d09237a4ad48dd852b02a6325c6e38127118d228e0878413081a286408482dd1ad6228c6f54d6b83c61a9c34f86a30d4237bc95a822f194e34d610389ea9a37091450c8d75182304245f6c6590c9a2c1e1608aea8a23043c50c81090d3e1964326869d0a2248dc38587b5082a10449f4823d135e46f46df938523de0b046d789b186524eaa4d7c69f0d3a4ab23dac69f1b7638148de8d1906522592385d2b11b1d144612092931abd0f161208d58821f04246be810f078a369c12185110db3013c34f86550c9a1a743508951136626c430781e50bae181c4d792d323de16b2288c10f078a090c6d38d7d0212017c080869f0caa193434e823f1a6e26cc4d8860f0c0e26bc2d6838326164a3c04686d924790f16123810f9afa042402f869f0d3a35840468705106e1c9c3ab87b50a221c2c08783c51b7636ac8f78daf0bae4f741e8801100260f9c08681e90246080c1038081192d0f166b0805f27e1043e38585111ac2017c6be808d0e0a20dc3da8703106a1be4084869f0d3a043c6dd92351b5e4ad49708c96821f1c2c2888d6100be35f41e2823d011a1c1c41887a70e0a20dc3da87570e4e042434f869d0d420b7457d8afd0222043c008800f013e048c0f38203040e08145f692970c1e4d6c5834bed99ae32ac69a804900f51c2e2888d6100be35f450c83c5047a023438388310e3a042434f86a31ae2357c3858d6327ae14846ef86bd26a618e46b78629182d1c2e1e2823d1abe14446b081090e162bae9c493aa8e1708f402f869f053a2fb429080a126cd144612283c59ac2042402f869f0d3a0f1404687030e0a1c1c41a883710621bb439387b50e9a2bac288870b1b5634fc6dd91ef1b5e4adc9ee857b066e2be68df8da88e17358402f810905ba4994088451195d6358402f808d0e1220743fa8705106e1ed438188350dda35f4084869f0d3a14446d58d3f1abe47bc6d7870b237e36a4016833700aa0f341dc83e7074e36cc20f846508ee148c2878db48e17023438288370f6a1a74350857b039606140098201079a080c1f3923d0c4e1082288caeb1ac2017c1e2808d0e161fdc40f8709103a1fd438388310e3a042457c8d551a8a500c2888d5095f32bac6b0805f078a023438188350ec635f4084869f18222be42bd8d1b13661a7c34e86a10c1e182c57d830f04ad346e6f39321074d30461e28a1904912be60468703106a1d8c34e86a1182a072c14e818527120804101825095d7358402f83c5011a1c1c418874d0e0a20dc3ab87270e0620d43768d7d07062bac57c82dd1a7e36ec2c292b695f3193432a85ad0212017c34f869d0d422bec57e8111021e2be4007809f0246183c0f38cd72662080c103804b181b01ec6554aeb8c9a0f1432a83830b5a35846be810900be1a7c34e86a115d634fc6af8dbb0b0a30340e58c11030a181c607c201040648f2575c109078a193432a83830b5a358402f808d0e1220743fa870710621e9c34f8c0f1aaa2baca048d50981f04241e2864d0caa0e0c2d68d6100be023438388310e9a1c0c41a87631afa1a743508d1b181e189c91e825704064e24100829d030a0742607c64d0caa0e0c2d681090d3e1a746b5858525aa303a6b5c1090706017c0468705106e1ed438188350dda1a7c99891bb1bea0ce49614d1b87061a7c3508d71260a161457c831718210f166b0805f0d3a0f146e5808d0e0620d43768d1b1b5634fc0c58d6b0c4a46fc3178da9264a36e268dc05f011a1c1441b87570e4e35f4084869f0d420b7457e8111021e003c09181e70406081c1028d1b011a1c1c418874d0e0620d43b1869d248635ac188932e9b97372c1208d5e9b9735841e28d7d0212017c32c864d011a1c0c41a876304824c2c69b8dcb0c4e095c16093889b97017c0468705106e1ed4084869d0c4a35ac210801324a135860b181591a12376a1e2c3c51afa042402f808d0e0a20dc39387571ac234fc16e8111021e003c09181e70406081c1028d1b99161b7468d4d618e0e20c43a68703106a1d8c34e9243256e0a742bd85830c4a189c3178257271236e21e2cd7d0212017c34f82411abe058c04693b50e0a0ed41d788371ade358439387b50c5e46ec1e28dcb25870f341f384209afb)))) (q (q (ReplayFast.packedGroup 6 0x14441c186d90a42119431591bd19f602449318c8e8db31a7c6b693e30d7a2aea288cd710caa19346b185ad0a221ae456246118986042434f86a127be3172304cd49053e366a1e2c1e7001e062c0888d4909863542084c3c504861a7c34e86a10c122be41e281090c2208fc66f46118f4e042434e869f0c1247bc1e183c52676195432688f51b4e16b496f895512264ad493b4609878a08fc34f86a110b2048400b801d0f4e0f1499d88f51b4e1b64308928524ee245c64481c104f618242eb82071941182634f86a10242026c9308123196218240438cb915f600a49b546118c124cec98985d7262918261e2861104861822308c61107891826304869f0d3a1a8457c86090f4e1a7434f91ef078a042466e8ceb0dca369c20a8585047e4efa304c3c504860f1430486118c2208e46b54611812e0f14084934c8c130f1411f88ab0f4e0f1499d804f0d4223d46d386d9082a104430886090c264c2c4ad81e525a523d612383c491570f1411f88ab00c2018c6b348aba6760f1442c823f048e369c0468703106a1bb457d85d71be521661e2823f048e23d23d3c239078b042434f869d0d420f146728121003e4ccc1e287a702d2056c6848db48f4f22ac1e2810919ca1a7c3508121014a330c6b592810dda20d438c870300c6026c04680d9081e11942908db4878b22ac1e28859047a09140b3869d0d3e47bc08486a1135e1a7434f86a115f2042434f8ce1252233d404b8415011a1c1c41887a716160ccc19f8ce9075e0e5c23284710a4233c242cc16711561a7434f83c523de0f0c42c92af1a8a025c6f1485991560f1434e869f0d42216457cc1211147007c1f248598dca0f0c0848cf519c2337496f8415012e2c2c19f8ce9075e476436a87b58016074a372c69d0d3e47bc08482411616007c19f922919d233846758cdd19be00b41d7809700aa1bb441a8749256e15ec2c186250c5e33ca1e2c1671afa1ed411e88f50d3e1a8409080a50136007c4558d6b078a013c3728dd71ace018442c808d246e2be46f748598e0e20c438e88a28dcb35f43da823d11ea1a7c3508121014a026c00f88ab1ad60f14027806310b20234372840f0822381457cc521237a2bc623b80f690b34cec11e870710621c7442c85d71ac6228e9f580d890b31c0c41a86ed2502335a3dac167115635f442c8d6b15e235f445583c510b24cec57c88a30e16103c20883c90f69228e99380630d3e1a84090809b1ad602343818707106a20c4376871d11462bf46078cb500a1303e031808d0e0e20c43a68703106a1d8c101933b04a6181415481d695fb21e469c4af98d3e1a84090809b003e2be457e4859821233d447a8ce119de3374031841102ce025c99d869d0d42023438388310e9a0aa460a81d10c0a061460743c59afa22ac1e2823d11ea35ac0b388f50d3e1a8409080a507061b9442c8c131ace33240308029011a1c0c41a86ed00a6350c28e4c138d3e1a84090809b00c6023438388310e3a28669fd852092a30ca40bc485991ea1a7c350812101360e0c372933b10b2018c046870710621c744a885d727f203624a8d3e11ad921666b38def00c211c46a646d99b0235642eb8d8e878b059c34f864d0706195c4a88d7d115636a46b5869f0d42048404d83830dca2164046870710621c7464e8d7d115636a442c869f0d42048404d86590c9a0b046b583830dca0f1436c93270406286242cc6570c9a0e0c24586550b5a018c6fa8def25ce11c442c4a198706193432a85ad143248fc91e858525920c3460a46d99b024dfc609806325f50f166d48d6b07061b9468d83c50db201840c592e7039536a61c1864d0caa16b4372810919ea33bc66e81670b0a018c0848ce1012e4e1c67886bd139935f61228167115635f46b5869f0d420484120809b1b5614842328da91a6e352403080d90e3e20743848db9011936fe15480de9b73196432682c126760f245754dab915635f46b582411b5234dc65a8d5100c24bfc91d4da9915635f46b58de29afb04246708cdd012e35be0b38de29ad7025404b92b32821346e20680630d3e1a84090809b011a1c0c383883510621bb438e874d15f6304464ed2f701b13046154924295f71a7c3508121014a4a0465c49518a424a6428e48ab82124cec34f869d0d4208ec4558ce51b76048400f93cb193a22ae11b81090d3e1a7435088ab12a247bc4d7c3e519d6007c0904951915608ec99d869f0cb21934350895102420b0400f809b046a26bc290846515fa30442eb8d491bae062c1548afb01b530466b3816715f12bf66b88d551bce059c154818b11462bee38f881d0e9e4fdc0ec49af846a1a7c350812101364cec0b386d915f24c2c4d78d4903161af41548a8f01ae079438f89e5103a09643a78acb0c0a076257cc69f0d42048404d933b00c610442eb8d370552035c38f881d0e12023404a808f19f64a1464746d982ce1a7c3508121013635c470288a300c248dc38f881d0e121b6404648ab8d3e22ac290851d0706193432b92989157193411d8655070616b4084869f0d3a059c45583c307ca007c199833f245233a467a8cf125be0ebc20a86bd0732217c3d388310e0e023404792b5190122ae326823b0caa0e0c2d6933b0cb2195c37289510582122c11a83c500c228642eb92e71bde1af44554a198d3e1a84090809b02ce4fe46aa82a925f6) (ReplayFast.packedGroup 6 0x4240768c4883cf05f466e8cef00c6019c6728ce126761a743508cdb02ba0ca404c81e7263a33d4208808d0e0620d43b1923f271a080c3028201030a072a0f3cce519ba4cec32c864d03ce0f244aa41e78132057403183cb0c4e079a1e5c09902ba0ca494a83cb0482337a1e5c1091892081c9318c8083cf1a7431282410af64efa0bec69f02fa36bc0f391bd0212317469f86a70c8a1a7c32c864d1b6a130c1e582b91b264a9c0708d250526330c13f82a314610f2e08480ed18b9079e0be80671b5e079c0848c5d04921a9c351869d0d424a9c02d8019007608cc10041e79aea340c69f810918ba079c9538d25030e0f2c313809902b2042462e869f0a3a148429184650142036438c88350e721d8c0bd82530246049c10192cb192d0f2e0ac869f0d3a18942bd852103a611943a880a10fee1c8406c41e79a06056402f8db5081e09040848c5d1aea0264046870710621d346af81e7254e4f0a0f3c69d0c4e18942bd92b682fb1a7c0f391bd03ce05f403381090cb219341e58c691b0237d46f786bd01da0ae46cd8609064a2a921e5c1e702fa019c08486590c9a18ac51483cb18e2354407682b91b420c9414f88e68db3042462991c3252e31c2315c10918f2225c70241e780ce05f40b1805f02121a7c0f38c691b0237d46868329013218ac6f786d900ca1474455873f103a1c24987808c8db33604686809900be1a9c352869f0d3a32840a98127118222ec28e86130a4649aa315cd0d1bea058c02f869f0d4248dc35e808d169a2b943818105106a1ce40bc41e780ce05f4084870b0db218ac0f392631899239e35c8aa483cf058c02f869f065202644738d552602079c04648e781320ca40b1869f0a3a148423288ab0e7a20c438e80a11b7d22ae291817e8c571a9c352869f02a61474290852308ca22ac67c8d19270a3214049862a9157058c02f83290132239c64581271155239e0b1805f1156049c65584110c5522ae34f869d13611b660be86d924c6042434f8c79189a470c63883290d7a2d3236cc6a70d4a054c45586a70d4a054c36c8d191a26130c47387a701ce32b2455c32911560f2c65389af824e1ae446048ab8d3e381465584c3024e22d236cc10918f2313436c8c708e17042462b8d3919fe1c2c1e58d8924c61a7c649809126e1227636188c090b3042434e86a118f2314c62685d705ba47aa0bec24102f90f2e2618bec82fb019c08486590c9a1a840be8c691b02359c16e83cb01da0ae46cd86090c230c9453d43cb82120f166348d0d24c6359c6c086a70d461a84a00417d80ce1a7c0be91bd135e2a0c44e861110b22a0c16e869f237a058c26183c5106e1e341e5832501da36821e5c69f237a058c1e543c580be1c9c3ab88ab0789184634f91bd02121844638489d85ba019c0b1805f0d4e1a7c351869d0d4208bc545889d040e024c4f589ed09860f246a8808d03164dda545c1090d3e1a848e18d3518812a0e34f91bd1453042462b88971b1126be34f91bd1ada130c3d3879182124baa0bec06702c6017c34f869d0d4205f469b8d3919f20b74194809915be2b5c1e484c3011a35440f3c7030a3a20d4291940682fb019c34f87910a3a1484291846503ce05f416e89af24c6042434f869d0d423134977832915be2a0c56b49af80ce1e4434f85210a3a148c0f3817d05ba11942958cff1b0a2fb44d7862b145205cc9be4a298d3a1a8456f83c715a2100c20d8d790c4a2b3c1db83ab1b1926be32c864d0d3a1a841e492e482fb1a7c28e85230d3a1a846ac8cfb065202645f6817d15be0f246e7417d82c6017c32c864d020a05f439f881d0e1202341e482c1153d079e232816300be1a9c35286a30d3a1a84117815314520b740c58a8b135e2adc6428207012627b40f383c924e92ade16e89af0d3a1a84194809915062b7a545c2dd08ca1a7c34e86a119fe324c04881271152229c541c3c90c5528a60b1805f0d3e1a746ac8c8f19f6049c0498329136305f445d88b50e7e0f2451448f58e1202323c8c06702c6017c34e86a111ea26c416e8a8317da130c689832901322b7c1e4808d0e1220743c883cb87964e9a541c6590c9a36242618b069363019432c864d1ab233ec9ca8955858226c247ac6a70d4a1a8c350822f02a623d416e8955135e130c68993c5194d26be34f86a115ae27ac19482071909255634f86a119fe324c6c481270986229a47ac69f1ab2323c67d8d6d024e0ca426188b49157080c965928d0246333c04f810a913b329c44bc4c310b303b43d3c6590c9a0ae457546d9a57e3102033c23500cd1446967806e80cf019c6b0816719c9019e94881090d4e196432686a30d3a0b0411d931d0a22019c62e8daf1a7e36ec2eb86d90546364c076805b007a00fc01d92c7195a08c46928c970412221a36cc10918ba1a7c34e86a115162adc08287a71139019e32c864d05821a7c34e86a105ba019c6a48df5031602841548a8f15161af43078def03b214843a884650fee1c8406f40678cb21934160806705521b621e5c4c305523542033c2dd0d3e1a743508a8315160f2426185d7079602846aa8e0503161484232862b01be1c7c38e881d10621b7c3ad8729002a079c085802500ce080c0918c0c8f4f4b1c02d46e5912e0c4445046d9a7a63552288c23b263a196432682c102121a7c6298d5f1ace34dc6b882a90822)) (q (ReplayFast.packedGroup 6 0xcaa02ac0550e3e42dc88c8fd721da017c0b0818b1362408c04c92631e0e081c09381e90eba1fdc380806b005e3e0c073913d054649ba545d2a720d526c60508161136128a60708f82936326c4076913c93630a8c92b471f8e3e3f2c84f8a1921bd1c7e93189b114521c7c7e24a8382c6079c9ac81788e3f0aa40f3871f103a1d3c4d74a298552062c0308a191d7a081c96c4a19831627b603082dd03de27ae3ac871d90621c740f349b1a12a3f04770806102c60b74050820703d61d743fb872d0216049c0948ffd01c23d724d7c1d1030e229e95390508ea3018439e875902f207a4395c12304064b2a382c0e71e6d0e260c5806124861d443a687f710621c843ac80d703d20274101928d1e6d079e0b182a926c1023629090ce80ab01540f390b722323f5c8768e6d0712058404b818b00be02343828f83008605840c5805f02460504811872b0f4f058404b86f110621cf419881788e57025c39581e90eae20dc39d876502f6094c29187498c4e1092395c09700a200b48b4871984064c6a382c0a102c2025c0c5805f00524a0437688350da61c643a492dd002a03640e983330722119439591708713058404b818b00be0e24091808d8f4e4b6c0f4857b0eb21d5c41888370de21c140288059011a00b41c588a68f4f080c10286dd20d51cae39583a90dda15ec41a92ba8e57014401693a122d10e26050816100be04343948727106220dc378871d0e9a1c14028805901b2074c046802d071215ec453435381c63e0a0f3c05503ce427c84a8e471f82018416e816301421e9c37d872b02220d4c08548e7a73a05fa1a9c12309820184452875910621c741a98a19219d0d4e04b8352914b01840f781eb0312080c36e904486a71d643ab8831106e1c74382835301b11cae0508163012e0b7403087290e4e1cac4188837103a1c4c39d875b03de07ac0c280050312080c8228045114a3ff41948179024a4c5c7ae48a5808a4a3403d8f5d024602d441cc27b03811e9e0b1809705ba4d8438c88350dda018495487f70eba4f1c0f746a58d4a4bec06f85070e421e4c18f46a58a0a140c41c831e83cf0aa40f343858c5e14d421241e783ce388c3528fca83cf017c47381630f4e437a02ac05503ce1bec154909f212a391c7e08ee100c20b7404b8027040e07ac3ae87f70e0201ac09381291ffa038c7ae41e7914a015402f8163070a427c84a8ee105ba081c0f381ea870b058c02f83851ca6437c77982dd03160284047802703de1d643ab8831106e1b6c38e874d0e0a005406f81d9011a2556199839108ca24562bd83a9224d0e1602f838511cf0b740c581ef11571d64454c8310e9a490a1c2c1630f4d0d4e281808c80ab42dc88c8fd721da39b4783805f0316025c0b080a1004e081c0f492db0eb21d5c3ae857b106220dc3fb86db0de21c14380801500aa02340378353070a229e8b491bf22e122967e08fcb1d7a3f1402e82072669225e42c81ee910f147428f843909c121669ab872a8f774aa43c9c7f70f251e9e726809724b91c260b193a70e12490a3c8c1610e4b0a8c92e47098e9a20c43c746fb85520a8485446a5812e059c92e46598f2a1eea322c23902f90f1641a872482fb042435386590c9a1a8c35086450df60aec99d817d18d236bc6c08d9b27160c9453d83c5047a359c0f286a524c608ba1e2c6590c9a1bec15d864502fa36046d78d9b064a1c246a4417d878a05f4084879118b91a9635089e313c20c3c4f243c582fa19141e286a50f231a7c35081210e17005c02d4709854624da383c05d0126082c018806a8b6320c441b87450e9a1d940d781d30b62094a37dc64502fa04241e280ed18d23174352c06324c204cc091928502121a7c62b9267188231140b3802f0d4a01ac37d88370e0a023420791bd18e11a960848203040e4c9c62943c5878a05f408486a4878b05f41e281090e0d0f160be8645078a042462b92ef189a059c1948cb1188a027408480630d3e498409181790e7a1cfc418881d0e3a1c2406c808d08ca103c2908c708e0f0f1463446d9813a035a352c3c518b9191611a817d0d3e1a8409080172676016c0848c6918a6175c11d8c788c5714dc21242cd813a0b321e2c3c500b518460528022878b00f435386a50d3e1a849a342b9a6760424634823b18f2175c11a8c5282fb05f411e82b9048a4c7215cc2b902fa08dc6ba823d1abe36bc35386a30d3a09146dd85d7078a34941158609840a24521e2c109254e317215cc62b05ba0ae41e2864501da196432686a105762bac94f86091b02366c9c586108c131a8430489348c8b0f140be823d048a042434f8c79237a1b62315c3c502fa08f415c8d590cb219343c88d5d064a0aec9c789368c13130c1508da0878b05f411e81090d4e1a8c34e82b9078a31746d78d751abe09146dd85d700b600f401f803b258e08ac6448cad110d0f2e60486c5168d0f1615c817d047a04241e2817d05720f2c315864505ba182402d470383220712322c23d1ab235c467d832924c633ec35386a502a626bc647462b848a05f2304c6a50d3e1a8c34e86a1007a00ec9638041195a102c45388a9078e22921e5c23d0212315c1228858857308dc0be41e7a75e1d620bec69f03ce46f40f3817d00ce33c46708cdd19ca1964326865707960ae467187a7064a0a7c552850509fa2a549d68a988797) (q (ReplayFast.packedGroup 6 0xafa374c08d0316018466e427d806a1b8c0d681af016e150413e83590ab610b4927418f8fb61f22046c08d1ffa026402a8ce11c8e063c7708207024e009c0358cc90df9063e04c8159031e42a41978835208a011437482031a1200b485f8641065e02640bc87410ed6095c3138ade9a1b4be402c4d098c822bea374c06104a21d543b380051991063e04c830b05862bf47ae804301d643340c78203040a411414886e900a2016401683bd217e4344675c56f03851ba610187a70c83048c03d418f82b233fc6759045031e1bb40288059005a0ef41d990bf21a243142b7840303d70cf41bd418f81424a2c68f882103d607a433b846705be063c15686e90c81340e19e837c99ff06240158ce486630cc457d4ce1811a338267dc031031233e6035935503d133867fe809919f242a4197883519c133e60ac80e701e63d7486680a1024a338404c8205031200d40f487590eb61c4c94d873f273602da41ac061040a06243aa408d811a20d2679c29d193920d67708093040e33cc7ae8129005e20d403586fd25f233e40288e4699f33b847ae802f012604a403586fd25361c4c04f80ed215202d41628c9c99e73b84049820701c2391c01380510dea1dac678c2530d9e094266ec1e90eaa4b5c3b286cf04a52fb60a281470d690236046829d00aa2fb48548cf11eba33748228cf3012e4a9c7234cf380c233ca67ac34306821982583c227160d33ce14e8d4902c232748f188f5048e434c20b90cf237a14bc20f84e7110d33c694680e10406391c04b816119d74aa464e937523c607a437993c697db0a740718f5d01da391c04b8029029f014492d8c9c811b2fb47238ce9208a02347ae8141029d0236822814f024602320a7c0451a92351c0a7408d8052025c028809f0dda0f14945806102c203643fd810d08ca1304281808c829f01ec03e814f030533a604b802b040a0624672c1e919921d62670d2a720892fb602a80e11eba027c5f68123028e058407790cd19c20364232846b08da433c86285210746338e21f84e099c31c6c93c810b19bf0b6c1914cdd840a00d466d4bed9a92351c0708f5d01da42a401d92cb00fa080c2ff8405080642fc01b8bed19b7062413f81e9035a335e3a28758999f04a46564cc9a5f20142661c0e31ecd32e623283a6996b1a442e84cb1884a26c4210474d8e9a490a656c09f0e4d0afe921874f23c6327215bc2b70ca60afa655c1d7194f4ae41cc42cf8d120b3a41dc75b27020c62352c16b0d4920de04c926e906b0174952451180ba1442419c061269120c60ad92888907120c242482f81964722416c06126bd20ae03193dc9053018c91a4515882e1452412c6a123e9208e0ad86d89043056c06c481f82b64e5a40ec05d1b85042e02f810a80df0174037407380ba01ca0f6c06103d907a603081e8821b017c086411180be0442035c05d00d50f3e03183ce879b018c1e643d180c60f42036c05d00d901c602e807083df01840f743d380c60f4a0f5c06103d520664198828900320cc40046db90621b6a3efc8310fbd1d1641887448e2720c438947fb906a4f22369c8350da51ece41a88188f2f20d43d9478b8f2e1e2a3bbc7970eed1d863cb87608e6f1e5c39b47eb8ff61faa3edc7fb0fb51f4e3fd87d28f871fec3e147b18ff61ec239ac7fb0e69106641184188677208c19d48139046204a3e0c8230f81200e41188028f3320ec3cc480f9076203a404c83b10111e563ca8820901b1e5440647f98f2a1fe23f1c7950fc51e863ca87a08fef1fdc40f47478fee1d1a3fac81d0fe91f8640e87e08f0320743c0473f903a1cfa36bc8370dad1e7641b879c8e8720dc3a14641905e19023e4c82d0c811f1e41586408f33209432044198f921062373c7c708310cee3cc833a802b1b9c00a46e38dc6005236fc6df00291b6e36d80148daf1b5c00a46d38da6005257dc09515f5328616e816306312ade0ac8ab6993b02849434aeb82b22baa64bc67b2449324e17e9218991f0bf49094c8b8cc647522b9c6650ae50a5e3348296853319a414c45e58d3a179217ac6a105e91a4e331869288bb199c22e44dd8d3e13722f4c69d0bd1137e34f84de89c31a7c27044db8d3e136a2b8c6650ae115e633285788aeb19942ba45778cca15da231c66708c5117e333845e88b7199c22d44618cce11822f3c69d0bcd17ae34e85ea8bc71a742f142958cd20a5214dc66905350a4e33482928d2b198c34a46998cc61a6234bc6630d2d0bee35082fa85ef1a8417b42f38d420bca322c3c30c89322608492f0990b19e49034c818cd2477263cc345074531d60848c7898e304246384c6d821231b2634c10918d131960848c6498c304246304c5b8212316a62bc10918ad314e0848c5298a304246284c4d82123132622c109188931060848c40989304246244c5d82123172609c10918e9303e0a38145181b101c35a4beda08a2c1e11286b48eab1d540f44afd82b20cc455b4afba6ca014257cc7590de320c43788a9e95d7017c04f812502152b7e2018420956f025c092936525012a7e04b92809363101c8e3414f8bfe08948d9414d829e1acc0a6489786061d5e2ff822a8b631d642d887568ea31d4409381251d4d1d4676581291e891d363a688310ea11d7680b81251ee91c9e030816305ba225c085471f82f20cae030873f0e76207441b875b0e4e) (ReplayFast.packedGroup 6 0x43f4297852115be060a3d3c14b080a01f2373c75906464a6c67944199aba498c63482c300aa0c2c6b5841919da388c6ba8f370086056c60687a6883335ac6ae926318d2337420c804302b21e9c101807b00fe048c0a4814b0806101c04c86e709fd1e9e04c818b00c207a496d8d350eb24b5c2bd862725f24a6c939805100b2000c016838b0842100c8c68cb9104113fe6e086b4883302640b6818b05863384022841909fe080c03d807f080a100c203815119c60c143768d251a36070c93e824d03a2273c14e85cb05b113fe0c58d1925b634d4348857b0c4e174220cc2c319c201140ac809900c235b4686820300f601fc091840319c61bb4379928b078a49f43fd873f256e05ec2c1858102b2028441084ff021a10643f491aa8dcf00b43d380508afb01841de80590dda4a2c93e87fb10424adc235846d08ce16042be88190dcd361614e82d89b030cf41bc4d7d80420dea6b5cd5d0316498c1618055061608b47118fb519d2038c0788fbb1e6e34640228029153e027410186ed0dde01ec68f9253024635aa6bcd1db038935d60c58029153e33a437686ef1f76347c929804503d207bc10192f500f6048c04e80b499c333a467081251ea135c633186b49adb2bf47cf4d6b83de4bd405a4d638b0218a48f681d29abf4a2c3874d5d811a3f026acc581048e44ca6a8c7fb24e1339622580b699bf47dc0e04cdd80aa02341168cdd008602640ac818b00c2039c6348c6719be319c6348043181a062c96d85b11a69337e99e937503d23036101807b00fe05240a58c0c99bb339466e818b1c3a027c0ac812519be216227fc4ff09f6342e06c937b021933960c580f319ca07bc16d922b057d339604c815900c21d643ad92d725364c0c93d873f24e64adc2bd8ce5024a027c0bd810d0a46130427d857b01b2342c232851b2341342e06c846508da146c1d3919699cb3e6c05080d908ca11b41d38f9299bb0a7415f460d867a0ea2116c08d0316018411680970c1a3374306822d012e02340c58d0b01c634e4103802719c9343604b818b25b607a469a87590b6e3432685c60d045a0234685818b00c203c468c82071d4e3c8404f8029153e0584376928b24fa1b4c06c92b7066611942368d378af60ea478b4d1983164b6c0f4857b0eb24be468c4d0b83161f6c69c8f75040e2a7c70081e895bf1304091810c8c1b1834116808d15be34dc6748fef008a025c0b080a101d640d46a8820300f601fc0a4814b1a1604246064d5588ca15ec1d44d5183164b6c0f4857b0eb24be494d805901b20ecc23283a720552166085885903dd351627886b495bf1834116808d031601547a28a9f0dda49f468f81d103de0a7466f460d845a023402a860d008a303c56f8d4502821f6c0848d991361351630680450316351456f860d008a33a40c581d1256e19d43ed818b00c23dd404f8a9f00521bb437786d31a3e494c2a081e903de080c16f807b02462be605a8af9016d2b7e306804503160b0c07180f115be35163a5924725ae1bd40f4871919c52b7e6748097031601840e892b70cea15ec68c86ed0dde347c92981e903de080c16f807b0246091c6a2809f005202d436980b72656150456f4d45878a4a2c7d0816101421fec06c810d082e119426085211f39346604b8a9f00b2338c7cd83b3237e3e4a306cce90c1a344e3ed905e8c1b33a40c580610586038c670860d1ea2048c101809f153e00a40b0807b0dda1b4c00d8047251649f483a80d9256e0cd4232857b075241ea67fcc0f0d69338e04b8a9f00a200b47c64ce18316018430682051ea2027c54f80290dda1bbc93e8d1f0da6494c0e892b703de150405a80b70cea0b7c57cd32b15bf10b4374c7990ed9183604b818b19fe07a457c8f50845b023411680930c1a3b2c70780ed1a7118361168087011a18347168d190316018410281e90eb234dc94d80e701e63d1481a809f006a036436d846508da0ccc1d1902a8c1b02343068c6918ce1ba40228c0f15be080c03d8ce100fd2b7e046860d010e062c96d81e90af61d6494d8adf1a2526c603e89b103052b7e0718e1d013e03c474280d908ca11ac2368e871cfe14bc2908183075213a467146e9831638d410292db15be1ba470e4adf9c6a08140f48759253615ec0438061013e00d436d833301b211941c983a91cfd1836070808d15be0234953860c9a87101c03f4d3f9b36366435a460d831607a43ac929b25b615ec043806101de03b43ed8f7520be456c04f803501b211b436d846522a20ccc1d4422d811a062c030860d045a3376765820719b908b60c58061045a383c10392db03d215ec3ac93752536058405080d9267a11941ca8e7f07520ccc19e86e3006639e2116c0ed031634e4103822d1a6934e63ed8efa845b062c03086cf0ea908a611686b1045134de3ed90168dd3038c689460d811a062c3068e2d0dd234d41028d189a6b4a840f44d2592da346e0e081970bd11ba63748d19a54e3fba374c6cf106909f60c5820525b609f40f4460d811a0154374860c9a271f6c72f4c0f808a08940a2807a8c1b319c634860d0406081471a804500f6303c03f4ce1828e3032306c18b00c24b6c0f492d726ea1d941298161267a16c630682471d1109f60c587592606074433a87450e264dd403080350b6209f2374c08d0dd22b7e07687db040a4a9c82f47db8546))))) (q (q (q (ReplayFast.packedGroup 6 0x15411c80551f8203b47fe9095216e140c77081270b62024415390448b633f047fe8ee1024e425485b82dd00aa00fc0738f5d029a333c434818505ee0bec134821b0381140e16e81590076039c7ae809f024a2bac42c8729030a00140c48713208a02d410e8838845b05ec036814fa5c61cea02ac05521be427c0a7910d0fb63f2a046c03504fe02d2038ccf506f90156046814f00aa43947e28071200a0564197822d1c9a140c7758027024e2bea281c09902b20cbc28180990b62048c0bc8afb0e8200b43b590f50e3209422d8c07b00fa080c201825121ea1d9c0168cc8845b40147e290e5065e08b42bec2a3193908b60ac80990e424a2c3b5873904a205e41018123024e4b2c7754071811a053c02a8fc5045a025c0388e4c845b02340a7805521ca3f1411687911c9915062c086290c29140e02f80250086011402380511ece414487a86ef013e061c13f92530e861b5c05c8359036113fe95c839c872b01ac05a87130df90d9692f81d6845b02340a780551f8a01c6038816101c23d9c04f9245135d01c615190e480ab02340c58055040e07a43ac9303029e01c41b28fce80e302340c58055040e07a49ba87010eb61cfc049822d02b2049c0bd80710a460b7e1f3841e80ab02340a780551f9e3af416f815b01320cbc41a8fbb008a062c0308755040633bc1ca8e230a0613fc79b4503805234221cac18b01320184197875504064b2c09182a3106d0b7e046814f00aa3f3c75e818b1f6a0b7c946820303d21d6415188a885bf015475e8fb5011a053c16f8e2319d23eec022818b1e6e2a7c3768d1f03d2080c03d807f028e33b4677840719fd0b7e16f8fcf01c23cdc01d818b013a0a8c0b492431fc61d2c3a792d723c607a406d820308ca01ec0c0851e8713025c39243658546490a16fcfcf05460e2202ac08d029e34e4116808d029e01549318c6905be056404c818b00c20d941ca832f0eaa080c27fc32f008601ec03f81230292052c57d802d0806101c27f439599d2417c02187a7072a01ec03f8149080e34fa1cacd99160d0d9667481590132062c0308365065e2adc3aa8f5104060114197807b00fe048c57d802d08063e321b2cafd1ee90b7e72f8099065e20d471a8045031601843aa820302b21904197809924da05e439e874126061dac95b85b104ad09f68d284172341053e1b2814f213e3f2c86f8ef300be09f4807815901220b7c729802712a90e4e1e2810c8663024466186f285bf039c7798fcb201e049c0488f6f02b2027c02f8ce325160f143fd810d01b2130423285030a4244ba153c20919f509f686f8fcb1de603b4729827d01c63dba13ec2c3031b04a404f8027011e062c02f80510dda1bbc93e8d1f0da6494c92192b703d207bc33a854104120b7c57c414f86ca0154046814f013209f47e28ebd0316081c0f4875925f206347e28ebd03161c1404c812b005e0e4a13ec27d054e3bac013812702b20cc2155c26105c10a9e0c582a7004e2b7a153c18b02b2017c04c8afd1d4e02846748ed505220e540168f1101d60a9c2b781c304064b6c69a857b0c4e1732153cf2101320564050881f054e0aac2be8f22872b062c02886ed251649f43fd86d310424adc1998465072a34da13ec27d1dd6049c726816d01ce053445381a3041608a44314cc38e7e3382373c6d102f109f60c5809902da09f437380e70ea2330c66e802f254e3d4266ecea7006e48b478846e7814205647078207024e07a442c82db0dcd330e1028cfb006a3a9a13ec0a1031602640b68adf1c1e039c3a88ea704fa4a9c76a4adf8132049c1c9c20719f1053e0468365029e3f1475e8fb50316081c04981e90eb24be4076818da61a388a0a7c08d06ca08b4775900501da3934049802700a21bbc92986ed2516017c16181610142053c06c87fb05560a9c56f818d030e330c09480b5016e0a0421486e8811b3f04046909486cb01549318c6906ca427c7e590df1ca60e4c66e900e99c71ce4670d39302f1337604a815900be337402f89558142255266ec18b004a00b4891840300fe080c0f492db0eb24b5c2bd92f924e646fc02c838b224d25560c580510dda4a2c93e87fb0da603644aa92b699730a2c0e343939f96437c0718f6f00520e4a606c0d924be076248ac0d90fd7478c36f439380be0584050818b0fd644c460680570dda4a2c93e86d301b24adc199846507262452606cd7f181a05140a38cb0981b32e40788047181932c620c8cb0997301f40788403181b44b41dc91228fd71fac02b86ed24fa356495b47eb87760ef4891912d080613ee29a841e883318cc35a4365a4c631a402a8419212a35947e28e4d00be025c27d8f670086058405087a70fd64144148836521fe2c1c0e1807b0ada273e0a486b486cb0a4402187a7012e35944e786ed0dde4a2c3fd879d01b22b7c0c28013000a2c1c03f81c907ce100c2ab90f507760d9256fc46524fa074c2bd839521f20ea48df833321ea00b436949cf8086016499283bd076a43d487d93a921f11fae0c3939900561bb437786d7251649f419980d903a611941c9857b075243e227dc0971f8a017c185809f0052273c8028159024a2a7c37686ef0de60f143fd92530e7e2bac08680b5016e05ec13082e1085613ec3c487eb0989273e7e2809f012e017c0b08a9f0dda4a2c1e287fb01b211941239101082e) (ReplayFast.packedGroup 6 0x2447da80ed1f9e1c141518223a4861d3c8f186d880cf015411c806683db088c6a141738fce1312033c18d0206019c0b981ed26fa20ea0f6c71d020616c4021805a82e71c7408180e10b61019e38e80b10206062c0c68727106e019c7078ecb1e0e039c0b981ec80cf0154081871d01621c9c033874d031602c4393832b040607a43ac929b0afa062c0f4875926061caa3a6c32b0442088c02180e718ce1d32393c7550b611c76081818b031a015438e875d0f1a498c3ed809f0e4e20ee783809120451f6e7a280911d4d1e3608180550e3a1e349be87db22791e36081818b00aa1c74076875d9cda32b470e45b1831616c23a8d33f03dd1c7609187510eba1e3438e934f1a711d760c588a505ba07bc3ac930324860a7c3ae471d8ea2048c3c6883b0316344c4348d39006a4b2c10181e919b61d6438e913c8ea3062c43987510656080c0f487592536079c452cf83024a408a439c0ed10d339b4433c2a9057d20ee3aa8e1c831b015411c818c8f2310ac26244ff89f205ea0c6c18d020613fc7e290ed02c6378a27fc05504721e420eac4ff03a91e460c68e4d10761e4210fc03f01c20adc10f89448f23063477590ed020601543c890e5053e3f1411d886720a20e3c8028127064e2a0a1c7c03f01c20adc4a2821f071e179a433c18710b307443a791e303cd20ee9318e4c811b027c04647919f8a039c7b392631dd604a4073823b01da053443985e70be60e3e2f6825a831b015411c818c854f19a433281c2831b06347eb8167054e06340818de31fad0d4e9b1806c831b0a9c081818d00a90cc62f885e8831b058492e82a9031a408c1a98f07004e049c198805086a706343c8816124ba0aa4050838f20d636b414e8109269e0874022823b04b601fc8bf84f50bee273c0919023227a013c0c580611f06054407b802919c60c1493e87fb0da60b6495b8415066612d441c418d8f22058492e82a9227a02841c7906b10763c1c0c68352907736b40848641981e4d3c10e8045028e096c320807e871f4974154818b00c200ac9cc86ed251649f43fd86d301b24adc1998465071e20e62bd83a922e10a9e02a8239054d1d363d386b48a074a2c93843918a8a15c2153c103054e3f5c71185031d7a0e447da815d05521c2479b812b10464a2c39c832d02f11c2601e805a8a070e447da82a902ba062c2818f3701ce3f3c193874c8a07492441143918a060e440768fcf053e050479b812302ce027406b871b24a602349538fba8a07140c1c8cebd0552059c1c8870581c23cda1c8c18b00c200bc04e80d70e361c848f186d7248e23d419981d9072215ec1d28fde8a07062c96580ed04063f3c0f4829f11550a9e08185030e1220dc1538e6d1c5a0b741968704906f062c093883393da408a384c78d0e120a9e153937d15151e360c581290b621d5650c8a288e571bec9214709a6fa39b22bec57d2279140e081818b0a0616c64f68e6c8a07062c93189ed1e0d0cae09192cb00f638b402181251c3907b677d82dd02c60a7c41d81ee83630a7c384410380aa08e408141438c6a1ad2081c5031c8e040c770808f004e42547e090b705ba058c2d881ed06561be403683e702863ff49f6817a8287140c7239095216e040c770808f0b620a9c82280271f8207b437680530df201b403582030e563d741f38d491a8e01540d88143083e108431a91c6836301547e0909502063b842818e47004e42dc2d8808f054e41140f686f900da1bb4029806b04061cac0d88f5c8e5707b4387809f199e02d405b818504f60d6c0e0804d217d16c67e090950a06391c0818ee1011e009c02a85b100a106c685b816305ba08ec86981b10306038c37d831f0d7a14bc86741b1a16e058c16e805f0f1a4e0493c92d7036223d22d8c1271ffa42dc0b182dd011e017c37683c51a3e1fec0d8c1ef001e044426081b086b314bc0c141b18476434c20b91bd219d040e02a85031c8e3f0484a81b11ffa0254081872b03da1bb40288003000a1c9a0f6c2dd078a347c3a0800f03dd040e04a805f024604949a78f5d208a010c0c4802b00f601f402882030dda1bbc68f874303da06bc08281030da6088c1108d491a8e1ad427884e70812264c1ac90be836306c42818e47212a3f0402a85b102823d7404f80290eaa1c3c05a827b10661c9c3954833830a06248228045043a07023aacfc1013e42541e2872b0e830b740b1810a8363015428190951f82048c0d845b180aa3f0484a850303631cac723934f208a00ac6a48d4705ba22943ac92f900ae16c485481b11eba1c7e94680430f4e088438f41b1914a1d643a2802b0312027c13f8cdb106606c4101835500f6011c85f45b19a92351c2d890d10e3318dc0c1825b0a66088465845b1877a03c4866421f843e086c2f4865d032e151414a81c68a0701547e090950a0616c47fe87190e5708e485b4725831207a466b81ae8e3f088c35a4719a1520b7419387191dc2049c04887048e3342a419382dd0e321bec050936e8e3342a419382dd024622943ad93810df63282382c1590e3d1c0619a83968b63015411c85b08c8317dc35a45b18a0642547e090b705ba16c477080e11eba0adc37d8129126a219c18082f68b633f0485b8163212a0b7428190a900aa038437d8f5d0142035c2d8871b208a49e49a78123021516c60c4809f006a1c9c3958cda8a07)) (q (ReplayFast.packedGroup 6 0x19cc0c7921e8633057418c46d58daa074a7ebc65b0cbe06827e7c33507560e5a7e5c18703a53f161fd8fc1867e0f727ddc09f0252043226ac4d502411ee61e786150fee1ee2396c2dd040e1cb40858003001e363a396c72d24f64dd437f882d000a01aa7dcc30123693ed626181109f5f058405080de9f43059c06f424f80c6175c0c581cb03a64b6c3a9824f0f2a18527cfc8130fd13e4e21886830cc13e362e686929f0b0d7c7bbc53d0ab53dd621c84db19de122a7b7c6b10d5e054c0a8804300fd3d9e12085e29ebb16d429d855b1ea30fac7a2c7c3100933a62b98571009a33a27a0c54503ea179279fc80f0bb13cde25c8cce9e67453c73383af22b13cc672090a5075e429a791d0912152175c8584f2190be201a78bc5fd037608c2788c4bb0d2d3c1e33c86949df712c46fa4ef3897a1a5a76ac7c91d9f1f4c2264ecb8fa61f22762c5f50d693af679f8f31024e3a7a75bc16d0259381670287749d13157473fc8030ee539e612f82829cbf13ac2558aea9ca71044726c6190fee4cf2723cf3b024e3a5a71ac51f09bd38b632e82989c470a0c70ec7770fa9383e2e586929bdf204c3c34deb9bd637ba705cf8502523c226f5cdeb1e8204a47624def9bde3eba702c7d3089d380621c84e09bfb06040a94df58cf61a5a6f9cecf024e3ee26f7cf3302563ada6f5c125024e3a826f3c1291d99377e33d84b50d2d376e7bb8fd102523bf26ebd25b01ad373e023807e9313265c4c4819f86ba25da0cec19d033e19826e5c0612679371e03f830700f90f4e2068339073e4bf41e94dc38a5a147a6dfc1870da536ee20883390b0a0e7a6dcc063081e1fea6dac16b258136be04980991c1536b631b825a9b5718dc2104b6f9b5636b436086c516dd36b661e86cf16e536ae36386bf0d962dc26d4c43b08fe0d243304da7887226ba6d0c53d0ac1366e02680708db31b641cb4d998bd617c41ee40158cb200526c9c4c30799363e103806b26aa4d12672c03719c9185e2eb86169b1b47bc8f88d898be21792388c3b908961c440294d75813a028474947118e2202da6b6c3371ad71b5c3774d6782c2042c9bd80d89acb081c0c593449abb01340114d59831208249a24d49831208140f44d47882a15fc1cc473388ee0e9a1f7c15b253a0372098c06907de1ccc0984d4385ae0a5269fc4bd0d3534e615090aa9a6f14ec2ae4d358852123c2274d2590121ff268dc4bd09de14da68cc2d71a27031c14a4d0d89d6116a684c67d0b961a5267fc43909b933ee052811899f310cc22d4cf38bda1ad2677c345074933b63b8933887032004408437786ee006c1c04ce9867e0de2671c69319bb193c2b9483b8b9620ea42fc7770501214642f86c510a1336e32e857699af172c2b84ccf89ca10cc22e4cc38f9a1ffc2ad863b089932b60dd8298994310c422f4afd9026177257cc65b0ae615c4026834106f12bae218845c95bf0dc42bb4ab7a42a4ce2545c68305752a0e30385da94531f3c3c249ed8a8a178a4e7c4e9135f045426e49558a92008a453c5490a8e008a452c43309b521e6327857690e70bfc35a4761816604c2106c761041921a617586b490cf1e0c397485983f6179241dc5450ae520e63e087e8906f0984173483380c60184411c53d0bb9132e21584ca8e671f0439947b58f564af492387b525811f6e03184110ff51e3600b81c08ebb139c270414f82f2053c0354755808e01f23a6c2910092071a3a3c16102ce05a47ed4727805e0244393872b90464a2c37c4727825601aa18cc32906311c963348665038d1c7e01680970776014a38ec54b0bc51c6627781568e0b00b41d786fb87321b6608780528c831904716808f1d95190604a80911c1d16c601d807c8b3b17fc205457d89aa46ba1c7c06b029e05ea195c0ab04d2046213fc16710f1087e21c84e30a2e136a0f3c0a5026604620c6c119023a02b426d4109840a062469a4103804e049c036408d8b321674330407589e61ad2033c349068e198202ac0550206063403380751c9a025404790051dd63f146b38d65011a1904828408d8472061c87682a910b101d6033818d00ea401404892631dd501d607080550472019c7e280751dd63d9c094802f02060154876809f0552079c38d872124a6491c05a81d104f606140c3905101da00fc10f81c080eb038402a810300ce3f1411c80ed21ca43b414f8f6700ea048c0849051030e02340e8927d0e1d0426076823b071d01d607690e5269e4b2c828820303ce061c01a827f035a1d1c3904067831a021c081805500ce042404a808f00ea33b47da8ebd06561c7c79b432b84723f5c111c2a9044501d60c68067011e040c02a807506550e1e3fa85128657286411c8f0680eb015411c8075031a019c04a8103031620cc0c5928d040607a43ac929b2606490c07186fb0af901d602a823900e9021667a837880eb063403380950206062c042807520463d1416e809f005207bc3ac92f926061b6c1998057256e0e1c2bd83a5205501d60c6806702060154084832b013e00a450c8dad00ea190483540759b5a042404280870b62006c02391690db245f431b871900ea096a36cc18b0776015c376928b24fa1b4c06c92b7066a119441c45b19b5a07b45f685b10e3245f22d8c07b00fa080c20187250ab245a2195c8671f05019e0c680870206019c71192631d7a) (q (ReplayFast.packedGroup 6 0x23a447e80b317c51b1e5e986c718622c4429e8a8297a72c3c5658be5187a23fc1308837058e2bfe05987850ee20a0a53bca770d821afc61b4a77a65a30ea474cccd19821af466a47899032204226cc41b0917122c36086cf1499122e53b86c514910b9e245810109ce1a7c1e181f325ca08fc97082e70cca1ad41088213030623a43c484d907e215dc32785431eea2bfa57ec4bf01ed2a0e41b8afd0f0d1e260f18c1d184e20dc3c287870f121dc4409873517a62a0c97f4bd384c223ac5e98c2916aa02cc1878283025a0cbc7b64c2796061b1456c4c1d984e1b145a94aff897e29a602d80f691d328e452188e90d9629b2474ca6903c60f0c537830f05ca1e1c4098a8314d613662e583f10af10b9e97292e1047e0f0c26c83f103c6040411e82e725ca4b844748aff18421afc60f4aff8a7a177440b878b106e2c0c35f8b0091d32f444748c27183a2bfc5cc8b5301660d7c1878f7e89b34b940c1869f09ce13641ea93010cc61ad410892e725de090431c868d01f14c0696d86c125ff1b3c5ac52db98521b145aa42e79472299c534853d0bba205c3c582e704ba099451982c10cfa4b6a97bc49b093a2e823f2c0b308a61f940965191a322114a978c1770259122e24586c30da22cea96fc495178d3e5635f8b38891707cc97283f125c20fdc27383d50d3e0f9c101848b0c86479c35a821103064b747ca86d10d861b245b94f958cf64bbc36892df113a02cc7a38fa31ee23e540ba8171082648fa977c68f00b603d296fc49b091e2c5a96ec6d10d862932245c425047a4b94970823f0d3e122c33286b50426060c2bb85790cba150c2e582c11eea4b7a245c425047a4b94970823f09b21a7c0c192e725de4b743568211033a0904011863901564784160848b25bd4b7634f86b525ba0e8c25f8ccb194637646fb8d0f082648aa96ec69f0d6a191c11e8f7525ba18dc31885a4a5df12342418b8ca5cf198c35a92e704221724975c2410c714b9e0ce85550cc202ac01152e5802e046296fc4bf25bd4b8605280d4971b126c24e848f17194b7e16c80f8a5bb08cc0c981c6a5b729b435f8a6ea56b126c24e8a52a4ff292c903c6bf14991ee620887b8871f02441c7422d812208b26c7c0931b1d3d761ae8f5ca3eb026493f422382ce088a8e6c65d2569454604f91f4a27b00c48e64fb5a27a45427c9c1651f693d063338f929a37060468d4d678142359a6f7c099271920ae208882a90531034414451582d61452689c3051a2536be01792069b4f17cc7a04d2b812e36ba68cc3051a3127b62748da6907717d441d481d811e207242ec2691a55216e2f789ec8f4f010c3d3484d90b6213442e92c31bde20ca96cc5f90bda17dc96ad2d300fd26be1f083df00420d2c4d78200a5a7006c1ef52cf8b0a1b52964c6b10d5e4b1e08a84dd0cbe47a2961c05f00c220da95fc47727414aee3608842841b083440b52b98ca21a4a695c2fd05e51b6600e8017038d00066958001001a1b6295ac24105f54ace0c881e09b3336642f252b18cbe0af237dc6ed00a50e6e19a839a8dab1bec36a52af83160762956c04901a94aa68ae91650bae439a924c3611b41382e7058fd89bcf49246f38fb6974f13ac22e4ba5974a2e9c3028baa974b182c3038ba4a54b25f42e089c292eb0d841af897489ab02b426a52a181160744440d25f01b921fe43f888306c2220294fc19303894a763308cf52533153c01152978b1e0e9294ac4d70a39336e1818cdaa5270b5c34a43d78be215441eb85e290cb218c43881a910c944c6277830722614a462c281d2a51f13d40ab47458dfa1d140d7528989e21182943c6490c86122a942c13500f94a06215844c845b00bc1165275830e072a938c52b24df130428d526d89ae046a935c48b097d499e29886b4a4cb14ac28f526182b602646a65257838215da0a7c12b0122053a410c46510413b8602e80631dc1494626083cca49304ac0928ebea48b0fdc03e52358ca2197c160522b805e01740ad920701224b3a912c16927c1487e1f891bb2433333c1bc521586be12448c75213877636f2903c12b012201b28fbc683058147d60178129016d1c4e3898728845b04ac11651ed88d63a028f5c57123bb196c23051d98552207a8eac67f09154736105806ea393150c2b851c38a1e1fe439151b58966107a8cbc18703a14656180811aa3231f543bb8286a31b05b407a5171812e1fec6a686ed24c945a637680509cef0ec41db8e76a2a345448c783bd232145461dc83bb233544f61d783b50766465273ece83075639f2899c011073d44c62fc86b4a25f056c0bf51278066081c28851238b0a44341cf800d00223532886c7a9257a478c960800901b144062a18572a1ff196c32784869ffb19a47fe50fda5d21d2a2d5d27d03a5169e2d5864f0b4d43e62788aeaa1eb056c74a4fb3804e48ea764c4db02353aee75d8fb302523b2275dc12b024a3aea876c3d90bc5439615483eea1bf119428f50d186720f322b1c1a90ac542fe2fb85ed07bd35ae6b580528df7004c00286fa831f14fc0c750b78bea15c284fc53b0ab542562fe86b4a0f71f4c8fe505185aa1a5a382c3350e0940ae7908d36a0474e8c12950178b961092807c67d0d2d401617e86b49ffb0c148da4fef89d21ad27f1ce1d2671336e2fe81bb19b60a4a7efc5fd0af13f6e2a185a8831f) (ReplayFast.packedGroup 6 0xf0c342883f19ad213e96983df004207c61a6833f24ad063e17f818f03e207cc4274a77816623fe40a88fd8d962d8a430c85513b2215e362897090ab1b2c35f897290a7201440387770fa62134142484f84b20f7c117801b00f9213631f845090971f4c2294849a4923d141f648478d8a23f4560481592021b1445f47c3902a1f0c1f54845965a1b145e1483f8d7e1b2c9038b2f11822d841b080b30a7a208c40888010f9e156c3438452907b0cfc1ef48338a8617142b948178882045c26e47878b9233b21fec36123f90b961a283de83e313a408a8a76825f04bc17f81f107fa096411741f185fe2c3a0c7c2ff0d42139c47f412f83e21a7c2738787031e04bc95d88610d8a214a097c12f23264b72097c18f03e620fc0f1812f05ca106c42642e58da21b0c42a412f80be017441e8849108a20cc40b87370f1604bc172832d108d20fe02f805d109620fc42b884f0ec2219c9614d6189e20fc422d843508660f92439c6a110e516e62dc89be982f19fc2d648cb8b7616fc465461188b6117419f861097d314045f448a3867e144625d845a831f063c0f8c51109ea0c1c03c8c17114604840a9818116aa17748c981f0982f0c1c27a86a10d6a198c5b784f5060e2c3e35088ff8d6a198c96e45db8bb61b1435f8b4a8bb72d343658c188a23144457f85110bb6078c1e1848b11fe1b3c3608b4d1182358457248ff91fe1b145708b491ac222f247fc8ff182e358458745118bb6144496d8a82a5bb106c2ee52db9efa16bc0f183c308362d3c3638b69246f25ec368895c8bb7176c17f86a1056e13b46b88f95a46e1b147ca523796761b2c5f345db85fe1a842ed8b6f0cc61ad47b9c4ed16a9176e17f81e3246e106c2ed4cd7a5da1b1499145dba3de1b1c2ed85dd8bba177e36486cb0d7e2d622eec5dd0d8a1b4461545dd96e61b0c5ab45db85fe1a841e18d7107f24b6c2ed86c50da230245fb88ef085602cc2ef848d089e1f4440988230bba2d3c29c8cd68bbf3214611853f0bba20443e7844f09222e722edcc3d08523dcc5ac88b7168e14142ed80b3098a113c3f4848d102632142ef8b509ee71b0c4608b4d01663dca2edc7d10f96204c90485db0d6e131296dc4b5091148de3508a2909da35c4903d2370d96481a91bca790d8a292a0f8c079060e13d46b881f107ca29d4905c01b038d47262768d70a37312c48dbc67b0901358608284cb241a20da622c7d3100914468db866507ce080c11f8235048204741f2801f00360d3419f80d500b615dc10a821307e610646248c4518e2315c62092f3246e35840178510a36f0f948d5c34d067e15c28c9c5cb1efb08d49754f79893a127c5cc4f73a356482c69a4f6d8b8e150c6764ecb8b8e4722676c6790b4533363b8828699830b144a44b79892e12845bc4c39887a19825b4c53d16d23e12619c42b0996482c2264bff89f246625b1c6bf11812d0632186b4831f1a7c273818f0f0f0c1c3c386b5166b198c5b747878f0e139c59a478787aa2d0403c830709ce1a7c0f183c30202044c5b18023046a08cc0de841b236e198c3638be517fe20dc3c388130bba14f45a7cb4f0d8a1b446104b4f96c21b0c5a74bff97fe30be36286cb16212ffe57286c315b12f9693f8b71a5ba1b145374b69870217725b1c19304b208ca5a0c4e7022a2cd68dc84dc831f063c5418aff95fe2cec3608b3695ff1b143678be49507106c15bc2b70f131b143688bd6856f2cc43618b3a85572f843628b34831f0adc541823d09ce1374220865b0ca219242138cff07aa1a7c0f183c316d230e457f82410f120b9c01181930aee0d441d185ad04061ad45b886c50d822c7c5708b4105562d8c24882610d76063a5b8cb71185e1b3c5918b6717fe474a617cb0f175a30cc5ffc26123fe14fc3398eca96e32d143678bfe8bbf14fc30785de8f13078c10186b516e21b3c3628b0f17fe30bc1308bd30a7a30cc2ee86730f112dc65b886c115c22d045ae82610cde14f440c88110bb92dc65b091d3168a14f413085dd17a620445b3867310312d565aa86cf0da24b6a5aacb710d861b045aa4b7196e21b345ac4aff87aa3304173802303262bfa660c69f09ce08f41ea82030d6a084420d83f10746090431c85ad0b5e333436886c517ee30846118b0319822e72666cc3d199a1b0c5a78b511636183c1c6835f232533365b08b2323a62d9c660c53d1f0a0984339924e987b2d143618b3c9873122c61bc41b14534b7453786c514850aae5708b1f055628a48ff4c298f9e1142535c6cf0da229aa60eca4317c71b345244bd3874616b25b4c6c708362b2656486c518712b269a88b688d8f2b243634aff87e215da564c6c526811b1e3638b529507139c53bc4dd0c921a7c43948fd858a39e2474c49b091e2e22363c6c316d90b9e1ba81bd0aed0ade15b82e689b33dcc7be86bd1ef10ade08084e70d3e078c1e184d903e64b9411e841b047e4b8412086c70d6a084c47482b70d8a1b0457088370f0e0fc440985dd0a7214f42bb8b5c856f040453b8b0f17ca23fc47e883701660adc3c282c319d929de08083c30d9e2b9441b83f10f0e204c2ee85390a7a15dc5b048e991d21b149a148fd961e2dc45658be511fe098441b82c515fd23a65b68be1161a23ec05988370f0a1dc499c82c3058a0adc56446c78cc6192c3218665058229dc36386c10d7e)))) (q (q (ReplayFast.packedGroup 6 0x1f0e04185f90bee255447787c310021b0c35f86c50bf227f43e289f69003020c47785f90bee25543e189ff0bf21b443658a1d14561f1625e8c848f8717dc17285f50bf20f0c44188010f862214541888c8f870d842fc83c3016622cc35f87c31ea20d8429e85f90ab616bc3e2881113b6244a3e2c7710f9e114c228848d0c7e1a6c16182828f871f0c3e248b38bf2289c2fc83c31eba281a400c5f70bf2283450789db102220044598a00910717dc2fa85f91416288c4418a1f0166276c40887cf0d7e2884501835b23fe114c2288a15091a109c8db4a8393b620444008b0e92ab1abc4d792c891df247c3628932908f097c33a8798831f15e42b9837512a9020e0c78a8301050a0612f8280850f39fc143418f8106063c47782f58602139c08a884909ba197c11f82f48cdf1974412418f8106106c350808309ce205c0c7866507aa0f0c51485dd0d8e1ad405985cb108e2d7c361866f087219ec67f869505de0b0c33085490a86008c5a8837513b615e440881a3199919be3618b1b0bba172c61e8aab085219bc2488a99089e097c3e587d50f321ddc5ad4b5f908e17742e58a2901662ab45ac85dd0b9630f455584291a6a2a943ea87d304be19dc3bb87c916b70a1429c81a30ae5211e2ee85cb14522ab436286d1173a02cc5fb8aab085212447028846955b12d433d869295570b5468448e38cf6383a0c7c08309ce063c47188ef88362276477889d116d23be36286d111dd282604e926091c71a84180811516bd063e041818f11c523f639a8eb691c7106c363483f8d0612120c7c18f010630dc27388e311fa289446e883f0352106c0598a57050a097c55286c31531237636286d111ba06a420d86d10d8a02cc5048846944b14f40598a25107e06a496e867d14e2106c52bc773100636841af8a570d862c6a538c287050a0b0c31f86970d2a12342d7844f188a157252bc7731006368451ec35f164520fe35082db107e35c48e986c3083627da41fc41b107d289636286d1142f106c4de4a098ee6200c6d0835f173923f620d8b4e91c71a1496e48dd8836287245dc5c90d2922ce2da8f84909f0b5434a480f84be0b141404561835214ec12f82c51e4215823c3c3ed1e8a1582106c36100d21efa041c20d10921e1c04186bb91ba1b144594083831e213c3c3880f11761b141068849031e1a847ca82b713ea2c9459984e307be01a40d48d710042006c1a580830392137476c82eb0d763b4245dc787031e083440788491766284c5ed806903522f6c5d983df0042006c19f808303923b4c1ae8b82901f29843628a3e8f0f08344248787101e225647d86c51175203e0c7884f031e08344248787112a23f440789f891a706a41b08f512491203e1e188b111a61b1445c853d03520d8492483df0ffa008400d833f101e072483c86b70bb1234e45882e5120223cc46081a906c21b441ef924911de008400d834b067e20140e491b920e641e43e988e3085211a422648b191a61b1445849f9911a1b1443d48fd909223f244ac8950d8a223a424c4e906024b1a3c3c18f109e063c3c38a470166048c1e1884913f227ec0348a090d8a1b1c5ad84e306c21efa504cc2d06c21efc27186c693f3063c55589f317762f042718a1690931a1466b4787831e213c3c3483f94561b0c50d47c59456276c51247878f0e02cc106818f07861f144fc86c3147a1acc27184d123d209bc41f8069109226d241fc6c3107e28240d48773100636841af8b74947b063c3c389f90d8a1f141e18a3d0166048c52b806910921efc1ad8b1c94af1b145948a178352205c0c786a1108a35c41ef802100360d2c06a81c909ba3d5417586bb1e9527e63e283c3031e08343c380b313f21acc26891e904de285c03488491389285e5df8aad03521dcc40187e51b4127e63e283c3031e1e1c0598123102e27e403488490f7e0d6c5d149f9977e06a41ef802100360cfc06a81c91e9a1f961af8b768f8b063c3e284e312361b0c48747c5831e1e1c1e18a3d13e602cc09187c50d8a27e41b086c5102e063c35089fd1ae20f7c00d834b067e035426e8f9105d61aec7bf47c5902e063c4f980b302460b943508a2b144635c41b089ff0da228741ef801b06960cfc06a84dd23723e2c7c8810105d6285c2348f7f065a1f923dfc0b307da1efc3e287cf0e6e11443b08427020213724f9ca0f0d8a27ca51ec6cb0d7e277e9188b2f00d22d84424c1a906c221223c3c18f109e1e1a0f8c021003607c24edc53f0c1e17623c3c18f02460b941e1920714e214f451e836113b601a41f687bf0f7a2004407855b0bb2180c04083df06ee0d347878f150f0e15fc35b8a7293b7277c36289da947b295c3628a3c94e329143628a7096bf137432486b4841b08345b18f94961f21949244aab976e1b0c5e04a09955a1b0c5558b0f14112ab65078aad161f06a412f8284907f2ed43618bbe870329c43618a66841b063c96a8b63041a20fc1c088bf09d20c0408a8153030217721c0c5dd0d8a138c1c08900907f063c5b1884f25aa078c1e18cd70bba20fc2718381860204546fe420d831e2d8c42781e307862c3c1068b2d16d6292c5af89fd0a7a0d8441181a907021582106c18f161e2d8c42781e30786211466b92070d8a28ac61881a900d208344114b638d420f7c1a5841f09c635c417884dc961f048c0c7884f03c6) (q (ReplayFast.packedGroup 6 0x18fc26346c796960b1455c467184be19c440c40c5818a1772300d20914c113163cb86f8885f17dc3e143cb8cf222ea17ace1d08a10a1e536876c841b19dc12f87c882e706a448d4155988a4922062c2f5169e0bd41068a1d2436055406286c7079628a4469817309e60a1a0b9cb2b16aa1b1c15b837708560d841e38da10ffa482426284f700d20d841e381c320e9055690d8a1d041a198c17a83010d4205cc27986b50c0205543638b2b0796146451483c700d2070c217866f8d8a26f2217cb3d16b21f94282908682e7486c50e820d0602055436382b716560f2c21583c702e609bc33e866f091a41420b9c53d14520f2c21786c5167a2a642828172885f10bc5ac420d8cc60bd418086a10d861b4410684f30d6a27ec3008155169a2cbc36389ff078e486c52681a914de0a1e64b82c3050d29be36186d113fe29340d48b4d187a146427c80690386421a4fdc20d09e60c0435089fa841b1b443618a1d056e055410646eb8dd61ff250ec3010d4213d44fdc81316a90556062815493bb23d43fa850e82e727740b9442f9812287429e8ac117ee10bc53746e9956a0c44604442f8352097c21786770dd2203a4f6c077251d03164f6811509d21a8444383010872045433d8825096a03141728486818b13a408a830107aa031450649dd84be19dc40c49cf895a2baa143c4ad135e2bac1a880b1050d23ce06484bb08b9204e2fb8d7082ab045418081550cbe20920aac51f139d0316062807702a91fa61af87ce8887008422147cf8f9e29823e8c1a905011efe2568c848cdf0f1c1b0928118661f4408088130f7e47a2226c06707510bd62ee82f5109227ec18086a10d8e2d5415b89dd09d20f2c2158b2b078e113408091b10fd2204c3378c33091a2cca337cb5506a2297444188f2889b486c5aa85cb0bea0c04337844c9667321447989bc96572c9c3628bb896531b3c60243eb858a259a17ac9fb056e212417a83ea964b14fc76a43eb8da21b0c106c6c7041a2cbc1f58b22963b15c402681c0961f19cc541c4291da90bd62ee8301022a13a417a88250cbe194c27082e50a3e12d42434a71a4a61e92536d209098d1f3e3f387cf2501276e3298694889b276c226857285eb045427482f509bd15d62a18574906717d441947c18bea15e2226c04d19bd0fae21583c709360d6c22683eb0f821f42530c42b098d297e00c802106f129765dc835b1739296e1b6857694af0b2c5494a55923a0b2448f4a4f97ae12845c14a2f945e2cc251eca3d14a629b424d8a5e947b28f495a84a1149d28f6528849f14b128be2508b1494572894513c947058a25c2512c2cb058e24da511c2cb12c1287e16589ba941f297c51f82c9145d1e1e3c38b8d16f2283a509ca0d05e506860fe81a08f0f287c3c38a12943f2f145ea849916f528561d185a694272e6c2488bf4941f2f2c24a8b80941b09d413b8022941715240d04a0387ca102a500c0b724aa05ea4fec6651d8927ee33283010d4213cc35a85f5109210724fbc3c707d527d62e3869893bf171c78349dd8bea35c24edc66f0ae126be21884ad08b5228e1d185a8909319942fd87c2869b0d342b842f589d2212417a89ae8a231a840118275253907c62fc887280d307c4034851111460f824aac4fd17d1228e27883e50696228a288c069086613940f8851111460f7a288c06903e20fc427284330a2123ce36289db16a1237602d80fc91a706a448748b98b9218842d386bb846e18e20f8c1f10d7522ce28284fd17e922c62828bee912b0b2c4b94891867e2236025837a910b1b4447648838bea150c2e285708c2319fc3304287850e36820f8d2dd00d210cc27284dd0bba0f7c010801b097218420cfc26f06420bca097c5f503e101a60978069033e0ada425c26f05f5208e1af8f851d9e2012408c6b309de046c8f447e58352241a3c3c6cb09262cf2097c12f00d217dc1f0420da7e63022097c069033e1e1c331812f041a22743e1c6a11f711ef65d786c317351e1e03486bb833e1772155c04d06f904be0978069033e1b1a097c12f00d20aac0f883e48557083409782ab01661aec36286c308362d3c2ee89f70a7a06a452b828514e2097c33e8a988d77083409786bb05560fcc20d8b4f0f0e28940d488dd147a20423c3c9ff0da2287235dc2ab00d21a1409792dd0d961afc1e183e303e2277a097c069025e0f821f6c2cb12d10aae61b820d80d20f820cfc41b07c1020e32186470b4501a610682ab010617e42fb8955041a1aec1f68083041a0f0c3de853d0f8606a43f28069033e1e1a3f2c5f717661b1459247c38bf2284c36289f48f7b17d45ed86c516650fb604185f90bee255410685f525b20f0c4ee8a5514ba22445308a5b00d214f41bb8a4f06ba0fb478a87bd0d6e3cfa3dfc1e31045083604185f70bf20f0c4aa87c3112a17dc3578a470fca1efc1068bc10d8a2caa3dfc5f70bea1abc5dd80690f7e0d6c5cf47e58bf227ea3e1c3c311de1f0c3f288d3010617e42fb89550bea212c47986c51171214e711845290971f9447787c3010617d435783c300d21efc1ad884b0d8a2c72425c0830d5e23bc3e187e5078601a43df835b0bea2e8a3f2c0830bf217dc4aa88b111de1f0c04185f70bea1f9442581a910220d7c36285f71625212e3628b288fcb17dc2fa8bbf03521f94408c0b310a63682400c84b1009) (ReplayFast.packedGroup 6 0x1a0c2434a01813a056c500532189c613bc08d531d8d5e1acc117531b807601fa98bcb0b067e05f2375c42b0a7a0d842ad83c70dd54c3e72f84eb09564816025845a9f5b47f4214920485c30c5c13282e09da3152c7684eb5a61e3ad40948fac99e3082c04993030ece33c298ac5fb0af113ce2798460a627187438e530f82563ad2985d13b0b06428a655c669052a1a9c3304b678b0632aa56ecb6715ba0c5c54e52cf882a4b3a4f9c20907d227ca7d8c4f108c53b1e1ae855a99b312dc3494c7f9d8e33640958c7e9d8f04a40928c829d733ae409481251d8d3ae675c812b1f613cd679a8ea4a6130e8c982c01b00b53d0e7548f39024e3d1a79acf43024e3cd2761cea31d323a9420a8187066a0eac6534eb59d86049475a53018756112c4624ab993862ae449852ff930a270c2de89d48e8b00c4105874520354bbe0158052a5db1cfc3b4438b87161fea035c02700d54b9e260811aa5cb12e429b52db8336378a96cc5830da94b5623684a2a5a7009c02952c984ca0b8a759c06100be3aca41ace9d1d2e20d474d4a199d423a4c74c8a191d354b1e010801f04f233d2920c15b2482035a961c127006201b295dd2b5214e0aa489d52b585460a8485a529d8bfa15c294cc5430b8e15ca006c00d0026072a83cc5ef20f14a3e1ec875ca50702cc73c5023812e408c0294cdd895a1a4a4edc9db05261ac466e525784d6008c05e8294a4ab0bf414c52498d3e13a46b852318cbe194c24247f18a1e043493c87f099bb337434a520d809a2bca8fcd20d098d474e2c2858122ad1b7e19b80390dbd46e60cd81e0a36f05a42358da0a363104c7e751938e36494c05c514f868a47bc6c6854b075145062068339072d1c460148710a27b05a4941472b8e5636ba887c52b083d421e1fb807d00360f7283cc5450bc91f363e687aea0ef0aa489f45e18bc20f7a83ac09700a5000604a8000a0c30c3499b505f882a061c6535051885211ca826c47121591e661308798a07339042c28e5c90b317cc42c4f858cf63e12768c5ed1da1031e18280c6966713a459948f389e623ca173c5ff05cd2b7e2fd8adea037024c89e4cff89c633fa513c4e9144d2f2e2fe8bca9bfb0bf46fe4cf989ca33e27dcc67d05aa3bca729c0631ca5329e2c28ca725213e7e0ad8da09f231d3c37993d89da73b4c0624f8b8a9a0e8a7c2c4b10d253de605993389ebb0c0c35a4f5580960de2746c4b9174d2d6e5ad85171ef22dfc2508bd09bc738947ec8de31f8530ce7da8e7b18663a32604c3a5090d295e52b8aa5058e2932164c2c9181229027a6c83f0cbe2a2a604c2c7152d28c619c8c0885930b2c1648a309e97194432980ae9e8b2b345b982c514f13cfe2a3836f0ae12ede5db911b065e4092396c0930e593cde2bc85730a8e0de252bc2c9059628d2507ca57141d3c8625990fe9e2b28bc3628a4e886f10cc21b812087c70f8c0be4bcb8a9206d42b948b391662f2c6034c45988a2dca42bc89510ae3c1e35f8894925324a41e3892299ff145c67f4ed983021c6248bcc57122e3102769c6a106022d7a064c0c91e6d3b4630e85e4987319fc61c4ecfa272452c35e914e9d8b3b148708ef50412415a762cec5040a082c7764ec59dae081c82949e186220c3c4f04e359c0238d275bc5a7167a31e2513c113144d285659e8a14825f04bc1ef4e81846a08ec2f24e23a0c23bf4105910e97df15142b98bef1c1f01342b84917847e245c1038c529c0b064c1004b1d8cba065458e4dfd84d20a523c6c01d0f192bce19f802295cf2b9c574849f15e52b9e24e8ae69b43027406c4d358bae07a2585cb0b02f934261a583dc99db011403f4cdf8972118a666c9d90d9625ca660cfcd06523eda568cacf06b62b4264bd0391d1a207c86b4c4596220c345664c3d891a12243c34c3785922522619c3ad1d012826031841114112b8e4c2899b093626ea546ca8d15c529f61878a7c985b0ce42bf8c098bae1ee2602c94912b60c344b94be997d24ec449b4bd797ae258a511ca2312492b9e2508ae697eb446c836820521dd0306060802297df15142f4936d0ae509ae135826d004509c61388bee9437011c98d4a05940a286c24d8a1097df09cc0114beb88e242725f4c311062e252a5ebc2cb124d2b8e571831715452f2e2808bea978f044c270447988f203da50fca1f12552f168568e632282476480d4895926622544ec4bc18d86259a527cbc51782293a15ec6830579031e063829a95030c3c1888a80945f28bc5908b3909362d5a517ca2f093e127458d4bc5975e2f9c24d8c2a9783127c24e8b9c977f2dcc591849f16752eee89f910f065240625dbc325064e40425dacad3062e2a4a546c311061e2a325d6c0a7015219825cfc5f30d3a1ad2427c67d109d2e6e27484da971b24cc660897296f3098412f8a8496c7172c2ee4a1f943e259a513c44109b928965128a2712612d7e27786b494ab347c39c4a25944a295224ccb2309322d1252bca570d0a0b1c5074b5b96b6127c2498b8896b72dfc24c8bc687eb0fd435a4b3d8cfe1692599c11509c12c7e3628a78957306a448c4ab5a09a41942eb905e8b7716fc2dd8982933f10a44cf484586c22112503c6c5140d29be5d686c5163d29b65d786c5164128768fc907693f71b144b048bb8d8a25922ecc5d91f3e132240cc67f0cc21f262a692988c7f))) (q (ReplayFast.packedGroup 6 0x62c1548ba983b2497c7d74b5b9d5e105420b84111d4a3aac75383a108ee3aa45ad854b1da2366428b842496b711dc17291ef21f2145c2128c85149e184c5ad8ba9184a126c5ef424f8822093a950c229040a24223d5c4650f563a9454d8ac325412a6e3a5874f25ae1d0c8f180dd01b20a8c154800301423a84953823f1d2e3a6c11c8a9b1d394a867e592a08f5711942c284150f5636ec55b839f1d4e3a8c19983f100820de472f841e8f571ea43d591e3248e036400781d2a7df165c1d253e9876614ac75453e7824604629f2cea723763a8a9f1c15d0ff54f8603092c0a7bf019c1d15259a4b201626aeccf51ab94f7663e8c7b2732014474b8025032200b40118cf51d45244674d8e971d3a08a41028910a7b710549eb53d982ce465e1238ea0a26744cc74c80ef245a3aa47518765232e4a869538e96a32f0a8c0c3919725421d4c3d68fcea26744cc9ebc2451d5d44ce3af80ed1d3e44cc74c80ef1d5210549168ea31f9e1ea48f193d905424f5a9ecc0dd02ce4f5e1218ea0a26710542c282a303ae1d3c3a991e30f5a44cc06d53d3956e16143d592471f951d7e236875e8ecb03b474f475f81de3aa212ac5d700c23524102875f25ae1e543b292730c2e0c4c12a53bd80c24ef29e8c3f110794d161f88ea29edf17dc31c4ebd89ae47ba75ac23f1d35358e3148581047e3a6c0c592b71ac61d4c93e82050f2a1bb474b86150baa0b941f88ea30e3e4a9c7044b0982d6058c75584d71d252c1631091ce95bb14bc28f4adb80b23822561c57b27752ade2c28335082a0e7a54dc189040a06b49a28ab7266d087610e8a1a951317dc7b74a879d6a3af24ffcadd16120c3456249ef95862d841868b0493cf279c54d831715b5279e188830f150d279656e8311061e2a224f1c47b08ea19824f0c9e113c6279c18b89fe93c327844f2830d13dd31165468c4495332a6418b8ad8a79b04ec35a53cb967222fc0598a4aa79309c45454bbb80fa08a25dbcbb717754f1e8f186dea78b0c9c4b553c38d8622529dfc46d01b94eee02d801b07494ee60279220a76f1c6c96b882ca76b010c06a486d8cce19a4436534f8cca199c9a7535f8096035227fc16123c649ec39f80d909fe043224bc6630cd20b645128d9c89272484331849726be124c4dd44978cc6199c2478497133521b64368976a767198c33482d9144a368a986c08f26194ec60239348a74700441cb4f499e924e8c34953af899e04729d6cb1d03854eae1948a9ca75327349d3c6c512d54e8e25a851e950b0c3c1888a84a73b1b145e0539b937a1b444b949fb93f626729cbcaf7272b1b443618972968b02ac08c4af78cde259a53ec31114f92bd65578af5061a2cea559caf715660c345a253938d8a1f9648f87e512d14e3e3628968a71b1b1449b538b92ba1b144c34fc18bda3a047d5c61f0c713d2633d851e8217028437e86f90dfe4a6c1e2873f193a4f6c0854f43897a12d428c4ce999d20dda1fcc3f9099a3f02308c4310c21379e6f38f429e7719e43494f358412081c7a44f2d8ca619742d14e479c8e3cb2760cec11f5604a479d4ebb9d763cd22acce970ab23a8a9c4c4e309c14e1e21884ab090d4e16093817a831f17ec0c7537f8bf615c29bec5f91ae14776278837123ba2b7a9bdc01f087e04643ae5379917a1b04460537780fa08c29b1d36310394dc604e816901b14dbe10181c2a6db135c28d49219242198c2ee5367846e16929b0c09d01b529de31b8d209243248433186671f2924869b089210302198c53b53618cd2198c9034921891a02c449080f691a7234c4da492192424d842259367245a37329b3d36108964d9c22580b10d56199435686630d5219a493192a70ba6055c91686371a4e4db464c5369825621929b3d22d1a094d8649086650cc64d9c9b08d1524c6174c31b8c8303461ab433386a919fa08cc105890aa6c34d849b49366a6db04ac1198864a6d34d7c01a86630cce02747cf871b24a602dc0bb8a2ea6cf4d9c953809d1f3e1c6c9299263190e00bc09580b6a6cb1e8c3ee53618a464d849b29367a54e33da9b2d2a724c6016c643802526cd4d8624686ab245a14dc29189210cca198c01a936124c64d949b4936b8c6e174a9b4cca926cf0244500c12b14014d960d180b10d56199435686670d5219a4931805b02ae08cc00b886518fe04ac9368c99081626229b0d22d0cca198c3338d151a0a174c20d8988a6bf199c4ca535b8d8209529acc04d038e4d5e010837ca6ab106c1bb410f821e45029a8c3f70841493e927855aa69f100c1bb44238a46108a97bc7e109461b242534c1f88061d525e7c53b108d28f60b38da0941f283c4cd4a058cd2198c3338a3d0cca28140d48b9797b24bdc60f44a1893e12825becb9725ee2df2250c4a1179d4d360208d02a69319943338d02a68718842d24921891a4d0c9a6849f093a4d249a1866910db2484059886ca69302c49a4897aa69b198c24693430cd224c405988750162261424d89bb2693060435586ad02ae4d1e93180f6a68719943318667132e266c2df8976a6831a0416045d9878e176299fc5f30a96179299dc2450d754cd6052926ca66711dc63c434b8696134c1f242f983ee0be26bec0191af94cc62fe8572a65f13c41b8845aa65b10e46845329812e23d20a9c6af0d62054a993c02100320c0450953238862) (q (ReplayFast.packedGroup 6 0x36c2d782451e963cb42d1865b015d036e3858e091ac615ec06d801f18fa31ec0898e9905523a843a8808702d205847558e93015602b411f8e9b0316074c93e86ed00b20e8c8f08477184a3ab23a8c0db02263a641548ea10ea2358c2bd8257847208fc74e8e9b0efe4ef2089c7511ac6036c2cf8597046e08f47578ead1d3a3a6c12186290efe3a840b381131b960c343b582568ea31e3c3a88ea08f1f358c06d801f05523a642cf823d18211d466b1801f047e091c60846a584723a8411b82a91d31036e00b80db00b6382206dc6a51d3a007c1d1843d08ca0e9404d80db08ee3aac0b480df23c61dfc2bd8c7d18f63e4474c8ba90b3e02ac7578e93082e374a06dc6a51d3a1dfc00f83a50af60e8c75480db23c61bcc7c88e990b2e3ab41de805881b7026c23280da8d4b026c00f8237047208d474c8ea11d360e8c1d284650af63e8418fd25f255d044e0898e9d063e0f2611b8e98863f0aa40c581131d3a059c030809b003e0f243ac878f258207bc18f8613049f08ec757411382ce018404d801f049e3a4c3528ea70ea23a6415483c90f1e4b0418c840f1d2a3aac1ac811323791d4663d8c7d049e3a4c05580ad1752358a352c24f1d2602b4055801f18fa31ec3528e9917520e92352c24f1d26059c030809b003e062c15483c90eb21e3c96081ef063e175475e92431d561d3c28591e31f410f2694d930301be3554957424f82ce0c2c0f1809b020223d408884c10fee093c75391ef0baa2862127c09b02ce23d4088806109821fdc74c82a90d4a3aac0c5801f049e0ea423292fb1f5e0f243a8424f8af6093c9578eaf0e9e2c149c083191d291fde030816703c604046ba8dcb0fee091475791330af6166c2cb8d8d1d5a3a9c31485d70c2944ce0b3809b003e00741d4846520bf4bec761c29d03c135d61228eaf082e10447558ea7229e363432e91f291eb059c0f18061003e49ec47a87291d320e94122801f18232d6c1d1482190420e8a394c729260630420e8c2a903a1358e00f83a49a8f46f47554c25877a3aa25d4c59b0b4219825b3c4710b0a2ea257dc15b0136000c6ba93e715f52a6e0b38ea0870f06bc74a87491d56057c11d8eaf082e016c00d922d1d464a9c74b86370af608dc74c818715363a9421283a30472148c23281d31d421d3c35e838695371d2475592910ea61eb42388ab6901b1d4c93e87ad0dda0e6400380568ecb08f474c474992223a940d78e950eca3aa40ad852b084a2a6c0d78e950c6e3a7404c862f1d5e10549538e970c4e1d2474c823d1d360184102923c8e9318dc74e862f1d5e4a9c74b874910192a6e3b28ea912223a940d78e951d5a2a6c757857f16ce3a74079823704723a7c2d393c51d412d9e7568a9b0eca3aa42958425221e17dc125863895371d94754852b035e3a540ad89111d4a09141208e991d36147c2c192b708ca2a6a3b2c9111d4a4a9c74b87651d3a48b47518237066a0eac11d8e9920be3aba3b2d22d16cd1d260d78e95065e061c04c92910e9e4c0c39f87670eca095c74d8749047e148c750815d02fd2d9e95389111d4a3a8c19a83ab035e3a5404c824b1d2e056c2368939082a3abc12092a11d3524e6886839692234c141d289391d32165c756922d254e08f411b85750ab22442561c2a906c924e60d78e950746056c23283a50af61eac75782471d420aa406e82410e423a6c40dd247255d1eae0d78e9502b61eaa406c0f31d3d075620981d51d491e06016923a83ab105c2078eaf1d4e0d1494b40138552160c1da847116ce004c0ea477f8132025c74a81af1c111d9610291f48ebf025c9cc461992a61b444a545c388d246c428987f50f51150620a841708223a9475593331d4d0fbe1f78061059f08f474d41cb8c52095a002c1cb0ff600148b441d9847e090c11c8e9b1d323a740c581d903a6025c3a987950a82175c6b18ea6835f03b40d78ead059e3a940778ea90762170c1218ea11d3e186415089388d1308dc74e4619853a0b3c75281af1d5a03bc754922d1d460cd41d885c304863a840b393bf0e461eb46a393d6859f170c1218ea1035e3ab430c8eab01de3aa411b8e9d0d1203b474f82a1059d1a262e182431d421d943bf928b02ce0a8406e846515b918663448ac30c311a2612285c28c333abc2e182431d42059c0778ea908d6105c2e182431d421af40d78ead046e08f474e86290c32206c3fa85130a4648b420f92a70ab24c5448845c39d321d7c75781af1d5a160407780ed1d523a7c34482a303ae1d4c406922d0b023a8c1db85c3254e15623afce9904763a740778ea904823a6c0c581af1d5a03b474f82a303a21d3c12387811d420b3e19282ce835f06bc3af8ea4981b08ec74e41af835e3a64484d30527dd06be0d78ea100b6006c94b81671d5e1eac1d1475f8ebe44ca1b2c36501b9186e1dd81cd874a0cf475141af847e3a6c9538e97030e0734077922d00b603b47548ea30036009474f82390546091c74e822903a23abc102874b1d8624243a183a3035e32841af890a83b316041238eae801f15ec11e8e9b00c208dc74e82451d5e372c9f087fb0fee4af439c800f0c32186c31386290bae3ab475385971d4a0e7c19a93450841003e35e8eab0a3e148c2978e9500170ca40bf400982ce0aa400492c125f64c0c00781d8801300240058c0c97bf08dc11c8e991d42) (ReplayFast.packedGroup 6 0x3a543a48eab082e056c752805b08e20064020910d1d462adc19a8e99073e15ec76183ee86330e1c9dd42b58d12092c0ad829d1d3a1dfc007839d1d420ca418c831f056a0ac49ee8afb1bad0e760b6804f056603d218cc15b053a1dfc16d87bb06310c7e0b6804f01e907567548eaf1d2e07542bd831f1c1200ac1eb8ea5082a0ecc28d8e9d0efe014c37687a308da0e7228dc54b0a350f5e754831f1c12152c2bd85971d323f2c93e86ed07ae3a7428dcdab0be23a021ebc77f27310c7e0d7805b070e48b474a801b1d3a3a8c3bf874902b63aac20b846b221a3f3c752859707460c6e3d58e9883ab3a5c7548eaf063618dc74e877f03aa38240d7805b245a3a5400d8ea3074a3a940ad846d082a0eac19a893883ab18dc74e877f1d5e18cc31385d51d52042474d81d51d4a0c7c67785e2863f15441d2431b9d2e0c6c704922d084217342f885450aed0c6e754831f1d4a0ecc18d431f874a0f5c210431b8baa3abc1678e9d1b5a369c2e642cf80561dfc02986ed1a3e352496787651d3507561d992cf0ec9002e28d823b1d3a3ab4167831f1d2a1dfc317800b1d521a4421285d10a5615ec2c78eab1d4a0754006c15f08e20032005cead059e08ec74e85911c120c7c74a877f0c5e0c6c02c86f30e7e1dfc2128523048e3a840ae800a8b23016c079922d00363aa475192970e923a9424483d3875611b44bc431f870a3aa43bf8241063e3a6c37683d30a37091474c43d3a4fa490c1549196859f08ec7568e9f1d3a0b3c1e98ea8863f06bc18f43d38efe091c12082451d423a6c74c829f064a490c981927d0ece1bb412882051d2e4a9c18fce0900b20c6e1dc83b31d463a94189c33d252d0b3e31784251d3a1dfc29585351d563a540ea815f048a3a6412382411d423a6c14f88a927c1095e7b98420822738243bf8e9d011208ec11b82351d5e3a6474d8581256e044c75283b51019044e704877f1d3a08dc74c82391d420aa411d8eaf0b0208d474d92b724fa1bb43a791e3010e2b0c06b84650006015c1dd93a11d45037e19c84110f460e642c28e9900c6037c344411182423a4a06fc77f02ce1fea06dc23d1d361bd43b586ed0f6608dc12282431d3a3abc750877f0c5210443ed81cb0626185a057ce951c1209141238e9923b23a82007c0db1d4a02bc749800f082a104c2068eaf1d563a9c26b91bd1d2a09141238e991d421d248ec8e08801f044c0078e9901b63a9408880df04ae3abc2c280091d4208fc74d92b70ea61eb46dd8ab727c9037e089800f1d32036c752809b010e1dfc74e86a5047608d406f8eaf1d361c842c2881a84af044c0078e990136091c1208ea11d36059c15488c68223044c0078e9902223aac0578e930136135c753806304ae0b3c75782471d42059c18d42cf84ae02bc74981111d56135c75384c10226003c74c80db1d4a161400483d31d42175c75a425782260444755809b010e1dfc74e86a5047608d406f8eaf1d361c6c97482ce8227003c74c81111d56036c752846508da3aa4089877f1d3a14ac352823b046a146c7578e9b0b0a4abc87e82ce8227036c752846d1d5211940888eab0226056c6e18e948227003c74c80db1d4a044c750823f048e3a6c75780612495044e232800f1d320aa40888eab015e3a4c2d180631d4e135c290400f82223aac06d8ea5047a090c11b82451d363a8474e8eaf00c2059c3bf870d0cb20b3c18f8e95001e1194236851b0a5a3aa2007c31f1d2a06bc70482570af608dc74e877f047a3a6c03082431d42059c96092bd015e3a4c05680ab01b63a9463e8c7b001e0e7433f83b502250c7e0888eab047a3a6c1228eaf00c208dc74e877f04863a840b3870d0cb20b3c3fd873901360ca418f8d4c84af0444755823d1d3609147578061046e3a743bf82431d42059c3868659059e1fec39c809b003a095c74a832920be0c7e0b388e6859f02bc74980db1d4a130426b88291d4d095e11e8e9b00c208dc74e877f04863a840b3870d0cb2091475781111d5602bc74980db1d4a095c232846d1d5214b49b6851b1d4e13044144257846e3a743bf82431d42059c11e8e9b00c2026c00e905e822719842c68eac8223044474c82431d42036c752809b04ae44f494d81111d3205a408993e1059d095e0888e99046e3a743bf829d02d2036c752847109ee02bc74980ad003a07848ea800e8223044474e80db1d4a095c757858501b63a9404d823504723a6c75082a9063e44f212bcc0d02231dfc0b480db1d4a11c400685851d5e044403082411d3504460b480db1d4a11c404d8d4c801b1ed4006839e815f02bc12b824e815f3a743bf82571d5e02bc74c81011e96058406d8ea50136091c1208ea11d360aa416e87290dc2044420984c11d56148428e843d2621095e0578e9902c2036c7528585082a1c2c74e877f0b220aa412b8ea08e17036c75280af1d3216140b0809b046a08e474d8ea103162f7c16e82a916ce119423693071d563aa43a5927924e204422c8c0db0e163a92057c113015e164400e8ec30dc11d46295851a8b23036c9ed8ea4815f090c05741138efe1a22057c57b1d4202bc756858d0b22044a385c4150dc3017c0b085a381361b82089c0db1d4a3abc20a816100be026c00f82371d3a1dfc11e92730e1a3a6c93c87ad05ba04442608d9907ca3a9c19c8f93073e4b4475540af8202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1662f8871c801f0b6434880f6801b09a492a400b8a5a4db2003c0d724b64e62002c1911ab9000e00380031d4a003402c8e99035e38243bf80050016090474d8061001e4b049de92f90af61c7c0e6400fa7b200160018ea5035e3824006877f020e15ec8df8ea3005a001466487b6800b000c75281070af60e9419980af1d4e3abc0028a9b047e3a6c2eb80df1d5a001c0078c7d18f620ac1e784c107ce108420f863302123aac0af81651d2a3a4c8e381370235042629790f4820f02bc7538eaf000a2a6c11f8e9b0bae016474c818b000e003c95b874b0ea64b5c974879503de185416d862708420f9c1e884c1020e0442002c0af1d4e018c002800d0efe02bc7538063035e382400380031d4a15ec8df87811d450016003800d00b23a640d78e090efe001206fc0af1d4e018c75780031d4a001c00680591d3206bc704877f0c5216040ec8ea11536394c3ed8c1506221d8c0e540af80063a94677857b00b2000c752800d015e3a840038e990efe31e42328008815f000c7528007035e382400680591d321dfc11f8e9b19de15ec12792b7277a3a8c93e802d0dda41d41dc8ea9266605a4755400780063a9400380af1d5e10446778ea6815f000c75280071d5e1044753800d00b23a643bf81af1c1235bc750823f16b631e2003c00d00b23a643bf81af1c1235bc8cb4003800e022c00140078006001c0d78e09001a016474c80af0efe1b541d98ea902b60a8c74a80f11d3d001e02c8e99015e06bc704800d03ae49f437687530f5a000c3bf86d507663aa4028800702b60e7c74a846502d2370c75540af8b0a160c0058eae8007003402c8e99035e38241c48e9f01be15ec0848eaf00160ed40578113232e0aa40eb874f24fa478c3768fa1000641d2089c46d01e23aa2084c1af1c12003402c8e990efe4b3c20a9123076611942388ea924ca3aaa06fc00d00b23a640d78e090efe037c7578585082a214400240df801a016474c81af1c121dfc0058583076a090474d9259256d036e267811a80b308f474d82451d5e00343bf81af1c120164756862901b63a5c084831b0baa175c3b38ea725f24f4438f8ea281b700341228eaf00b23ab431481af1c12090c750823d1d361dfc0078c7b0322036c9068ea307761c7c4c181130dea037c3b58def04a63a5410181e5129a21749178069217e3b4c1ac411393063b44677897f0afe3a9206fc1af1c124f4475183bb1301036e0c8800d035e382411e8e9b048a3abc0078ea70bae036c38f8ea3009a008c19e83431d4a17ac1da898080b308f474d806104863a841228eaf001a06bc70480591d4a165c1d28cef06923a9c2f584110bae037c959829d02ce4aaa06fce9b0496044a02cc23d1d3601841218ea1048a3abc006877f082a037c02c8ea727a20cfc1f891bb0baa41e41bd8b09009a4cf474b93751a91016611e8e9b048a3abc2eb80df00b210541218ea1001a1dfc12581af1c12003c0ee8e97106a095416783290c4e075474a41dd832201342b792b30046173c0e38343068219f413382d31955037e1228eaf04863a84006877f035e3824751802d075e077475380df0df507760d78e091d460ebc02c823d1d36003412581dd25664a8474b41dd835e382475183af005a09147578415047a3a6c03082431d42003415a8e950efe06bc70493fd02d22c246a34059848a3abc20a823d04863a84006877f035e38242bd85950b1a077c0ee80591d4e093c3828ea2849f0c6476893d080b33abc20a8e9b00c2092c0d78e090786175c2f5894513020ebc751805902273a5c114860880b31dfc0078c7d18f601342b78d5d00b2071c0e282691d3e080c4ab8325062a48fa02cc04d0ade32e46ae400d9d3a0164756800d046e3a6411a8e9b031618dc0058eaf0226096c11c82031d424adc3a5874f25ae1fd469a882d1d4e3a4c63c846519de3abc2c5933f1b1a3af426085151d5500361e480591d5a18dc75281af1c12003475383191d460ebc75280591d5a18dc0068ea706323a8c19a800b049e3aba18cc3f108410036752805900163abc20a8ead0c6e044c0d78e090672003404a8e9503aa0e643d292d704b608d41018e9b031634d2127c415194e062c11a8e9a83ab06bc70483b3084a14d4754400d80b2002c7578ea5082a3ab431b8113035e382436a83b3084a3aa49f485351d56003474a4113846e3a642bd80591d5a08ec75785851d4a33bc31b8dab237e096c12b859c80b30f2402c8581049d016611d8eaf0b5e06bc70481d5046e3a642d382351d36044c11c8061256e3a84981927d0dda01640d78e0907760ef47518ea9257e15046da8eaa83ab0f2411d8eaf035e382411a8e9b02264adc93e86ed06323a9420a81d4863306bc704861b035e2b6a0eac3b50da906be0d7857b063106be4888ea503aa3ab41c38e990b060c7c75781af1d2a0e7474e82471d420ca44b5439d863e093a1c3d3d7063f075475683190af615fc9dd8ea486370814129431983aa3ab44888ea5245a3a8c1d6922d03aa3ab4953855912fa15d44bf41d58b5e4a9c0058eaf0e923aac18d8e9d245a0e1c31b83191d463a94238831f09123aa41d581d5174a2e2a18fc7491d560c6c74e83191d4a11c42d7800b070e18dc2e88eaf096a26ac4d2860b134d0c6e18f85af00163abc02d801b07464fbc18d431f8efe16bc0058eaf035e) (ReplayFast.packedGroup 6 0xcdc0c4802b0fd51ece02f90e120ae44b48928189278e1fda3adc09502b20ca4383c81d02fd11fe3d9847f11811b7e23287070dbe478c3fb470788ca207236fc523096614bc25c86df0eb602c425c852f0966148c0b080f70e0e498c08082031d9a379c0bd80991dea0844776882d04723c22383c1610162040429187071d9a379c0bd80991dea084410d8eed03123b5a383c0b1268d1b7e0e584650fee4a6c8f1873d0dbe1c1c0738e11042e089472781891c6d1c1e0018217044a3da40c48f528dbf1c1c0b080a100be1b7c0738f47151202640bd46df860e38448438225183e3a1471b86df1cf52a2602f8101060e379c8438225183e3e6c7a986df1f1d1c1e38380e7000608847b847079c22088472a44b98a5e062c259852303961194183830305fe080c25c870714131eac40ec73d0e234a6c3fb47078a5e12cc2328a090b3a0c8c812881d00ca14bc0808de701ee1fdc6b392a70e360b747f892e3200e1c1c388481d81ce38bc3fb871b23c64b8c379881c9413119425987f70e36478c97186f31412039c717881d903a239c1f38a6520520fa41d7903523e240b2532d1fb26bd282603281011bce23fa25cc465060e0c0c6fa80f901fa00f406a801f014e12e43fb929b0e7a28243d5901894130c0c51244b98d0649a49e4418b860e0c0c17f8203096618fc25c852f1cbe20ac291922d0315262e11b8ee288ff0c5c44c418b983e10c435686a701fa299450480bf0862119423f91bf067a206407e898b0ff6066c0ce8a891e123bb40c58ee295131fdc94d873d0f564094803818b1ffd299607e8c1f19f602fc2188fb71d7e056c0488a6508fe46fc19e8a8913161ab435392db0ff52a2621886ad0d4e2062532c431141327ac46382d88c2310c4308858b0e3d1cbe7db8fe11f9a28247f3463f88623432096c12d0e621cbc3b892090c7e0a0a52ecfe32421072e0e584b30396145c10f8439090a122433f8cee8397072c2ee406f812201ba52bc30d2591248e0b38ac28f670c3c186889e89631ac450c41cb8396114e33d84390a2e12c424241cb8d660bfc181830712461ecc33d82b716aa28a444e8619016648dc0e58ddf05864ce43b9877510061f4c52b845308a2123424d863b0d26238c59585af056a2d3a52bd23706b6281c3618b2e83971b143688bb914ba072c2f8c2c31bbd072e0598b550cf6072c99c848d0ee61a4c4718c85100616bc5a785f11845281e593835b16352516457849b116d1ece33d84ad0f6617aa491caad05fe0c1c25a89230b92281c5aa4923928a19ec21c8c0885970b2c4914a1984b218e2503c94513e3145c4d249ef858637d24f5c67b090d279e3aa8228934b10e424147b3887219ec4d787b3095a0dbc2e38c0893170abc1914989a37e43fa142ce1d0509260e4f389ee91e30c3c99b48cb919623c24bac11909c1255e055811e929b22cc60c47fb817e033401147ab82b21fea2e8c5d10f5518463338610928b0f549bd493980c24ca248bc09125851cb60b1872c92231034868477f89d61dfa3ddc6470f7523d693b891691cf023c96948c7895e4c8a454c4692361229627288a490e705041cc485182660e721c8c5ef072120ee2f69312906b0174759482b88624c3a2d4c69d0c9a195431285a90d3e47bc123817c84eb13ac66f41a184ea0682414c67917a5204627188108b7316fc2dc4461867a0d1c230481b970a2e542808b908d8f470c6d042c985921b1c53247139f761c4c8a8480d809248723fdc09127091fde0b093d480d7081c03547f5808e0cfc1fd837a81b7029409e80da87cb135c1f247df99fe107a3edc65125611f0e0b586bd1c991eee327865d0caa11323dac4ad0bd51ece33d8cdc8f5703142ff87c28f4b19e47b682451fb51e56183937c8f1f13ac2f5477f896e117225cc4b90efd1e062ff88728eff10c48e08d0c88a702cc22941c9809a4d5c0e44765816604b23a9d22d01ed1d3e60c810512011d2e52b8f448e93139c2fd83d506da102a394c05d011e3eca38fc67f090d1c4611a852f20211c2e59d80b311811bee18092488dc33d9c2f446d589e2116a352c78d25591a262e585f50ae5186e50389f08c2f15ac2e646158526182632986968be314ec15a45eb88622bac22d804b06f60cf424345d18be21f0a2d1c383090d167616a8dde87fb123c1fe4595955a0b622c8c15b02f516362d9902a8a8315042ac898a8abf00740108a5f031e0df22acc9890a820d6c4be454192ea2622296c0b32321022625187dd0fbe1e8c39e8397011602240bd451b88261494234839726ca128a28ac30d062e2c8a1f7c09f0e210f5e2078d928317062c4f5882c8793090412382f2873b029408d4399808601f21c3c5bf06ba14f47a88ec686932a0454a4343916630aa1a0c5f121d90c7e2fc8a88863717dc8d943158b9617b441d804d07210b4e34e8cf2859f0c0c1358298856b0d842ad42679cfe157a12ac43b0742121a127c48d093e34345e6424ba286439c16e8fd283df0c0c65641e5a32a0bca0eec59719dd035e06b8ef71db6081477841d98ca2197c15d41d78cca42520eac5f90bfe10820e6c4af15d5072e0598fe308a506be3348f5c822717f42bb41118552435a084c0a11a15041e2f981fb0bd101d618086a10cce01d206fc0992581035e06b90e30412416206bc20b040e4152057c3f70101)) (q (ReplayFast.packedGroup 6 0xc0c18381cb000e00e4159848d0d6614dc0b68203050e094441f827d23a2292c9e5922303b21cc416187711ef109f624f895c84a30a1c13e849f159e28ec5488251164509f613e8b72857b229c0de8578856712343598537116a29041598b4b093e2c62159c0b315ae123433d8efb0b3a0b0c07180ed06462a5c5a68f79090a0c5c3ba84271c321f4c58c83b908a101563608a488073001c01c859d177e00e42ce81cb0bb600e42ce805508563e5202ac0390b3a3e5402a80390b3a13dc183830311fe1afc5b781052796106c2638b21165a1f9c1ad8c28850f22fc24f88ae80ab00e42ce80548073072c17f84f7000e1234183830304060af401c8287114228dc56b8ad3044a02cc21587750fa611443608ae108362b42143c86b056628b454b8a9301660414215828726710ace4b0831712ca0376082842b0565015610186bf23a100e61618df50592283c01c80550856041426387ed0f164c7c06e42bd954a23045728a4d169a2cec385842b020a131c3f387711cf20b0c6fa874a856747e4964427da3a222fc5258b4b16722a8c128c1050eca219c98f422594f64a0c51b4217a3e2342424341d983b2090c3ed4211946a227c0598aae831701342b78d0282ff474435f8ae4823b1b143a740dd8d7e2a8a02ac899111e0b1c45f403994f628dc16391d0806311fc372400785fe072c183811d09660c0c0c58007007200c46fa8fd1144a12cc02a80fd01f208e401e8a8b04e60352018c03905fe072c183811d0442001c10d8203006208e406e403189663afc7de80310a463edc11c815b071e02446f380e7046e378a06ec00709660bfc0e58307023a00e41088fd9044220d475f846506b2038c0768fe51e7212248eb87471c4a28f415f808f253605fc7f0405586b208e47a64039800e062c17f81cb060e047425985231f9a00e402a82c301ba0c941978fd91f6e0d64918821384860af206ec2c3053a11941838303040603747128213010e024c04c8ebf1f6e08940708fbd059a3ce2109c2510ece1da494d873f26c244bc79c80e11f6d03760278097274a03f407d8fbd06b24ab421e883e80ab0bfc0e58307023a12cc0038039053a3f3429184650606080c7e880550426389404b93a5042e059c06e87210f261dac9ad831c842f252c97a891e842703b40738fb71e72026404e924080ab0bfc0e58307023a12cc0038039053a119410180551c4a03b40738fb719823ce43938fd91d7e421c123872e80ab0bfc0e58307023a12cc0038039053a3f3404b80551fb20acc7e1881f1f6e49741ac81691fc9015617f81cb060e0474259800700721a0c14e84650616059c66080dd06b24a6c7f284892462475c16082bf047a3f847e3840f27c100e625982ff03960c1c08e80071f9a148c23283231fb200e47e8805519820d6407180ed1fca12248eb87471e72389415f8da1012e3f8494d806302ff103c960405588ca080c02a8fb701c603b479c8e25153e496c51e4039858600e202ac15d02fd00e66fa830305fe072c183811d144a3f42003c27d007212cc003852303961194101848923ae0afc02a82110436084c383917a842704043a382170e2206243fb871b0e464b5c3fc882d0426460213ec0390966001c29181cb08ca12248eb82bf0472015689a8507225900e625980070202148c0e5846505fe00e424491d709720afc8d0823f02ca1fdc87d87210e46491c3fc8323053a090c12390cd00aa09f48d292af0c1e144a25cc465047e085c0b087f70e46478c3fc82130972374c49c80931d16498c79244b98822091c8d342178a0e440a01cc4b3000e148c0e58465060e080c01c9087042e089428781630e0e1c4436f84b922051c4625c90888dbf119436f4707a1f6421436fc189276e1fda287d18122f6141e0b284b98986103c28787110fe500e625980070a46072c23280392302059424491d70fee0afc391917b0ff2084e261840f0a1d00e625986b3000e14dc23283030072024c1098df51e9a12e46e9840f144a457a25cc213012612cc6fa800703961194181848923ae0afc8ad874b0592374c28391a0857f1ac438342138126058c25986b3000e14dc29181cb08ca1ac407180ed0912475c10984b9057e1b7c383c34523de07d42f2862307491b7e7428d6f219912e67458d6f21a9084e0498163047a09146c68213057e3e8c88181290e590afe02f84c3081e2772109c27d1ba500e6232803901c603b40018e110fee06c68f186f3153d00e66fa8f4d144a3bf2003c18b0966148c232852f0972001c01c815904263bf40d88ef5065e026438341b184223bb411c8f09064e06c44c54213896614bc003926301f905fe04c825125da05fa01cc05f0396119418383031d9a421c10b8225183e40d48038ff12052062401c833701f24ed404d87eb0fed001e25c852f00be062c25981cb060e0c0c36f93b9000e3b347a39087042e089411093b5183e40d48038ff12022026c8148189005635b43af40078a4612cc25c86df08ca056404a80070fee1c8494d91e3248e1cf4379817f04263bd410d93991dad084e17f875f06523b5c784821304860c8c7768ee3053a490a003c52f0dbe013c259852301ee02540ac818b03961194183830305fe421c10b822504424ed460f809b0f661d6c40e832304860a740039053057e411a40ec05f22f643bc836916b0fee) (q (ReplayFast.packedGroup 6 0x1ac401c8ad9168e22dc5ab810504222cc411285f11ef10896059842b0eda1dd490487350fa6132c3b08451078601941a8840b140d00e60e58965049e00e435386ad0d660bfc18181710422001c15b4039822606b4003830706060bfc1018225113a1acc05992110f961f54904873704a200e48e84251820a488c2938a60844b044c003830705fe123424d82251bea0b0c4a28acf020a09f47bc85250c021db2112c445000e28ba01cc59d096a27bc4508039044a38749084113800e0c0c0898c1d0606044c0038a6a842312d42ce867b086226bc4f592c70749044e00381cb06060c1c17f811304a20844368889284230c0c18382ff0396044c128800704221b4451c421186060c1c17f81cb0226094400381050421099625688e304e50946520888f020a28da089c00703960c0c089892b16e2094452041138226001c0e5830302e20bfc35982af04e60e041598a431472099453142b38da2290451d8a3f09361fa2157c5cb155909ce33d8431095a26bc4f585eb06d60e92132ca590856131c3f6878b14ae1674519417182e2093e00385dc842723c49788c2a83b707345ea4171800e05c42468175990a2d520b8c265049e076c109800703960c1c17f86b30d4e09cc0b880b10166273c5988aad0b920aca0b8c967020a2ab425a85c91bea0b0c52e93390eda1dd43c18735266e488c185817102ea0abc159c6cd166d0abe25a8df5155a10c44e789eb0c22039c2cb89571bc509ce10981db04ca093c00382730da22ab408285c90b3a12d46fa82c326721db43c18a570d9e2afa139c1db049e001c35980b10166273c3c44265800e0bfc30c424f800e0c0c17f824f14721b4451b424f800e0c0c1278a510da228ea127c21303b6001c181824f04e6099452242738606001c0ed8213049e1b4453382658b8e2ab2127c24f091a3214535848d190a3072127c10516e2290c1278a3f06be1f3c128c4fd1499093e3df8be28427001c0e58213168e2ab42e486cd1691084e00381cb155a17243688b2884231b4453141db860e001c0d681db042223b455685c90d9e23aa108c307000e06b436881db917e22dc55685c90d9a22f20d6c0070bbd04b680d92a32599047653e8aee8227001c1818be480ab1d0c0d640398162228451b80b3039a2b4a003c307060600e400380550d9602c472f92070d8a2f9c059890080ab015401c8113061a099400381cb060e0c0c0968b1f058a0a0c3b68783023a4b22096c6cb0071015601c8055000e1b143658acc800f015401c8007091a072c183830305fe1acc15f81db151e3bec1618abb113e28d40828211267204b43ba88fd0a6d08460588e5f042104b627b8a3504c2227c55d81051df60b0c99c812d0eda1e0c19682e283b70afc01c81cb060e0c0c089893304ca3bec16188771366041483087850ee20a0c7bc80b11cbe2672089c2bf05fe256a02ac2bf058e044c20d8007091a1a0c02a84311056397c31f81d903d6231a02ac055000e1234359853702da0b1c0898c8503960c0c1098039060e2254365874f17ce24041288a7880ab001c24682c70226106c34181cb060e0c0c2978055042e20ec0ed81df0c420abc25882b31e4216b20edc52f09ee106c2468c85060e0c0c12c81df0c424d0412484b10cbe09cc0f185af0b8a0af412781db17ce30ec5e18c1918620f1c5b4424f97062e545d18b770dd62eaa0edc49f049e2ecc5ed8be1078e0e1a089c2c70d06001c246830706060b349c38489090e197c21e852f03b60b0412384b10b3a0af408985ce83b70b1c003848d059a1a0c243823708360c1c21d843d21fe09140ed84b10b3a173a166c307000e123434182cd060614bc24691bf0c7e0e9413893bb01ed0b36242843b07490a1e2dd92a5119505fe11e82370451044e003848d0d6205fc1598f21050e044c164d2a701ed0af69af875282ff0af42b8405582fe09cc02a42c78b3a2dba109c59d04250afe362803885671ab4353847d1b524782143c007091a0c1c18184871e4210f4956811284e3007c00d80d483b7076c11e8023037a279c089421385fe30bc01c417f81f203f401e80d480ab084c545403982fe0acc15f86a70d5a0bfc18181cb000e123401c80550c7e20ac1388a2a82ff1a9c17f8039057e0acc16386ad0d660c0c18381cb000e123402a8e5f016218fc41586b104060a0c3b6878302fe0b2445f828716950b2614187750e6a1db43c192090d7e23045a69223020a05b441b853703c613dc8dd84c9098e17a431d8b6d0bae17645b7841b165d0b1e12e825f04c23d0453d428796e6041499b8a8d04e33d04143827085670acc1638038856700e4003848d0d4e1ab417f8303039601545b78007091a197435382b2858f001c24689890c7d0afe18186a70d5a0bfc0e58007091a00e402a927e856743fc308859909610a1e19e88c683b31ab435388330a860dbc5d6880c80ab18fc1a88e5f016210c433d8f851df627ac161833d074a32142e3858b0c221e3c5d6825d0b3a09e40ce91bb066207641418055149907662d78ac90ee6200c7bb8b610d822d7201cc007091a1ab4353803903b20a1c33d84892462019c1d28c8515fd0a1e7ca81d985fe0c0c18381cb000e00e4159848d0d6614dc0b686ad0d4e076433d8efb058612249188067074a32142459379129609f608282519ef2480c3b241d985fe) (ReplayFast.packedGroup 6 0x1b962a18fdb067a228a36fc37126fd1b2619884da8d770c145af46a78cba2c742b946a389f2308a343c4e30d690fb61f6892c8c7f1b444b545b98042006c0e242b38566300a2a9c5b90aa616e44be463b81f218ae38480fc8c3325d405284e08c231b2414446018d0a3c1a1b9c6b10c710dae278837308ba116c1b587fa86e713c421a91ad0ff60dcc23145a78b4e3e2c2d245f1a40a11722f4c6af0c71176e0d1932a850b10a40598285089d10ee417829287b710ec40c410787b6041a2ecc5bb14d912ae255863e8b83206c27e8505170d16ee35f86cb1645145611e8eb6835f13b40d7411d823a2a4408e8515159d047608e830d14fa2aa22ccc5990e3916ce11791db008a071a2d0c06723c1167e9ef85a68b3b46b422e41af8bfe06ba2cdc4290ce614ec76a459998f216b22c5c7bd0d961b2458d45538b6625fa221c01d0885149e3678b148a270f642f6861f03fe179a287cb81108a2e82283c02d012a35aa274c36b0da903464558d648183034406044d9866a0d8a169c4e305a5135666c84b70ca22e9a269c5171ee9004e209801282a305446e3814c899b213414144cb860e08aa264c5ff0465131e04380528907174c23ec5cd087b19e434b42b1a0ba41042c2906484fb17e40d74257930a270c2da89ca849717ec1b884f123d5084e8c5917d0bae43ca0cdc5f50b9612ec671400d8e12077c109800d0746016c93192a7033624242ba8257056203bc2cf823708fa48c414b85a1090a10f41128ca102da166c11e8ed11b1a08a412181e50c72048435786b10bee4b14512824b0906131c2ed8f9511fe02cc13e84d91621131e5128cd7156a21943438dda890724cc2a08ece88fb08dc2cf89090a5e11067b7841e8563084c00683a30b3e242407c84b3083e17dc35d428991a624aa0e5ce471d8204ac0928eb0829f049c396400d83be003206bceff02564072006c59f046e0a249318909254e08f40cd857504260e8c12b827901ae08a42cd93b300b6005c012803d0486092c5d4800d22223bfc7bd9143039603bc23b901d22c605a4194814e83973dec8a68ca122c2112c485400d81ae08a45158a25001a031c19589e121e63f747c3911f03963c2a125c65f087211f414b8d8d1b320794512812104950a261218b0a84af12d46454213a54e242407380ed01e6084c32f81df074611f414482570c550a262cf8c8505b20a6435886ba84f34bfc2dd92a5138109469968c78842703cc48484c904a208f410942518b421a9c3498ba905620a2416c42138992039c0cd80f308be090c93180ed0b424a9c484857504f21a8c3578ba90d26055c158823704520b641d1827b001a0cac24284410426106c24180d704a220546228dea890727846f589f8888308a434986af0d46221c78a90bf1d8a379c444887b088221f213cc0e7033603cc22f926301da166c2cf92a70bca08c413c8c7923de120c26685171d7a055c2128237190a3c547628de7111509e693192a70462167c2cd85e50992016c00c8243002e03cc07680e70b42066c484817d175208dc1d1848504f21c640ab84e9098d09e60be827905ee046c26786b484f30ac40be823108be09e45a2827b042647143ae851c842715d4265800309a6084c4f08deb10fe3dfa269cf651e7a3cbc0938030899715d42a08eb900623f547819115039643a2264c05b0486005c93180f301da039c2cd859f254e066c48485750cd21aa4356864b0d56055c265823d04620bcc2f28d8d023e280c2648c7f10ca349c6998d2f076e21b2265c6ab0c961ab4354823d0b3e0bcc4ba8c79134a145c35d8424899332dc6638003198a27cc65944c7829a0314090419b867a066c1d2424b8496458c8a1916525521af4586419b80822424953833d098e16849a483a3086212bc26480bf0996066c01144cb84864c5a264c4c715d643e4357910106f5131e1be83790bf64402220c441226e170443a44b989a63422258c1e50241122e17f82f288ff2d0c5b9850516951146030805d00c63baa220c24d10c510fe2758462881311b4235912a872b0e54238846b22e50e568ba846d23010e1e3fd845e86cf112c01b836687031a7c3308331888210fc011432d93aa24641268970863b0e34248917284cb321413242e385aa19f478842cd88121d52163c5f30aa607e42f241e583ca0bea0e8c167055222040e842bfa3ae2cf215ec46b0fed0ad65538abd071a2ac2018c03108fe22b2159c8b118410abe27e84f9171d0a1e3338d4484e701a44524251850e16ec4c18dea82e705cc499424f80820dfa112c4390909084e79a800284230c8c5068824839700bc0498207013e04a41ca41ada3ca1fda0b8c029272105be48892fd2281044e1b08801056901be26a8cfb275e117201cc49123fe1f341df4007860e001c0d6803900de221400381ad039601bc01c811306060bfc0b78b01143e05c20edc48d01f105c63598171042202c40ed4211980e041499c876d0eea1e0c39a9337065a488a0b8cc07020a02cc7bc876d0eea1e0c39a821282df1b4401c406f80721b440e58007060e0bfc18181710072044c10189ad0d4e1ab4359821112a621bc4ca810508ca10ac05985f104fa3de40b7876d0eea48243c187350fa6132c26388f10ec2114420783e9006601bc28987ef0df100e60898171035a001c0e5830706060bfc35986ad0d4e)))) (q (q (ReplayFast.packedGroup 6 0x7c0108391057219148f78af3191216b463083ad07010e4600d805b02c604743508c570f1631d4628869f0caa193434e801b003e00841e191ef15e632242d68c6107220e061d58c13196a31b20b1c01b00b61a7c34e801f004208f411b824318a6315c62e817d048a4bcc1e18af324520f8463a8c8918c231241f3841526a2058c8938c40823b006c02d86a10efa047462e41b38a9a06e40d983030cf219a4350921b04d20e04398866091e319e44fa48ed86061852475c6790b99228e2a185c70cf2228c12283a31ed923a64748b8e860b152c18248e98d8a2c5a144c2890fc9238e360896e91ab235446cc6c10d8a2a8246acacb0d9e2a92082cb2117262ebc52988cd15da04149a548d3a27244ec72c9107005a0ebc81148cb8b962182464c7a500a5231e18493ad05f514562fa85150699230685c8e6f22e646048c193cf223518a633091db015648321a6c3df27a20d3228ac5451f8110be36189aa87eb48b42bb41d3830e33c40e943918c5216044e443158cf2171c34943058b921452159c3f505662fe203ac8610cc60c142fa85cb118210bc769807507220c541bc921b245d0c1618281c2918308d4702861f0bda18e2182d29f00920c140228ed92436381434e85ed1ffa107a452c6651149089e0228dc719da089c8e246998cf61a6245fc58f074d1fb694587a308e2104c9d192248887110c8ed43f585661fb21f9c3f307e922f65f48c04849b24344b1824d134d22de36789d6916b075412d4823938a208c4ce48b3847221723edc0170fb522c64438968915b4ae422f48ab82362092452c5fb23652286853841321590fb61f689c2913f4f0c50f489997ae26a244ac4e707e238d2447ca23133520d61c688348a9301ec00b8045031d092e12585490dbd092e37587fb04951b2e3dd860d0ae115464478860820f154408386ca912702cc4cd488f9f724e5a445c9d70d8a25ba411c9ab139a208c4e9448f891e126c4bc48898d8a2fda443c96106be2572144c6d105110a164648b8714a22ba41428b7a8fd31fa44ce488589fa26aa2aec1a90ab9208e2da88228abb16d42ae488189222c3a411c4290922208a43fcc792742102a311c6231b11203643d880c90fb19345a0486d90da376243dc021241521be8bb8585217517962f6823f0bc913a621a84e883b307644414265895a099221dc2ff08750b2e165898c90db0ebc6e2426184be098449a45639cfe158a433d22d01ce118a364c01903c113ce57986c885970b2c4af4387886212bc1c344b98972178a061c65b018613ca269c4e309a51dc6183877085eb02cc17a928290cb4d8c986484d862e04741c6872c908b1acc119483f82ee2c4a0fbc1f726ed0306182865d0a8e152406048378d8626d2363c1690d8d20d61ad8fac8f9b1f3473940cb817a032c011401586720054488482f8856267a06ec4f901b91b2e0fd882a8abb0e342ae450f8fe6143a24cc6bf0d9612622f2c61f0bc90c361868a8515311ba63748b46905b0e74412482b873a47a240ec6690d420bf4933481b96d60c4456343b1a2ce0ec48b547378e6e206c73483b522cd206e1dd83ad1cd5015602a86ee90331b145a847ef903620643f7481ba2ce39a41d9916a90330ee41d58e6a902b460c1d691729003408488b832f227515fe8c59179076a39d22aec53b0b0e34942ae434f8b0215fc85a43498ca2193c1a7430d96062d641868ac0862f2acc1a4831715022b52250cb7d09422e5a3fccb650d8a30d23f9c7f30ff22f62187caf5176a0c3c1888a7e8ff30d6c1af8bbc8fe70d741af8bb08fe345ec87785d723091a1e34f86868fdf39bc1d791728fdb4d74605434391660d0c4a684f918011fae33d86948fd3265427e89928b83468c2e0910483df07bc0dd865d26611e4e6198fb51cee1e4a1edc69d0a9630e41ed80228fcf02748c98da08fb7007c1be45158c3a20ec28a8ed08f9f17d42a485768223460c0888c968f9b0aa472445998bda18742cc47c38f8616042c191588f87429c2bf90b08f7f012c1be47bd82561e946c7463f8c7e26da3dac15b0e51019e1d3806707451ece3d982a320ed1ece69c90b88b83175c8d443818cd209a41c04593a51a3b12033c59300cd0abe2e0881b055e2e723d2c029004e000a3c9cfb51cf91e3e8ac90b10b0645923c4c78917122dfc2478b988f131e24474849117e11e2696f8bd080730d6c01c47718d3e1e22173d1dd15be02fc06688a685330c0c14c81bb19b60a4c0658770859f12fc8554299837617fc14c82cf0cba296a167c1bb05320b3c32e82e68f170c8c0be47898bfa19947f7478391aa23641c688c48ee30db413540d38dd606dc0c740c381a6030c4534769848608f442e47658d3e138c13e46bb8cd21aea2a9c3a9068e116a12bc55304ad01ae047806a831f063c375c5470dd51d8633d87b489ff028427f410b82c6042a3adc1650fe11d3e2e387a48e970ed496c455987ce15622afc0190abd1d0e04c93e28b87104c2e145ef8bde2fba39bd1771ce60ebc8b647358d3e10e440c4731a35e2092159c95505651cbe03484de887709a421d8dfc8e5b27944ff40c181820a62393c305018209ac14a4721986e25ca38ec4170f851c6605988528e2317fc14344f1876239aa0e6c4af086213c427487fb03990a1613082848e1723d498b4707860e075a375c36d26fd) (ReplayFast.packedGroup 6 0x3cc421290af0b9212d41d3408d820604f414384b511d202345ba883f1185023605d90a508ca023419a84e8811b052c081846501d2390405d90a5005a025402986ef0f3a1bb43cb813d091a02c41b18429089e1f2c3eb8153214e31e485481ad1f7e0cac04682af081e4942046d0a708ca123469d8d3d215a4144399857d0cd602348ef85a6835b1e5c9458c9d07ae19dc8284153820603a472080bb214a00b404a80530dda1e5c0a582870fda42b47a184c1122242a49b683d51f7e032c02f80a1030a141a0a5c13d020603a405d8287035a09c425a83a3214e3cc447484710a3e42b209ec16d050e040c69e80e91c82025409e81530292052c212831f1ae1054e09e80bb214a040c0748e41005a048c1438edd02a60b7c03686fd25f24c9447390af1e6210942e4841f19de13d4205413d8176429408180e91c8200b40918d3b1a7a04f409d81391dba0b7c03686fd25f24c94857841908490a1e2c58425020606b40728ff702b603a47208095097e119405d90a51a7634f41dd8f31215e11dc317841f08ea42b485880a7082e374c7df828d06560a1a146c4f502761062143ce41012a4ed43968edc84d7174c13c90ae820702ec85290ab0e1239041dc858b020637d428f4103a15a37d434290ab017642940818ff70a4a10942848c85214e0ea400d88dc8207038472083b908d623a205dc04b0176429c143810321560b3c856846904d5040e143851f020606b414380e91c8212fc05d90a7215a11c447483b5202e42ba081c0bb214e107c1f890a90672100c76e840107fe0f9c0d6828701d2390425f8103009634ec69e87bf059e42b423888e9076a42bc34586b519ea0a3406a8123027613147df42cf8a3e0a1e14384b510c10a660728ff6821f39042018edd07e242a4087840d0672023c7708299073e4c340ad838b0dd90a66720808f004e1eb437b8050850f119405d90a7215605e4720841f08060fc476e88bf215105e6025805a820702ec85381ad015202948fd8fbf02c20a1c23287f72536478c39e81032156121c33d8a4f053239040708ff708063b7409380910d8a05e214cc6f30766239c36a4103814a3efc14384650fee1c6c97181ad23f60f9c07280e91fee390404a840302063b72143c1ad0fb647ec05280a90176429c0258d3b1a7a0a1c85584bf01d2390414c8bad0aca1a5214cc68b215e0ed44748471215a14643ae928f27a10a1e236826b91d20ecc14340bb809606b469d8d3d1a0602ec0ca80a7237e150c61c8bad0cf21e1c16741958096340c19e837926be034c42a8299074a171c2e2832d04b6426205dc0bb035a012c681833d06f209ac7df8023114e065424781850aae12748558235047206848df9091214623c416e8ae712b1127682083e721321d1436a448fa156062c857922d1c820ef44bb897b093a123c34c8984832b06b40258d03067a0de4091826b1f7e34ec69e92bf01d203948568e411fee025427f8829031606544f1860d097e19e437248298dfe0f9c82089170dab100c76e426b835a012c681833d06f217ec69d8d3d014a1b54855826b11ea0352135c8a7067a09ac4f193a08dab1b54246882891eb13d49e646d58266060a274d0a7066e12be63c90a887a74d9425341ad835a107a143c05b1c8106b669d8d3d07ce12bc85584e9035a429c1e98403009611542008371237e4e8476e91e7084a0a1c64280071af2016c8208e410daa18dc84c878b8416219236ace410f1642ba1e9cd3b1a7a1b54328865f08624f7a0d6c4af09d242ac0d690a50daa10c41e948bf8766043a0d6c1ad095e20a691680fc835b12bc85581ad08060fc476e90a901c2208672084d9876611b4087c10f11cd06b685590a50daa33e4218852110a242b47df846b035a22a2257c3e708ae42940748e41005a111407284af1fee056c04a84d907763cc48578c79117e42a48588063082248ea1e9c3a307a6429a3c5c3bd0bb1136604a802d00a61bb4377928b0f3a13641b190a70666004441040758406081c105909100ea41023bec0e11fed1686120909088f70e747df447588f611d42d04735824e3efa281c12b0a063e7a398c7ed21591cb602e8fb31c81030606086888c8b334c66886b486630cc45e380228b5b198c39a88288b530b14492407780ee0dd4205401580c600520f7c1bb1e6e07bc0258fde83e707cc117458f812a3542284c469075622a43d487e10951133e26b83dc898b009c04784c489970cdc1f484c587ae0e46262806c870317e426542b9a5d2244214fc8a726fd05f6832911304163c020b1c4cf0a31053e00f8ed31155047600d80210d42016c08e814f02c61e2c628869f0caa193434e86a10036007c01083c323de2bcc6448c61075a493460986370c5e23d463a85ad18ba161439641638c4e1a7c34e823d03c2090c11b8c530af631740be8c57048a01841f092f318ea106c28e871d18e1053e00d805b0d42053c12188bd18b9053e00d805b029e316c628816318ea1a7414f817d18d208fc62985d715910a7e63a8c510d3e1954326869d078647bc64485ad0b0a14220b1c6a1003e091c1208c5d18a648a414f93831891053e08e801b00b61a7400f802102c60ae431285a9048e09042c78c5d02fa314c9148c6515e6312411d8c6118ae0eac9a88c6d18820e140a78c4c8573058c08e801b00b61a7c32a864d0d3a)) (q (ReplayFast.packedGroup 6 0x43c798415182da429c0528e41012a00cc7ac8fbf02b2049467040a59f7e00cc887841f215a14c40528edd0076054403e4149829242920a5c0331eb20f9c1fb8daf1db902ee11d8247213202ec8514149867e010490f410f898246ea084c16d0066076a05dc09912a102a629180a91fee14d40b490ab00ba00cc05d808f0126390484c823b046a08e485890a30d7a170c852833f23764f441f88ccf20f2093a05dc46908264b044ee92bd098222a48dd90a4815300cc7ac815f012204ac0bd873d2536029e2388da0814b00cc7ac805d0826148c0b28129014242ac29a8ff701223542050c0331eb2027c20984690eb613048dd90a5011b22a45388ce480d703bc7204033811a00cc035801f0212429c1d18efb0bb101ae05480a7003e042485380a5214a01ac8558d3b1a7a0edc0504033814a429403590ab00660ee43848e408067052c04680330a5e42b2019c1491f7e01ac855808d0a4611ac15e872323c61f8c37984a3088a02ec019808d1a7a239c76e9239021e0e620a4c06b21560524856846b02d2052c01981e7014a01ac4288cf901c2390404682db0982042485385231a7634f40a980d505fa26c48e38edd00ba239c04786ed1b7227748548417068a0fcc2f090b082a70234291804300923b74820805d11ce023c37689dd1a3e105c6ac85a12161052e035862a829301ac315852f0119043e0d793b4821301ac85580a5214a0eac23688e900d60424019810f1dba48e42ff8383011a34ec69e8489000e4712087c06b2156029485283ab070600cc046852308da23a424485170a5e0e747fb8a091f7d042608790a9081a0422087c03307323b741c1806b21560234291846d021222842978ff714124cd47df410980d642ac05290a507560234291846d0e021ea43f088550951029604680a509c6043c8538149021246ec85441498292043e04680a509da116419e8f54821300cc05282cd1dba01ac855840d0672042472080e108da3fdc1cb815b01224432084c033014a0b3476e806b2156023445f84690a5242b2052c06b215600cc05290a7183e3b7408790a91042052c05290a7021e42a42068033183e3b7403590ab011a148c0708ff708da024408488e9024e087c23d414b814a0526853806b21560ecc03a410f814a429c03590ab245a39041d9922d1c820cfc1f88033183e3b7405290a711ce1bcc3f0810f088a3d5209cc1b701a9043e03590ab011a148c96a40a5814a01ac019808d27423bec0ca8455021e106c997826a821f0294019819508aa46fc9d0867f009634f40f5842103b227f2052c033014a307c76e40a5867a02947df81610152029c04d806b215602342918d3b1a7a4fac06c929b23c61cf437987ab1fee038472088e7077a02868f090ae80d700cc0468d3b1a7a01ac050810f214a012c22b833d032a340c7aa80a709da17ec43f83a50a8630e2087c08d01d239040508edd004e023c29a852b1fee42b408790a9081e0cdc1f481391f7e052c0a487b6829742a401983cd09820e720a4d2f9261904e609384ca821f023403584b318f10286046803301d239041cc80a1208200ac29a852b07ee3fdc85690a9012a057c2078063247502860468033073213b491c8d3b1a7a2c1a035d0a7011a00cc0748e410a6a14c42958ff7215a01ac852804b183e115c76e84b3097a11c4474810f076a0ddc8fd8a6514be42bc2b584f3103a215408f873511c101ae04685351fee14ac85680e91c82025485383af005a014c3f686ec806701ac85280331dba05047fb81391f7e05640a4808d09de048c2918d3b1a7a0284720802d012a05ec39e92f9264a014c85783b9083242ac210840724cd02860198edd02723efc0a480430246023469d8d3d01d242ac050807f22621082050c0a10a4634ec69e83f7080e42a48e290ad098611ac207875a80d700cc76e81411fee04e47df81590292010c091808d02f201ac03ad22d1c8101ae85385231a7634f404a817b0e7a1cfc97c806b20824bbc3af83b3213242ac0f6926680d7286c2018d3b1a7a087410a82272132424445089388067054c7df813b02963fdc03a8e410066429404684ef1a7634f403590ab08ae499c200837713fa1082035c08f0246148c0bc90a70766239c37786f325c61cfc0bd815d214608fc11c909100d642620bcd3a11df621820a9c14b1fee01d47208027011e00cc852804b011a048c29187ab0e7a1cec97c929b25c6239c03683e702a642ac1de83b3215e429c21091bf0b8a07aa0a9c08d08ae14ac7aa90ad067a429c050922482970604046410982b6164423680110e7101d60198179214900ce019808f01221df47204033811a042485580e90066048c2918e410a6a3fdc0ad8591071e1cf439d92f925c64c9403690af07ce10846d5807521310426084846508da429c04680330246148c0a5806d0dfe1cfc2c881811fed052e1f484ae82130234019812302a61ea437f814b00da429c1f383e9215247c426081ad1f7e058408441ad85ca47c40468d3b02760b4c21041538246023429191e30e7e1fdc2c88fbf02663fda0a5c335075600cc29188a9072e42b404584150a5e42c47fb838f0476426410385a0827b239c04783528207189c31b92cd2131015e02b8e4080231e8c94583970022036205dc0e11c8102360818299020603a472082870176429416f808d0776) (q (ReplayFast.packedGroup 6 0x14642738461079612fa005c05f0016017499990ac8017002c7fb805f014e029202ec00b1fee057c02e8edd00663d640488c7908ca06dc38d850325c6148c0a5841e80bb0fdc02e406ba3ca3e7a02ec00b1fee017c05291b518f1002e02f800b1dba0fdc27d400b80be03bc005846500ca017404490a500be00cc7ac8e41011e01ac1a28477215a06dc04e816923c635343798417264a42c494b90ae80d739042328089214a00cc7ac90a71e62232437687a325161c040458da08017022402f80ef001631e4798400b8066017c0448f5900163efc09480ef1c82429401b813d07ce05ea005c05d00be00cc7ac809d001642b40b48c79214e2284238806b1a99023691284710e461eb43804089832a017e01980ab1dba028401d808d00be42941fd81d880bf0424091808d068a02247df805f215a05940198f59013e02ac76e90ab19ca1c3c1e2810d09820fdc1ee410981563b74050803b248902360558edd014200ec922805f215a42ac85380a100663d640448fbf013e048c04681488143017c85680891f7e02ac76e90ab078634ec69e8e4102a6025c04a90991fee0fdc11390a7076604240918147028a02840a18422821311a40198f59183e2154852844b07a622a202fc0ab1dba0fdc0198f5901123efc04f80ab1dba42ac09f90a500be020403f931b0246006c7208ce507de0f74387808709820e4a02fc0331eb204fc852803701123efc04f805f01563b7485582030212006c01d804507be390482085d5077207d4848818903d21d6497c86db00a60cd411390a6821304fc85280331eb202247df809f01563b74855807d0246339438783c502123fdc0a381ff07c213040b0810c83ff0c1c69d8b9e827f02ac76e8d3b1b9e0fe441e875501770c1c5cf408981563b741e18d3b1a7a0fdc09f90ad0112048c2d8807d010239040a9801b012e02541ef90991fee17cc11091c7030502260ff84d10066333c69e80ab1dba0fdc8558f59011201f40408c1f002e006c852885502320f7c22588db05fe17cc6b8408983fe34f469d80ab1dba04fc85683f721560f0c09a8a271fee057c04483df0176390404a81528177175401d931b0046080c0fa8185058e42440f48a550175022629280331eb20ccc19f8345214a429c22583ab08d202220ffcd3d1a7602ac76e813f215a0fdc85580331eb2421c7e291f107ba04d485290a706663fdc22583ab0a3504fe1fb84d7099e4934843801b027e01fc2f991c50a3902ae0558ff70213042485540ab815600cc07d40aba15600cc7ac8d3b04c60d1491690a508960e8c1d2822d049e11940558fbf22a2357c3fb40aba3de152c055862303fe0482056c34518f2479c055926d044a046a055c34523ce33bc63c801d002e02b4055848507b63af2131c0330292429c855846d00663d641d5825104d642b41318fcf239e42bc20a862f2161098e853833500663d64225802f00ba0274236826b1f9e0e6c04587c31b421f9c48a82410e361c8c13190910f3a1f8c0c483670b1a129a135c44b25ee1ea2128d1b723ca22a2127c0331eb242ac11683f1214a112c1a291e718f2089426080331eb2135c7df81610e2508b61a28c7923e227c420f4227843a3fdc69d8d3d07ee47c41a28c7926a2107c85f868717da001c040421d812a024472081eba4c63b72035c08f00d5054e85490ab1c82054c20f80331eb200a41f383f707e23b7485283b9027a048c09581831fed054e85580331eb239040a983f11f62106c85283b90896149c53741538a4642ac0198f591c8200a402886ed0de61e8c3f08153214a0ee422581ea82a700cc19f91bb27a2333c18c8153217e33a42a2837683d722a425190a708ca31e20a9ce4102a6410431386370836426404b875f0dea1dac96682531dba080c6e741538a4600cc7ac8d3b1a7a01342b78153083618bc31981db06ee0dec6be81eb21621ad48d6833f214e371c22e84151dba3b8427d852b1fee42b40af812b0b1d054e2b7804d0066054c1bb8d7d235a1dfc1354153863215bc0198f591a760f9c1ff84031dba054c091812b02523fdc7df91cf031a37f43c081c282a7023c0198f59005201b437f873f02a611f4135421587e235f20edc3ff083e13ac1bb41d9867e48648f841b780663d64232937082a714d40a98ff6832b06541f880a5035f13ec7fb4195832a0cfc8f38cef18f200cc69d8d3d07e20b94128854b0c520c6420f88331cbe0dda0d6c05d00663d6404e81691a9906561f88c790fbe47c20bdc0331eb23efc0948e41011e42941f784fb215505e60198f59025602440ad817907ce36bc11686ff0e7e1b9a0bcc15902b600cc7ac816d02f242941f493ed045905e62328033274203e4853910f209905660ad80331eb202447cf85030e36148c054d2e305be36ba053c0331eb20fdc0a58edd0dfa1bfc94d873f02b23efc05380a918f1056604880331eb204ac0ac86e70f55029e0198f59014e135c3a880a988ca3e7a053d0a700663d64856815f014d02968538d3b1a7a0294720910f0842107c85680a91dba00ec03f91310b61029605290a700663d64027809502a21bb4379873f02f2048c0958edd210e307c26b8f310e6105e620f81538a4614ac0bd815f2159054601981711eb10296853816d00663d647df809f024a05640528e41005202540a8873d0e764be493c8053021a) (ReplayFast.packedGroup 6 0x238a02fc6c517190176010801906460c04099821080ab090c161805f046e08f402e806104f6217445e906d17ea23b44838bb700aa031c73788632596038414b832b1c15018602e82c300be08dc11e8b8d00c643bc88d906d17ea0184039822900ea1a5c6fa8679048a07848c2801d00420b1c01483a913d245cc1c0841524c604647378fd90056025c0b0923a80eb18242454063917a01d4031407f9d8a01ca03ac05d046e08f40cc9327091601cc00c807b1d8901ce4818905058a241a031c2c300be10f40f0405d80be0b0c02e405f847a0b0c512824310ba22f402f8191256608dc95382450af6446c7379185012e018c18181b9267e495c42a89d1003e27643f88613241a0d148b5870522e5018e161823d144a090c42e88bd00be08dc88d819121de36cc91982071e12011403d807f0e061c9c375856d1ff9015601590ef0312446c5fa80550ebd017e1618a25018e08f4121885d117a08dc5fa9233060608a444b83990535017621e92b280b340e473340579d964a643a7804d1b01014e3088ab8806b00d401bd1d30f1d00ce98591428053182c30389c6802308ec9b3400b806a390402f8ff7001642a403180331eb200dc852805308ca0044856840f00520eec1dc90af215614d4212809d02d218dc6a68097213100a600890ad00a600cc7ac80351c8200a40db91e30de6015a008c053006a0044019847701f5014e02f8ff700b2014c56e90ac80b300441d18347074e00dc85280351c82017c7fb803307760ee485790ab0a6a13ec21292890115014e0198f59006a39040148057001642a4207805300220e8c00f8037214a0cdc02f8ff70dda1e5c1e683d709823efc08d8181055d014e00883a3003600dc852800b215234ec69e83e707d2028476e40378022022469e8d3b002200dc76e800b2152014c18990b1082200d4720805f1fee0164856852f0149016601a8e41011e06b2029c0351c82004400590a9006634ec69e90af237e00dc76e808f00a60ef4855805d215a103c0d6405380663d6404e80351c82017c7fb800b11ce1bb494580d9147a05a485190ad048e029c03a8059130100de2018047014100d602f8ff701de48b485590a5006a4a9c82081eb00663d6404e800b21520cdc01b805f1fee018c03986e30dae1dac38d805280e7002c854833707d200cc7ac844b006e02341b4809d00be3fdc0d380b90e1e01cc38a408d80663d6402f8ff70f3e1e6c039c76b2516014e8db90ad0206473a01ac03500663d6485590a50896002c8548337006e017c7fb90af076e498c76e83e906c61e6c94591b706b242b201ac0331eb242ac852844b001642a419b803700be3fdc69d8d3d0246060420f8425013a0f9c27a85f7016e102c38b814519621e8485783b706c50046853805f1fee014c008846d01de42aa008c053214e0044856805f1fee00cc7ac80ef2156094491690a480230044055871b25c649e401a8109024602340398fbe811b048c02f8ff700663d6409a823b1dba4264017809300d901ce120909100663d6404e8741048e428a01ad0a7001642a419c840d002202ac38d92e9079e175492992e300a600cc7ac809d00be3fdc0318d3b1a7a3c8c9539041006a1b5c0c280f91f7e042409180b51ace069416d80730402023476e410980be0d647fb40f9801642a403180331eb2027419c80350dae017c7fb835900663d6401a925325c6017c7fb8123026a02d476e81a500e502ae00590a9214e004419c840d00a600cc7ac809d00c628f485192a7208200d403a83cf0f6e1b6c0c4823f2121023610c8bec80eb091c005823f1e45014e853800b215200cc7ac8e410052014c046807522810236029808d00663d647208011013a002c85490a70672103402f8ff700c60ecc1da90ab215e14d41c280a5215a05a4912871b25d20f3c7918d4d012e08d484c40a580be3fdc69d8d3d014e473c20183ff08323b740478dd31f7e04dc0c14053a14e1194238846d215a014c855408d80663d64720809d001642a4853840d00be3fdc04690a480a7017c6e18ff6802300cc7ac809d001642a4853840d00be3fdc1f38053214a0fa476e80111c820236798808d215a14bc86f80370e0201d63d487ad23c61bdc2638da0802300cc7ac809d001642a4206805f1fee00ec2d8928501de048c7df90ab02c20eac2368ce500221c3a029c3e7214e014c76e80a500e9029e297841e814b002c85480a509b242aa052c05f035d014e1f3800b2152429c206805f1fee00cc7ac8d3b1a7a307c50d8135028e3efc0b080a5213248b47208029012e014c8558535083a1e544304053876611b402980110dd9029660f804703da2fb2050c0a1083e01f46e38b5e8143101c0ea807e8117172425f405f811611940508e4100be4c24853405f88e2017a050c04f00664632045c0331eb23e7c0458e4102b207aa045d1e30de60542044c4652741017e019805f02da03e2035cdef0e861d8a02fc06b215a002c854805f214e103403180331eb214ac20f842507ce02248528f31075a056c85786372132026493992e31b5e07aa044d0ad0a56107c00590a9080605e476e406ba15a087400590a900be429c206833900d614ac044806302b649ca044d2e9001642a420f83e724de0f32035c05f214e002c85480331eb21194035914080bf00cc02ec4770a56107c21283a30e66))))) (q (q (q (ReplayFast.packedGroup 6 0x403a85f70116014c0e189fd0a2648bc1f28b631efa01ec463405389ce1a7c08a8301011900de36e840a8003144c000805309ce17dc000866500c62154419869f011601c442b82d90ff2017c02780890cb6193c2a3808123720e9400580370aca27444c289711e661b443078a16811320cc2fb885500e21fe456f857706a2139c4a389d1130a24c44cd853f04be22041f88e011351017e00084e70bee1a7c045872f00e22124173835900bd01c62fb85cb0d1215e432d93d10eb9017e273869f0bee022c000806310aa2124419885705b21fe40448071074e017c00084e70bee1a7c045806305b2215c05583f480bf38ac7108e0d1cba049c02f40ab90661d241d2866510aa1fe403a869f0cb6193c04091b9001600dc20d86370f0e12fc71189188113018c27385f700021a7c045885705b201c44198749074a21543fc884919fe22542bb87cf0102078402c805b007a2a1c43a4071800220cc27388550ff2212403a92cb1c4201c41fb8e008103091c8e6407180ea000442492cb1c5620cc1d38e5d00be049491c8e1680c7018c13785f7000201c42bb83210c9e0b02038c26f09ce1a7c00089fd27a20db41ba80710eba0bc408b8a0b004501c6273869f000227f49e8836d06ea01c420d807f8872147a038c81709be136c01182f11fad018e000823d00e2014e08b818f0b964b72000c69f09ce17dc045807500a60224040800107aa01a41f28063017201c4034834b0bee01fc1ac83f7015501fe03f80d10ca6090c17d40d1846e46e412285c90c71030e48e890503522502031c07500c61a7c27385f70116029205cc4e70bee1a7c0458075014b1f9436280a182e62712031c5f709ce1a7c02980890002022c03483d507ca018c038c3211095018e03185f709ce1a7c02980890002022c03483d507ca01fc35a834b00ea020420d8359014218bc31b824905d2147c05286610156172413285552402006406a80708157215442b82d910ea37cc7f540a180f60bec329865d016a147c2ca90630d2a4d0c12b407b848e08e431c407183962272031c3f70003014c04485f700ea0204273841b000201c40c186ad0c42020434f808b1c6a0bbc175806303be1a04124863723ee167a031c62100c6172445c86790d2a16549ef406390aa215c16c8ab91fd6416c55a881b00c501c6029869f09ce17dc045807510261ad40cf885705b2215455c8d228003106c34f84e70bee38d4000864b05de1ad2000c4e70bee01d4029808908361a7c0508e350102000431786370b9e198c40982eb049202ac0f091b9003210cc03d8071081502ae20d84e71c6a1a7c40982eb05aa0aea000c5f700ea106c27380a100020c8499d82c08003014c04485f72676139c03a841b0d3e022c0508e35010213041f381830156095c33188130d261a5417580f30b2a113428f80eb051202e406180011139030e7f98fe91c4e004c7f6400182ba030c8248e31208641142078471076a0002061c2a901863d3c111904e8187160c15a8177153902e6835906f20d238cc23883b502dd02ae34f808b016a4ecc43480aa816b0b0c34a885681574ecc34f84c10512418c7fa90712096165416c844d0a3e1a4c0759081211e3d5c20984710d8e0aa444d81771529028634f808b0ca2136c28f80a50cf61a0c2ca885704ae215455c9062811317dc1ec861f0bcd020608a8ed300ff1ab432591e880a71a7c27385f701420bb4356805307b2022403f834b01020f540fe841b0a3e029433085550b921772052c67f0cf6173a050c69f09ce17dc02983d90112023635a864b1049022e334900480ff1a7c03f84dc81131a7c17884d70d6a19a403440818bee3df203fc0690c924012029c4e70bee014c34f86b505e2106c2738e3480a701d42fb84e70c9219a4333875d1666136c08b807f0816106c9af823d046a090431c851f08ca191c33186690b9e305c23b805319662484697407f8c921d7408b84e709b62ccc333866900ea4b2c9da841b047a08d4120851f030617dc31c86470cc6173c5788c1680eb139c17f869f10264b72031cb73185605dc48040618dbe0dc4061405f91c20e34466401d8586007402a87b3126e1b144a440438d8624fa00ec01d05860c8c647804312e622dc161872113b237d4642869b0d2e172c32789870bca208a021c05f05860c8c00e82fd04d208fc6898dfd105602f46478c810092010c0dd81390dba1d24210404385860c8c00e8c8100be09a417e823f048e344c6fe80bd0092015424b80610876041c42a88d5008600a43e481b32396274413c8eb70b810186161801d064609a417e823f1bfa02f46898c8100be091c415804900aa07142dc819708420d0446a8043005216b42e98a1480bf0b0c191801d04d2344c17e8dfd047e20ac05e8c8f190200fc35082db00aa125c95380fd03061d94408831b010227f42a0837721ee44948608f130546034202ed2a701f900a601489e880870a8c86c403f846a22ca01dc92f12d60b144a1401d803a08fc11c805b007600fc02e401d85860c8c11f8239003a017c07d804300c207042c9807280c31a8417f8061038e08a43ab887280c317f4117814110e622940c1405f858603f2021c04900860176114807e803b007400c805505862e3442b8323092e017c07e80fb00ba1a5c34d818301aa194432784eb08b606842b781c303e2) (ReplayFast.packedGroup 6 0x3ee613897b0bfa2ab41d38b790646040c29c86890ae2068c1a8932b01f61dd4246907b1341040e4d0842911021e641a8876d0bb63f7a07fc0e101a2036416c8aad09760c8c07dc395134103e606880d91e920b62070c0d10bfa03847ef90b7037a151c185830d01f20bfc50940e181a2036416c8aad274228a406880d905b20d4455680e10d12066c29c82b701f6259c49f825f06222e744408bf681f72af4611831116a10386332830d03e20bfc1a8830b0bfa068c0de80f90916284c17b825d0ca60dbc0b182b7005e14b4070885f0fa90386186928123fa1ba437d88de81b32f2c0f085fd0bbe26ec34a86530c9e19ec34486cb01c20364186848b01f3083c97540e186460bfc1e48a1881b300cc06ac819184503462e580c790aa26ea05cc5c90dd6228a05ac551127e0fac49540ab85fe09640f9408985ae031a042ce510d22395a03fc2d71e2101f6002842080f737841d78dcc80d74b1c44640618d420c046b840538b96018200fc4eb0ec1004e2768780800b232c00285f5083601ac02984e300261994343807b003e006c79f89751e6e0bf40f8922e80f7001427185f5083601ac02984db002601fc332852b011201ec0f8808480f701fc0028053043e138c2fa841b00d6136c295808907464e24080801310aa01f403d87931eaa1d4a03dd2210bea01ec1a885710c9e1a4c4c240858c3203da03ec41b0026001427185f500d6014c26d852b2712040422e8d0d01620d4403e891b131e04c443b407d8d8a241c4af813110d501ee30d807b0d8a233c0988b7680f72c4c09888ae80a717d48d58052802719942fa80050d0e1a7c35d801308361dc403f8861025e172c0358b9b271214ac09d82c919c501ae2198af880a7106c00983de800b232c002403791f223941e388d0800b001400ec4bd10c100162fa801d00a6193c349801d000a006c03f853709d6021420d80370f823d5407b40378bea007402980050036150c1d2865d00fe14dc3598037002e13bc04281a30092013445580ff0f260b0c03540539c1e15ca01bc01b003206fc0658e2d0ae5007601b8855003900de2fa80ab0ae2106c002807f0a6e13ac79b84ef0d36014c534401d94da17d420d800500fe14dc2758665010a13bc79b80ab0ae202e40f78379067a47ec03e86b300260d34068801d00a60a2c0a78323188a047c05a401d81fe0a3c4168323188a01ec01b801c81a317d4002807f0a6e13ac20d80ab0ae2021427780b905a203f205cca6501ed02d66f5803711f2239446883c722f502ae03f8085000a14dc275841b0bea3cdc32785470d26150c1d285690f261762042c005083601fc2fa866511964a9c2b987c10caa19743278041010a022e27592e4800b00142904089a54e48b43e040818d660bcc17b8277264101fe430807f002617d433285cb1f0a02042b8841b0a6a14bc299834d27421a6c34980ed05ae194433e887d09b6303c04586390482091c1228451011206040f8818d0e8e22f4046c395118200dc47440898ca60222045c653046a086c11c80898f1a06040f283088103172c32785350d2501fe2fa88610b9612f4671407ba27e44ec1d98e5880eb1a8404540138836004a035c5bb0209017e2a888bc8027232c0094037806e0ef41d9917680a70a44532403789e239ca009c013002b17d47d540138c6e1454318885a800b21842e58f84800301d416d85f70c4e139c34f84c107ce022c000805303861e3433289fd0a26106c02f806904e61cbc26d80370d4a0bc417782eb0ca210e41a8804d0ade13cc00286e50c1a06149168c1f030611440098631246a005403f807b218e3fec84e90c5081e01aa03fd1171f0239ac78290eb0f7a408203dc2a900e3010c4a44063a19240c48bb91d91d0500be2468693187900562288015005e018c8c3903b23b23a3a031c41300f611c40e88f86805f3d8486d841300f5005600a863f0b063b9480090971ebe4284095802f1b1d0056228801500c6160c31f4063882601ec7ad4015882611440b5801500c61e941da88e917d634ac91d4063882601ec70a40158b0611c449140138ca2189c91a80b515fa1a4c24680150006004c7ce8f971f4a3e9c6168f6a8027018c7d48e1f1ec63e240098f9880c7105c0b480630e52386a031c47111d2018c70a83b51ec1018e2c2807f17f63e0c2eb8f64802b11440318071002a105c040807b813a01ea040cffb218a42d48498edf0bae1af409588fa80f705a423892251a9a1c6c15c8640802b3b9c72590d32196009c04e801480e301ec038809d010245fc7868e7522f2009c00a4081813a09fc040871b206e0ae4819408185521cac78f80131c2501c6795918b00e240fa03dc07b0102402c87980711de1020620b858100fe400c9158ee880f7105c03d858100fe020461686410e9639b2040d0211cd61ed4782407f8d7a2b1447b8bdd14e60a9438c407b82d201ec78e917700e240c203dc4510b0a01ec518864080f7105c38e870d042645f432c83d080c7018c03d8081011201fc793918700e240ea044d175205e01c478d4081a07a46240388f2880ff10546168e870c821d2a03dceef21e24024038c2a90e55018e86d90cf21ba425c61690c680bf000403a869f09ce17dc04580530386017c01b804d03820d641b8841b245a1a940e1866500fe1a7c8ed84790a3d017e20d84e70d3e)) (q (ReplayFast.packedGroup 6 0xd7c9c540d181a2030c12c8b34818719a433182d910ae19940e18d230fca030c11c80a106223642068c64b047208dc8fb40c582f62ae2060c4110e5102ae331866910ad02460258d02811b03a40779263150d0186277806080fb127c15b407781e6024202bc09d02dd011e155804680a700142ee80158b9600540028f48802b172c42780150b9617d4556805704760e9c0c4933b047200149c58199000a00cc0ca8311273500ce9ca8966805f200409d8325064e403200ac5cb0bea18e4017801505fa09a41e44015805e02ac2e585f50c72213c5568057000a1a9c1208015018a091c03483c905f61acc019848d0976107c2a48001081607941a8878d0d1214e431f8149032a063c12f81ac8067338c349878d0ca23b2200ac5cb002900be2e585f50c7200cc120802e806702ac2e585f50c72213c002929305ae194c32781291a3215c436e88bd0c3e0c8c9e88183083e01f41ff80bd031a37ac0c8402f8b962ab402b80ab0b96213c2fa8aad074e034401983f10bde00ba019c3230af24a9c45e8737271500be05585cb0bea18e4427832301a2030408389fd0612014c55683a7034e1a9c12280050cca01dc02d814d03461e340e0829f06a200cc046889517360404328802f117a172c0d3884f155a05240c792f5026e253a046c3230962110c3a3868f011900ce19188bd006618fa0a6c0050bea172c055814d109e2ab467186890af2157c246853906a20cc431f8149032a063c13081ad8cea20bc76a414d803648bc79f86eb1e6d03062e585f5018203441ff824b26fe10142bc864f0b961a4c24680050156060c3c6811903461a9455683a7272a26844db81af05090346002841e8183001427a841e811b22f404640aba72a02aa056c6c5135502ae46580050bfa02ac0568573037606b2056c8cb0bfa02b40688303037603040a68c1f1e2d0346465864f0d2a001405582d501a106be002838d1d7622720d6caab01a1069e00281a5a72a02d20d0cd7110c1066e33c88608157232c2fe819b253a00149cf80aa833f21541a1419b85fe19741e488cb0bfa286208ac11517f906662bf863f069e21ba0cbd1870a4a409a09bc005272a04dc2148a2916f226e459289b6832b00140384191800a22720c7c005056d0626953922d0af1061625d869282f71afc0504135826a0d620a7c14f122902360a7808c8057053c0154179829e354206fc14f01bd05de0a7923a82e7053c93a416f829e49820b5c14f21c905960a7917082c7053c6df4161829e4b020aec14f0db505660a7883082ab152c2cc414d837615e2069c62506321b8203ec0d300fa107a065c65d0a9a032c14a40cf807e0c8a03fc4bb00fe033c328865308ba1acc6a141298b96276a090c6730ab9042e0d48e89101d02de0aa83fc815b17d41208a1881530b5c34d40a7814e08241058d56814f34741038d20813f0fc47aa4091829e498c77f805b245a00f48a68f7b013e458c0539157082609448b080ef02d2407404e847101223532053c09f22c6016c01e8017245a498c05480ad0246029a056d14d1ef645842258eff1b4646dc38d92e924a645447e9811b015a13048ae83e9066e103c1e640a980b600f47bd801b24c63bfc077901d074611942598f9f01521c6a053c14f013e458c02d803d1ef648b48a692a720c6009400d92631dfe0e941d1800d08ca002c0c380a722c203bc0b4901d013a3e7c48a871b25c6494c6d78357016d029e8318eff0af6002c0e99111091a08ec15f409f80b600f47bd922d229a4a9c831801b002e498c053809f22ae0e8c23b83a522c215ec006809d001633940c385ab0e1d027e931922d00b6005c00d803d014e027c8a68da301ae4584077910f0a56053427a89ed0ba21ac409084d70815035e1d5938a814f3dec8a68eff0246035c09480ef1fa6458408d926d098245741f480a722ae0eac236816e814f0e8c10f8182813f053c02d803d1ef648b48a692a720c6009400d8019013e455c1d18477074a0e1c8b08575001a02742258ce511ae002c462870f030e0d54369409f80b600f47bd922d229a009400b801924c63bfc19a80a7203a024404f8fd3023649b4260915d081a0fa41c883cc813f053c9318eff00b60064916914d007a3dec053901d01220cd49539063004a027c0ac9161221e0f9c03686f9021636fc8a182430015056624683ab0d36215446640a781de029c8b0836b2601054e449893082a30fb41af888e80cf11d4033414f90821b14421414b85ae03520a4c0051451051e2c281d2828b0cf444641438b6608aa0a0c0070e22075c3b0413f8742173a09ed3730465008e0118a0d05f104ee885913b0652405209cccbd197e1ad2020c4630082167209bc6730cee250a099c5630fa104c621789a0808f0ddc1be8047099104be2189227194104ae2b78d9a824f1b3460d41258cea20244238589084e168a08fc401083904764d581178d8a258a08ac6c5167d04364948a468213195c98b8d0c820f047458541059a7e23ac7794103862e1fbc47440ff8d9e222a07dc4ef0e0d01de27a807681f318d445a40e18aa22e32015c02b24750366079886681ab12f431d40b98d3a1a7c08e83e280af17d405c888311460dbc02b40d181a202d406a888313be1d3c2ca833d1145035606a80d11452036416c8aad074e03e407080ff056e03ec33986751561) (q (ReplayFast.packedGroup 6 0x94c97087670de2331200dc6ab0d52019494a840a80230f9c00686650cce19a40088d7b0806326c4328203041607246944011966a106c354938b076a2cd400683f10806013400886391be2091c2068db702ce00ac00d8d32802300440018b35004e000428e402780061474201804d07e2198c33384bf08ca19943ed86ab07ce003432484c112ea048c0238d7f193e009c03686fd25f21d7c00d8d2c808f1994331840d0672244406287b68023000c59a86430c92106c243851e80072cd435586650c86199c32480d1271603040018011090200dc1bb83f10836136c09d403790da0ee41d98dbc8023000c9c5801101a22cd435586650c86198c33386690c92011c20d853706ee01ec04783b9026e4d4c1d38c7902aa038c0c084db1b8212646628153006d04de32186490909023e332866706ee15046e24047800603049c586ab0cca199c3248047011e0d1426d81371b8a04fc159835f0fd104fe068938b0006011c03d808f0cca198c09f41378c86198c3338649090a1e1a047c6430c9212141d1407b82f60532023c08f00062cd4313800d0cca1ab4333837708060cf41f387bf0556011c06f807b025a328a06fcd2f092632ca047c0032716034459a800d0cca1ab43338d8307660ef40418d7b1b160ddc19e818b14ee106c023807a8007199c33280df002219243218663166a0ddc20d926b067a0aac20183f1237e20ec6818019001a1ab402387db0d56136c32580f101d6055c4558201011e03443d284bf08ca01341f380c102a2057c02888650dda04dc001415190ca320a06fc0110182034459a80df02a2106c33286632716199c0b64151a716034459a80110182037c1dd80f10cc6199c25f846501d605440068cfd1a2a32bc04b862f02d2368468b929b082e05820a8c0110cc6199c07584bf08ca4e2c0688b350182037c1dd800d0d561ab4354815f02a232ec322862f19aa105c0b241518182057c3318667097e119406881710dda04de9458da081bf03c400686630cce35dc68280df083612fc23280eb198a06c47cf40df883e037c09b8417081e37446e08cef0c3a0b9209bc0f11a0a037c0af800d1aee025c33286690056349c43d84b30745037e0788d0502be00346bb8dbd0826037c94d847101d6368466240c18022034459a938b0cca190c33186670c9203046fb8485077206343c340c181e234440ad800d1b0e04dc6ff862f1c06025c9c586630cd203046e4802d075e05dc6ee84111bda33bc63c81dd0af611946a78d8506c90306332866706ee0fc42018ded0182329209bc00d1b0e4e2c3328667076a0eec6ee8dc927620cf41bb8ca505560f9c0a8403989222482008d38b026e04f401c92872716034409b83bb166a00442328da302d218bc6d28417001a05946b9413780724a1c068800d0cca199c09b8d731b2a4ec419e8377055632541f3878b1a4504de01c86430c921214259813680234e2c00686650cce361c6cf801107ce04f46e493b1067a0aac65281518f1634c209ec6690cca198c33381508023367c332866706ee00446e4403981a22cd401c813d1bee06246ee86650cc6199c9c584bf075e063620d83771b91062633286630cce4e849c584bf1b92106c0b6c8550fe504f601c8d9f01a204f46ee93a101ea372209ec46d02d904a61d9938a81eb0ee49c5403981a22cd400686a902d204a4235847101ea00e46c18dd90712352c12293530c7100e63318667097e003435586650cc6199c3348649083614d49c5837700220b2c44783ed1b7a35dc682803918f20cbc2df84db08fd03d633286630cce36746cb93a1097e365420d80f482532cd4331866702521e1c09e416d8cc619a444c413d966a04a433186691132198c33384bf1b3904a6332866708360ddc3318669113203d46ca40d18d56190c33186670cd2192463780d118d61214235892118861e1c29b80e311323162068c0d10cce2cd433184bf083619941bb8c5f01eb215428740d198de4a1c259938b08ca05a433286630cce19a40688c5901ea312c072841f18860f9c6d0871b25c604a40a88c5e8253003462a86650cce4ec419e82ab187e406c62740f598b24e2c0068c550cca198c333866902da0cbc07a896107da0d7c0488c5e81a305a40068c55166a03c40758c4b1886368494d80d10c5e31dc20b80de81a3003459a86a90c72188463986650cc6095a062d2bd073e15ec2e740c384660312053c3b7077631aa047c00d014e324464382051919020e0068c55077235da03dd38b0cce01f4502404b8d561ab4354938b02f64e849a4846500962484322404d801a025c0478c908037013400686650d5a199c3548669038621ec392837f080604f2008c6650cc6199c33483ed111e0d84165400d847600449c580d10cca198c334800d0b9e095c6398e07245a016c6e6801b046e0ea46a98de10b0a0eac3fc8df90c0203cc6d1400d8252004433286470c86198c33485a501060034639827910aa09640e18ab9189d003602d801b00190046068807b02520e9c3238643002101ee09480c327161994333804f06ee0f9c03d840310ca32a203dc6650cce0ddc1f380c327160ed420188651935013e027814900f505ee1de83b91b9905366e283bb1bf105260a4921318c505261d683b518bd030e1018551018504ee331819e826f198c334889e82531994331936a8203) (ReplayFast.packedGroup 6 0x117c123917322ce3e0422589fa80031a6c073922d0d26194422f862d01ee4eec0048551002a22f4000841b00c24e2c95380a90a820e3404b939320e500062a888bd0d36039c91686930ca2117c3298603155a03dc9dd8009002a147c0128001001a4e2c054838d00ce12545ff4025917a00541e488bd05fa187c03880250142274c4c789bd138a02dc4ce402586222f0200bc55101ee4ea401a869b01ce48b4349865108be005405480ed24c64e2c3358653155a4eec00b841b0a82009402082390235009600a841b0a8202a49c586930cd60c2c45e812101f208d4040806100490486349866b02370dcc2f48157004b14dc27b80970d8a25844b1802512bd025e4ce8949012e24ca00bc05b002e4e2c91680f3008222f420f85f7000218e411a81e481e708e42204035a77603cc02d86c9006903de64280f307950106020918322ee0eac8b64067945226844878121136900c688c8fc909864472004c009254e498c12c803080830ec41db8814806317e431c8241045100262fc8551245a00542e4862f0c6e016c95393bb2716498c00c803d00ce08cc0bf8a75009a1e5413e8007064600c402080eb0012106c07b82b709220c748368f092236074c85c40f78646046c07b8990823746148b5906d21724f4c8b940f789362682004d22d277603ac191800881d74e2c18b884d061e48544c14009a4c61504004916f20ce42cc8b381471e0500c602d8017097a1a4425d81a50061023649e82c5124d00c69dd922d00620464046403186464e2c0188871227644e41af878281bf244c4a189bf133224bc1af813281a3196c25c40c5a02a1a44816409181224482010c0210399030e42a84a4818316d49c540bb8866003205cc5f31d0208aa055c4db0019029e1ad938a811f0d7c047409b89224e2a049c35f1f7209ec070809302662522049cfb912920d7c04b80931235025e13d80e110ee0bd42158429001a114c4d540939f720604032841b01aa4c6405c4091a0e6082c787408fa2724454197901e80cf1abc42240038006019a041c003025501f6001814280d7000c035407b800602ea03cc00307e501b6001880c80cb000c898405780061e02028c00327bd013e00192c6809b000c0f8404b80061442023c0030339011600184188073000c8f040378006476a016c0030cc100ae273800c804f485c2908d1a804b124441a401b8b6e4e2a009c35d271500460018012801b22ec4d9400986ee150488a40038012000c073802727160044246800d00b6498c01280ed0036348464380df196633dc04985230072280200dc6ad000600343549263004e08cc00d400981564e2c00880030012365c1d5922d1b290026001938b001236549539309001a35cc691800300220edc6d189090016061c33286ad0cc6199c354846503a2364411f822b1ab621541028a2106be2842008c003254e000c00686ab0cca1ab4354866924c6016c119803d005a03cc07680111a5e328c0158d0e805b198c33488570d520034356823300061aac33286691b3a348c09c8c9501de3404015c15726d1004600180f30021009e95380028037215433286630cd22ae2008c0e71995002600186650cce4d32001c003004e004459a841b0035000e0138009271600441de83b9091a000c59a86650cce14bc20d804b06ee18bc0418dd11a0a025c0ad802b074e31e41d193530af6370401080f701fa35043a6841102e6349a015c009271600441dc86650cce009c59a841b06ee000c2978d0502b6020c1de804b0c5e3744246864308ca145c10b8dc108220592013c0092716199c331807d15c50046004938b166a199433186670022317c0138787083612643f94027801a315459a938b001212340088c5f014e31cc3178c770006190c23280270a4614bc28b841b1896085c04c815b18ce10440b78dd302f2026c0158c46804f00249c5801118be1994331866709420d7c15b40118012123459a86650c86198c333864906ee106c3c38493090e02446214009a71600240088c5f004e04f462c4027801231ac00186670cc6009c631938b002214ac25f8b35029231cc3178c77082a003462a846501e203ac6258057188500463328667001219a49a79359001a199435686630d5219a40618c4e801300343328667002200240138d831b8a0ddc9d8833d07ce328c155878b1a5d009e013800280130044001800d0cc6199c0048d8308ee14ac25f400980224e2c1dd8003166a1994334802d07ce106c01b8df9001233bc1fb857b0b2e328c6a581d31a5e070c10188648013000c008938b166a00b420d8037077637e402284650c5e37ec1f380970cca198c6f483370b9e104459a86270af6165c3dc8d4b0bae00246b4823f1b61011659a80030836147a01bc6630cce11dc25f402d80060044013808e8057048c08d402788ee4992008c01100374e2c332866706ee00dc887800280234e2c59a8627001a0f9c008804f006e006c1d78d7b0c5e37940138d29025a326c1fb813d1baa365c20880f102b2341a013cb350c4e00341d78d7b012e00b4332866900a21bd43b5936f04a5006e9c58037009e199c0018b35001a198c6bb8dbd0a56025c31784bf1ba2119420a8dd319ce00346bb8b3507ce000c313801b1a4e05640968d05026a326200dc00d1aee2cd404b80030c4e199c334801b19320114153820300f2)))) (q (q (ReplayFast.packedGroup 6 0x21840048001254e016c01e82970ca63bcc212400985ae2182001c86105ae002c004800305fa1a8400c869500f20d2469f886104d20bf416b82931bfa012400192570326217412380f308490066005840107fe01d2005c86100060b5c69f841e8013218416b886100061fac4308269001219e41d340098d420142001c86104d21a8400c868b096a014413482fd104a218400c86a104d20bf434882931bfa1a2c04180e9000600b4072921b0ed2002c24685af0afa00dc047800910ba08d45e28071010a397472c84710132104c0b5400990c2006425e86911bfa02f490d82fd0d4208fc212841f001200ac02240378aa2396c809914b228e056c2388095082605940b59109019e44e2016c86100321a446fe80e501d212d42a8826905fa1a84149868b01061da4001800b005a00dc03085670f76483c01f85cd0406189c13e862f0f4e4c7411f88d300b2396c8ec901280b32184348800b091a16bc0478071010a016415493aa80e3002c06492bb103d017643085c91bea0e9a00cc86105fa09a416b921b052600642b6805d10c20bf416b86a1012235c200cc86105ae006403880918a6618ea038c8610d420bf416b80450209006643082fd04d20b5c149921b00b9000e4308003058637f413482fd05261a8405e807100324c846b8856d008a120a038c2c31bfa09a417e82930092016c43082c30006486c0c180fc80bb060c02e400390c21a2c001886105863bcc038400390c2154417e87690d4209a416182931bfa1a2c0418ef30976024407284b500060a8c7fc90bd054242cc067851f21364f04861409190c20b0c6fe80e501d215443b482a30542024c0648e291c8610940678015012238fa049c8610d1612d41618dfd01ca154435082690ed20a8c04980cf00a242747fd832f084a0054458409380064ad2048c32f116101c62a88070811f023c715408388ae020a047c8610192000c062406f8002218202bc86120fe422409480011c71012e02584eb2735012e275939c808f39848a480c922a500e60478034805f01b401740358176031a010c06d017633ec010402f82320242011c1150a0a1a8a010c3df0121007e1e380a680130bf41348008800f001c4304009a5ce47a2003c007095a19ec09780071cbe12b40ba4007821a042c010800709d6007c02b81410646041a003c4310cf612b40908431095a00d438f84ad006a02fc066843111e619ec1d08485000e036c037804b135d001e218867b095a1214086807f004200d41d087fb017e03343e480070216008c1918b0b0012011c05c8093005e01b417289af0bfe1fd4118402f812601b40174035821a19ec2568f8c8043008412d812309d60992010c67b095a1a4c256802101ce00d2010c021086212b433d811c806b043421888f304ca17344d78021017e033433d84ad0bd6121401a803900960fec08c802e807312b4086843104ca173401a80210cf6121424389af0e16046c01c4021817e033421888f300fe043433d8cd9095613ac00f9239245a099401085cd0e1610048e4804b0611048e218867b095a096c090c265023b01b4049848481cf039c6fa411b886223cc03f810d028a11641f88401034200bc1778308821b12b418a84310cf612b408689af06de3022086c01509d62d52085c2e310c103e604d8a82814f029c3c8883913ed03de04d81010b3500162d78861000a03be33c8184818f01b4055400581de333436180ef000a031a077c01b000a027e04f80c10c7d027e00a8b4e8037222c31380050036027c20e8371024d037e05d806d08b9001600293a900ef006c4454005800a4ea4060807680d3023c03440d187824e2a065c3bf271503261d7938a816f0d549c540ad892a4e2a054c49b2715027e2de938a8127130428e400d89ba0032048c4e10019023e1ec800c8103145c006406d89ca0032033c4e3001901862a780ca804f03240134055867e027a020c55100a900d633f8254805f147c700851c80330bf441240098db201b2000d22d0aa2002407b93bb000218bc31b805b254e006401e802f006a09d47d8841e806b48b42a8800901ee4eec000862f0c6e4a9c02d8019007a00bc9318015006a4e2c3138061071a0104248890b056e106c2a08090808341f48c7912900823c62030c9bf122626641af8491143900d69168551001203dc9dd80010c5e18dc953805b003200f4017938b0c6616bc00a80350836018408a8ddf05860b5c06f4061802a15042d7806100ce01de9c789c480cf16bc84f88070eee019c4b18907126e377c16182d70fa2247a033c0670d8a246a033c0671bea02b2033c5af213e201c3bb82c30d1a0b5c033893d0fa2249a033d09f0ffa48249c584d3090e122400684f701a21e4408686c50125018600a89611322242c49d89971bbe14ec16b810b124900d69dd811d0cf6121c24484390a3900be931869101de12ec25a84bd03c24e2c00a8627005e002c01a863f27160ac41c6910b1df2451c020c559025900d608a890d1322268c0be835f0b0a451a017d38b002a06946498323117a00bc01a89631322023c4d14035871a18fa017c02f1162459a000c00105861a5434d865301d212f495382970349000607b93a9002a000403b84bd271616d45a7400180022ab408e4001800200961c6938a802f11b48c14001a45a03dc9dd80170d36039c00086930ca2) (q (ReplayFast.packedGroup 6 0x1f43d7866d04be019c4b187d90a762f3c3b6800d0162493c1a886b708e6123422580a712c1019e29d825f0cda01fc003896100f2019c0428ed480cf001c4b0807f039e14ec12f806f035601dc0338085891a0222037c26700dd01f636280250b02003c336825f0a76209c213876f001a02c403e89611d1a2f0203ec76f04be19b429d8827001a11242238cc280f3001c4434077814610a4216844702c6053c376808727320342012c6c5001e097c14e802512c203dc4b1827b00c1009600780c10a76097c336857b000e258c01285891016209c23383a7003e466a02ec00f04be19b402e81a90ee61db440187791a6e160435c803080eb17b434e885905fe07ec32d864f04b201f2007c60b0d8a25a4029888a8003003c000407381b20002006c00d1cf101be006828080cf00344294065801a1332030c5950001017600687d080b71d340004055801a4ce2023c00d265501160768000808303c4000403b810a000201cc00d050500c600682ac805b01e4000402981c6000200ec01d00f6016200ec00101e20112006c2c300034e5c00e80910052018402380cf0002003401293a8801b004c0488116800300340468dad0052033c04883a7000200b4885824d00a6070c02a905c805b00a40678091074e455423591528053033c04883a7013e0034009800100b600ec0128029011a02cc32880471b5a024c039805b005a026c018804b08ba116c045928d081200e478d820b19d641fa01cc505007202ac2108053112100b602091292332142c03385050a1a14cc05580af1e321ca4105802d254e41f2023c52f017900a602d803b004a0e9c014400d813e02440098001019e003402d803b00b2014c046805d00ee009402380650062026c0809355231d019602c80750c9a00040098091019e0034046805d008e019402d804b009a02f419188bd06b20e52023c03b00b60094014c0b5015a140428f91988037012c22e400d819e0034037808d0b9a17f4064400d819e02441d380470036014c0ed804d0019006e067808d01220e9c023801b0b9a185c2b280d3015210847408239002200a2054c0cf01220e9c023801b18b602342e680fb183e15bc30b823305fe003619188bd001900a60098029117a4512018c03112c101de4b4892d058a2502023c0cd008d01ce2a8807280c31094037841f00c201dc04783a7019a01d432883ff07e2147c05581310032398c094915480ef033c00dc061074e1074066811f07e2100c00d80c70152045403b80d50b9a159406985e30f1218148ac81291ccd03568ae8eff22ae22fc732401b819a0dc400d85cd22ae04a473240a9818e2f240548bf280c30184067c19b00e901865aa80750ca201bc00983a7008e107c1ff83f10a3e457c03080aa80cf13dc28280670a6d03360668e5d01ea451a066c0d70252396a064c075245a4a9c43c40c781360ada02dc05b12c503163e28860817b035443040b9860a2182059cef310c1029e4568860813f403c430409989aa218204bccd910c1025647988608127346c43040919bea2182047cc8510c1023634d886081131a4c43040858d1a2182041c67d10c101fe33d886080f7172443040798d22218203ac69710c101c625b886080db1b1400940618a0a13f44d0405f955a218202dc551011900c62a8803080b3222c360801280ab249c4d181a9121901260778860808b3cec430402180da02ec22d836f265e17c406f85fd036a011401082c703f208ec5dd404585fe07da013d08b1c7604a4840401f89762182009d39b00170054430801300aa263c00589c5003a25cc499804509de01ec48d801f133a009c024401f90c2002c4e28055003e263a013c8610016271402a898f12e60d842b08fb91291007e49980270089004e430800b138a01544c780151266011400980271339004e430800b138a01544c78013002a24cc02289d30a7a3ee468d894909ee097c00f8081135619dc07c400b90c2002c4b9405592e6106c07f4049939a1b3c642888a808b218443b827b01c20124022899d06c212f405980970e3219f431e86930b5e044a024c86104f601244ce83611f72025a024c861096e001c4d589730d9e222c0098c85139a3ee4339853b1292097c0608467249d011643084eb096e001c4d5897305c62524367888b002632144e685611236013419188bd007e00948b9403f8096001c30685528073218425b84f70a0a00d401c8d60807b467c8d481291d2100c62d4893a802b218416b80008017005407f4009813e2182001c633023d00069ca800112ce19bc000c00b10c215440048efb097a3bcc69f86790006000419180310ade0e9c01bc037007a39ac07a9172807b035c0648e6e806f45ac734812922cd00c64308efb00023bcc33c84bd0aa2000c191807f020a106c1bb854122d639a409483a722cd00b68f68e45054624f2006ce59227e04a407a913b0c1a44e2004c861029614bc43084bd0c2a0c0c77d8ef30cf20e9c35986b10c9e194464080090296079c03f855106460004016800d00aa00dc00a88bd04b60e541268030806f21841bb841b020900b61918577020603ac1ca402b803222144d0401989f214144de400b8006017a004c861011201fc001855105360a5c359865f0ca609b46ef8ef30232002445e855100062bdc361899d10ee25244d580dd12b5002628f800c8003) (ReplayFast.packedGroup 5 0x13401280a08013002c004801f0e12006a004c059002a000c0008053003a012c0268008803b007c01f4009803e002405281c3004d005e005804b008200a422e400b8006194400f80888007005c016804b00320054000800700b2023c026803f0016000c00e80bb08b6147c000803500d2224200ec015038600b493780a50056015a001c0590002002c00a802d0096006402681c3011e00fc00380df24de029402b8023005a18bc001800d0025002e02c862f000200b40258059009a005400c808f007e154400581c3004a1b143f280028033014c02c4017803e012c384922d08c500062a88000800738f484181292119000645e8003003a00042918323000e007c022802901be00fc00c842e8007007c0018089033600fc025865108b600042918323000e147c0028017062e2134056919a802f065c8c14003800222f40038003085d000645e8323002e0004010801d088a13ac038803f0a5e00a406f8463174e043c21b8031008a00ba018d17b2302130c7ec402f81861f74945802f025245d48db8f80805f39c48db8e1880030054191802100e2000401c80370e12001402a8e73230604a48bb400180e213ac04c8463245a0002010c007002e22244b140178646000c00f804b011219440cd845b007e001400b40038646001c016803b0096000c22d84630cae197c0288036800700c40018007274200b4025803b002a0c8c0398c5d009e068400c80bb01be02543fd80bf061200bc0108214803349bc00c8e71230204a48ba4031864601c4018803900860014023875300ab01c419181090076005402c8053083601aa023c071002f005c8bb404380e20c8c01c843f006f1c2401b403980e2001c9d083a3086a3432018c071003a14bc01f8394804b009400a803900f6023c06280b900c2123400f80310d8a258c4b08101085247f43e9891f041a14f43618b52806300c401cc00d274d00c60628836804b23640068025018a010a012c6c51539003e2a8938c801b1b140068551126d003600a86c5123e1b14006800f0aae15ec2e6825f0cda003c29d8025104e1dec3388785179e1db43e3805d0aae09ec14e860f0c0625b448380750bda2fa44a5803105c2011c02a81cf0b0a02740f181e90356179c3ac83c302ba02dc19d4025801a00b4007825f084e00944b0804b08ba116c058835100ca201c3bb8038804b003401d802d0b5e003c29d842912c600942c281250ffa01e4032c5af213d009629d81010b5e156c40288070f621f4c3bb8065088e032a006c6c5004a16142c0800f0af601f43d7806712c60034237842908ce25841d3919b233a01c428f400d8d8a003c01285810b0a))) (q (ReplayFast.packedGroup 2 0xec016842708561204040939c800723bc12f80f6800327ec00180490012006400a8003013201c40058d0d000200140e1805b002235f2002c0090006026438480970106001c00b80710016343400293a1004e006c01e8245048e018c08881290f9a11b449e401b801213ac0018019002a025c041800100b2) (q (ReplayFast.packedGroup 1 0x1640098053271d00060008013001e23bc0018013000a017c08b40058182040400980050ffe0192002c00d0cea097c29d880b0b0e1b141c18963249e) (ReplayFast.packedGroup 0 0xa806d00660164062896b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36833 : (runProg 6 (evenMask 217) (s36833,get4 s36833 0) p36833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h11 h20 h64 h75 h76 h84 h87 h96 h100 h103 h104 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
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
  have u128 := (R u64 Z3264 64)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s36833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z7420,(R u1 Z4 1)⟩,⟨(R Z1074 u69 69),(R Z5247 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 Z1962 104),(R Z5816 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2821,Z6704,Z2821,Z2821⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4927,Z7550,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5422,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z6865,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,(R Z5056 u127 127),Z7677,Z599⟩,⟨(R u126 Z1536 126),Z5570,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2407,Z6310,Z2407,Z2407⟩,⟨Z3378,Z7000,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5134 u20 20) u84 84) u100 100),Z7791,(R u76 Z797 76)⟩,⟨(R Z1764 u100 100),(R Z5670 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3585,Z7138,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,Z7454,(R u65 Z33 65)⟩,⟨Z1116,Z5301,Z1116,Z1116⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R Z5842 u127 127),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u87 Z2858 87),Z6769,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z4966 u96 96),Z7585,(R u11 (R u1 Z398 1) 11)⟩,⟨(R u11 Z1347 11),(R Z5440 u96 96),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨Z2259,Z6080,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6892,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5076 u20 20) u84 84) u100 100),Z7705,(R (R Z651 u69 69) u79 79)⟩,⟨(R u87 Z1590 87),(R (R Z5596 u96 96) u100 100),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6358,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3428,Z7023,Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R Z5158 u20 20) u84 84),Z7837,Z859⟩,⟨Z1805,(R Z5696 u100 100),Z1805,Z1805⟩,⟨Z2659,Z6560,Z2659,Z2659⟩,⟨Z3641,Z7162,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7491,(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5344 u96 96),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6808,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,(R (R Z4990 u96 96) u127 127),Z7608,Z472⟩,⟨(R Z1393 u75 75),(R Z5493 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6932,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z689,(R (R Z5096 u20 20) u84 84),Z7738,Z689⟩,⟨(R u65 Z1694 65),(R Z5622 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z6418,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3473,Z7073,Z3473,Z3473⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5180 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1842,(R Z5749 u127 127),Z1842,Z1842⟩,⟨Z2683,Z6606,Z2683,Z2683⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4727 u127 127),Z7527,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5381 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨(R u121 Z2964 121),Z6844,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z583 76),Z5027,Z7639,(R u76 Z583 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5518 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2346,Z6252,Z2346,Z2346⟩,⟨Z3324,Z6965,Z3324,Z3324⟩⟩,⟨⟨(R u11 (R u7 Z716 7) 11),(R (R (R Z5117 u20 20) u84 84) u96 96),Z7764,(R u11 (R u7 Z716 7) 11)⟩,⟨Z1729,(R (R Z5642 u96 96) u127 127),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6464,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3534,Z7105,Z3534,Z3534⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5208,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5785 u127 127),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2748,Z6646,Z2748,Z2748⟩,⟨Z3729,Z7384,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,Z7431,(R u1 Z12 1)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z1968,(R Z5822 u127 127),Z1968,Z1968⟩,⟨Z2828,Z6713,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),Z4934,Z7561,(R u7 Z306 7)⟩,⟨Z1315,Z5426,Z1315,Z1315⟩,⟨(R Z2240 u75 75),Z6048,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3091,Z6873,Z3091,Z3091⟩⟩,⟨⟨Z618,(R (R (R Z5061 u20 20) u84 84) u100 100),Z7689,Z618⟩,⟨(R Z1547 u96 96),(R Z5580 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2417,Z6324,Z2417,Z2417⟩,⟨Z3386,Z7005,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5138 u20 20) u84 84),Z7795,(R u1 Z817 1)⟩,⟨Z1770,(R Z5676 u100 100),Z1770,Z1770⟩,⟨Z2637,Z6524,Z2637,Z2637⟩,⟨Z3595,Z7144,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,Z7464,(R u1 Z37 1)⟩,⟨Z1123,(R Z5309 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5851 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z6780,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4975,Z7591,(R u65 Z422 65)⟩,⟨(R u11 Z1358 11),(R (R Z5453 u100 100) u127 127),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R Z2267 u12 12),Z6094,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3204 126),Z6897,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R (R Z5080 u20 20) u84 84),Z7714,Z657⟩,⟨Z1614,(R Z5602 u96 96),Z1614,Z1614⟩,⟨(R u104 Z2482 104),Z6374,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3445,Z7035,Z3445,Z3445⟩⟩,⟨⟨Z882,(R (R Z5163 u20 20) u84 84),Z7851,Z882⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5703 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2663,Z6572,Z2663,Z2663⟩,⟨Z3647,Z7172,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4291,Z7498,(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),(R Z5349 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R u121 Z2952 121),Z6816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4995 u100 100),Z7616,(R u76 Z479 76)⟩,⟨Z1401,(R Z5505 u127 127),Z1401,Z1401⟩,⟨(R (R Z2319 u46 46) u61 61),Z6148,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6939,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z695,(R (R (R Z5101 u20 20) u84 84) u127 127),Z7744,Z695⟩,⟨(R u65 Z1701 65),(R Z5629 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩,⟨⟨Z915,(R (R Z5184 u20 20) u84 84),Z915,Z915⟩,⟨Z1885,Z5758,Z1885,Z1885⟩,⟨Z2697,Z6618,Z2697,Z2697⟩,⟨Z3684,Z7344,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4907 u20 20) u84 84),Z7532,Z267⟩,⟨(R u121 Z1268 121),Z5399,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6008,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6848,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z5038,Z7652,(R u76 Z587 76)⟩,⟨Z1474,(R Z5525 u100 100),Z1474,Z1474⟩,⟨(R u126 Z2384 126),Z6264,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,Z6973,Z3339,Z3339⟩⟩,⟨⟨(R u11 (R u7 Z723 7) 11),(R (R (R Z5121 u20 20) u84 84) u96 96),Z7770,(R u11 (R u7 Z723 7) 11)⟩,⟨Z1737,(R Z5647 u96 96),Z1737,Z1737⟩,⟨Z2596,Z6478,Z2596,Z2596⟩,⟨Z3548,Z7114,Z3548,Z3548⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5223 u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1931,Z5790,Z1931,Z1931⟩,⟨Z2770,Z6658,Z2770,Z2770⟩,⟨Z3738,Z7398,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7440,(R u1 Z16 1)⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R Z5831 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,Z6727,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4942,Z7568,(R u7 Z336 7)⟩,⟨Z1328,(R (R Z5431 u96 96) u100 100),Z1328,Z1328⟩,⟨Z2244,Z6058,Z2244,Z2244⟩,⟨Z3117,Z6883,Z3117,Z3117⟩⟩,⟨⟨Z625,(R (R Z5067 u20 20) u84 84),Z7695,Z625⟩,⟨Z1560,(R Z5586 u127 127),Z1560,Z1560⟩,⟨Z2425,Z6338,Z2425,Z2425⟩,⟨Z3413,Z7010,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5148 u20 20) u84 84),Z7801,(R u65 Z840 65)⟩,⟨Z1777,(R Z5680 u100 100),Z1777,Z1777⟩,⟨Z2646,Z6534,Z2646,Z2646⟩,⟨Z3610,Z7149,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7472,(R u1 Z41 1)⟩,⟨Z1127,Z5319,Z1127,Z1127⟩,⟨(R u121 Z2112 121),(R Z5862 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2914 104),Z6793,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,(R Z4980 u96 96),Z7596,Z440⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨Z2274,Z6112,Z2274,Z2274⟩,⟨(R u126 Z3208 126),Z6918,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5086 u20 20) u84 84),Z7721,(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),(R Z5610 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u104 Z2491 104),Z6390,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3454,Z7058,Z3454,Z3454⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5168 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨Z2667,Z6586,Z2667,Z2667⟩,⟨Z3658,Z7299,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z4451 u96 96),Z7506,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5356 u100 100),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5980,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6829,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z5010,Z7621,Z483⟩,⟨(R u76 Z1423 76),(R Z5510 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6950,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z701,(R (R Z5107 u20 20) u84 84),Z7748,Z701⟩,⟨Z1712,(R Z5633 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6440,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z7089,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5188 u20 20) u84 84),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1895,Z5770,Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u100 100),Z6626,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3712,Z7358,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4915 u20 20) u84 84),Z7537,Z271⟩,⟨(R u121 Z1276 121),(R Z5407 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u11 Z2207 11),Z6020,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R u57 Z3031 57),Z6853,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z591 76),Z5044,Z7657,(R u76 Z591 76)⟩,⟨Z1481,Z5538,Z1481,Z1481⟩,⟨(R u126 Z2391 126),Z6284,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6980,Z3353,Z3353⟩⟩,⟨⟨Z762,(R (R (R Z5125 u20 20) u84 84) u96 96),Z7776,Z762⟩,⟨Z1755,(R (R Z5651 u96 96) u127 127),Z1755,Z1755⟩,⟨Z2607,Z6492,Z2607,Z2607⟩,⟨Z3566,Z7124,Z3566,Z3566⟩⟩,⟨⟨(R u87 Z1050 87),(R (R Z5235 u96 96) u100 100),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u104 Z1951 104),Z5798,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2806 126),Z6666,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3752,Z7407,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,Z7449,(R u65 Z22 65)⟩,⟨Z1112,Z5287,Z1112,Z1112⟩,⟨(R Z1998 u40 40),(R Z5837 u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2850 u23 23),Z6739,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4953 u96 96),Z7578,(R u7 Z342 7)⟩,⟨Z1339,(R Z5436 u96 96),Z1339,Z1339⟩,⟨Z2250,Z6070,Z2250,Z2250⟩,⟨Z3121,Z6888,Z3121,Z3121⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5071 u20 20) u84 84),Z7699,(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1574 u23 23),(R (R Z5590 u96 96) u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6348,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3422,Z7018,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5152 u20 20) u84 84),Z7827,(R u65 Z851 65)⟩,⟨(R Z1788 u3 3),(R Z5689 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2651,Z6546,Z2651,Z2651⟩,⟨Z3627,Z7157,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7484,(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5333,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 Z2121 121),(R Z5870 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2926 u128 128),Z6803,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4985 u96 96),Z7601,(R Z464 u12 12)⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z6124,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 Z3220 64),Z6924,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z683,(R (R (R Z5090 u20 20) u84 84) u100 100),Z7733,Z683⟩,⟨(R u1 Z1672 1),(R Z5615 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨Z907,(R (R Z5174 u20 20) u84 84),Z907,Z907⟩,⟨Z1833,(R Z5737 u127 127),Z1833,Z1833⟩,⟨Z2674,Z6596,Z2674,Z2674⟩,⟨Z3668,Z7310,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z4603,Z7520,(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u87 Z1212 87),Z5375,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2180,Z5990,Z2180,Z2180⟩,⟨(R u121 Z2960 121),Z6839,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u11 (R Z515 u3 3) 11) u12 12),Z5016,Z7629,(R (R u11 (R Z515 u3 3) 11) u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5514 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨Z3320,Z6956,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u20 20) u84 84),Z7753,(R u7 Z707 7)⟩,⟨Z1720,(R (R Z5637 u96 96) u127 127),Z1720,Z1720⟩,⟨Z2576,Z6452,Z2576,Z2576⟩,⟨Z3521,Z7097,Z3521,Z3521⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1905,Z5777,Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z6638,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3718,Z7366,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z293,Z4923,Z7543,Z293⟩,⟨Z1282,(R Z5417 u127 127),Z1282,Z1282⟩,⟨Z2221,Z6028,Z2221,Z2221⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5052,Z7667,(R u76 (R Z595 u75 75) 76)⟩,⟨Z1498,Z5561,Z1498,Z1498⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3372,Z6994,Z3372,Z3372⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5129 u20 20) u84 84) u100 100),Z7781,(R Z779 u12 12)⟩,⟨(R Z1760 u100 100),(R Z5663 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2612,Z6504,Z2612,Z2612⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩,⟨⟨Z1056,(R Z5241 u96 96),Z1056,Z1056⟩,⟨Z1955,(R Z5806 u127 127),Z1955,Z1955⟩,⟨(R u126 Z2813 126),Z6694,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3757,Z7415,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z7425,(R u1 Z5 1)⟩,⟨Z1076,(R Z5252 u100 100),Z1076,Z1076⟩,⟨(R u104 Z1963 104),Z5817,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2825,Z6706,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u69 69),Z4931,Z7551,(R Z298 u69 69)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5423,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2237 u75 75),Z6042,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z3060 121),Z6867,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z605,(R (R Z5057 u20 20) u84 84),Z7682,Z605⟩,⟨(R u126 Z1544 126),(R Z5571 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z6316,Z2412,Z2412⟩,⟨Z3382,Z7001,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z5135 u20 20) u84 84) u100 100),Z7792,(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1765,(R (R Z5671 u100 100) u127 127),Z1765,Z1765⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,⟨Z3589,Z7139,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3830,Z7455,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5846 u127 127),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u87 Z2864 87),Z6773,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u11 (R u1 Z402 1) 11),(R Z4967 u100 100),Z7588,(R u11 (R u1 Z402 1) 11)⟩,⟨(R u11 Z1349 11),(R Z5441 u96 96),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R Z2264 u12 12),Z6086,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3197 126),Z6893,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,(R (R Z5077 u20 20) u84 84),Z7706,Z652⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z5597 u96 96) u100 100) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨Z3430,Z7025,Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z5159 u20 20) u84 84),Z7838,Z864⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5697 u100 100) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2660,Z6562,Z2660,Z2660⟩,⟨Z3642,Z7167,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7494,(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5345 u96 96),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2131,Z5958,Z2131,Z2131⟩,⟨(R u121 Z2949 121),Z6809,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R Z4991 u100 100),Z7609,Z473⟩,⟨Z1394,(R Z5498 u127 127),Z1394,Z1394⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6936,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z690,(R (R Z5097 u20 20) u84 84),Z7739,Z690⟩,⟨(R u65 Z1695 65),(R Z5623 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6420,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,Z7075,Z3489,Z3489⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5181 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1871,(R Z5752 u127 127),Z1871,Z1871⟩,⟨(R Z2690 u20 20),Z6608,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3677,Z7328,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4904 u20 20) u84 84),Z7529,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),Z5390,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6845,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5028 u127 127),Z7641,(R u76 Z584 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5519 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6256,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z6967,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5118 u20 20) u84 84) u96 96),Z7766,(R u7 Z719 7)⟩,⟨Z1734,(R Z5644 u96 96),Z1734,Z1734⟩,⟨(R (R Z2586 u54 54) u58 58),Z6468,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3545,Z7106,Z3545,Z3545⟩⟩,⟨⟨Z1023,(R Z5209 u96 96),Z1023,Z1023⟩,⟨(R Z1922 u69 69),Z5786,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2766,Z6648,Z2766,Z2766⟩,⟨Z3732,Z7385,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,Z7432,(R u1 Z13 1)⟩,⟨Z1088,Z5262,Z1088,Z1088⟩,⟨Z1975,(R Z5827 u127 127),Z1975,Z1975⟩,⟨Z2830,Z6716,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z315 7),Z4935,Z7562,(R u7 Z315 7)⟩,⟨Z1316,Z5427,Z1316,Z1316⟩,⟨(R Z2241 u75 75),Z6052,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3105,Z6878,Z3105,Z3105⟩⟩,⟨⟨Z620,(R (R Z5063 u20 20) u84 84),Z7690,Z620⟩,⟨Z1553,Z5581,Z1553,Z1553⟩,⟨Z2418,Z6326,Z2418,Z2418⟩,⟨Z3388,Z7007,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5142 u20 20) u84 84),Z7796,(R u1 Z823 1)⟩,⟨Z1771,(R Z5677 u100 100),Z1771,Z1771⟩,⟨Z2642,Z6526,Z2642,Z2642⟩,⟨Z3596,Z7145,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3839,Z7468,(R u1 Z38 1)⟩,⟨Z1124,(R Z5312 u127 127),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5852 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2887 64),Z6783,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4976,Z7593,(R u65 Z430 65)⟩,⟨(R u11 Z1361 11),Z5457,(R u11 Z1361 11),(R u11 Z1361 11)⟩,⟨Z2269,Z6100,Z2269,Z2269⟩,⟨(R u126 Z3205 126),Z6898,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,(R (R Z5081 u20 20) u84 84),Z7715,Z663⟩,⟨(R u64 Z1615 64),(R Z5604 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u104 Z2485 104),Z6376,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3446,Z7036,Z3446,Z3446⟩⟩,⟨⟨Z884,(R (R (R Z5164 u20 20) u84 84) u127 127),Z884,Z884⟩,⟨Z1820,(R (R Z5704 u100 100) u127 127),Z1820,Z1820⟩,⟨Z2664,Z6576,Z2664,Z2664⟩,⟨Z3649,Z7293,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4299,Z7499,(R u65 Z70 65)⟩,⟨Z1182,(R Z5350 u96 96),Z1182,Z1182⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z6817,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4999 u100 100),Z7617,(R u76 Z480 76)⟩,⟨Z1407,(R Z5507 u127 127),Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),Z6154,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6940,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z696,(R (R (R Z5102 u20 20) u84 84) u96 96),Z7745,Z696⟩,⟨(R u65 Z1703 65),(R Z5630 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6434,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7086,Z3500,Z3500⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5185 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,Z5759,Z1888,Z1888⟩,⟨Z2703,Z6620,Z2703,Z2703⟩,⟨Z3707,Z7347,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4908 u20 20) u84 84) u96 96),Z7533,Z268⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u11 Z2196 11),Z6014,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z588 76),Z5039,Z7653,(R u76 Z588 76)⟩,⟨Z1476,(R Z5529 u100 100),Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6268,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5122 u20 20) u84 84) u96 96),Z7772,(R u7 Z725 7)⟩,⟨Z1743,(R Z5648 u96 96),Z1743,Z1743⟩,⟨Z2598,Z6480,Z2598,Z2598⟩,⟨Z3550,Z7115,Z3550,Z3550⟩⟩,⟨⟨(R Z1047 u23 23),Z5227,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5794,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2771,Z6660,Z2771,Z2771⟩,⟨Z3739,Z7401,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z7445,(R u1 Z17 1)⟩,⟨Z1107,(R Z5276 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,Z6730,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4945,Z7571,(R u7 Z337 7)⟩,⟨Z1336,(R Z5433 u96 96),Z1336,Z1336⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨(R Z3118 u128 128),Z6885,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z632,(R (R Z5068 u20 20) u84 84),Z7696,Z632⟩,⟨Z1563,(R (R Z5587 u96 96) u100 100),Z1563,Z1563⟩,⟨Z2426,Z6340,Z2426,Z2426⟩,⟨Z3415,Z7012,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5149 u20 20) u84 84),Z7802,(R u65 Z843 65)⟩,⟨Z1779,(R Z5685 u100 100),Z1779,Z1779⟩,⟨Z2647,Z6536,Z2647,Z2647⟩,⟨Z3611,Z7152,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7473,(R u1 Z42 1)⟩,⟨Z1128,Z5320,Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R Z5867 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2916 104),Z6797,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z459,(R Z4981 u96 96),Z7597,Z459⟩,⟨Z1372,(R Z5480 u127 127),Z1372,Z1372⟩,⟨(R u76 Z2275 76),Z6114,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z679,(R (R (R Z5087 u20 20) u84 84) u127 127),Z7722,Z679⟩,⟨Z1659,(R Z5611 u96 96),Z1659,Z1659⟩,⟨(R u104 Z2495 104),Z6394,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩,⟨⟨Z895,(R (R (R Z5171 u20 20) u84 84) u127 127),Z895,Z895⟩,⟨Z1827,(R Z5716 u127 127),Z1827,Z1827⟩,⟨Z2668,Z6588,Z2668,Z2668⟩,⟨Z3661,Z7300,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4459 u96 96),Z7508,(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5361 u100 100),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5984,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6833,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,(R Z5011 u127 127),Z7622,Z484⟩,⟨Z1424,(R Z5511 u96 96),Z1424,Z1424⟩,⟨Z2332,Z6164,Z2332,Z2332⟩,⟨Z3317,Z6951,Z3317,Z3317⟩⟩,⟨⟨Z702,(R (R Z5108 u20 20) u84 84),Z7750,Z702⟩,⟨Z1713,(R Z5634 u96 96),Z1713,Z1713⟩,⟨(R u121 Z2551 121),Z6442,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z5189 u20 20) u84 84) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1897,Z5771,Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u100 100),Z6628,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3713,Z7360,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z272,(R (R Z4917 u20 20) u84 84),Z7539,Z272⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6022,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6854,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5046 u127 127),Z7658,(R u76 Z592 76)⟩,⟨Z1495,Z5544,Z1495,Z1495⟩,⟨(R u126 Z2393 126),Z6288,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6986,Z3355,Z3355⟩⟩,⟨⟨Z772,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z7778,Z772⟩,⟨Z1756,(R (R Z5652 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2608,Z6494,Z2608,Z2608⟩,⟨Z3568,Z7128,Z3568,Z3568⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5236 u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u104 Z1952 104),Z5799,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2807 126),Z6668,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3753,Z7408,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,Z7450,(R u65 Z23 65)⟩,⟨Z1113,Z5296,Z1113,Z1113⟩,⟨(R u104 Z2070 104),Z5838,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2851 u23 23),Z6741,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z387,Z4957,Z7580,Z387⟩,⟨Z1340,(R Z5437 u96 96),Z1340,Z1340⟩,⟨Z2253,Z6074,Z2253,Z2253⟩,⟨(R Z3123 u128 128),Z6889,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5072 u20 20) u84 84) u127 127),Z7701,(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1577 u23 23),(R (R Z5591 u96 96) u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6352,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3424,Z7019,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5155 u20 20) u84 84),Z7828,(R u65 Z853 65)⟩,⟨(R Z1789 u3 3),(R Z5691 u100 100),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2655,Z6548,Z2655,Z2655⟩,⟨Z3632,Z7159,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7486,(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5340 u96 96) u100 100),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2123 121),(R Z5871 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z6804,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4987 u96 96),Z7603,(R u76 Z467 76)⟩,⟨(R Z1390 u75 75),(R Z5487 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u76 Z2284 76),Z6126,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 Z3221 64),Z6925,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z684,(R (R Z5092 u20 20) u84 84),Z7734,Z684⟩,⟨Z1680,(R (R Z5616 u96 96) u127 127),Z1680,Z1680⟩,⟨(R u57 Z2509 57),Z6410,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,Z7068,Z3470,Z3470⟩⟩,⟨⟨Z908,(R (R Z5176 u20 20) u84 84),Z908,Z908⟩,⟨Z1834,Z5739,Z1834,Z1834⟩,⟨Z2677,Z6600,Z2677,Z2677⟩,⟨Z3670,Z7314,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z4651,Z7522,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5376,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2183,Z5992,Z2183,Z2183⟩,⟨(R u121 Z2961 121),Z6840,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u11 (R Z517 u3 3) 11) u12 12),Z5019,Z7630,(R (R u11 (R Z517 u3 3) 11) u12 12)⟩,⟨Z1447,(R Z5515 u96 96),Z1447,Z1447⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3321,Z6957,Z3321,Z3321⟩⟩,⟨⟨(R u11 (R u7 Z710 7) 11),(R (R (R Z5114 u20 20) u84 84) u127 127),Z7755,(R u11 (R u7 Z710 7) 11)⟩,⟨Z1723,(R Z5639 u96 96),Z1723,Z1723⟩,⟨(R (R Z2581 u54 54) u58 58),Z6454,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3522,Z7098,Z3522,Z3522⟩⟩,⟨⟨(R u87 Z954 87),(R Z5195 u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1914,(R Z5778 u127 127),Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z6640,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3722,Z7367,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4924 u96 96),Z7546,(R (R Z294 u69 69) u72 72)⟩,⟨Z1288,(R Z5418 u96 96),Z1288,Z1288⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨(R u121 Z3047 121),Z6859,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5053 u127 127),Z7674,(R u76 (R Z596 u75 75) 76)⟩,⟨Z1499,Z5562,Z1499,Z1499⟩,⟨Z2403,Z6304,Z2403,Z2403⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5131 u20 20) u84 84) u100 100),Z7783,(R Z780 u12 12)⟩,⟨(R Z1761 u100 100),(R Z5665 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3574,Z7135,Z3574,Z3574⟩⟩,⟨⟨Z1058,(R Z5243 u96 96),Z1058,Z1058⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6698,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3763,Z7416,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7428,(R u1 Z6 1)⟩,⟨Z1077,(R Z5256 u100 100),Z1077,Z1077⟩,⟨(R u104 Z1965 104),Z5820,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2826,Z6708,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z302 7),Z4932,Z7553,(R u7 Z302 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5424,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u75 75),Z6044,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3071,Z6870,Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z5058 u20 20) u84 84),Z7683,Z609⟩,⟨(R u126 Z1545 126),(R Z5576 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z6318,Z2413,Z2413⟩,⟨Z3384,Z7002,Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R (R Z5136 u20 20) u84 84) u100 100),Z7793,Z811⟩,⟨Z1766,(R Z5672 u100 100),Z1766,Z1766⟩,⟨Z2632,Z6520,Z2632,Z2632⟩,⟨Z3593,Z7141,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z7457,Z35⟩,⟨Z1119,Z5305,Z1119,Z1119⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z5848,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6775,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4968,Z7589,(R u65 Z418 65)⟩,⟨Z1352,(R (R Z5442 u96 96) u127 127),Z1352,Z1352⟩,⟨(R Z2265 u12 12),Z6090,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3198 126),Z6894,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z653,(R (R Z5078 u20 20) u84 84),Z7708,Z653⟩,⟨Z1611,(R Z5598 u96 96),Z1611,Z1611⟩,⟨Z2461,Z6368,Z2461,Z2461⟩,⟨Z3441,Z7031,Z3441,Z3441⟩⟩,⟨⟨Z869,(R (R Z5160 u20 20) u84 84),Z7839,Z869⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5698 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2661,Z6566,Z2661,Z2661⟩,⟨Z3644,Z7170,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4259,Z7495,(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5346 u96 96),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨(R u121 Z2950 121),Z6811,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4992 u100 100),Z7612,(R u76 Z477 76)⟩,⟨Z1395,(R Z5502 u127 127),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z6138,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6937,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z692,(R (R Z5098 u20 20) u84 84),Z7740,Z692⟩,⟨(R u65 Z1698 65),(R (R Z5624 u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6424,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,Z7076,Z3491,Z3491⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,Z5754,Z1873,Z1873⟩,⟨Z2693,Z6614,Z2693,Z2693⟩,⟨Z3679,Z7337,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4905 u20 20) u84 84),Z7530,Z247⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6846,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z5034,Z7646,(R u76 Z585 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5520 u96 96) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6260,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5119 u20 20) u84 84) u96 96),Z7768,(R u7 Z720 7)⟩,⟨Z1735,(R Z5645 u96 96),Z1735,Z1735⟩,⟨Z2589,Z6470,Z2589,Z2589⟩,⟨Z3546,Z7109,Z3546,Z3546⟩⟩,⟨⟨Z1032,(R Z5221 u127 127),Z1032,Z1032⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5787 u127 127),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2767,Z6650,Z2767,Z2767⟩,⟨Z3733,Z7392,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7437,(R u1 Z14 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5263,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5828,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z6721,Z2831,Z2831⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4936 u127 127),Z7563,(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1320,Z5429,Z1320,Z1320⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨Z3106,Z6879,Z3106,Z3106⟩⟩,⟨⟨Z621,(R (R Z5064 u20 20) u84 84),Z7691,Z621⟩,⟨Z1554,(R Z5583 u127 127),Z1554,Z1554⟩,⟨Z2420,Z6328,Z2420,Z2420⟩,⟨Z3390,Z7008,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5146 u20 20) u84 84),Z7797,(R u1 Z827 1)⟩,⟨Z1773,(R Z5678 u100 100),Z1773,Z1773⟩,⟨Z2643,Z6528,Z2643,Z2643⟩,⟨Z3608,Z7146,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,Z7470,(R u1 Z39 1)⟩,⟨Z1125,(R Z5314 u96 96),Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R Z5859 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u104 Z2907 104),Z6787,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4978 u127 127),Z7594,(R u65 Z431 65)⟩,⟨Z1363,(R Z5463 u127 127),Z1363,Z1363⟩,⟨Z2271,Z6108,Z2271,Z2271⟩,⟨(R u126 Z3206 126),Z6899,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5082 u20 20) u84 84),Z7719,(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5606 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3447,Z7054,Z3447,Z3447⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5165 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R (R Z5706 u100 100) u127 127),Z1821,Z1821⟩,⟨Z2665,Z6578,Z2665,Z2665⟩,⟨Z3651,Z7297,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4395,Z7502,(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5351 u96 96) u127 127),Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),Z5972,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z6823,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5000 u100 100),Z7619,(R u76 Z481 76)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5508 u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2323,Z6158,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6942,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z699,(R (R (R Z5103 u20 20) u84 84) u100 100),Z7746,Z699⟩,⟨(R u65 Z1704 65),(R (R Z5631 u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6436,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z7087,Z3501,Z3501⟩⟩,⟨⟨Z917,(R (R (R Z5186 u20 20) u84 84) u127 127),Z917,Z917⟩,⟨Z1893,(R Z5767 u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u100 100),Z6622,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3708,Z7349,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4909 u20 20) u84 84) u100 100),Z7535,Z269⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u11 Z2198 11),Z6016,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R u57 Z3029 57),Z6850,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z589 76),Z5040,Z7654,(R u76 Z589 76)⟩,⟨Z1478,(R Z5530 u100 100),Z1478,Z1478⟩,⟨(R u126 Z2388 126),Z6270,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R (R Z5123 u20 20) u84 84) u96 96),Z7774,Z758⟩,⟨Z1744,(R (R Z5649 u96 96) u127 127),Z1744,Z1744⟩,⟨Z2599,Z6484,Z2599,Z2599⟩,⟨Z3563,Z7119,Z3563,Z3563⟩⟩,⟨⟨Z1048,Z5231,Z1048,Z1048⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5795 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6662,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3741,Z7404,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3808,Z7446,(R (R u1 Z18 1) u3 3)⟩,⟨Z1108,Z5279,Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5834 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u23 23),Z6735,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4951 u127 127),Z7572,(R u7 Z339 7)⟩,⟨Z1337,(R Z5434 u96 96),Z1337,Z1337⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R Z3119 u128 128),Z6886,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z635,(R (R Z5069 u20 20) u84 84),Z7697,Z635⟩,⟨Z1565,(R (R Z5588 u96 96) u100 100),Z1565,Z1565⟩,⟨Z2427,Z6342,Z2427,Z2427⟩,⟨Z3418,Z7013,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5150 u20 20) u84 84),Z7813,(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5686 u100 100) u127 127),Z1782,Z1782⟩,⟨Z2648,Z6538,Z2648,Z2648⟩,⟨Z3613,Z7154,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7475,(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5326 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2117 121),(R Z5868 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2920 104),Z6800,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4983 u96 96),Z7598,(R Z461 u12 12)⟩,⟨Z1376,Z5481,Z1376,Z1376⟩,⟨(R u76 Z2278 76),Z6120,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6922,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z680,(R (R Z5088 u20 20) u84 84),Z7727,Z680⟩,⟨(R u1 Z1663 1),(R Z5613 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2498 104),Z6400,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩,⟨⟨Z897,(R (R Z5172 u20 20) u84 84),Z897,Z897⟩,⟨Z1828,Z5732,Z1828,Z1828⟩,⟨Z2669,Z6592,Z2669,Z2669⟩,⟨Z3663,Z7301,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4467 u96 96) u127 127),Z7510,(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1206 u23 23),Z5363,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z491,Z5012,Z7627,Z491⟩,⟨(R u76 Z1430 76),(R Z5512 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6166,Z2334,Z2334⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨Z703,(R (R Z5110 u20 20) u84 84),Z7751,Z703⟩,⟨Z1715,(R Z5635 u96 96),Z1715,Z1715⟩,⟨Z2556,Z6448,Z2556,Z2556⟩,⟨Z3517,Z7092,Z3517,Z3517⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5190 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1902,Z5772,Z1902,Z1902⟩,⟨Z2719,Z6630,Z2719,Z2719⟩,⟨Z3715,Z7362,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4919 u20 20) u84 84),Z7540,Z290⟩,⟨(R u121 Z1279 121),(R Z5414 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨(R u57 Z3033 57),Z6855,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5047,Z7661,(R u76 (R Z593 u75 75) 76)⟩,⟨Z1496,(R Z5550 u127 127),Z1496,Z1496⟩,⟨(R u126 Z2394 126),Z6292,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨Z773,(R (R (R Z5127 u20 20) u84 84) u100 100),Z7779,Z773⟩,⟨Z1757,(R Z5656 u100 100),Z1757,Z1757⟩,⟨Z2610,Z6500,Z2610,Z2610⟩,⟨Z3569,Z7131,Z3569,Z3569⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5237 u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u104 Z1953 104),Z5800,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2809 126),Z6672,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3754,Z7409,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,Z7451,(R u65 Z31 65)⟩,⟨Z1114,(R Z5297 u127 127),Z1114,Z1114⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5839,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z2852,Z6742,Z2852,Z2852⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z4962,Z7581,(R u11 (R u1 Z389 1) 11)⟩,⟨Z1341,(R Z5438 u96 96),Z1341,Z1341⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6890,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5073 u20 20) u84 84),Z7702,(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1578 u23 23),(R (R Z5592 u96 96) u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6354,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3425,Z7020,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5156 u20 20) u84 84) u127 127),Z7830,(R u65 Z854 65)⟩,⟨(R Z1790 u3 3),(R (R Z5692 u100 100) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2656,Z6554,Z2656,Z2656⟩,⟨Z3633,Z7160,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,Z7487,(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5341 u96 96),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2125 121),(R Z5872 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z6805,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4988 u96 96),Z7605,(R u76 Z469 76)⟩,⟨(R Z1391 u75 75),Z5489,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u76 Z2287 76),Z6130,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3231,Z6926,Z3231,Z3231⟩⟩,⟨⟨Z685,(R (R Z5093 u20 20) u84 84),Z7735,Z685⟩,⟨(R u65 Z1689 65),(R Z5618 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6412,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,Z7070,Z3471,Z3471⟩⟩,⟨⟨Z909,(R (R (R Z5177 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨Z1838,Z5741,Z1838,Z1838⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3671,Z7316,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4659,Z7524,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5378,Z1235,Z1235⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨(R u121 Z2962 121),Z6841,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u11 (R Z518 u3 3) 11) u12 12),(R Z5020 u127 127),Z7631,(R (R u11 (R Z518 u3 3) 11) u12 12)⟩,⟨Z1461,(R Z5516 u96 96),Z1461,Z1461⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨Z3322,Z6961,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z7757,(R u7 Z713 7)⟩,⟨Z1724,(R Z5640 u96 96),Z1724,Z1724⟩,⟨(R (R Z2582 u54 54) u58 58),Z6456,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3524,Z7101,Z3524,Z3524⟩⟩,⟨⟨(R u87 Z956 87),Z5198,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5782 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6642,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3725,Z7368,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4925 u100 100),Z7548,(R (R Z295 u69 69) u72 72)⟩,⟨Z1296,(R Z5419 u100 100),Z1296,Z1296⟩,⟨Z2226,Z6032,Z2226,Z2226⟩,⟨(R u121 Z3048 121),Z6861,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5054,Z7675,(R u76 (R Z597 u75 75) 76)⟩,⟨(R u126 Z1533 126),(R Z5565 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2404,Z6306,Z2404,Z2404⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩,⟨⟨Z782,(R (R (R Z5132 u20 20) u84 84) u100 100),Z7785,Z782⟩,⟨(R Z1762 u100 100),(R Z5666 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2617,Z6508,Z2617,Z2617⟩,⟨Z3579,Z7136,Z3579,Z3579⟩⟩,⟨⟨(R u87 Z1060 87),(R Z5245 u96 96),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1959,(R Z5810 u127 127),Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z6700,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,Z7417,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7430,(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5257 u100 100) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1966 104),Z5821,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2827,Z6710,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),Z4933,Z7554,(R u7 Z304 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5425,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2239 u75 75),Z6046,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u64 Z3088 64),Z6871,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z615,(R (R (R Z5060 u20 20) u84 84) u96 96),Z7688,Z615⟩,⟨(R u126 Z1546 126),Z5577,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,Z6322,Z2415,Z2415⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z7794,(R u1 Z814 1)⟩,⟨Z1768,(R Z5673 u100 100),Z1768,Z1768⟩,⟨Z2634,Z6522,Z2634,Z2634⟩,⟨Z3594,Z7143,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,Z7459,(R u1 Z36 1)⟩,⟨Z1121,(R Z5306 u127 127),Z1121,Z1121⟩,⟨Z2083,(R Z5849 u127 127),Z2083,Z2083⟩,⟨Z2878,Z6779,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4971,Z7590,(R u65 Z421 65)⟩,⟨(R u11 Z1355 11),(R Z5447 u100 100),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨(R Z2266 u12 12),Z6092,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3199 126),Z6895,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z654,(R (R Z5079 u20 20) u84 84),Z7712,Z654⟩,⟨Z1612,(R Z5601 u96 96),Z1612,Z1612⟩,⟨(R u64 Z2464 64),Z6370,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3443,Z7034,Z3443,Z3443⟩⟩,⟨⟨Z873,(R (R Z5162 u20 20) u84 84),Z7850,Z873⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5701 u100 100) u127 127),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2662,Z6568,Z2662,Z2662⟩,⟨Z3645,Z7171,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4263 u96 96),Z7497,(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5348 u96 96),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨(R u121 Z2951 121),Z6812,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4994 u100 100),Z7615,(R u76 Z478 76)⟩,⟨Z1398,Z5504,Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u61 61),Z6146,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6938,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z693,(R (R Z5100 u20 20) u84 84),Z7741,Z693⟩,⟨(R u65 Z1700 65),(R Z5625 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3495,Z7078,Z3495,Z3495⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5183 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,Z5757,Z1879,Z1879⟩,⟨Z2694,Z6616,Z2694,Z2694⟩,⟨Z3683,Z7339,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4906 u20 20) u84 84),Z7531,Z259⟩,⟨(R u121 Z1265 121),Z5397,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u11 Z2193 11),Z6006,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6847,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5035 u127 127),Z7650,(R u76 Z586 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5522 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6262,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩,⟨⟨(R u11 (R u7 Z722 7) 11),(R (R (R Z5120 u20 20) u84 84) u96 96),Z7769,(R u11 (R u7 Z722 7) 11)⟩,⟨Z1736,(R (R Z5646 u96 96) u127 127),Z1736,Z1736⟩,⟨Z2590,Z6472,Z2590,Z2590⟩,⟨Z3547,Z7112,Z3547,Z3547⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5222 u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1924,(R Z5788 u127 127),Z1924,Z1924⟩,⟨Z2769,Z6652,Z2769,Z2769⟩,⟨Z3737,Z7394,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7438,(R u1 Z15 1)⟩,⟨Z1103,(R Z5267 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z6725,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),(R Z4939 u96 96),Z7564,(R u7 Z335 7)⟩,⟨Z1322,(R Z5430 u127 127),Z1322,Z1322⟩,⟨Z2243,Z6056,Z2243,Z2243⟩,⟨Z3107,Z6881,Z3107,Z3107⟩⟩,⟨⟨Z623,(R (R Z5066 u20 20) u84 84),Z7693,Z623⟩,⟨Z1557,(R Z5585 u127 127),Z1557,Z1557⟩,⟨Z2423,Z6334,Z2423,Z2423⟩,⟨Z3412,Z7009,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5147 u20 20) u84 84) u127 127),Z7799,(R u1 Z830 1)⟩,⟨Z1776,(R (R Z5679 u100 100) u127 127),Z1776,Z1776⟩,⟨Z2645,Z6532,Z2645,Z2645⟩,⟨Z3609,Z7148,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,Z7471,(R u1 Z40 1)⟩,⟨Z1126,Z5317,Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z5861 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2910 104),Z6789,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4979 u96 96) u100 100),Z7595,(R Z436 u75 75)⟩,⟨Z1368,(R Z5472 u127 127),Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z6110,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3207 126),Z6900,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5083 u20 20) u84 84),Z7720,(R (R Z676 u30 30) u46 46)⟩,⟨Z1623,(R (R Z5607 u96 96) u127 127),Z1623,Z1623⟩,⟨(R u104 Z2489 104),Z6386,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5167 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R (R Z5707 u100 100) u127 127),Z1822,Z1822⟩,⟨Z2666,Z6580,Z2666,Z2666⟩,⟨Z3653,Z7298,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z4407,Z7505,Z141⟩,⟨Z1198,(R Z5353 u100 100),Z1198,Z1198⟩,⟨(R (R Z2159 u46 46) u58 58),Z5974,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6825,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5001 u100 100) u127 127),Z7620,(R u76 Z482 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5509 u96 96) u100 100),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2325,Z6160,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6949,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z700,(R (R Z5106 u20 20) u84 84),Z7747,Z700⟩,⟨Z1706,(R Z5632 u96 96),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6438,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,Z7088,Z3503,Z3503⟩⟩,⟨⟨Z932,(R (R Z5187 u20 20) u84 84),Z932,Z932⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨(R (R Z2716 u84 84) u100 100),Z6624,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3710,Z7356,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4914 u20 20) u84 84),Z7536,Z270⟩,⟨(R u121 Z1274 121),(R Z5402 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u11 Z2202 11),Z6018,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R u57 Z3030 57),Z6852,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5041 u127 127),Z7656,(R u76 Z590 76)⟩,⟨Z1479,(R (R Z5531 u100 100) u127 127),Z1479,Z1479⟩,⟨(R u126 Z2390 126),Z6272,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6979,Z3352,Z3352⟩⟩,⟨⟨Z761,(R (R (R Z5124 u20 20) u84 84) u96 96),Z7775,Z761⟩,⟨Z1746,(R Z5650 u96 96),Z1746,Z1746⟩,⟨Z2602,Z6488,Z2602,Z2602⟩,⟨Z3564,Z7122,Z3564,Z3564⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5234 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5796,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6664,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3750,Z7405,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,Z7447,(R u65 Z21 65)⟩,⟨Z1110,(R Z5284 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z5836 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u23 23),Z6738,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z340 7),Z4952,Z7575,(R u7 Z340 7)⟩,⟨Z1338,(R Z5435 u96 96),Z1338,Z1338⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨(R Z3120 u128 128),Z6887,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R (R Z5070 u20 20) u84 84),Z7698,Z644⟩,⟨Z1566,(R (R Z5589 u96 96) u100 100),Z1566,Z1566⟩,⟨Z2428,Z6346,Z2428,Z2428⟩,⟨Z3420,Z7016,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5151 u20 20) u84 84),Z7820,(R u65 Z847 65)⟩,⟨(R Z1787 u3 3),(R Z5687 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2649,Z6542,Z2649,Z2649⟩,⟨Z3620,Z7155,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7478,(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5327 u96 96),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 Z2119 121),Z5869,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2923 104),Z6802,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4984 u96 96),Z7599,(R Z462 u12 12)⟩,⟨(R Z1388 u75 75),Z5484,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2280,Z6122,Z2280,Z2280⟩,⟨(R u64 Z3219 64),Z6923,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z681,(R (R (R Z5089 u20 20) u84 84) u96 96),Z7728,Z681⟩,⟨(R u1 Z1666 1),(R Z5614 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),Z6404,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3458,Z7062,Z3458,Z3458⟩⟩,⟨⟨Z899,(R (R Z5173 u20 20) u84 84),Z899,Z899⟩,⟨Z1832,Z5734,Z1832,Z1832⟩,⟨Z2672,Z6594,Z2672,Z2672⟩,⟨Z3665,Z7303,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4575,Z7518,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5372 u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2177,Z5988,Z2177,Z2177⟩,⟨(R u121 Z2959 121),Z6837,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u11 (R Z514 u3 3) 11) u12 12),Z5015,Z7628,(R (R u11 (R Z514 u3 3) 11) u12 12)⟩,⟨(R u76 Z1436 76),(R Z5513 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨Z704,(R (R Z5111 u20 20) u84 84),Z7752,Z704⟩,⟨Z1717,(R Z5636 u96 96),Z1717,Z1717⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3519,Z7093,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5191 u20 20) u84 84) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1903,(R Z5773 u127 127),Z1903,Z1903⟩,⟨Z2735,Z6632,Z2735,Z2735⟩,⟨Z3716,Z7364,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z291,(R (R (R Z4920 u20 20) u84 84) u127 127),Z7542,Z291⟩,⟨(R u121 Z1280 121),(R Z5416 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6026,Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5050 u127 127),Z7663,(R u76 (R Z594 u75 75) 76)⟩,⟨Z1497,(R Z5558 u127 127),Z1497,Z1497⟩,⟨Z2401,Z6294,Z2401,Z2401⟩,⟨Z3359,Z6990,Z3359,Z3359⟩⟩,⟨⟨Z774,(R (R (R Z5128 u20 20) u84 84) u100 100),Z7780,Z774⟩,⟨(R Z1759 u100 100),(R (R Z5662 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,⟨Z3570,Z7133,Z3570,Z3570⟩⟩,⟨⟨Z1054,(R Z5240 u96 96),Z1054,Z1054⟩,⟨(R u104 Z1954 104),(R Z5801 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2812 126),Z6690,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3756,Z7413,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,Z7453,(R u65 Z32 65)⟩,⟨Z1115,Z5298,Z1115,Z1115⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z5841,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u87 Z2855 87),Z6747,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4965 u127 127),Z7582,(R u1 Z392 1)⟩,⟨Z1346,(R Z5439 u96 96),Z1346,Z1346⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6891,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5075 u20 20) u84 84) u96 96),Z7703,(R Z650 u69 69)⟩,⟨(R Z1579 u23 23),(R (R Z5595 u96 96) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6356,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3427,Z7021,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5157 u20 20) u84 84),Z7832,(R u65 Z856 65)⟩,⟨(R Z1791 u3 3),(R Z5694 u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2658,Z6558,Z2658,Z2658⟩,⟨Z3639,Z7161,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,Z7488,(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5342 u96 96),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6807,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4989 u96 96),Z7606,(R u76 Z470 76)⟩,⟨(R Z1392 u75 75),Z5491,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2289 u100 100),Z6132,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6928,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z686,(R (R Z5095 u20 20) u84 84),Z7737,Z686⟩,⟨(R u65 Z1692 65),(R Z5620 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,Z7072,Z3472,Z3472⟩⟩,⟨⟨Z910,(R (R Z5178 u20 20) u84 84),Z910,Z910⟩,⟨(R Z1839 u40 40),(R Z5742 u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2680,Z6604,Z2680,Z2680⟩,⟨Z3674,Z7322,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4707 u127 127),Z7525,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨(R u121 Z2963 121),Z6842,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u11 (R Z519 u3 3) 11),Z5022,Z7637,(R u11 (R Z519 u3 3) 11)⟩,⟨Z1464,(R Z5517 u96 96),Z1464,Z1464⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨Z3323,Z6964,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5116 u20 20) u84 84) u96 96),Z7763,(R u7 Z714 7)⟩,⟨Z1726,(R Z5641 u96 96),Z1726,Z1726⟩,⟨(R Z2584 u58 58),Z6460,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3525,Z7104,Z3525,Z3525⟩⟩,⟨⟨(R u87 Z961 87),(R Z5207 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5784,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2745 u61 61),Z6644,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3727,Z7377,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4926,Z7549,(R (R Z296 u69 69) u72 72)⟩,⟨Z1302,Z5421,Z1302,Z1302⟩,⟨Z2232,Z6038,Z2232,Z2232⟩,⟨(R u121 Z3058 121),Z6863,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z5055 u127 127),Z7676,(R u76 Z598 76)⟩,⟨(R u126 Z1535 126),Z5568,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,Z6308,Z2406,Z2406⟩,⟨Z3376,Z6999,Z3376,Z3376⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5133 u20 20) u84 84) u100 100),Z7786,(R Z783 u12 12)⟩,⟨Z1763,(R Z5668 u100 100),Z1763,Z1763⟩,⟨Z2619,Z6510,Z2619,Z2619⟩,⟨Z3581,Z7137,Z3581,Z3581⟩⟩,⟨⟨(R u87 Z1064 87),(R (R Z5246 u96 96) u127 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u104 Z1961 104),(R Z5815 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2818 126),Z6702,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,Z7419,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36833 ok36833)
