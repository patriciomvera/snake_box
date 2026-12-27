import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 1004379691844468744) (lf 15101075617) (lf 15101075617)) (node (lf 128657491845258) (lf 1044942878508122180) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040714415) (lf 7674674288259443916838) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 8265006121918684200988) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 1004393986301149204) (lf 15771984011) (lf 15771984011)) (node (lf 46734814781461) (lf 8117233999950018412552) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 8117414167024857743410) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 100067235512366) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 127556167467044) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890978005) (lf 936825693676109836) (lf 123709890978005) (lf 123709890978005)) (lf 17249050849)) (node (node (lf 51131384569877) (lf 8855401031261475225664) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 129757338239024) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 8117513229723985657876) (lf 16040927463) (lf 16040927463)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 7084252365015470014480) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 860290892048072712) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 1062972120894373958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347153) (lf 891810587452260400) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731940491) (lf 8043735265026314502172) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971431) (lf 1004410478975811604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 8707746009480191049784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5704491029) (lf 138550143057966) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 1004411579695415334) (lf 3825655849) (lf 3825655849)) (node (lf 794719) (lf 882786895388770324) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 121508719763613) (lf 119860995244116) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 1044940128856637490) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621353597059760168) (lf 101158828245028) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260743))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 1044909887320743944) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 1044949469739343952) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 936852081955274800) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 8855220874082240544808) (lf 11745239183) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 1044957719029415956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 8707664918298619166728) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 5838921751) (lf 138550679928886) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 891817740988891178) (lf 103916399648923) (lf 103916399648923)) (node (lf 9445746397716005126304) (lf 936830091722620948) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440925)) (node (node (lf 86441664369572614215221262) (lf 117661971955796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14228693124) (lf 1004423675531460664) (lf 14228693124) (lf 14228693124)) (node (lf 16040960235) (lf 891813885987192868) (lf 16040960235) (lf 16040960235)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 860288693293219852) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 1062977070374420584) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023639) (lf 1062960569982206000) (lf 2023639) (lf 2023639))) (node (node (lf 82209907429036952849072136) (lf 123156577386536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094107699) (lf 107758515421220) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675162) (lf 6936642381429482881036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 6107144219) (lf 117660629778496) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 107764957872176) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 7305757411287486660628) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 1318945) (lf 8043744299713359953998) (lf 1318945) (lf 1318945)) (node (lf 126457663250566) (lf 1044940129527726140) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177957) (lf 990907372917112868) (lf 16175177957) (lf 16175177957)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 105012487553032) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 1062957271447494724) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695729) (lf 8560199068592405823526) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 116558702215196) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 81370236190740) (lf 15906201741) (lf 15906201741)) (node (lf 51132995510293) (lf 74770012209160) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 8707755013380910923826) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 8855274920576303972398) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 129749620613156) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 6789203536828359393292) (lf 139103053766813) (lf 139103053766813)) (lf 2105537)) (node (node (lf 85837127663781805736230924) (lf 1736788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 860290894866645042) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 828753594659684388) (lf 16040911047) (lf 16040911047)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 7084306408210998558736) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531660455) (lf 1004410478170505224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192783) (lf 990902981514461258) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 1062947375842476080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537279629) (lf 8043744272225569259548) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 909808494965243924) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 882780298319101960) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 8707908139066776682552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670533) (lf 102266795671606) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719529) (lf 1004418176765280294) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 1044916484390027284) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 121508719730829) (lf 119861129461846) (lf 121508719730829) (lf 121508719730829)) (node (lf 869299194305118368) (lf 860290895269298232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404841) (lf 111055640854564) (lf 132506789404841) (lf 132506789404841)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 1179664) (lf 4764852231) (lf 4764852231)) (node (lf 26940786647049) (lf 1062972116733624328) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 1004423677276291154) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 909834881834975280) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 102265856147496) (lf 11745222791) (lf 11745222791)) (node (lf 7717969971) (lf 122606686879780) (lf 7717969971) (lf 7717969971)) (node (lf 104576584825608357357895706) (lf 8117396129536604045320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 14429642887) (lf 1523770) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 945849386612178986) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1062930883168043028) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 1564833) (lf 138552693194836) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1062954527768805432) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1044936275599491108) (lf 16040943819) (lf 16040943819)) (lf 3178841))) (node (node (node (lf 92918464454791) (lf 8855193845887406506012) (lf 92918464454791) (lf 92918464454791)) (node (lf 127555698237576) (lf 1004410478438940684) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092909203) (lf 630578717843881992) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 1062963868517138480) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 119858042454056) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094058517) (lf 122608834625572) (lf 4094058517) (lf 4094058517)) (node (lf 53332555817045) (lf 76969035464716) (lf 53332555817045) (lf 53332555817045)) (lf 1958111)) (node (node (lf 12550643867) (lf 138551351017536) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 108858027065392) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 8117414150532183326740) (lf 7315693605) (lf 7315693605)) (lf 3326251)) (node (node (lf 6509830173) (lf 8265123246295321624660) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 891820484734795844) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 801731996492890150) (lf 1957999) (lf 1957999)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 105012487651336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300615) (lf 1004417079401119814) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184944) (lf 8707908129171172032550) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (node (lf 15839084684) (lf 1004400583371014164) (lf 15839084684) (lf 15839084684)) (node (lf 14295916741) (lf 936823494652755976) (lf 14295916741) (lf 14295916741)) (node (lf 16980598971) (lf 7748479288848530505784) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 8855301942174068244526) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 122606686961702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 8560117989505461846028) (lf 139103053717661) (lf 139103053717661)) (lf 3162371)) (node (node (lf 103914386186381) (lf 1966192) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 1004410480989077554) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 936839987327189028) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 6715398548333900709904) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 909832137216704520) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756686) (lf 1044946171204460618) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 936849882931986480) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 6715398561528040243240) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688745) (lf 945860935041040404) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 945830694041813000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 8117504244514963456060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 116558232961156) (lf 1490998) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 1044957720237375526) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 8560036929110215540756) (lf 1843297) (lf 1843297)) (lf 3375377)) (node (node (lf 8117414157133615939724) (lf 123159932829786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 1004410481391730744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241449) (lf 127550328537124) (lf 15638241449) (lf 15638241449)) (lf 3342667))) (node (node (node (lf 10134560903) (lf 113259361976336) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 122604942032908) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 1062972121699680338) (lf 50033618214931) (lf 50033618214931)) (node (lf 2072805) (lf 1044942872669356080) (lf 2072805) (lf 2072805))) (node (node (lf 1187857) (lf 7822284270745919422504) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 14965669924) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 7748515291257270468616) (lf 138003542139083) (lf 138003542139083)) (lf 2105595)) (node (node (lf 270357) (lf 117660227125306) (lf 270357) (lf 270357)) (node (lf 7010609527555859234970) (lf 1044940128319766570) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1594336947366314084) (lf 8707664924895688933396) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178789)) (node (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (node (lf 1468229558850871302) (lf 1004410481660166204) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15772246187) (lf 909834881834975268) (lf 15772246187) (lf 15772246187)) (lf 3178845))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1342130966160039946) (lf 1004423672578670604) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1089990970819895442) (lf 8559919828922833928200) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2023609) (lf 1062977062656868400) (lf 2023609) (lf 2023609))) (node (node (lf 720655664502898824) (lf 7896161319033439420456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825508373) (lf 114362027737124) (lf 3825508373) (lf 3825508373)) (node (lf 51133398294557) (lf 1044912086343516172) (lf 51133398294557) (lf 51133398294557)) (lf 8658067569)) (node (node (lf 12550627467) (lf 123158187999296) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 114362027737136) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 7674728321559367811092) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 4362346513) (lf 8855419057754612645974) (lf 4362346513) (lf 4362346513)) (node (lf 1486246157188947978) (lf 1004413780731969604) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175194347) (lf 891803990382477350) (lf 16175194347) (lf 16175194347)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 1004400582565707784) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 1004423676470984774) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 7231952432688632627242) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887580933094851559428) (lf 123155772080156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 860290892853379092) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330671253) (lf 747672308155727880) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 7674728341350577111096) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 131953073193006) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 1004403883113906214) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 81367081975828) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3285391)) (node (node (lf 103914654638229) (lf 119860592590926) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222010417) (lf 1004413779524010034) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129454227497) (lf 1062940778772611108) (lf 62129454227497) (lf 62129454227497)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 7084369458605781860368) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1004418174752014344) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595473) (lf 945870277333106768) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023667) (lf 1062950674377408560) (lf 2023667) (lf 2023667))) (node (node (lf 5301723143) (lf 95668786282536) (lf 5301723143) (lf 5301723143)) (node (lf 35737416572945) (lf 990873288258060308) (lf 35737416572945) (lf 35737416572945)) (node (lf 712789) (lf 6789203534629336137736) (lf 712789) (lf 712789)) (lf 141304224653533)) (node (node (lf 188435) (lf 116560447045686) (lf 188435) (lf 188435)) (node (lf 94905178124558541550665770) (lf 1004403883382341674) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890896033) (lf 846758097833033748) (lf 123709890896033) (lf 123709890896033)) (lf 3424537)) (node (node (lf 221207) (lf 117661569302606) (lf 221207) (lf 221207)) (node (lf 178127595151364) (lf 1004413779926663224) (lf 178127595151364) (lf 178127595151364)) (node (lf 7315742763) (lf 936846584397053988) (lf 7315742763) (lf 7315742763)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 76972189679628) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469814947858) (lf 1062970471157170268) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986896983) (lf 1044943972181000240) (lf 7986896983) (lf 7986896983))) (node (node (lf 44531361882121) (lf 113260972589096) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390700723) (lf 122607894986788) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003407855771) (lf 8560280116893024223240) (lf 138003407855771) (lf 138003407855771)) (lf 2105535)) (node (node (lf 466953) (lf 138550948364346) (lf 466953) (lf 466953)) (node (lf 9224227823600260169882) (lf 105015708942384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 7748461254658811691028) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 945860937725395004) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639371844329750628) (lf 1062957271447273508) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375457))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 81370236092436) (lf 11745452171) (lf 11745452171)) (node (lf 5704933445) (lf 6936642379230459625480) (lf 5704933445) (lf 5704933445)) (node (lf 1908921) (lf 8560118010396182773810) (lf 1908921) (lf 1908921))) (node (node (lf 936836693155233928) (lf 8855419032465845207080) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 122609640030244) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 801717702841729036) (lf 68725987057693) (lf 68725987057693)) (lf 8657969217)) (node (node (lf 1286173) (lf 7896161332227578953792) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 122610311200816) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 12953329821) (lf 122608163479612) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 945863680263340100) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 1062940778772693030) (lf 16040943823) (lf 16040943823)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 860268901815189512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053962173398212746) (lf 1044942872669577284) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855513644349823500462) (lf 8560118003799113007142) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 8855301932278463594524) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 860280997248581652) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820741) (lf 8559955857719852957704) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 8560136024794692288562) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 7822239238048180518958) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 127550328922148) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 990868890009862156) (lf 139103322218715) (lf 139103322218715)) (lf 17249050817)) (node (node (lf 51131384569869) (lf 8855419045659984740416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 860288695843356722) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 8560280123490093989908) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 1004406080123928584) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092566125265038) (lf 936859779543466058) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 909824986230177840) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537246859) (lf 8265096193911231774748) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 891817739512496148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151175) (lf 801715503818473480) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025499227553884) (lf 8560226100085774745656) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 696341) (lf 7896161322331974303790) (lf 696341) (lf 696341)) (node (lf 532537) (lf 909832139229970470) (lf 532537) (lf 532537)) (node (lf 778331) (lf 936830091722522644) (lf 778331) (lf 778331)) (lf 3211529)) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 1044957721042681906) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621357445551800360) (lf 103358119936036) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 1044957718224109576) (lf 57728185999399) (lf 57728185999399)) (node (lf 1080987069898670224) (lf 1044957723055947856) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 990895278289027120) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 100066832859176) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 1062930883168428052) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398278219) (lf 6936804508817045258248) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513899808129212)) (node (node (lf 12282159251) (lf 105565599039546) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 891806191083634730) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564843680) (lf 945837291111579668) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490077)) (node (node (lf 1319067) (lf 119860995244116) (lf 1319067) (lf 1319067)) (node (lf 15302434948) (lf 1044940129259290680) (lf 15302434948) (lf 15302434948)) (node (lf 16846266603) (lf 936849882931986468) (lf 16846266603) (lf 16846266603)) (lf 3195219))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (node (lf 101166412513416) (lf 860290892316508172) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 5460866824533992112136) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023607) (lf 945870276460675120) (lf 2023607) (lf 2023607))) (node (node (lf 79724190736521) (lf 131952670539816) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825623077) (lf 122608700391460) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029609626) (lf 7231790286609372577804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 6107389979) (lf 119859653066816) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 107758515421232) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 7453331363877431509012) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 270365) (lf 8265105228598277226574) (lf 270365) (lf 270365)) (node (lf 126458200121478) (lf 1044957721713770556) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980517101) (lf 1044950569250865188) (lf 16980517101) (lf 16980517101)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 10846928735012546469894) (lf 74773166325768) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100949364644900102929465358) (lf 1062972120760156228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 8560226090190170095654) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (node (lf 15906349197) (lf 122605479002132) (lf 15906349197) (lf 15906349197)) (node (lf 121510330785989) (lf 828737101985251336) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599027) (lf 7231970454783723536440) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 105564793733166) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 129757338239012) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 7231952416195958210572) (lf 139103322218709) (lf 139103322218709)) (lf 17248952545)) (node (node (lf 86322065875085) (lf 1753174) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 846774592856358962) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 846767993437601828) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 92368640737296) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 891817738707189768) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412305) (lf 990902975072010314) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837136) (lf 846777889042399280) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537246853) (lf 8265123215508996046876) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 1004413777510744084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 891787497708060680) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599021) (lf 7305793462074738245692) (lf 16980599021) (lf 16980599021))) (node (node (lf 85771907383428) (lf 105565330604086) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 1004423674323501094) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 1062930883167944724) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 1004406083345154104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257833) (lf 114354578391076) (lf 15638257833) (lf 15638257833)) (lf 3244363))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128485) (lf 860268902083624972) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618231379) (lf 1044950569250971730) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072819) (lf 936856480001851440) (lf 2072819) (lf 2072819))) (node (node (lf 13892706439) (lf 8264979106917989695528) (lf 13892706439) (lf 13892706439)) (node (lf 7718002739) (lf 105014769303588) (lf 7718002739) (lf 7718002739)) (node (lf 121510733439179) (lf 8560117987306438590472) (lf 121510733439179) (lf 121510733439179)) (lf 1007711)) (node (node (lf 14429905047) (lf 116560715481146) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1004418177033715754) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 6936777493816350752788) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 1826977) (lf 119861129461846) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1062950674377728056) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1062950674377408548) (lf 16040943787) (lf 16040943787)) (lf 3211609))) (node (node (node (lf 92918464454789) (lf 7084333436405832597532) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 1004411577950584844) (lf 1400875) (lf 1400875)) (node (lf 1089990970954121427) (lf 6789032397843495747592) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577781943) (lf 1044950569250865200) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 123156577386536) (lf 114908697043081) (lf 114908697043081)) (node (lf 3422855189) (lf 111063492804644) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057755) (lf 828739301008506892) (lf 68725987057755) (lf 68725987057755)) (lf 1958079)) (node (node (lf 14698127515) (lf 116561118134336) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 122608834625584) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 8560136008302017871892) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 270353) (lf 9298140914424935563348) (lf 270353) (lf 270353)) (node (lf 1486246157188972619) (lf 1004411581708681284) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7584211023) (lf 828753594659766310) (lf 7584211023) (lf 7584211023)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 74773166424072) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 945864779774967878) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 846770192460939306) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7453250302387237781643) (lf 116558702215196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 860288693830090772) (lf 129754989936780) (lf 129754989936780)) (node (lf 117112149942421) (lf 990866690986508296) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 8117414170323392626744) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 1425454) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 860285396503117862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 7674692288364302270476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3187075)) (node (node (lf 121506572230797) (lf 2064508) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 891817741525762098) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 945847186716147748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 7084333429808762830864) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 1004413776705437704) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513262256791076880) (lf 1044957722653294666) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986896979) (lf 945857082320945200) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 6862972514117985091624) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622097) (lf 945837291984273428) (lf 35737416622097) (lf 35737416622097)) (node (lf 1108007568553853078) (lf 990866690986606600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180221) (lf 8117513256112264724548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1062972118746890278) (lf 1531963) (lf 1531963)) (node (lf 6510321745) (lf 6936741465019331723284) (lf 6510321745) (lf 6510321745)) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 131956428636256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 891817741928415288) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 129749620228132) (lf 16175145129) (lf 16175145129)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 119856431841296) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 860278797688422412) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026183699) (lf 1044956072647655516) (lf 63228026183699) (lf 63228026183699)) (node (lf 2072789) (lf 1062957271447273520) (lf 2072789) (lf 2072789))) (node (node (lf 26939175854093) (lf 8265006128515753967656) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 105015306240036) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 8560172030501967134728) (lf 121510733373595) (lf 121510733373595)) (lf 2105591)) (node (node (lf 3825377289) (lf 119859250413626) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150620029098) (lf 1044957720505810986) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 1826971) (lf 123159932829786) (lf 1826971) (lf 1826971)) (node (lf 1468229559387742214) (lf 891816086688284732) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9224444023324234301610) (lf 945863679390810148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244381))) (node (node (node (lf 92368171745412) (lf 102265050841116) (lf 92368171745412) (lf 92368171745412)) (node (lf 1342130966965346314) (lf 1044940126306500620) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1089990970954113170) (lf 666607514057605128) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577798329) (lf 6936804531906789441586) (lf 16577798329) (lf 16577798329))) (node (node (lf 7674566190327676371080) (lf 8265096200508301541416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4093943829) (lf 114355585286180) (lf 4093943829) (lf 4093943829)) (node (lf 68725718605853) (lf 1062926485121433612) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 14698111115) (lf 131954281152576) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 114355585286192) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941733) (lf 7748515297854340235284) (lf 1941733) (lf 1941733)) (lf 3408183)) (node (node (lf 6509830161) (lf 8855446079352376918102) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694858) (lf 936856487451033668) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194343) (lf 936839987327270950) (lf 16175194343) (lf 16175194343)) (lf 3228009)))) (node (node (node (node (lf 80273610948740) (lf 3359103) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875314855) (lf 860288693024784392) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 1044943972181205062) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 828760191729549360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1206973497100812292) (lf 131951865233436) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 1004406080929234964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832803989) (lf 6789149491433807593480) (lf 14832803989) (lf 14832803989)) (node (lf 16846119099) (lf 7748515317645549535288) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 116559910174766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 860290894061338662) (lf 466999) (lf 466999)) (node (lf 1135028616763703452) (lf 801722100888141844) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293443)) (node (node (lf 121506840682645) (lf 123159127523406) (lf 121506840682645) (lf 121506840682645)) (node (lf 96716463925156082222497824) (lf 936846585403932722) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1621357445551800420) (lf 93461709930532) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 990866691188293640) (lf 31339370061863) (lf 31339370061863)) (node (lf 132506252353681) (lf 990906280049344592) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056435) (lf 882808885621522480) (lf 2056435) (lf 2056435))) (node (node (lf 5301985295) (lf 7600842277067709333544) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446953) (lf 1004423673115541524) (lf 62126769446953) (lf 62126769446953)) (node (lf 794711) (lf 6936777487219280986120) (lf 794711) (lf 794711)) (lf 16980484317)) (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (node (lf 94905178124558541550665754) (lf 882810541734133802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 882786895388868628) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490073)) (node (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 1459221260487139332) (lf 936853738202202168) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7449960491) (lf 1062947375842476068) (lf 7449960491) (lf 7449960491)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 8855364976076177129488) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 122604942131212) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668838203410) (lf 1062970465587028060) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986667575) (lf 1062958370958917680) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 116559507521576) (lf 44533509398541) (lf 44533509398541)) (node (lf 133053122240658) (lf 105015977410596) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003407790235) (lf 8707908112678497615880) (lf 138003407790235) (lf 138003407790235)) (lf 2056439)) (node (node (lf 10330428900450144256008) (lf 1572928) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1548349) (lf 122607894986800) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 8560117993903508357140) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 1564815) (lf 138554572243056) (lf 1564815) (lf 1564815)) (node (lf 127007486173319) (lf 1004418178241675324) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 1044946171204288548) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408225))) (node (node (node (lf 2885787659) (lf 7822284264148849655836) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 122605478903828) (lf 15772016811) (lf 15772016811)) (node (lf 5704933397) (lf 7231790284410349322248) (lf 5704933397) (lf 5704933397)) (node (lf 17248886969) (lf 8707691962986127622194) (lf 17248886969) (lf 17248886969))) (node (node (lf 936836693155217544) (lf 8855446054063609479208) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93694038668630720082395158) (lf 120959097602084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 828739301008605196) (lf 68725718556701) (lf 68725718556701)) (lf 8657838145)) (node (node (lf 15944730714125) (lf 8265096213702441074752) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 127556167467056) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 8117504222524730900500) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 15100813469) (lf 107764958093380) (lf 15100813469) (lf 15100813469)) (node (lf 128657491869899) (lf 1004418178778546244) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943791) (lf 6789203551122010554406) (lf 16040943791) (lf 16040943791)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1315106069458231300) (lf 666607518017028104) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1695823) (lf 1044957722250641476) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8560136018197622521894) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 1004396185324437524) (lf 12684976269) (lf 12684976269)) (node (lf 6241820693) (lf 8707529810309797806088) (lf 6241820693) (lf 6241820693)) (node (lf 8389615675) (lf 8707709977384637136946) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 8855256906177794457646) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 127558314950692) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 1044912086343614476) (lf 123709890977949) (lf 123709890977949)) (lf 2105585)) (node (node (lf 85835946946058649289785356) (lf 8855446067257749012544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 828760194346844210) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 8707908119275567382548) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 882810539452432392) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 945866978798223434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014928) (lf 936846584397054000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86321394720901) (lf 8855392004271011168284) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 891794096455729172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 828737101985349640) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227553852) (lf 8707800052675719594040) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5704491029) (lf 8265096203806836424750) (lf 5704491029) (lf 5704491029)) (node (lf 466985) (lf 1004413778718703654) (lf 466985) (lf 466985)) (node (lf 778327) (lf 945837291111481364) (lf 778327) (lf 778327)) (lf 3293449)) (node (node (lf 121506572181645) (lf 131955623329876) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 1062954527366152242) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621357445551783976) (lf 107756703318052) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 8265006115321614434320) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 1062954524547579912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1080987069898670224) (lf 1062963868517261392) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315731) (lf 1044938474622779440) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 100066832859176) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1062972117538930708) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 7231952413996934955016) (lf 50033349713947) (lf 50033349713947)) (lf 1056887)) (node (node (lf 14429642899) (lf 105565599039546) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 1004411579963850794) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 990873288056373268) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 1319063) (lf 123159530176596) (lf 1319063) (lf 1319063)) (node (lf 125358554259588) (lf 1044936275599810616) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726091) (lf 945857082320945188) (lf 15906726091) (lf 15906726091)) (lf 3227987))) (node (node (node (lf 2751602697) (lf 7822176177757792567324) (lf 2751602697) (lf 2751602697)) (node (lf 127555698237606) (lf 1004406080392364044) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410819158163) (lf 630578717038575624) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 990906273405468720) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 138549740404776) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825623061) (lf 108864469516324) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956382669815962) (lf 7674512144379207122956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 10537361555) (lf 123158187999296) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 122608700391472) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 7674692292762348781588) (lf 7047258149) (lf 7047258149)) (lf 3195179)) (node (node (lf 2214830097) (lf 9298122896727891165262) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442438) (lf 1062952873400983612) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980484325) (lf 1044956066809085988) (lf 16980484325) (lf 16980484325)) (lf 3539297)))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109426215) (lf 122604673597448) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929432590) (lf 909835982755938374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084153393) (lf 8560235097389424853030) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (node (lf 12617859212) (lf 860285395295158292) (lf 12617859212) (lf 12617859212)) (node (lf 14832804051) (lf 846751500763168776) (lf 14832804051) (lf 14832804051)) (node (lf 16980599019) (lf 7305757431078695960632) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 105564793733166) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 860280998456541222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 7305739392490930634764) (lf 123709890928797) (lf 123709890928797)) (lf 17248952513)) (node (node (lf 103914386186389) (lf 1785946) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 1004406082942500914) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 882796790993436708) (lf 16577781959) (lf 16577781959)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 7822176171160722800656) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999046) (lf 891787499385962504) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843434513) (lf 1004423676739420234) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 882806686598234160) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 702640716170477700) (lf 9298140883638609985564) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 936830092729516052) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 909801896485978120) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599005) (lf 7674728343549600366652) (lf 16980599005) (lf 16980599005))) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639145) (lf 1044940128051331110) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 747678905225494548) (lf 1827031) (lf 1827031)) (lf 3293453)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 882810542673657912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175145189) (lf 115454224236580) (lf 16175145189) (lf 16175145189)) (lf 3260747))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 1004384090159480844) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026200147) (lf 1044957723190165586) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990869) (lf 945863679390810160) (lf 1990869) (lf 1990869))) (node (node (lf 13892968591) (lf 105564391079976) (lf 13892968591) (lf 13892968591)) (node (lf 63225610002451) (lf 122606955348004) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139091) (lf 7674692286165279014920) (lf 138003542139091) (lf 138003542139091)) (lf 909407)) (node (node (lf 963870385950048390) (lf 138550948364346) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 990896932791222314) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 7674647256766074994708) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 1269911) (lf 123159664394326) (lf 1269911) (lf 1269911)) (node (lf 1468229559387799623) (lf 882810542942093372) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16846250187) (lf 936852081955274788) (lf 16846250187) (lf 16846250187)) (lf 3277145))) (node (node (node (lf 756683911430455428) (lf 95667980976156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1342104577880973322) (lf 1004418175020449804) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 981902380739747986) (lf 6936606350433440595976) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577650871) (lf 1062964968028782640) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817677) (lf 131952670539816) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094107685) (lf 111057050353700) (lf 4094107685) (lf 4094107685)) (node (lf 53332555816989) (lf 882782497342259212) (lf 53332555816989) (lf 53332555816989)) (lf 1827007)) (node (node (lf 12550627475) (lf 117660629778496) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 111063492804656) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 8707709960891962720276) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 532513) (lf 8855446078252865290324) (lf 532513) (lf 532513)) (node (lf 1486237360290619402) (lf 909834889686761540) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584210991) (lf 846767993437683750) (lf 7584210991) (lf 7584210991)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 122604673695752) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 1004418178912763974) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 936842186350526506) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 15839232140) (lf 828743701672427540) (lf 15839232140) (lf 15839232140)) (node (lf 14295916693) (lf 1044909887320260616) (lf 14295916693) (lf 14295916693)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 116559910174766) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1004400584578973734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 7453367388276404027404) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195139)) (node (node (lf 121508719730843) (lf 116562057658446) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 891810589130145842) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 990883183660941348) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 95667175669776) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 936823495659749384) (lf 31338833174565) (lf 31338833174565)) (node (lf 132506252353743) (lf 1062960569982378058) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255332435) (lf 990893079265738800) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 7084333443002902364200) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446959) (lf 1004418175557320724) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 1044909887320358920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050861) (lf 8707908145663846449220) (lf 17249050861) (lf 17249050861))) (node (node (lf 116558702747780) (lf 131953610063926) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064487979) (lf 105014769352746) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 801722100888240148) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490065)) (node (node (lf 8117414157133615890572) (lf 138553498501216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178127595274309) (lf 891813887665029176) (lf 178127595274309) (lf 178127595274309)) (node (lf 1080992019110461608) (lf 828760191729549348) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 1004393985764278284) (lf 57728186064937) (lf 57728186064937)) (node (lf 12470512453668972429395) (lf 1044956066809110620) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1876181) (lf 936857579513495600) (lf 1876181) (lf 1876181))) (node (node (lf 26939175854089) (lf 8855301938875533361192) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 122607492284452) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139035) (lf 8707745983091911983112) (lf 138003542139035) (lf 138003542139035)) (lf 2105583)) (node (node (lf 172041) (lf 123157785346106) (lf 172041) (lf 172041)) (node (lf 9224227824150620029082) (lf 105015306240048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 1237135) (lf 138553095848026) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511622) (lf 1004411581171810364) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1941613) (lf 990899676335603748) (lf 1941613) (lf 1941613)) (lf 3277149))) (node (node (node (lf 92368641532038) (lf 7896044218846057807900) (lf 92368641532038) (lf 92368641532038)) (node (lf 10994736881380318601226) (lf 1044957718492545036) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1744981) (lf 666607514862911496) (lf 1744981) (lf 1744981)) (node (lf 2105577) (lf 7231952437086679138354) (lf 2105577) (lf 2105577))) (node (node (lf 936828446616682632) (lf 8855392010868080934952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1387141674337452052) (lf 115461539381284) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 68725987057749) (lf 6789149493632830849036) (lf 68725987057749) (lf 68725987057749)) (lf 8658067521)) (node (node (lf 14698373275) (lf 138551351017536) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 115455096930352) (lf 12685107357) (lf 12685107357)) (node (lf 15906676933) (lf 8117450179329202356244) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 6510092321) (lf 9298167939321234718810) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 936856481008582724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 945847186716229670) (lf 16175194319) (lf 16175194319)) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 127004935774343) (lf 828737104602660872) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125297862) (lf 1044957722384859206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347177) (lf 846774590507466800) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1206980094170578948) (lf 138548935098396) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943850287122137102) (lf 882810540257738772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 6936723444023752441864) (lf 14295802005) (lf 14295802005)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 123156980039726) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 882796792805621798) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232471708) (lf 828743699055018004) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3318163)) (node (node (lf 103914654638221) (lf 138552290541646) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 1004418177570586674) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282160193960349040680) (lf 828755793682972708) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 8855256889685120040976) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1004423672310235144) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429430990) (lf 990906273606893648) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990867) (lf 891816085010481200) (lf 1990867) (lf 1990867))) (node (node (lf 9731956875) (lf 7822203205952626606120) (lf 9731956875) (lf 9731956875)) (node (lf 62125695639569) (lf 1044940126843371540) (lf 62125695639569) (lf 62125695639569)) (node (lf 794709) (lf 7231925392399170682888) (lf 794709) (lf 794709)) (lf 16980484285)) (node (node (lf 450583) (lf 123157516910646) (lf 450583) (lf 450583)) (node (lf 94905178124558541550600218) (lf 882798991828877354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714698912) (lf 891794094777827348) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375389)) (node (node (lf 778267) (lf 123159127523406) (lf 778267) (lf 778267)) (node (lf 1459221260487139332) (lf 1004418177973239864) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8255266891) (lf 846777889042399268) (lf 8255266891) (lf 8255266891)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 6420223628153316507676) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 860285394758287372) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972421138) (lf 1062972122370768988) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 2023667) (lf 936859778536783920) (lf 2023667) (lf 2023667))) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390676114) (lf 122608163455012) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956933029675210) (lf 666609713080860684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 105015977410608) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 8707691946493453205524) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 1826959) (lf 7896161339924160348238) (lf 1826959) (lf 1826959)) (node (lf 126458200178887) (lf 990896933999181884) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175177963) (lf 1044949469739221028) (lf 16175177963) (lf 16175177963)) (lf 3440993))) (node (node (node (lf 5033271307) (lf 7896071240443822080028) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 860278798225293332) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 7674512142180183867400) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753999036600) (lf 7231970451485188653106) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1204243) (lf 7084369475098456277038) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 120952655151140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406669852) (lf 846753699786522636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105597)) (node (node (lf 33537050976269) (lf 8855392024062220468288) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 129755190755376) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 8560226080294565445652) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 12953329809) (lf 127558314950719) (lf 12953329809) (lf 12953329809)) (node (lf 119860593516682) (lf 990899676537126980) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911055) (lf 6936804525309719674918) (lf 16040911055) (lf 16040911055)) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1004384089891045384) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1062957277017636932) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 8560172046994641551398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (node (lf 15906349227) (lf 105013292957716) (lf 15906349227) (lf 15906349227)) (node (lf 5704818709) (lf 747672307484622856) (lf 5704818709) (lf 5704818709)) (node (lf 8255332443) (lf 8560172053591711318066) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570453523) (lf 102266258800686) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 129755190755364) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 1062926485121531916) (lf 121510733455517) (lf 121510733455517)) (lf 2105569)) (node (node (lf 85837127663781805736280084) (lf 1687630) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1004403883919212594) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 91262686642212) (lf 15638257831) (lf 15638257831)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 6420223621556246741008) (lf 1409392645) (lf 1409392645)) (node (lf 819750800968704134) (lf 882780300131205128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712209) (lf 1004418179181199434) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837160) (lf 1044932977064558640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940485) (lf 9298113862040845713436) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260750) (lf 1004411578487455764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 846751500763267080) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 8117513249515194957880) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 117108525670547) (lf 8855446057362144362542) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 945847187588923430) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 990873288056274964) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 121508719730837) (lf 138552693194836) (lf 121508719730837) (lf 121508719730837)) (node (lf 141300197728441) (lf 1062947375842844722) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145191) (lf 108856349163556) (lf 16175145191) (lf 16175145191)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 8855301925681393827856) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 1062924286098661384) (lf 31339370061861) (lf 31339370061861)) (node (lf 131956429430928) (lf 990907373118521426) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846315699) (lf 891820483057057840) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 102265856147496) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 105014500835364) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 7674674271766769500168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 12282159239) (lf 7896071256936496496698) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 1004413778987139114) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 1044916484390125588) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 1319055) (lf 131955623329876) (lf 1319055) (lf 1319055)) (node (lf 125358554259588) (lf 1044957721445335096) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726059) (lf 990893079265738788) (lf 15906726059) (lf 15906726059)) (lf 3277139))) (node (node (node (lf 9740061023700435124228) (lf 8264898035527627112476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 882810539720867852) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 6124949611188743929864) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 1044949469739221040) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059465) (lf 116559507521576) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058533) (lf 108858027065380) (lf 4094058533) (lf 4094058533)) (node (lf 1810525) (lf 747674506507878412) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 10537361547) (lf 131954281152576) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 108864469516336) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 7748479269057321205780) (lf 7315693637) (lf 7315693637)) (lf 3309867)) (node (node (lf 4362346525) (lf 8855401042256591503444) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 891820491177246788) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1062977062656868388) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 1004393985495842824) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644899552838074382) (lf 1004413780866187334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 8560280133385698639910) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (node (lf 15839232170) (lf 801722103908155412) (lf 15839232170) (lf 15839232170)) (node (lf 121510330785941) (lf 882780298319003656) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 7674692312553558081592) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 8265006131814288850990) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1004396186532397094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 7674674273965792755724) (lf 139103322218653) (lf 139103322218653)) (lf 17248821441)) (node (node (lf 121506572230805) (lf 1835104) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 882810542271004722) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 909818389160312868) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 8855193839290336739344) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1004411577682149384) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 1044946177043005514) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011597586640) (lf 891813885987192880) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1171471) (lf 9298167905236374257692) (lf 1171471) (lf 1171471)) (node (lf 26941189333009) (lf 1004417076045676564) (lf 26941189333009) (lf 26941189333009)) (node (lf 999917328870719638) (lf 936823494652854280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598973) (lf 8707746011679214305340) (lf 16980598973) (lf 16980598973))) (node (node (lf 116558702747794) (lf 8855301946572114755638) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526441) (lf 1044926379995160614) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 6936723450620822208532) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 882806688410271800) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789388457) (lf 120952453464100) (lf 132506789388457) (lf 132506789388457)) (lf 3293515))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 105012755988492) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 1062964968028889170) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980533461) (lf 990899676335603760) (lf 16980533461) (lf 16980533461))) (node (node (lf 7600842263877932630150) (lf 105564391079976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 12818186276) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 8560136001704948105224) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950)) (node (node (lf 188437) (lf 116560715481146) (lf 188437) (lf 188437)) (node (lf 138001260044443) (lf 1004423674591936554) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 8560090972305744085012) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 1468220762757849094) (lf 882808887433527356) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16846250155) (lf 1044938474622779428) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 8855220867485170778140) (lf 79174032212100) (lf 79174032212100)) (node (lf 1342130966965370923) (lf 990896930777956364) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1089988771796639890) (lf 7231754255613330292744) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023657) (lf 1044956066809086000) (lf 2023657) (lf 2023657))) (node (node (lf 114909770817673) (lf 138549740404776) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107669) (lf 122609103093796) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605909) (lf 909804095509135372) (lf 68725718605909) (lf 68725718605909)) (lf 9445859000902036996286)) (node (node (lf 14698111123) (lf 119859653066816) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 122609103093808) (lf 8389107741) (lf 8389107741)) (node (lf 1908965) (lf 7305793440084505690132) (lf 1908965) (lf 1908965)) (lf 3391797)) (node (node (lf 794657) (lf 9298167936022699835476) (lf 794657) (lf 794657)) (node (lf 1486246156383641610) (lf 909834883244310596) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449731119) (lf 882796790993518630) (lf 7449731119) (lf 7449731119)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 860285394489851912) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 990900776048754758) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 6789203553321033809962) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 119857237147676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 1004403881905946644) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1062924286098178056) (lf 14832804037) (lf 14832804037)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 123156980039726) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 860288695038050342) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 8117504218126684389388) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3219847)) (node (node (lf 88521223348365) (lf 117661569302606) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1004411580500721714) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 1044926379994693668) (lf 62129454243881) (lf 62129454243881)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 8855220860888101011472) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 945830694914506760) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573265) (lf 1062972121162809418) (lf 123709085573265) (lf 123709085573265)) (node (lf 7718199347) (lf 1044936275599491120) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 95668786282536) (lf 5301723147) (lf 5301723147)) (node (lf 62125695688721) (lf 990896931314827284) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510272597) (lf 1062924286098276360) (lf 6510272597) (lf 6510272597)) (lf 17249050813)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 860288695306485802) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 141302345474257) (lf 828743699055116308) (lf 141302345474257) (lf 141302345474257)) (lf 3522833)) (node (node (lf 778273) (lf 116562057658446) (lf 778273) (lf 778273)) (node (lf 178126521409540) (lf 1004411580903374904) (lf 178126521409540) (lf 178126521409540)) (node (lf 7315742795) (lf 846774590507466788) (lf 7315742795) (lf 7315742795)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 105012756086796) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470404365078758055954) (lf 1044957723861254236) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 138554707312852) (lf 990900775847247920) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 26939175837705) (lf 1376296) (lf 26939175837705) (lf 26939175837705)) (node (lf 102266796662930) (lf 105015708942372) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003407855819) (lf 8560226073697495678984) (lf 138003407855819) (lf 138003407855819)) (lf 2105567)) (node (node (lf 466965) (lf 131953878499386) (lf 466965) (lf 466965)) (node (lf 9224227824150619963546) (lf 122607492284464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 7674674278363839266836) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1564823) (lf 131956428636256) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1004413780195098684) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 1044942872669356068) (lf 68727060930661) (lf 68727060930661)) (lf 3318163))) (node (node (node (lf 92368641532036) (lf 9297996768450533867548) (lf 92368641532036) (lf 92368641532036)) (node (lf 12550791339) (lf 105013292859412) (lf 12550791339) (lf 12550791339)) (node (lf 6241820755) (lf 6567707497755597504520) (lf 6241820755) (lf 6241820755)) (node (lf 2105529) (lf 7674674294856513683506) (lf 2105529) (lf 2105529))) (node (node (lf 936836693155233932) (lf 8265105207707556298792) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 115455096930340) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 8560036924712169029644) (lf 53332555767837) (lf 53332555767837)) (lf 8657969249)) (node (node (lf 8043618171440365453450) (lf 7896134310629814681664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 122609640030256) (lf 16980091067) (lf 16980091067)) (node (lf 1876165) (lf 8560172037099036901396) (lf 1876165) (lf 1876165)) (lf 3359035)) (node (node (lf 10805813393) (lf 122604673818632) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 945863686705791044) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 1044926379994775590) (lf 16175194287) (lf 16175194287)) (lf 3342697)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 1004403881100640264) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 1062958376529264710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 882803388063301680) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86321394720907) (lf 7896134290838605381660) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 882786897200971796) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 7674593206973476683784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 237589) (lf 131953073193006) (lf 237589) (lf 237589)) (node (lf 4362543159) (lf 1004410480183771174) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 846758097832935444) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 121506840682637) (lf 117661971955796) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 1004423675128807474) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 97859890708516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227975))) (node (node (node (lf 882786900221427845) (lf 102264245534736) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128487) (lf 1044940126038065160) (lf 57727649128487) (lf 57727649128487)) (node (lf 123159329751184) (lf 1004423677142073424) (lf 123159329751184) (lf 123159329751184)) (node (lf 1990835) (lf 909830483788398640) (lf 1990835) (lf 1990835))) (node (node (lf 9731956871) (lf 8264925063722461151272) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 1044916484390510612) (lf 62126769446929) (lf 62126769446929)) (node (lf 189122443133012) (lf 8560090965708674318344) (lf 189122443133012) (lf 189122443133012)) (lf 16980353213)) (node (node (lf 712727) (lf 131953610063926) (lf 712727) (lf 712727)) (node (lf 103916399648939) (lf 1004410480452206634) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 909808493555744788) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 778255) (lf 131955220676686) (lf 778255) (lf 778255)) (node (lf 15302557893) (lf 990896933730746424) (lf 15302557893) (lf 15302557893)) (node (lf 7181262891) (lf 882806686598234148) (lf 7181262891) (lf 7181262891)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 7084306414808068325404) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 1004400582834143244) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 1062977062656868447) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023655) (lf 1044946171204288560) (lf 2023655) (lf 2023655))) (node (node (lf 82209907429036952849072140) (lf 119858042454056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 107764957872164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191345281055680184474) (lf 666609713886167052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 3959660571) (lf 116561118134336) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 122608163455024) (lf 35738222026781) (lf 35738222026781)) (node (lf 133056612319460) (lf 7231970434992514236436) (lf 133056612319460) (lf 133056612319460)) (lf 3309863)) (node (node (lf 8191210140627507527822) (lf 8265096221399022469198) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 117661570228358) (lf 1004423675799896124) (lf 117661570228358) (lf 117661570228358)) (node (lf 16980484331) (lf 1062963868517138468) (lf 16980484331) (lf 16980484331)) (lf 3473761))) (node (node (node (lf 5033517067) (lf 8043645193033766928412) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 747678908379611156) (lf 15772115115) (lf 15772115115)) (node (lf 51132995624981) (lf 7748299118475156291592) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 7674692309255023198258) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 100067235512366) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 122610311200804) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441811996) (lf 882782497342357516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17249050865)) (node (node (lf 51129237020685) (lf 8265105220901695832128) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 129749620613168) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 8707800032884510294036) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 15100813457) (lf 860264503768612872) (lf 15100813457) (lf 15100813457)) (node (lf 128656686538890) (lf 1004423676336767044) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040911023) (lf 7231952430489609371686) (lf 16040911023) (lf 16040911023)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p29916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16447ba4f8983e63e227d1c5bf1f453e460fe8f909ef719247bd4f5583f63d52797c0551e5d3d6e1c48f5a826b0e5409a4efd87223bf2152c39505491096297842489bb14ac26e441f8a5e107a20ec52f0839108e2978422861f0e4c187431387260c4a18ac39306290d661c8835886a70e441a9435187220d4225ac52d096912ce29684b2896314b4258430d87260c32188c393062112b629684ac895f14b425743ab871e0eaa1d4c38f075114fe294853e89cb14ac27244e18a56138226fc52b09bd138e29584e28a7b14a429e453b8a5214ea2a0c5290a813e3e0fc8f8e9e2b14b478a4f2787263c9a7f3c03b1dbd3f9601e87ae9fc717dc3164fe181f2015c1154fdf9a3205546444739901e1ce2153c227045a162c1534fdd821e04ca3a4c74903813f6e01783ba8eeb203c3ba4e438bee189a6eac05f0b220f92681c0c9018a006a4c1c50b0a7d24ae6a28e4302fa340a190c321064e0c7c461432192560c844664981872a030409a474583ce0d7c0af818689131e343a2447f8912374c690847f1ba90f1601b83c492fb17cc2f8855e889725f44c0844b13053f66029803500d93f5e324811908dd3f562e8855e86ab0e441aa47698efe1da27e9c10f08e13f467e58fcf80a608b27e6c52b0a5a11aa7e5c58f0b161bba7e4c27706a53786087846e9a4f1a441aa44898912349423e8d26891312242408de09eaf1bfc7ab43ad8e060eb27e3c7f50e4b1f5c3924fc58b0e08a27e1c0b305390d5e1c883569f830e4434883569f7f143c2234fbd83ee02a407b42a9872a0aa27ddc38f03f20ea27dcc5630b4109b603d826c9f6f0a947dac5ff0bf6157a139c07b04e50ec638783b09f67158c1dd4fb19f62329406c8cfa9f63036c06e8c6a9f5f34dc0aa8ca49f5b1b6c368867c9f571bc43534fa9872218ec31f83588e3b16fc38e8fa29f4f00ac7d04fa5872218ec31f83529f4701fc1394fa18ace0ef27cfc5670b7201ec01582730ec60ef23cbc7d70f2d3e762ac855b0d393e6e2aa85570d393b3e2c88ece9f3304940c34f978ada161c7b742ab8dc21b7436d8221062a07541554f95871e1c3c10083ac9f271c3c10083ae900b205440b88049f23030407b4f8f86fe3e3638183ae9f171bd41cf4f898a421bdc21785349f0f07f41d74ebf8152028c75f805700353e167b786fd0ddd3e0e297852d07c9150e38785429f0305640aa8d548cf719cc33d86ee81f701fc13840f581f6071c07a4f7f82aa34ea419c2b1057620ca2a1c5290402150a7bec55f0c96179a7bdc11908e50bf61c582fc8e471c8c3c84f79804a0ee27bbc059019a0f927bac2ff1d9d0b4e00d8ed505a60c427b9c08707f92146217842910a13dc63c0876b903a1daa39fc8170e7d3dbe346868b0abd3db62e486029ed7021c1ff4f69871e1c2419583b09ecf0e3c1d84f658d1e142436144c982c21322210c52f019a10827b1c08708013d7e29081f51ebe14d43f0c7890fc61f827b0c1fd01f13d7e0fa83a29ebb00e4773801a9eb71a240b1833a9eb30e4434c8f578be21bba7aac5290a1a14fa7a9c52b07221a6c3774f51807a0f0a7a7c64902320b6a7a6c0c11e9707f407841b58c72197c2af41b38366070c0da4f498afe01341e94f47846e3d161028f4380ce1d4c391c8130e453d062fb862a9e7f00e40954f3d834604aa79dc6910ddd3ce63fe87549e6f09441024f35803e036404d4f338e261e3a798c24b04093cbe2a983e09e5b16dc2ec4f2b8b721762794c3b90bb63c963c987fd901a1ff23b1cf250ec53c9e336814b06211e9e3d38f2590221e3a791c60508813c8600a801100dd3c7e3d388110ea13c76015856b04093c6e075806e825b06940964f198c3a185c3774f178c8e1a6c16e4f158cda052c2584f1383821f3c40b87489e231e9c40887289e1f19bc33a86ee9e1b00ec1e14f0b8bea18aa784c1c7038a0aa43718312826b17dc154412f8d1e138203bc135002604ba03ac077001e01d2783c5290a853c162c3825d060a3c0e02d822c8c5f3b9c09546298c521b543174f018b6e176a77fc5d101220ffa77ec69906a53bee2af86030c761bba77cc54b0b3d3b9e085810903bd1d6e2d08ee70eb53bde2ba83c2884318042104ef5872a0a9a779c52f0c02109275fc18b032e028c0ef8109015a006c0c581971d7d3bc602e801a9ddf000c3b347618a5e1082390c7210ec13bb63af87a38fae1e8a3cdc8110f4d1c4e389879a9dd700042be820e9dd31e6c773c8110fdd3b9640887629dc71e743d447c78b7209c238cc7190f8d3b8600087f18af60f4238bc7170fe11e7638b879c8ecf16dc1f7471d87de1c743b3475d90261d723d7c5770f5d3b7e2b883c28f5f12741e242a3872a0a8a38ec71d0f5d3b763ae88130ec93b6e408875a9db315f42d0473390121cca76bc1450292006a76ac1470286006a1d7c38f075d3b4e05982b301c13b46315856d0c593b3e02f822c87430e1c1d04ecd80d201ac00d4ecb88ee120c74d4ea98c1e182c7544ec9821a3b1e31f82da9d8b156c168822e9d1f3a3c76282e105da36e2762ce7f05c63732761c991131e10bc4244e8f9cee370c1738e8e9d83015c75fc05b03bd3af601d83c69d7700e40994d8188f2120c6c04eb9890e0eda631ceb918c6007c0118cdc98c73ae4639802918c53ae60108027005a319275bc1f5073d) (ReplayFast.packedGroup 6 0x411677a82a904f6085c2af443b83fe10ec82250f18b8e179a877c6d30dc6189a778c1df022e3bc2876c1750d361382875c0bd017e006a874c50d21cf1c1c7f84fff9ffe0e8a872c15f0d0a0cea871c3771f8143863358314a1bf1bcc2758534a1bb1c1c2208f06a1b70dec1d750d983fa434619790d0a1af1dd43bc4cdb9ce2336c1248de6a1ab09346d850d38ad60eea868c7091ecd433e86790d11b92092471b50d184ae09446d050cf994a332c1258c8aa19b3b5c2594f5d810a3d724f7c4f309e227ba865c14b096943263419018822f045c08981dea18f00dc03950c588be12b2861c425087943060f6836b0dea0c8c1cf50bf872205a40ef50bd8a0a150285dc16906ad196e30080cd084505060a0865aa10f06647735067a10e0ee23a3c1691a4d1d060b4906681ab117c25840d382be0e240f280d5030a034c06b87470e7b1ce40ad40d58e821cf439c871f01aa056a855d0ab02de0b5a85cc28906ad42de0218210a13f180484f50ab9e9e42ac16c50b58e1e14fa859c37b1f2506e60dc815aa163047c0f18186a15f0adc30947438e86061a856c3711f2542ae32384e0a15300d4037430d82860c32853c165024e06b27adc2c71eb5429608682d6a147052c25950198de64062850cd030551427e06682a88cb7196c17e509d8fb214d284dc06f2127005c09547b78e961eda3bdc3291ece1b4c36a90928e871d0c3bd509989121a9a7f5c4f91fd5425e13c8ef4a12b081c13582a48aa31c5c2a8509184260a9415186e32121424e10982a921230754189508f88be3c52820c37120813f260668fc8a11b0ee4845c09b21131cbc3cc50878b42421638b8790a1071b84361508184fe0d5a83fc0351eae006a83ec1cf01f141ee01b83c0a0f316341f150778bc618aa7fcc1f51ff141d60868130993f335c6488239193d41ce24a812e8f9f1f3c3ed50718e861e22837d035077541163858f06a07b17d481e5041a08a09dc1d781c3038e4102836c6dd204141ae3868f868a1f1c04287506982ca059c766506784ee3f0281fc15f207d41960b28167003540fe1b3903e9f1b07f47c6506382d606c20d7c165024e06ba830c6d30db61b0a400c72f1001417e13b828ca0bb1994377505b8c861bba82cc1f920af1c341d750558bde0a6a829c5a120a31c5c3a9504382d2410a827c02b0139413602a806ea097173c1414f47816617b47a3504984ee40840e78fc087430db437a83a0a08f13e43798534a08b09dc36886d506ae073c810504384ee410681086dd06ad40fe342833ca07b1c34316503b8d5240e63f58782a00b084c18981d502693e260618fbc837702bc0dd90049efb1bdc7be8f88a06f00ec1e050358eb21e62398c76b0e6140ce281853e881b02ec2064737884e14ea06fc73701bd40c634d84e4a05f0a2c07a502d8bc2157a815c0a70142006a814c4e509c6117c28e5027807202b2812c69502da0b541ac50238182408613b8ef490331cfc3a444898912206280fc283052140760608fbca037014c11550199efa14d280bc587045540562ba83bea02707ec783501182d6138a807c5eb081540362c883e2a0173ce42ed500982ea1a6c27150078dc612ca802c33d04d63bd2801c1e720031be41d04fff8e6a1e227fec0c11de9143e2878ff09ff703047f64ff98df60e843f0c7e10a693fde3f6861490171a3c271478b8f16202a7fac1ff0a7d3fce0ff8f068e771cec3c44ff183f614fa7f7cf5700e13fb62fb8ef49f93180477a429d8bde0a727e1c5871f9d3ede2b883be9f171c643ca4f7d8d521fac3ed4f5f848a36c21d8c38f07611d3e3b4874e9eaf013c02881de9e8f037c30987378e6e202a798c5f508453c2600a806c9da717d43124ebf816a038275cc5f705491df63be87e49d6f046432482dc9307003c00b8132906700e475f42d387260b4a40fc5731ef920761ca8fb69037008c7a34817870e3d7a40ac5291305204e0128fb290231a347ab471d80fe1c72407c38d1f8520361ca8fc890130af44194807870e3e2a07dc5bf01f5132629184c89007072478447e38aca3cc21d1c38707450a6e1c6829a8faf07c476945358a4214d214ec38d05390bee1c582fa86730e2419c47b5870e3ada1cfc387073d0e761c3839c87370e1c1cd478d805e3ae2205c52708151d2e3c6874a8f171e343c5477d8f1a1df239bc78d0e6d07063f181c08e871f8c3a1477f8fc61ed239ac7e30e691cee3f1873a801b1dfc00647598efe1d62397c77f0e5d1c9e3bf87268e371f5c38d47bf8fae1efa396c7d70e591fb640488068ee3203c3b847eb902e20523e7c8170f9d1dbe40b876e8fd320743f4471f903a1c7a3d9c81d0f651dde40e87768fab200c3ea47cd90061f323e9c80d0fa51ef640687bc8f5720343d5476d901a1db2395c80d0e551f2e40987ca8f77204c3dd47e790221f9a388c8110e211f0640887c08d9f207c36747e990361b3a2a8c7e90aa11f9e3f385508e9f1fb42a8474d8fd615420e0c74d03811d2e3a781c08e8f1d2c0e0471f8e8e0702006c71f00191c6e38d800c8e2b1c5400647118e2200327f5c1e90a4214d43ed8817102a1a143534fe9807a12641e3433787120cda19dc38906750cf61c4833c898f148c263440f8a4e103a206c527081936062438d80825f14ac09743ad871e0eb21d8c2010761349e1c88d269eeb)) (q (ReplayFast.packedGroup 6 0xa5414685c705051c961c983950b0e08bc00a8041001e3f14118825d04be451c56b8bad143615ac01882050eae1c9403387f301a202b41c983951f8a097412f8a1b15ae00c411891470ad608143ab87250f2e0eec3f98a83034a120c5df4a8387260e547e2825d15ae2a4c175916517051d3e2df874f1f451d8e3b183b88fe72ecc5ac8a61008a1fca165c93b059628fe51f85650ac62b7a51fcc010ad62c02165c93b0596294a501c5590bcd1fc62e28f6a85971fc416547f381ae019a3f8d14707220e3c8b287f117ce2b7c5c782e705d60b8c5e687f3153a2eb42b986bd147e2ea41c18a25092a068c1438023008a2fdc533914916751fc68a387f115ca45945698a0315ae28fc5048045004a0e441c78a8314ee03fc1748adb0d7a0e0c0bc828705162b3c5658a4f00f6035c3888729012d2a0e2b9914715ca28fc5048045004a2c042bd81d70dce12cc54186bb15f6120c1dd878f0e260f4c2518af516cf18f4087849508dd2a0e8a38ae5147e28240228025160215ec5ec8ba90f1e12543898af51443128c1e94a0387220e3c17282e114ee2b6c35e838302f2068c1438a4f159600ac1dc908916251fc68a380310fe20b9c17582e30fe615cc5b38a21050e0a2c10287570ea61cb43cb87171506280c51f8bc322422eca501cbd914052a0e1c8838f070605e45ec8a4b15062a1c06b807b012d2f665d4847507752ea61c983950cae156c1178ba5801e005c0984a2180622ea451f8a2122be0eec23a84790cae18f45ec4b6780621af435d8ba917ba120c1dd915f144228fe12d91048fe708c4882823107260e3c8a6824b04a228423f8d165228e28fc5d087f1046209448828a168fe300c43f8820485970b2c3f9914707260e5451f8b7b22ca2b4c5d2803116ce089c1188205046215ec3a987170b3e18245aa4b678062014c50b825116cd45961c88393072a458e16c82d70ab62e4e00b822e947f0e441c98a3e96f70e441c99107171d28fe8838b928fe70e441c9910717410b2e1658c0116021fcc5bd8a3e983f04cc1c08656979302141414b7b960200c45bd824916cf458c1024a4583520a3a3f9c031220a08c481a42cd80f6026a165c2cd0fe60b2c512910504b628c61718bac85970b2c522910504b60b8c5e447f18ea61c5c89042cb859600c451582310fe21c4c3c783b8945700c481a47f1a28e0e4c1ca82270452441402080150ab228ac51883ff080a1fc2165c031183e16dc1658b670e99307e8a38393072a15e42bd822f00a628aa5b3c79707710b2e1c8839305960b2449447f3859a451c5048ae5160e44142bd8231159e18242cf87f30ffa2d9c7968aea96cf45647958aca859b451c1c88393072a2d9c1188251044e08a456f8ae5160e010400a85590af200941418acb059a2bac1ff84050fe20b3e389878f1ef10b362dc8391072601fc1dc878f0fce1c4416782cd12512d9e8a3916517ce2b945b38c1ea06b40d41dc4b678062451c10287530e2e16943048b66a2cb458456f857b22ca1fd42d05165804a15ec02287a30f2e0f4c25c83baa2c71d5c3cb8f78a2c315ec829c02320a5457e0119034a2b30e441ca91538ba202441414aa38c12167a49dc577127515462a885a09277294c1c9839512762a8c7a88f0d0786003c01b8227147e280c8a989fe9547294c1c9839522b124ee5298aa312752ac615f82b712192a8e8a3839107260e547a883c3077e003c009822f0ab60b7c55181c90db2128c25d8155131e2ac4245853ea2bb210c41a82b510ad456e2ac83fea2b3161c1178951801e0f0a49dca5307220e4c1ca893b12a20f1c0078013045e156c16f495187220e4c32682d8927705543738a53228e075c259839312760e444a88fe5058e2a328abc7190f41455606b8f44a2a7451c515857b004e08c450491518aca414e8298204a29f149c05d81c08e2b1e7438a514d86622f0a551caa315ca0bac5c94f23880a0344791514b8ea21c4c3f8514980f6041c102871b0ead451e1c98395228b164402f822ea28717147b151418ae23d4289fc06f227b0054056513b8ae23fa289cc07d0eae1cb404e51378af60f3289ac4cb1ec544ce02a83e2a26301fc2df83f0a21b01f404e510b8aee125c75e4b2d8b8a179a58dc57122252b1e21c80f894a7294c5634b178c121762400c80101392c4e03d809c961b126c0d2807694fb00640984a53a21608c48848b1305d60b8c1738a7d162e2c6c33c8b2d0aca2c8c0d18a5300520814586872b8e561d52591c391071e443403b4b0d87220e540bc81a314a6027403c807b00fa2c3459185d1050544be0d28ebaa25b18f435d8656a25700dc894c57707853be63a987170eaa1ff42b286091df21762893c577077d44962bd804507a5448e36c86e70cf944862bd8fb8a23f16141f1511d8c6e041c22c511b806a446624a9117821e04c2885c3910726442c8838b12a2172b1c1c9838f2215445634f81790705444e01b83c2a22315c41e24fd38c7a3f4a887c393071e0cc2885c2e3221544363298382a2170cc458b510987220e4c883c63f05b144161c983952207014c11350af8bda42ba798c4391e6144061b5880687130e2434287e8a1ff0d941b58942a1fb00c487dc3b5206b40d410250f98ab60f8423484b4a1ef1c142d98626a0b7191c82d50f58d0a1aa284bc01b1a06425a879c5771e19) (ReplayFast.packedGroup 6 0x14ac2978f1b0f1e1f0420484ff0d42125401c8c4d094630748e0812a8d43139c3f283c50a5a14ac5f144ff881212ec78d87950faa139c3f283c508ea14b4295817909fa13fc3508be39582127c7bd8ba305d62c12350c3c50a5612540d18c4d17c6130c3508c3322863182204cf1b0f1e1f043cd83c508ea14ac621849500723134204812b0346437c8a18c330986115c22a800b0a9e0fc2204c3c5092a313423a80fd021a102286fcc6109ce1b7c36b852d17c61b0c35089d09e371f9460283c508ea0edc0188b04988714ac27387e5078a127c296863d08e6005c5608155148600cc78d852d0a52310c29989aa8fcb0f1424e8ac102aa44ac52146cfa21614a40e581d30a563f948d543c58d9e30141e28fe515810f163678c050aee05541e28a428e971afc28946cfa35a313423c91e087a301342bf83d088132e8c31b8458816f1a0c37984bb03de1f04080814f08b202dc319874b0fca1b3c20490de956f2adc1cf4b31966200d48eb8a42a3c314a429691df933e12ec4d151dd81d610fa236c52d0a56122c2368fcd002e156c7c151db80aa3e0a8ecc4912359475e11b8b04a3ab14b4297919ea3a714b42978c4d0946467c60e51d18d7614a4295849b0a253fa62ba8fe8a343025429481cb03a614ac28a91a10355473e24991a8a39b3134296852b0a5e0ff41fd80190aba11ca8e5c5290a5614628e4c52b0a5e02442e88402a38f1afc28b40b98c7e0b7205bc0b701721c428e2d0390d49470e296852b1ef5470600c8017021a3e0c5d185591596100c2618c32a37f194c09851bd8ca601da82ac0bb20a946ee2968529139946e6296852b139613ac4e851b78f961e428dac3810d853fde1d187879fee1e1a8d3d0390d4d3b6600785530785296e53a85631db2296c8d891a707761e643ac820514a146ce14c820ea36311d423c91a914d9296e52d8a749db3293453a8487005e158c1dd87910e2e296c76c51af85fe0cc28d4c52d0a5646a28d6c63d1f9946ae0d58514a353043c2364a5b94a2092c52d4adb8b3e2b6c0334a6b94d6375452a51a7806229428d2c52b0a5e468e2e283faa34314a429586c10a25467e02a83de9db3158c296852f224229ac6ea8ed914a9229e45384eb1141467634d817506ad466e2a283baa29316dc2b39148a01b017c806487f89ce13ac270887ea33312441e251978e0a19f279dc6ff1e754656842859e9547095c5514ec585fe3b1416d5193809a083a8c8c58722d90e9e1d383829dc301f4770518f8a9e116a8c6c61f0bce170c2e0867aa31716141f0518988b200241e951878b7e01ec1f887b10ed21cbc3ac827101360abc10251858892139c26e91838986270a8c0c55b045945fe2e283fea2fb1564115517b8ba210025ecc56117b245e68288204a2ef0e0414a4f238b6e1d9c8ba8f230bb145d603e809aa2e7144c28e816b09c945c619f82dca2df3c5416d476780fa1d9a8b6c2ff045942de2be90b6a2d715ec2d0515f85fe0b6a865c66d219543ee2aa855308220f845dfc01507fd29be014802318dd298e13e817106a129762b5803114ba0b9c1718a6314c22a745378483177e43ea837c56b006208125dfc393071e08c41984b898466081254ec391071e069c5df4a998062434a546c28b180d292e0968a4b22122e3c1758a9c94972a640969109151a292c88482eb14b90e861d08ab78e3e1e02546ca8d09062a342438b89156d2a362b5803122be2a34837916a9597041c565516b8ad600c40a9820505c608e454986791579457e175856b0062054c1de87990eb208141788239170619e45d04b8987220e3c8af4acb8c6e116a54cc12d22122b2c5c482eb153145a635d91678ae6195a565c12d22122b2a8b2d109225b0b9c5c74adb856e083a565c2f305ce2a32481c573225904b68848ad3159604b453b82e915b504b68848adf149e240c56b8adf025a2b7c0a98393071e0cc41188679147e2c042be8af59f721fd43cb83b4825b00e423a847909062bd457d810f02592b2e8848ad3149e054c1c88395050a2b2c567829922ca241a591c1a3164545960a9828515962b3c14c8393072a0b1c480515f83522efe35f83829207293c4818bbf22be0e441c78483070606a457d4bbf977e2b4a8afcad3177e120c35f8afa92072b4c527815714ee054c17c839107260e541c782e115b6068c1c1828515962b3c14c86531205455676d820ea27f00cc89f514d802600640565149877a3c942ec514783520e0a7d1c3bb1e733e2c22c4eef87220e4c8524ee388221102770c4c307e12fde79c85d897b315ec303859e978702742798f009767183c2cf4a83880e3bbc7718ee093ff27fc012801f14cd27fe512802b13fd294e2bd859e90b718b407b860f01b6216a50bcee307dd24ee31e846e8e4b127409842cb87220e543f9415394a60e4c1ca893b05963f1412f872502a62ecc50b8031004a282250bc393072a161c1178017001e3f1412f8a171d922b4c5418bbf85c22b6a541c3931d922b4c504839103b6072409581a301e22a0c41f82c71075285e1c983950b0e08bc00b8041001e3f14118825f0ad60bb417191651712285c5aa812b0346455452e4bb382a61c941c98adf1d920b8c5c741538e4a054c17882e322ca2a320a9c393072a3f1412f8a0902a629da5d4c07b00fa2cec8ac8bec95072b3c06b8a4e8fe7))) (q (q (ReplayFast.packedGroup 6 0x11342de44ff8056002c2b18475077a1e4438b8aa70a5e14b46ea8a810fca13fc2d045bd9556002c01591490c122a2a27fc23914f5026603e84e7012a002c29481cb03a614ac29784ff02f206ac1ad87f91542158c015887f08ea14441de89d3137627543c787990f361cbc1f880990b6e16f421581f3203121fe55381cb03a6025427f81ab0ff22a84005887f140e01547c185530ab61afc32b487f8056158c297852d154e375454087e5048a419a3fcc5290a56125c3a544ff8a5214ac27f8aa1092e145227fc00b00fa14a4295856300560ee43c7879b07e216dc27f8ac48fcb14b4297857d0af62a046ea8aa68f6f14b4297857d0af62c946ea8c0e8f631edc20547ad8a9e152c8c447698ac609442d046a18a5a14bc2be857b09932c7c6ea8bea88a300d412d844f80a601ca1e5c52d0a5e15f42bd80b19656375460c400d801600342648fe50ed202c45ff802b0016158c8d68c4900fa14b4295852f0e9227044e189b7077a113c22883e90f1e1c443f3804107961a823a4d1ad08f23122058c7690dbe1eb42b187b1090602c205bc5290a5613c405b40b1a35a0254058874918a11ec623e91848f5b46b404a86df0a52072c0e9852b17f6130c8c289d309ea13dc4ea8897070206c23b4d1ad012a309c6168bf108fa1da461b87498a52072c0e9852b1386271427584ed13921d244494769a35a309c6168bf108fa1b7c36b85290a5617544e189c509d613b44e491b511251d2635e81b0899346b404a81cb03a614ac55d8aab035a2ad426184c908ee2282264caab157646b455a84c30dbe4614294852b016f13dc4e9400d801611d40068abb155602dc56284c909222a842b1802b077a1e643ac8a8b0fc629ea264cabb012a072c0e981ad0a562ad42618a7b0aca132454d8183112d13260148287150a461c545445b84962a2a139c4c31595041638b859a816f01f423a800b0ac216dc05b8ab509222a8401583bd0f1e1e643c9879b0e5e1ff422d40b78b6e002c770879b0ff216dc2b08b17151502c601583bd0f1e1e643c9879b0e5e1ff4264400d801611d424e8495016202dc03d8105189230b45ff85bf0ac600ac1de878f0f323b943e08273078a2e7c083863708b200343f384a300821a862bc8f83183104160058475093a125405880b700f61b5c37286a1184e2fc42b1802b077a1e3c3cc87c10eb21d242a7876915de19f478e8317047204123b4c495184e11d4296852f020e116400684a300820f7c60747498f823b9403d8273078a2e64083863708b200343f384a3008215e47c18c0e8d4316fc3508bfb09863b843d887ad0ed21c645658b9104e60f12350c5bf0ac600ac1de878f0f321e6c3ac8ee115f21f8c5bb43c58c7e043416e4273866609ca05bc52d0a5e2cfc5a38b4b169e158c01584c3077a1e3c3c8879b0f821c5c770854b0a9e11542518b451baa2b3458782391f7102c624a849d08ea14a4296852b01620f143508bfb17e202dc5ff46a1801615847d387930ffa1a8461685b7162e2de2350cfa70f261ff43cc872f0f1e1e6c015800b0ac2132457790fd04962dba264c07d0b6e116e1f8807d17850f16294852d0a5630dc62e8c51016f130c35089ca8163125424e8475001602c45718aff15f22bbc2b1802b077a130c03e878f0f321f043978acb15aa18fc08682dd067e2b740c1809c8163002c1438475093a125404a86df0dae14a40e581d30a5606c40588bfb17e22ffc5e884c3030622ac32988ad075e0dac43f40b1805215941dd80290aca1e3c3cc879b0f821cbc3ac82050462093c11c8251078a01f404e809b01a202dc5ef8bdb098602c21e2cbd705ce0412058cacb016204165928bb91732040e17f8ec881632b2c03e83ed013a0fc404d854f01a2079405a845b0206041405880b7830628f47ec8b2a8163147c4fc82f50ede1d22005c0b10fca301405b8a7500560f1423a8b050ad6002c0bc84c91582125462683bd21fa1e3c3e08acb17460c94764810d178e0bfc598812a8993047c005c7e5180a2c142b5800b1582132405887e5180a02dc53a802b078a11d4294852b091a313408083bb0f1e1f0422b86a1897626c2264c0b10a5a14ac05b81cb0016074c0d688a90a5212ec455400b81621f9460280b714ea00ac1e28475092a126c6268c57076e1e3c3cc87950f821cbc3ea809d09fa002c25d8456829f3e2c56540b1878a053c62b849b1582047c1e287e5180a02dc53a802b08ea02c41db87990e5e4432262c63f22e1053e3f28c05016e29d401583c508ea02c41db87990e5e01f42618c4d092a2b040bf809c816330cc8e680b714ea30cc8e48b5300f61f94602802b078a11d44fe851f098a315c24d8ac102a2053c08091a518c23e843c787990e221cbc03d802b1f3e027404d81630d1213240588f12898b02dc53a91c916a601ec3f28c0500560f1423a83b70f321cbc2628ac10d4231842b385b9013a13cc79446a1816e29d48e48b5300f61f94602802b0a5614bc2e28403013a004400c81790255131605b8a750fca3014015817f16251026295852f1ee502de1e2840918ae1a8452191bb0a5e14ac7b98c330a221f94602849b158200bc2468c4d08ea27f4296851f1e36272c4e889b90f1e131405b4a43878a102462b849b15820554521848d23a51a861e286530812472c62b44ff8d761462204c3c508ea) (ReplayFast.packedGroup 6 0xc45644a2f80020eea47cc03711f215dc24b83c691f3100c08e852d0396074c595857711f2466452a81ad165205fc251888a91f31024592852d0a56442c2bb8b2b23322ca4251881a8d430bac17882f322562c7c5e88bb11722096c31f86a0915309dc87146a18dd2077402986a09037130c4d446a185fe089c16c833f1de911f623d847d08ea18c68d6848717f511f6229847c89931e8c3ab447d88ea46b4242847b1891100e201852d0a5e18c2201c8a9080628bc01185950d42116c23e881b093a132440987990eb21fe2454c52d0a5e2dac6ea8b109037165437486d70d42100c517825108fa09cc313852d0a5e206c6ea8c210c12269240dc5950dd21b5c31382671666182447a46a18806055451744c98a5a14bc264447d8b2a0034535845b0a5214b4295852f08ea46a454586a11baa206c5f5847d1582306240dc59511511a862ca845b08ea46a4545800d14d614a429586a1163e11f45608b2a8d4311d481b4403a3aa1a845ea8ae9080630442ca88f901a203ac5358b6b001a009c22687570e5a206c14382cd168923e68ea840318221b3e294852f087d1a868ea8ae908063044294852f0d9e47745354403a3aa100c5ea859516422ba435082f308b51a8617382ed1556040c53a4403a3aa2dac30786d7084e1654374862d16421a842ac852b15d2092c542800d08b629ac4fc874d08062a2c60c8c0f098623e410d825b1d9229d41718aaa950b47545908ae900a61a842ad86ed03ba0bac1788aab14ea0bfc12d82d9067e0a9a367c59505e60032350c6a115561b3c55746a1a3b61a8453a82e315d11a868ed8ae905d62c842ca845108b50f2e2ca85790afa15ec1e58a2f23b62c84350845b150a2aac577845114e92a162ca85790afa15ec1e58a2f14b61b3e8ed8acc8d4315f42bd83cb145e15e459086cf05d60bc45558ac514e90f2e1e582510d9d0f2e2be857b150a2aac1e585450b2a1b3c175845b1fca43f43504aef85c61b3a542c6d70dca165433e8aef0c7e2a1417986ce950b15f42bd8579150a1ba40ee8b2117aa0bfc16d82d9002e0cfc77a822e95df15ec2be85450b2a003422d8a6b0d9e043401c802315de1d5c1024aef87961e5c40987250d412aae296852f15552b365908ac584b6014c8b64ac1834a14521e5c57b0afa11d48d683cb151611e435043cb88ea15ec2be8595235a2a2c23d8477001a0f2c8858a6a955f1b942ca86d70cf92aae5cb8dd516292a2e296852f1652375460a4a858a5a14bc1ee4a2f8a5a14bc5178dd5141d29d6296852f176e375458c4a6b8a5a14bc535495184b63f3a367c52d0a5e1b3a139c45b001a002c36f81d30a5627e44a88af914a2450c7f291d115de2b8c57f856308fa0ed43c787c104e62b541e2828b2171296e36b86e50cf9254622d800b12a23f948e88bff006227e4624856508f20eec3cc87590fc62de24a8c00b0aca116c006852b115225448a18a7514b62fc4018847d07761e643ac852b22861f8c5b74a75851627e436f81d317b60b9c5ce90b90789285612582511429296e261852b1319293601c86df03a604341e2801b010a3cf41ab4a4394860b8c1768b8c94872eac1738b8693fb11f48c149f9892a46a24a8ca5b14d122a67f2845a91430bfc16c487f8aea3c3242dc56504962eca22dc00b14f6159442d857708b62a82201c52b0a5e021c201485b94f60034526800b10b63c34550485b8aca116e01883b90f321d6422d820490371ba436b85290a5e189c21e47b7891a46b23a5d0851f71176e84283b8826700640994499803204aa225c2ff044d0266021881a801b00348d2800d23920254148400d801614a4295800d0132112c2b2802923a21d2c22687570e5a12642ed8c370a2a01f40bc809c8bb7002c2b28029089a1d4c38b824b0c12176c3db859c89331d5c3cb847509320eec5f885db18151d2e006809908964744014800b0aca2dbc5c085db0e961d345af45db8b6e01f424d85da8e97072c36b835b075e00a42b282050462093c11c82e716b62c448d78b568b7b0434095444d80521f8a225c00d0132112c01585bd00162c2c2b0801f15de2b4450685b70c12475458b8ae90af611321e8c40707a116f67f48ae28897003404c844b23a22c2a225c099001a002c37486d70baa189c24d874b15de16f4225860915a116f62db807d0ac22ddc58b87ff0e5a16f404e444b8b6e01f42b086d70a5a072c295885b0e9a0ebc5af844b0bb21ffc39683690139216e2db807d0ac214a42958b170ffe1cb404e81790a29041608287908ff7475457445db8a5214ac3ab87550e5a1ff404e85db02f21a7c28b47f98aca3cda3f2c56504091d360d385290a56126c8e3474b891e46a2367c57d0af618c65648dd515d113fe31f84fe8b7b05e403b44ff893645a2221d089077102660068aab0132110c5578407155e025400586e903ba1b5c0e5852f10b62a2a221c45300fa2a84015800b0ac60ee43c887170f321cbc3f285290a5e166c302844301a2026a229c5290a56125c3a586ce889b04143fd4099955600340058aa7013211345508453158a15d4236c52d0a5e25441ef44538a5e14b46ea8a8123aa281c0218245003e11b455a807d0fca15842db84530ea2081453d44538e22114c3f3444d801a2aac04c800b0fca158c01584ff07721e5c8d08ac50b6e1d343188fcd156a)) (q (ReplayFast.packedGroup 6 0x33a821c14b06293fae1248d28914b047c09188a49fd3070c2704fdb83ee21ea7ecc14508e1334e6eb824919a5335e66b8257049632427e9c00f07c1335e6ee824919ad1f8637d87e10f69279e25d89e680cf01140338a529fa33b9c0a64fcd8692077a7e3c4371fe53ee608a81de9f5715fc1ea4fa382ea05b42384f4380461fe40228f429f3f052c1894f83a2aa1d427bec01700dd3dde2bf91929ee3079c1b688069e8f045c2384cc180520b34395c72b0409321664282eb19813cf608f815a997f32fc6414f1f9e3e0fc279dc02d040932fe1758cbe9e73046424f4b8d8de62e3279bcdd51eee0a8a798c3e101920a8a794cd8500be18045264ea980020ee2752c16d1d99095612a823b1b2d3a8e7548ea50c123a8a78ec2530476321a78dceb706293c4e08f88609e0323d425e88fa935b26b425d89b29df305d41ac4d8580be08aa6bfcc87047e3252626c0c5189935f66be860f0c1636126becd7f0c1235f276ec6d50dc619f26efc011002a01ca3d1c05300a20c52107cedd041d1d7e3af87a31e9131866ef860b18c1377e6f3860f1bbd3b8620b805f07c131863048ddc98af00846474c51834e01da626c0850545310e0ea80f080cf3f1c0334c3783fa3d9a619c0450e45309e2098efe98431cb48ba4723804a1c8a60ec05523151c8e03387231ef1305606082a298230a843014c0f83ee03e2605c1c3039e03c2602c11105b52fee0fb81aa97e3104c7b54beb80aa0f825f1d19507712f7e2db8bb295b707dc078472780861e3c3cc87911db61c9c38b8ada978f158c8334bc39f6a41125dcc2b71e8d2ece2b38f2893f307c44fc49f7a21227da5d1c02b07712a8e2b08aa29733092c77c4b9189d643225c6c3651fd52e068828fd094ab160452a49d1822a27425b5c02904092d7e2b18fda96b70e4479d4b5780560ef25a9c5671e012d1e1c6914e93df13b44f74b4586ea410a58ac56b1629240e2468902967f1c347b34a33828e28ca139c47504e51fe601187f89667091485b4b318aee4662537c03114dd2ca61b390e48e830ddc3a04b2583f642f2590c1e9208d205638088148f6b1bec3da4b1f892a3f4a58bc0c31e612c5601883b89623070c0e780f6961f158c7bc4b05a19e091c12a8c948f8f01ec3e34aef806a1eba566c66d21452b162c085830ddd2abe27c8f7c955707e486d4a8b8032004c076819f01592a160b584e094eb07ec29e4a6d80ba0f7a535c1cd038a06b252ec017028a43e252ac5c10ada157a526c58907c1292637586e30a5a05242598a3980b2077a519c219062528562178990941f094c12c90d493f30acc1cd8f71101d27de52e8a6693e3054c11b8233142127460e981d11397416c16e487b8a5e030c0ef481b823e048c43d4817858e0bd23ecc5d10122142420047ad86fa3e32350c5f90abd1a1e36e87608c671bec40b4631840242d223ec08f09a61002139c47b0c61012623e80490b2a15dc2298fe504e511f6201847d009214a429681cb03a6139c31984a31fca06b434389cd0a5a14ac27689ca8d0f14b444a463388fa01248ec85770b2a29b400691130c6511f6024857722261654024840323b23f9422d847d0c67055451c447d8aee442c7f2827308b61024251911308fa0554519447d8a5a14ac40d427388b6444c4f8404988fa1654024845b13f200343508563080609cc52f8a6d14a246c431b8107094600c47d1427388fa1654024845b13f209cc350859508b6100c3d68aaf08a218cc56a8af90fb2128c31b810708f23ce2319c59508b6158c01886330f221c5c34347e789464472319c5290a560eec23a8ac10c651f665068af908f2204a343c563079644842cd8a490c122854568463388f2120c624447d8b2a012422d87ad1d920bfc55743e98c7a11ca024c7ad0c66014c350847d0806158c01783bb0f221c5c296852b009218f4239801300e608c4890415180a601ba024c6a108fa100c2b1802f07761e4438b80490946283c890404993ee1eb431980530d4211f420185290a5a26ac08e8563005e0eec3c8871702a21e3c38983cb079a0f4c0248a4d093e14b429591210b3608c42f584290dee14d43ec87db0f661fac2058073135200cc294852d0396074c29583e90fce1a1c32989d10a323eac1ad81aa949b14b44e049f78d4211f42018563005e0eec3c88717023a14b4273849f2242270420184a3141d18ce23e811d0a5214b431984e713ee127c8ef49f78a5614b47bd815514320bac50646338c661edc4f8c155147918ce20186a108fa158c01783bb0f221c5c3c787c10e2614a429681551472128c0808633135518d631f915e8c6707bc1e5851f02aa12ec2cd8a3913ee0f3422c85eb08521bdc31986350fd24272350c9f10d4228a60aa8a288d4327c43508ae293e3100c37486d70a5a14ac2ca800d08b609cc53489f918162fec2518a4d09362ffc2048bf109862d94313860913e1293660586e90dae14a4296859516ca189c30489f3097a279a453c8a71145292658582511491283e57c824b16ed23e6261918f1dc11eb620185950f5a2c7c52688f902aa283a526c52d08b6473c59484a313151eb620183cb0b2a158c5358a75001a116c52a87ad13f22ca23d6c4a308f20eec3c787130f821eb41e987e7008218dc5268b1494eb14b44c584030a5a14ac2518b291ef62c541758ac894d7) (ReplayFast.packedGroup 6 0x12a402e83e291ab198425948c18ae20f1a417c5530aae1dec7ec8471002e0f82127c829118220bc15988d4848748946fb824f0486361a922c58d0ddd457687f924495632ac48ae482990520afc15a8826905322d415b8828a35b403415486012359491e383853e9c0708cc1238e0287d30fa424f524592d20d744a652438c7a11aa920c55b22d9489671b92251b4101c602a8070a47f39ac72884811a8d48f61bd8f86a47700f41e0523986d61bd48d390c0a46f17341fd52358dba1b443134f1b82962b3478a8bf11e3548ce36e86d10c5516be2d685a71edd16a62d485af1edd0126024800aa4631c1c783522f8b6648b6382862ca45700dc22752298b0a16d2434c5c30cf5217e1248f9e90bb217443482b510bd234e0bf81831a7122fe46988be9747158c5d14c118b963042911c56b2445123e0d2848e904307ac41044618cca1182206c5ef081929763328a5c9f3f15a45b545098d1e14226c2c66d1f3d2fc62c88d848e8f17245f8437986f21d1a3d8c5270f6146362b6918c9bef37dc11a8db09e53162c7945227882e293272fc6171cbd489611c8deaa42703ac31450858026005c03950678b0215c42da4e0b81d60a526c5c5c907f527b68338d8a92cf015452646038b02180a47dc8fb13d92466705908512320ab44b3508585620aec48550478aea444a39dc73b07352fae2c4841b17d53d7e0298f5ea003073427047d38fa61e4a6c5cdab1cce08e46f94d7f8c3603d2665c61901e932d60f3861293cf030407849278b1608a247dc4bd13cd234e47d82ad0576249a468c8d1196922fe45f88d28c27184c90b4c71897223da608c58b1821319e638824318cd328665b82511b6523d630990008f17484c4c846138f16184a468d047210a35fa45ec8bd11a20ad447a4c99849a3262643d22519423254643824319153286665824f046a3282665cd8b199548969128259048209346cb5225a44a36241228dc8a44b094411b8e02a447159c2b18de69d6b15942b4856b1d693d7e2c5822a9b1708e464d448f8072123c7ee4cb59ebe32d46c58c889ebf488c7af8d86a447094411b8df69c0b32d41278c8893fb34fc6a28d3b13fa350a6c5c2510472326264ecd8b199e323411c8c9c9b1738146e782451b15381611b82511c09397e2c089858ada16d2487ce59080e397a47dc9850562243a45fc8fb056a22fa705c8b7119a0ad44714ddd897226aa64fcddd193d29261ee8a4d2436488c2678a489bbb377412282511b2137766ee82371c153db620d8f6ca447293490d801708e147b632491eca44300b463d521f8ad63302801c607132122060f688808f0f1be43c39002a43b13b44e1488183de220290dc6e30b121dec8d65219863e241290bc6f9074548562b58a2aa42710a44c346138df2184a079c1c503aa03ca908c27702d20dd41ab520f8d0a057c0c3520d812a0a328edc6dd02da476c1ac4187830e1aa281fc43d20391df6590877d207d482e06a8518a4131aec29f52078ee2205a7b2c3811ec948162e4841307f5474637586e90b960a0c8e8808903bd480e2828ff0a16f04f485b4d0f9a1e035c6634211809a0842900d15305213e6627d8f98925f071429f43d9925e0f62808c505202147fe01980ac8313047c0c4514fa29e25d28fec085051d20860f681e3104147ee0f1811f23c147e62e085e6a3ef354c73982eb1b7947d62f2855ea3c71fac351492f925e0afc8f151f3a3b6006a8f8c10d1e7d47be8a68f3ea3db04642384fab87060a3a497d1ed125d20f60268faa907300cc03743d990720f6441e51ed856e23f28f5d13d07c1478e159890487b30ad4418406187b20182558cab123c547a675b83c5093d479e1b28870a27b003c89e51e5a29a0b728f1c9190566259a8f0c2c70e85250e1b18942a3bb15cc2f351db8dd61ba40888fb89d4b05c475251d986b60a528ebc1ff018610dc07b51d38df20e7a8e8c08d23690bee09e82faa39b01dc08d51a1a342256a8e5c58907c91c76061841e866b0cd438e51c78dba0a141aa91b4954715ec55151c1808a3d160118f44a377016c8aa51b58b960a0a8d8c1f7015203c28d7cff5087946b62c483dc9887071462151ab817e051c03051958aa646528d4c015001e086476a8060a34b172c14742d394660b4a43bc35d06d20dac43b50bd838a42f2440c1e3110146864c882b51225466630185cb052106261b490db20e206228cac5550c05464e27989d2a31f159c391418583ce0da486d90710309455637586dd0dd21b548aa518986b20e0a8c3c5c907fd4616061843ca307020c04081dea2e304541a082d6a2db01641f051559f9608ba83ec1c320f942e60e290b89fc33f8418a514f89e625ba886c051029943e6039803301ed439635e86569dc3162477050df8b0216d286dc1e706d20e7a86ac55b0aba180a864c311061e051c11550bd83aa03e285cc1d501ed42de1b180d288c31184258474396520d9c0af87428d4317f435050b5840243423bdc4b1095a05241f0432986521dec1098802a14700cc0394d319e2a0cc2694cd31046634a2582cb0504a6433a84ec0cf03bd3f662598fd909592196091886489131a0c0b086a7030f12240c350898d0a0ce2842c24b04663282833d0671bba08cc7054fe1a0363f82833c24b047e3642823c257047a09246cb45098a124042822c019002e)))) (q (q (q (ReplayFast.packedGroup 6 0x475451e84030aca46dc294852f00020264217842d137902c61fd91b700161b3c05880ff17fe102461685290a5e21fc62e8749144310f461f474995062f62000c0ff17fe0f2c2cf87ef0fee1c4c3ac82050ff200040168a3d157647548e78c1914423122367c0b101fe2ffc01d918b07f703fc5ff8fe7016103fe2b5803101fe46dc81a40ff8ad62de451582470cf22f02058ca7101622ffc3a4802901fe46dc11886cf16560fec2b785b487f703fc1fd91b69657034453881dd039618145958c5d0c3e03da595cfa722921e64616872f23920b345a746cf8d9e14a42979275187d02c60588a3d01fe2c6c8db43fb8b0e2de41198b2a81ff02c451e852b0a5e2d5c5ff80ff185a0fec2aa911281ff02c451e8b5717fe03fc2b28b1b001503fe538807d016228f45ab8bff005208143ab91d518323d0c07f871b009a0124595825f24553d0e55d800d093a44425abca71005215ac10287570f2e2d5c3a4c4750e9111b68458f78816329c40148b790492035c2368c191e86002c2b79207185a01f490a8bff013602c4394871101fe3d4455d52078a5614bc8e48b4f198215a48d18c5c88db0924236921517fd11b62bb846c816314b42978043008a02c25cfc4a3224903fe08080ff173d46de005824b16f12e7e5cf91c31891462e37486d71dee189a8b0c5751659426621f925f08813e6601d80ac9f0701ec61acc350a8e1514107c20f04e130d610289e50ea2152c772827096531594128916093cb3e0c1024779858e2ca409292070ef127765f880cd24cd0dce1b98d26933b198425649778caa19342af495d872a17fc377489f83ee02a40d847bf92fa18b23dcc58507b90fae24b9126837b0fac29385231332109c61a87b907d61b2c29381bd036e1b1c292889f110e109c61a8f990a860fac3658527037a06dc363897708be26544ce87bf12b925de2138c351f32150c1f586cb0a4e06f40db86c70a4a25dc4f287bf13ba14049484f998e02140c29d489fa46207ec0e185431f32426428092a513ba25dc4f287bf113d426627086d10a753e66281812e82df05cc0b74ed380664a3261ac5210a4e0fac4cd4c3186f6415a604c55d0cad1f4e3e984fc96ff07f41d443eb87d61c1c343473788be27121f5c3eb0d0d0fd6349855f07ea138a1f5c7370a460fac592c50113190fae1f58988950b18ec31e8a848f5305d434d835487d714943d4852107d627320c4c32303111ea61f587a9084e2c9436581bd036e1b1c29285430a76140c4b0888b135e1efe1b684308f77161489947a9a54e0fae1f581c7084e3c1c343c521131d10c627d90991f310fae1f592a0883715cc76943eb884e0fac3b0841b086118e692b863d0c7110c6213842307ae1d841fa851f0862157c95686398c72075c25844318c7a157a20dc521084e15dc2b9856f0c4a106c2188c030c0e26cc29d84cb254910c62bb8573083615bc29084270f7e263c303853b099611e4625441b981211e42418c4f0996316a1f5c521084e106c21883eb099614ec4c74431884e106c31e86a087d715dc2b783eb0d0e2fbc601860708611a1e343928b18622bb4303918a8d0f1e6c3c787a90f7646dc58a8b0287d715bc2b98c3518be2c241f58b7e88371b8c95484b108361a1a956c6930dde1d8433283f50abd05be0b7801a8933004424c52aba4ca157a343c1cd03aa1a1c27252a9895e12b40ea86e308454a9e291852513514a9633084b1038a48c281dd03b073d41c6838839ea5471984258524d8e024932950c52313193fce3838ff2a53f444c07a503182ea40c2349c6930d2e157a94ec0c308454a6e8ab83cea533149429089aa8267004409952978b0619942af52958076021c05640038a4e148c0015293839a12c2948c5270a4a14844f1928f8e0e14ea769c5c50abd0fce293852300fe16fc1f944318a4e148494584310f761ea242dc48f15851fd62928521097d1efe29385211da51ee62828a7487d7149c29185210c1e10c43dc87bf0f361fd41f5854b10b546de29385210c0e10c21f6d1b70775000e3cf87130f561e3c1f68003077146de8db84bea513149c2919288a51b021c00d528b8a4e148c2db83eaa26f149c2929136a51301f41f6528788ea0f02942c17f09f94a0e29185250202115a3e8c3ed0f361f42940c10f00353b4e4c88987131e1c2c769527f808a0f3a93ec5751ea1462e2938521231549ee38183aa971315ac5c452798eb21fe293bc6f70a691f860fa87e0a4eb21244c7842b130d49ce32586510d4149c61c986630ddd40b62ee902ca4df17dc917517b812245ea936c5f70c5a16148b68fc9084214b42fb83951da2495c7ea526b8872030409a926780be499a934c5ad0b4e157a760cec1045d499e2c883e0a4cb19a42595263a0b60b62930c06510c1190632286410ddd12d633286ef0c8a12d292fc3b10cf20e3c38685290bee495c7c983b11c861af42b986570ce218c437785010b86410434e40c5818a3bd292ec48b2029462e58a87bd086145b68c5858522da017c09a525b8b0e08b292cc84900ca235a3dec7bd0f25495e31d86390ddd49561be8f92a4a71c147a0429d81760a72928c5f70bc643da8fac5df23e93ffe0f88ffe9e3719b478d524f83fe1c3c7b3524d8a1614ea788d1751e221d9a7ffcfff01c1492e21a85f50e1618b2924c709186d48961fb84249bef) (ReplayFast.packedGroup 6 0x118c6f1c1452545376e1c182949b2b19f437e86569b2718f423843f9818e0fe26c7ceb5244637642b08dd69b1b192c328855e99330dec7dd4c5d885e2e323f1c7090fc5312636984b0987f07fc07b404b8e2e012a61ac58d0cc20f92618c10f0d9d30b6616823f04963662616cde704663842610cc21047e08cc6f189031bc93086610824b1c1a240c7074c219b26240c6ca4c198e0a1efa604c49b18a1301e6038d8d047e375a603c24b0466381a5c7cb8f049608cc7044b8f9bb608fc6c748478aba2e3a41bc23f19e120264048847106d300615e897292230ae41568834908f0abc1568846906f20dc15c891097ff158c2be8be297ef2fcc6c4823f1b912fce1258e028267028c0994beda3fa0a525f3c6d30dc618b21fcc3f90ec109c6015807b01361ca43978ee50f3209c42a383b897b31aec8ee4bcd8bea472a5e0c7070cc219f25d6c0c10551201606185f508721d82263c161098d1a8e93986511f09184635188050c212ea633690428e971d2c5874b8f84f620725bdc365058e3d6c86b814094e312345384b7983be03bc03a4b6188022cac8be4b578b9a13442004b4f8822499a59dc5ad03692cae8bd8fc907f9022e045841507f92bfe282807695bf134491b4abb8ba20a4255bc22d1f8a015c77a4a8da1f610441e1800f0022456c1f04a83808a128c94d845694e318f4265847094cf084c15447cf863e0ad430944c783d213b493b87cf098d293e2aa8c0894630044019901e8f8f0a643e34a2b89962c7a512c04924ad2886296905c93ff155c2f348f5857e10b447a433984d60ce24fdc1f918610de61bc83550d2a195a4fbc035250127460a98a09047a2b3a19dc6c90675242638683aa920b0df493d48ffa4ce2b3247ec70d186d234e0fe8f6891771c241d748b5924e3f1431648b38e122aaa458c5530ab6195a418c0cd0c823d1a414c235046e3292413cc991bd51f8e19587b18cc619f23b6c5590aba0b7486447658b8a100218ec2ad06391d762d986288e9316ac2d8855e8c1b27dc52745bb9fa2077a2cfc1a705290f9e2b585651d3d0e660fd9230870b2b345f88d84858716cc382832d0cf90b061c981431f7209be3318310841741940d5409792fa189a023cb6102a60b0c1608a25047a010c8848b8f008e301c04b8b3b0b72234c56f8569004608143a88ee51db609bc163820a858744245c78b61012e234c0238c0707221bac36c8393072a3004313860912120b1c48242c185862d8404b88d307220e541c28261058222ca1c2cadf221228c45c742c1812e44245c78b6111a60e4c1ca82c7116108362088c1c812f2b7c5b0809714ce083406b8a2505860b041ca839122a62fb40238c070b6e054c7cf826d0ea2182476d879b18023ddc3b38be7080a3072106c20d05872d840a9823315bd0b065b0815307260e3c16082ad041224b2160c3950722454c5f68047180e025c53385b716c2083415b8adf04db15a45fb8f9e841b025c53383950722454c5f68047180e2b7c7cf802918421d5a04bc28522122f348968ade809715f42cf4047808e459456f404796c2054c5e682871676234c0238a25008608f41458a6713fe3e0c56f404796c22f34023828711a62cec0a9828b14ce2b7c1cc802904662fb407d87651dca1d743a882050a8a08345bd867905f22eb2023cb61179a0a1c4698b3b02a6081c4fd8385180215f411f83e70516299c56f8265175200a422683170e921d443ab8755009a012c0238ee51db61cb43b68be701f609b41068bed0f6216ec2f187e305820b0c04b860d03ce057c55b47e381a2036c7718bf28b77299c5d48b61050e234c1c8838f070616ec0bc809701b62fcc2088f2122fd1ec61c883930aae0b641638b8e8b770344161860516590f9e5e688ff16c2054c600823f179a0a1c4698b3b07ce2fb407d87651dca1d743a88adf1dd61f8a1f3cba9012a2d840a98c01047e15f41c881db070a07241ca838f07ce456459d88d3116622d456f8a3f00521f8c7c187510eae1d4c026804b008e3b94396871717ce09c42dd882701a203dc04b84270822079c0af87b11175209e414859c8733456404a8adf00522ea40a981db03920e545b088d304661d240268be7183a0e642088bad17e603dc13080db104d1d2659d815311a608cc61a4399a2b2234c1c98395183a10445f9874911fa0e645e688ff01b60c7c41848ff8516299a47ec15307260e541c788fc8e93288460e81db03921d2420889d104c22b7c5b080f7175a0e6447f8a8d1799274660e841100aa076c0e490f88e93307437581db0ec210e43a492290ada27423a4ca2b07260e541308749175928ae0ed8c1d0dd61d845b0843911a628ac4e8cc0713a22b7a515c56d24520a1c1308bcd07322eb2510c585183a1bac0ed8a210ec2187c51588d3147b171c40f4a2b872a0e3c4854a2182a60e4c1ca838f22b2234c47ec8fd22120be45c748ff96c21b641ca838f0baa2744208915911fe2fcc78588d30c1624424e8c0d1080a1bac0ed876117da03ac53380291e2123fe2ea8b610db20e4c1ca841122b22fcc78588d30c164862469c15305322cea3a4c31f11fd1c4677386cf806a04c2204c34d13a10c7618e82091bd5100e4698cdf030233f21fdc893139213e44e2400180022bfa07fc07b0e2102c618d83d8800314a429786cf14420fec00580b11832)) (q (ReplayFast.packedGroup 6 0x4478441b983de047c27c81b921614ab65f88acca447488c0a284aea55319e469b529b88be12ba948c5b304cd43962b990e4a51b15bc32b446588ca049c24f4a3980ba28e2940d065035923de940850f11ed4a0632984bd11e13f2e1038fcb0b0e0122936c0cb003510c634284309f471afc31e8fa31a4d49165f8842124cd488e2568acd0cca0b6a90cc5ad13ea1a4c0bb4347868e0e0a907c34f02ed482e27d89d8a40f140429f81c501a947f62d98c008ebf0e040d94493807a043c249813084231d7c10851e38b0e15bc33a8f0f24ae473e2e7855e9eef161c12f85b48b4b449438987ef2241168e2d285450b453bb62c492449b1715fc026829907aa3bb47bb433b8f0a1e043ba87770675031677f8b2b1b1603128e3cf0f0b9e25da097c12f070546de3309196a34f1b743164fd183a23f427e6c0351f9941261bb9048944b054c5124829846620a231cc52d0c712e260188b8893e302148e349118e1224424e8c9f113a10fe62fc83f8955b06f45564b73837a2dca5fac1bd17e928d60de8a34988306f46204c3d837a30f25cdc1bd17352bce0de8af2988b06f46224c23837a308a61cc1bd187129262c48a489e6f0d9c907448989e612220c4c1ed03110b4e33382d28f673f2479b471f8fae361c6d08241191112960618760881f1c2c7aa43898a4e1ecc1c4871f094a103a589c02b1625418e1978ef28863057c2184dbb83f2418a695cd2b05ca36ea8c9c0b51ffd462e6dc8dc305ca348a8bec1ed064e3fda8b2c6d11fe123d60f888f4a2b71c2491e433b86760bf274dc1ff1029355674d847908f6355274dcd59090e3a6a37dc6fb05723ffa898c32f00e944b62c3825f1f9d2b1e0618ac6a22318643109256a1fb26d48c9888ea1f711ec6d650f98afa159411c85a096f715ac2b18db0934f197c2c9494b9342252c4d3899f16f624ca1cec6f5234e0e72706c36b113927d634a869924d124ae27884fb09ee27d2201c403125530062fa922c9013344c758817f1ac9093e404824e8d47300470686a29fef1be47fb50f58ada179a413c64d0caa2f0a407c7051c851f5e41488268e631f5c398880e87430e1c0b083a0a1af198c18950c78bea189a84ec1f70152279a533c0c114cd3ace8f187da9aeb36046ba847b1d6523d62f588f49ae711dc6b9508b887a111c82ec0c30849410e37a8ffea06b0a54148837105053fbe81885189fa3074c3774fcd893604c27e1c663061d3e6e0b4835088bb1494291845c9ed31c247c34ef38e120eaa161c66305853bae79983ba84ab130c89842118afe0842121c255048520660fc88ba871704f41c58819216135f60fc90d086ff07e41bf83ac9a2b071c8684c61865e24125c8c36721e92de6331919696c307d41b08b9093bb0334779491186560eaa35cc32b0cc60c440e28f68812f154c2ad85a7012d1ace4ee8ef4874f0e9c35980750e0a0304935926d23590e9e359839523aa01541d38585183a48a45f99133213e033430085550aae15b47e1814b1bbe40848519085052a0b74188867b09621ae45bc876109ae100235cc4d902ee0e047cd46a39dd623b21d3c8d70d660e548ea891124ce16447678d150d461ae4488900d1d9e499c03a8055214601cc01a90851bbe1acc79489dd13220aec1d380f70ec23e446be81f71036423c5b043a7a01a052c68a84b124ce3f241ca91d501de077c7e68277052a05dc26c86ef074e31827e6c2bb052a0dec4ad4f798dde135c79746b98d6624444ee8591201a3b3c0a58d151ef212c2358c6b90d621bba7ddd20b0a393de631e8a4c98c3499c7e48591201a0e548ea8f270c7e293463080ef1d460b72526c5731d692446359839523aa015484f8a4d0552073c0e380c11fde00cc41b844112211ace359807492233de44f6490d9222243415788429ef3036c4244f2f8c8211c26e8cf79105534562c6866d226533be061843901ed339e2b7922897ef0d1414846b38d663eec673838f0e122fdc0758709071e2fcc8ea87ad05223e0c8ee4ce78d66246261acc3519de00ac6e84c35805200c468a4bf79bbe2fcc3598fbb01de015491391d50dde0d141d7891897e716343309132868b173c1a2828284ab2fcc12a8bf687df10141f74c2180aa431a359cfbb01d6015491380d117e2475421c8705183a30d48cf83e11e5e444c313855b1f9a0e3c83586ef00e6377c359801d006a45fc1b88f9d0982128432b847508be127c27388d718422e3c41b807d01361ca43cd87c107e2153c22a483799ce08cc41b4ce799ee092c6734fcd80aa3eec913843901d601541f0855b0e0a30748cf8c3517e247548429197221e1bbc1988ba905ba0d2c1a1828c9f77475402a8fbb12320e3c38481fd21460ebc58890b910f630d48cf83e1149a154c2ad86ef0d5e195c06a83711f393eee02a870512ce18b43158585183a44cc0618fba92cf17d44b34fbb900a171438290a3217203dc93492a3039219145104fb980aa428a7c1c5c10b861bba7bcc8cf056622e27a3d1832139280e2a98a029e8715ac87e4eeb8c0a300415f882a9dc715cc76dc63d0cad3ad67da855f0b8e3bd2751c3091f99384637e867c9c1f17042e38ffc94eb069453a4e07a13e461c7034e0d85760ae442b4c01908630044674e09838e1b5477a4e079dfe0a92701c27b051d27ce25e89f298c331841238ea29bd7) (ReplayFast.packedGroup 6 0x44e548698002460a320c0010c8120ce00092569023000476047fb800221a23dbc00124e11d360008ac48e8b00045ad472780024632377c00120b51bb60008ef08dcb000484346df800242fa36bc0011eb9045e00081168cf7000483f462f80023d5a2d0c0011021153e0008b808a5f0004419452d800219ea295c0011f09116e0008f0e88a7000478c43e580023d621e9c0011df50f2e000862e86bf000477342b580021bba0efc00103bd09ce18b8a0f160a381211fc1e706be41c43a241d983b223cc25d88f083b312f463841d38002062c31741bb8002172c8e3416380a6097c80b40b78ab6155c2da404989460f3a006c4bb12c1002e11f81d28003058c05b80010f6e076400684530cf2002c02483cb15f22b8c240802f0ac60eec3c887170375003615a827307a6003405b80010d7e1d344e684970aee195c31f83e514310ad613983d30092002c0ec8a2904724852139c273056a116c53483d30016012411c8565079616843fb8759089a2d9215ac00d016e00041e9800b009208e42b283cb0d7e1d343db89cd092e15dc8ea86570b4218fc3f78b9d056a1c4c0ee4529892e41ea139c3b307a60124005823903b209cc7a1445b93b200320ecc00d016e00043a689d502c500364e680b7000214ac1e9852903b20bcc22d800d09363f340868077034a297a0ecc3d30092002c294823903b22f6c47b847b08a63d0c5e845298a560f4c02481d915f2002c05b80010a5a125c57185630a5200bc23d83bb0f1e1c4c0ee87fa8a5b14ac4e68ad50c7e0f4c29481d9009202dc000916908a62be423d852d0a5e467c57c8ae916162b8c0ee8567005e3baa295c163139a02dc000852b1446283450c82f3140e126c086912f140219e4006452b87a614ac294811d07c914ae1e9800b009209141e5856520a5116693c87f687cb055422d43d38cf2058a13ac4791e85097612e919083b302dc3db800083a71c9c409416394b60f94295852d139a2e1c7bd8bbd03a62a5c23d8101016e000437686df0dae14bc0ec8497176200bc44f8ad902c630745db84a321a61e3c77287130f82077422c8b190a9e15347e5825f07a6406c003829704ea421405c427586660cfc13a8b3883b30f944e68b8703a615bc31f80b70002195c35f889e83a715bc1f289cd170e18fc05b80010dda1b7c0ec86d703a61b943a68ec9078a126c18983570cae3f2c13f8d8c939b0f944e682e905ce2b6433c8529816e0004294852b08b6003424d8ac114a127364e682eb07ca2b644e682eb016e000433c87b700922be423d86e90ff605545064453816e114c00049d9816e000435f85290a5606a428c49cd87ca23dc4e68a9713ab19e422d49cd816e1d3400049af801e424a47bc3e5175619e454d80b70002126c294852b001a2b0453243e5864a055c1f28049062e1b940ec89af0626161c2b783110c7e157c05b80010dbe074c47b8a7b0e9a42041e248f78a5a14bc18b86e503b226bc1898dd5062218fc05b800105da27544e680b700021edc29686bf113e2f545ed849b094623dc03b49d585da0c5c37281d9135e0c4c18883e5009202dc000825f13aa1afc0ac8a2293ab18fc05b8001139b275423a849b092e3d0c55049af87ca01244d789cd225a27640ac8a0693b30f9402489af139a44b418b8162939b2a041788ac887cb0c5c05b800103b21b941038313139a227c3db86bf13b20bc4171845b156a2a442b7863f0cae0b6c23a8497002e2a841f2856b00622a9c77581dc93b327340ab8a7a93ab1b5c372928d0cf9273618b86e503b2081c18989af862e02dc0008ec90e9a290c56a82e115b923e63cd87c111f1227e44f89af152e0bb454d49af85e20bcc5d5489f95b229ec1778adc87cb14b4297858507c91ba625181dd22ae4472344c2950522147e13f838289870c9419188cc871300d409543878b0e16d20e0c1c113690ad655382eb172d06ee0dd85a083bb128c7a441cb87be164a0e0c4bb135d06ee11f823915a1058e0aa8157143d02de05b81630a5a194c90e416393aa02de29481c112e202dc0f68162816f02dc29481c112e2147c4aa835d037614ac4e984e70396074c29781b117b63dcc44f4163816e14a429589d30a3e25540b181c112e20e1c0dd852f137a14b44e686e903ba0e044ec86f50d123bd448e80bb0bde0ad4261838916dd0ad629486e903ba3bd448e8b7716960ad4156829913ae23ac2d980488d1314a41c089d906ba14ac4e981630d1209ac19e877716df1e0486040b7816e194c8dc451f8a5207044b881bb0a56274c0e9851f237222641bb90e306d247245ed889f89862f5a28fc5290a3e24740e08971037614ac4e984e70396074c2978375113e06c442a8f7305662dbc5bb451f8dbe074c908827721c646e20ddc529037625c40e0c6d703960ebc555837d237106ee8e18529255e2554296852b03762764329924283770d741c385290a56274c0b186890a5e26f429689cd0dd2147c09f81ed21821e243c081c1168e1ddc0dd891ca55f1b7c0e9835506ee0dd48dc4b6f89862dba90ec4bb097a27028dcc5290a5643f687e89c5938a2274275889693ab12ec8dc49c589da13e44ea40b78a5602dc4e284f72439271644b84e9112502de29488990a5202dc4e2465d8cbe1974371902d21ed20c6300852f072a20c2858c4fb0d4d41de37f90769e13))) (q (q (ReplayFast.packedGroup 6 0x3d2c0fe8371017e3e140e5c5dd0bc206d438282b510664394816869d01aa072a296c805162e03cc0758ddf0c36187c896898106620e3c5fb852c900b03cc6ef80eb0e0a0cc47c38371100a189c72191b50521201638283311f0e20140798371071e10e41438ffb0c321c142ee85e1036a0ad433f9103208e17548428389084e20cc872902d0d3a164c8cf845f093e139c4c981ef12cf1bcc759853481e703cc563870512ce03d40538ad10b5a3b444be83311ec243ac52eca5d23713b46382896701ea18ac1458b17a0d60cc2568c0f51fc618a445a828b11a241ac46649678cf21c14314862d12ce39ec7c3828b2172282646a91b8900b27ec19840f38e0a201458b85f515a228242e2862d1da207242d3867308a603cc956cddf0d261002955c6611c214a7e37f92979b2243bc04b92798b423632938c97d056949ae07780e703bd25ee4bd82b4a4cb16bc29652638e0a025a828d05120dd41c63eb8da1191608f46c44c9b8c7a046a414c5f7124d1f5e3eb88290492091c64d4fb9836a3d8e35582b4942f0d0c16c4729811e0ff211dc7290476285a052ca970455027e04f80a5003533be1a1889e846f05ac11b4ac7872e0cc2504ccef162e3ee456346458dba1b0a11bc1d11fa205a483840f38d2617342af84011ec6191400a80f325460f8a11ac153046e090411a8a08a4af18fc4be423782a6286c11b8ad6a487081c1148fcb82a63f2a90cca6d2431488e341839ca4332fc487083dca07325dc8934e3fa55a2ea2352c6f50d4a40e48604e139bfe091466243d19c2639046f68e3d07a238fa203c4071c7d484624892a2a3c7239447084f910c141960d881b3006a41928eac1cd01263b528e7c35702da2d6c1a9460d8c1a292a8e4c14b14da0c144d34e059c0a077a667c62f199d433e2b98c188413082414e44ed89da263a139c273219d12d625a92aa99bb00bc66e46698cd2164a8e3c5f71ebd470e48988d7063a24c25ebcdab1a820bc47184a179b5637cc11a8e30915b0e440ef44e989d222b22dfc0310afa08e45eb43d18b7e01fc2038a1707a146e625d898aa34f20cc93448ff91fe2ea276cc2291db2089a7fcc98f1326221427c898f1ff2256a033cda31c8a329c1288066a323368c7228251194d46368a2926b24dd019e6d18e45194e38f42b2802300cd2be66d18af91c55460e330814ca2bf43bc8cb4adba1d62b6a717c02f1a3130ce6198e2ea1c703a4871515782ae056463a512f8dde49a259fc66b062107e60fc8b3ea1a7434c13151118c5e428a871c0e306be3b3277dc3590d2a3bea869c587102142fe1508262a12727dc5258116a10f1a5434c8748a10316149324a2187220ad41f2c3e5144141fe34a8358a0f341a40d64ef98d363be2838c9cb0d39416e37f8626a0a715cc5008656a06705b40ef811106b1381600a8e04a03307240ed80f09f2f1b448d34f85952e089a7c1c1f703592e4e5c982da9ef703b407281de9ef319ac15a4f5d80ae08b27acc8e11eaf12f446d4f478c5e01ca73dc3311db935766e58e7b1ab93cf637e87b69e5f17dc1ca87051e5306d415a4f1f9f9608b278ccf4f24453c3e2e18a218d2a157a4bdca210cd2157a4bcc979097625ea4bfc4bd097225fa785c4f520313bee34c855e9de3045c2374eed940e0f82335c66b0cce157a773c69309c705bc2714edb8bfe17ec4bb4ec18b9a0ad273dc2eb1cf53a8e3388677056939de2e3855e9c0b00640a646e58dca06640c68cce801b00344b24e018b521b0a255c05d0955375676690eb0125364636c86eb0c4d347676b8a6c9a273a941ab4ccd9a26036c06b8ccc8f7b081c0a981df1daa20420cfc19f0326077a219c31f12b50ede299848308661ef41db4ccf829a077a16ac2d50abd31c61258249199d2f8e0da852a97b720cc2af4bd78ac62f8a5eac1fd01ed2f4617f9144977b1c1476e862c976f3f2c1174bb1a32e15cc0da4bab821a006a5cec57709223b6a5cbc0b905b2050c86b4b8782de13825c0c1c903b603da5bbc27f0ba5137634984dc96df1b4c371862a82ef05dc0ef472b81b600a4395802922e909b62db826c96cb16dc78f47299b8638c41198e00859b237425d88e081ff0b3407f8728847708ec1238d9096b71bbc16d4b4b802e00542d3921889b313647e84b398d26138a58cc39113ea0ad2585cb0b05e20b8c6a64b0b9aae0bac73b4af985da0b8c70e4ae982e205b400d4ae3a4a6058a56ec249242912ae255907895b312448934ad590fe15d494f4ad188723c2a564c7050b66390a0b9c01902e63c5c2724ac5a52e4332560c61f156b15b49144aa78a020354369853e95431c0481944a7894e133426782b50002489a54dc4111ba92a5e02d805703bd192608c864922bd1ace79486b317e12a460c581de9503126c8974a7b896205140984a69806a0f2a532ced7025229aa52fc08d03bd296e0f383231e7929461ff83fd0b9a1382521cf9721e928e60ef9065079528a624a8ee294470e3c35c87b70dde473a50fc6e30b1a286625283e0941f283c0ac81551a39283e645815718e500060008a38941b00048f14a0780023bb2500c0012221276600091c693ab000493149cd80023d1a4e5c0011f0525760008f7891ef000479746b180021ac2479c0011d4516ee00085ba91e300044ae471180021c42160c001058112d600084b4913f) (ReplayFast.packedGroup 6 0x36941758e1e922b11e42438d588877019c03a431d922a257c18e893288730ae44ad44098c7e326a033c43b00cd05ce2f98d8c811b3b5418a406780ce178c046929e812f28c4039408d8b4e0234331839324f2019e6468ae3011a198c46980971f9a0e4c068860502e6260421384390c322de405480a701420a2c75983171daa0c547bd9267081214b403387e08813023433180970142029c76a83150bc217740b684091b212de60468663012e05cc621898108720c549338346941346e44c7498182e632342ee8ae3011a198c04b87051f9a18b407a90bd0bea3dac18a8453a48a0d1e504898e82e73234571808d0cc6234c04b87051f9a0e4c3d190a31da210e430c87b716f2260475a855b02e6472493541738f46428c11b834702e6114a75ac08d1f9a025c5718c8d0cc61e8c8518ed1072628048164981811a3f3404b8ae3191a198c3d190a31da2039c2f08393130208845008eb496f302345718b789da302343318705012e3f3431690b9238e0c52646cae30e0a189c2f985f11919373e8158c42991b25dc638ced1131d2b8e0468fcd15c6187c6388147217a428c85c4ae3811a198c04b8ae3014e028433c8eb295c702343828ae30c361edc1c982910b9e469a638c08d012e19e41374ae3811a3f341c98ae3039a071485e911121712b8e0468663012e169c92987050c5648cc46983151fc22b8c0e181f701ea27c48c4828e80cf019c43bcc71191a095c6e7452d90ee14b2203ce3d080e39027f0c0971f9a02345b78fe09d673b54188452da1fe25a21a7ceb3131d05ce1a7828c812f419404b8173011a0e4c07280a1014e3b5407681df1ff6045405c409782e61c1404b86271c86023483c88d3052a3a6429681f7253e0e0a04bd065011a198c38281730726025a83cd0650e0a05cc04686631f9a0e4c83c8e430c4e17c46ef90cf85223a6414150798e0a025e04b861b0b5a0ad4377855f20d7173c14850658e0a05cc31586290b5a495a7fdc34106930d241474dc3998e09246e14e9985220cfc14a4c199dfe0a42204c225205505ce04683930bba3a6438281730142029c76a85e10cd6102460c4e998e0a185c89744098c323dec20482b482e71774046839302e610e42fa87050dde49a43164173811a17740b98bb10bc2177433583930c2e187430f86ef217240b42c383129997088409a44539bbe1fca0e5cdc31e863a620b9c5e1011a1774335839302e649a4323845282e7072c046870505fe26042f085dd0bc60e4c8328ccb0dde1edc7fd8b171d6e1a740b987f2a0cb1c147e6808d1bbe0a343f9834b05a225f43db41cb811a1c1418082ff0bc60e4c8328ccb0f6e0d0c6778017039541963828fcd011a0e4c8428c190c3233bc3db4c198bc218fc60c503ba35640aa7fdd17f2346006478b4fcd85860232079c27d06b1023604680f31aff16cc32e919694bb0ddc14148fd9b7a38ac1248cc283eb07d41ab4623822a077a079c6230152297438285a70b5a23f41ca8ffb0bee260481d82890c56496c78180f31e5d1f868f188e10fc2233247ec08d11fa29725a5c6610599188e52e808d1f9a03d46bf86232032469c81d88fd9f8a23f45a5503b84f63fea814c61d0c2e17748d34fcd811a23f452e912d13022d2a7b0c83320593d5e43088e506da23326c8c705036a288268ec5dd17612d2e8e1895a94bb02348af85dd011a2ec24e2c16d2055259e19783828e7b0dac37a903a896f1bd48e2880681e72d2c7bd408d8876263c04685e301e616cc94f42d5812a36447f38a4a83eb09fc16a8354826f3b5c258408d81e61c142d9808d026e07d487b8e4304ce46e48c691bb11a904de04680f30b6604dc133918d0cba029c05090cd237104de05085b301d63b348fe8a5d219d023609b829501e616cc38285dd0bc2023407a90191886332c21c91b9096a499c133408d8bc203cc09b865d0b661c1412d806900d60a3425b843901ce03bc30c808d072209f45108ea503be34742c9408d826e03cc146825b00d2411c25b84391dfe186407780e7084e26042f085dd0baa16cc382865d20d608c418b87f30032023439e8389237218e481685790b2614c44b386e103ae011c52590291f7600ac4e28bc718a5259e0f7897b03be19fc34e84a909be139c4b3896910ee1f8239ed0651f9a2fea25bc5b30e0a47f47cb8b8121723bb450441f584c2484a09bc137050a3fec079828b01520d6c18b832f0b661d7487b921304ce109c2f885f3237646344bb88d5158e1f8425b413781e616cc09b80f31886099c8c68a08826f03cc382813721ee025c7ab4137862e03cc197825b1ec2197407780e7084e1c1409b81f507223a940ef41f586b60e0c0fa87e112b507d6273907914524a8c8dc4137850e186407780e7087201ac031835b026e07340eb82b5140240b42c98d1d012648dc7a984d1070641e408e895b03ea1ed439e87849ec348bc2f98f578be225dc768c4bd131103ce07987ad06613ace4c98949171a22126f2c08d05052b1e2988ac6962f0d2c1464ad1893e045c1f444b7931212dc4b040f38cf203ca296cc4323a20a42079c70501e6390c31389270be2025c296897711a23d5a47bc11711ed03ce29680f31ff603041448f4b06612b1e56383fa81e703cc58b4ac789ea13dc44e480584923792079c0f30c32187c2968439051640646058c430662)) (q (ReplayFast.packedGroup 6 0x2632224c45100ea467c21b8a08870b4214228807501de039c22492491dba131c1c28d851e4e02e44798ffc898f4214763832123c5112633086531832114403a80ef084e10ec33b8d3f133a431446a899113262634224848d14d61a0c29f8885098e263a69fc677221e1984228807501de10ec02a9227200e33e478a848d0a7e10f41eb89770d32173c7e48f1a99f33b3c19883af217a0a4260cc43b183215548e14c19983201d2673cbc71265306632a86530baa114407384270876470c8fc8a030b86383c75890072492090c3bc87b7070a1c1c8998fcc8e5f363c4df8933077a1e3c3cc87c10e5e306469f82eb19f245d47114abb9d8e18fc456c115022222b416c446f926635641dc878f0f221c4c3e08717157611bc5e391210afa37c2237d0fb1b4e361c60c8f490c7a12842374c3f9f9e153c2a9855b0d5a195a55dc9330906121c23c8abb1a7a34646a28d43224243ec23884cd0a9d2cae32a864d0ce20ff476086a112ee3a8c4d3910309af27745958b5709ad308676084009577156c31e8fcf090243e483243a585e62aea0bbc38f074a0dc40bb4c199b4e36b43f38d9e95770bac70e4489904212224f6cda31e8638ea428c58b1f71114e24184871a8911462298c1913da2aec228803710a22c445c08ce69577114c2288c1910a22aec85c8c2116360ffc94e865b0dc61b547af90cf062a0cc433e485188a63064228843b10a23c2401b82910ba201b40298c3f1c0e4722428cc1908a621444f6c0910521214642884511a0201d485c8c211636114c70a91d7253a196c3718f5f096627b41664e1581a236ac733856507fe3bfc8c385591c2a3ff480d89ed1981306682384519da2114403a8f9108a630645ea4ed180ea11445ea80bd1e2e474261fcf09238a0ffa2edc247242911862b191210056176a228c451074e10ec48c8075018242e461f88d508c11146261845099bf36ac90a8e4a88a32144718867910a238c44288e671b560cc47258b150f221c5c87c8df305fe389422882eb1a81306605e91c897d718fc32b4889823e2222428cbeb10a23c5c03a485197d6114c768885117d710ec60c8beb074e337a5f5c075170242e45888c1910f607dc5f59213098642141c490ff23c5484e03a8b8118322fac229843b242615b472f92292539484e2e28edd0ae63ee45964c19a426306422952139bbe47428fece2d090e34da8f1cda11a6e0bac70d51d1a2fe114a8e4c2910ba240d28e2c3a70cb6093a8e1c65323b946ee8dc865697d701d45f5838f21722c440fe887b0876150c3c551b9a1aa20ca760c5c91d8121462a18850a1c31724846c5fd12ed135e26b849e9da32f5405e8ed09e2f030c5ea45b98b72366a768ceff22fe0a42428c43b10a24232233c4672545337e32d891897d7114c1988ddf19be01d419890b908a6377c7f990851da22fac5668a0897d719dc331839317d63a8c4ae85cd1e2a10048068f1706293b468428ddf00ea0cc41c986550c9a1a84751929d0b9a4ab420085911e2e438266fc39307f926fe768802f0056337a428c85110ae10ac4df5179a1f215948bc51a7a33e44cc2fe84a4a327293c8ee445380ea3fcc229518da1e20a327a3c7b71e3d339e0fe8f46935b192c7da8fb888c30b3400682bb1359114e229807521720d1a229c4530876339a229c45300ea42e421d8a0911ae263c4c889ed097a10a44c4898708c2129432a86a0a25f1c243d689cb23b9114e03a90b908a534fe69d8cdf1a7e2dec7e55111821e0e221c5c6510a5505860b0838aa20b173c2e58ea2a1ff3a6405c50fb847237a669682eb1bd1401e8878ea28913047c2444f798726198c4e54b198cee2c6225ad00709693ac62ac8e0f2035338e0188ce29af7155487a4d17838e109245fc3931ef122f67588d1702fa35ea435c64b23e9217645e84bd117d1a5e2f28fb887fb461c1ff83fd0d2e3a8a156c2ad10d60aec42e4eb5a30e2d5c15a4a4d84f629324bfc0311d6915562ac85550b6925e64bc847512fe076415d89f3897227ca85ec2b5175a0d124bcc8fb12f20aec0ec4cdd80563372671c029005a338a858c9a511b60aec4af508d90aa26f421689d6910710f4212917b0f52454a156c2ad11051e2e3c5898e9beb235c4ad82bb13210c7618e88da8ef322e446788ed0ef22312240cd2d1bde12046fa50798b8e4772832cda51b5a120468c4fb98dfa3ee281fc5c721e93fee87d8d189fc307240d54fcd965a430a7e5c07d21193e8e350842285533ed41544ed199fe009c69d4eb5805633a248fc8ed105610bc475486f855e0af448f42ad90ba0ab4437486b90ba0ac4435429f84420a7a153d10500a6440c06082a6949b08842af49ff8aba27fa14fc29f14991ece5f885910f6537768ef921d1bb93ace37a91929b230dac25b4d599a8e36c41758e2699370bfc3778a30820b158c08283ba963319c44e5897688631c1458c436586ca10c2646c36f21610e860f383a08ef307b43bc4a438b86290a50bc48d1f4511962838464908f155442346478c8e285a5bcc2071f951f3e2c782b48717078c1c546118de21842236c02508d90e8629183a086f305a41bc47798bda1f3a1b3c3670ef12b8e033903e8e630acc39848f3872623ca3fdc5c10ff528c62f0902d12fa164a486c90d1ba1260606781de83eb02141428bc9003605b40fa49339a76) (q (ReplayFast.packedGroup 6 0x20cc2188a4f24d21db47e4843e84a71c1438f82cd0cc236142d6926304a6186c31c843124d20b6442388c3116e231c1638b831c3637ec4ec82991c2d094e93187050c563d642f88976848f091c1298c9099f33be428c4cf7824e425a663ce2d198a08f46ff442b9096268c215899498d707549514c67998e05546ab4c3f8a023e7248cc575123130b62bb89190c613066212844091e7126c479845a980f455c7d7458da4ce16325ecc44905b512ae2558424971f1afc28e4b2b80ce10fa560c5ad0b4e27664ec8922956f108c536c0cb202d1f5e6d58caf049a38c238fc71f20e21f5c78e49799f62343c718466b8cd60c4a2c6cd8507ba29b42c6831284b319841f1424192f2319c12c824119ed293e2c38ab6944b43247e249f38b96173c22d49799a2231ac1228cf492c70d7c75d492583da485a3b6d017002e1db2491c6750cde14ac419928c9233125c1df48f38c761ab4946485d906e40323c9c3250f2520de78a8ecf095a12bc2c78f028f6315bc1c347a38ae248a23c9c31b11851cbe22482dc8d2f0b6c7a78de28cf70bcc1748db88c471a8420e44e9925613d4274459b9b0235d42428d72898f19dc41984c68a9f25a44b284eb12c510a64d189a512be10a44ca42118946084226cce7f05d6359226bc9cb21e910a62148632874304fc1d044c78d3a3a8a1a0c3010682077a237c86b0b123ee21a3c5df0d2d06860d0897506de21e20d0c3691c19067630091ca832b06840ca81de812f025c03a80eb1fe6025c851805500a20d1a0c8c19d0322077a186c39308920c32228c86d0562226a224c1110c450a9e2f98592812f0a9c1c7809708a201d46ef908501de19ec263838888770d7c0984385860a28e20bbcedb1759025e8958385012e10ec3838075016e15540bb8ff5251a2f6435f8294870b01d422880971bbe10dc0bb838508761c1c7fa82a7071e0ec446984d907fa30fc46b8d8f01a220dc6038b8f00563f2a1f4c7070f610a9e1c2843b1be9090e25c88dc812f114403a80e7070a10ec1f48097225a19d405b86790ade30dc1548918812f01d40bb83e9048649242a7870908a203bc1d78449070a10ec153809703b211bc91e84d68a9f10ec26c44d7906e301c01584d6812f05dc03a824308a20e141d38709054e1eb452780ef075e0dc44ce88d51dc6014404b42a782ee0fa4121870908a201d407783af08920e1421d82a70a9e0a1c0ec923d106e301c01584d723bd11261038fcf0b162894224454f8876090c228807501de1c241d783e902ee0e141d3899d0c7a112456044d7980e30b42cd84870e5d11267e7854f0aa61122121c3e902ee01d41988edd070a0e9c21d89790cc22674708863d0cae154c7e78243175a2172237c1d90f260ac449284bb12450fa60bb8075070a0e9c21d88d3159a25e20bbc46f07d201d43838ff50a0211448428ddf01de43a40738385074e10ec32a864d091a267488684d712320ec40bb83ae89af0e5415382a9199e483c2a7446f80ea11441f48ddf01de2054383843b0726198c26b8d7b0caa3ddc86f846e89af01d422883e90cc6234c38380e7070a10ec33e89190c9a19541c982a91f6a088447d8ef488df0a4485e8e0a87d301d426b9249070a10ec48c838500ea135c92486550c9a3ed41ca89f3210a377c329845101de039c1d3846f2046382c1c188f30f46333c0ca83e888df10ec03a86550c9a1144073846f05512b0684f843c93e701d421d8451070a135c92480e71232193432a82a91f6a293477a48f382d623ca26bc4d70e1201d4469838f08a2039c1c283a70876377c21e86790caa193459586a10849135e21d838508a20e9c19883931bbe246421e860109ad23ee882897689af10f426b8ea291e7141c7c148bb9ab637241758e788f47267446a848d14c90d9e46288ef10c60d9c464479393e623ea397c6091a51166e6c78f01114a30b460383b90f221e4c38b87fd0bb2152c2cd8d288dbf092c7a143859bbe0e12237ceb12385113e4e591c2870b10ec2288385006a113c842813100e60154237838921d2014446a872f0aaa01d407380ef0dbe10f484f828323860a42397c243059911be1c290850712114403a80ef006a01cc237838f0c5e131e0c688ba88df0e14842838908a201d407380ef006a01cc02886df0662198c1e287a2870b44ac1c244498d5e195a1c2c44900ea0e1492484c6870b11243978385137e01d433b86791b1e42147638ac11fea30fc479846e95830e1463848f388920cc41c786770ce21cbc228807501de01549138cf8889301d446983850892262426191fc8893114403a83850cc619dc2248883931212e44c54449872603bc0738acd02963c5402a9227089249aa397c3850e5e01d2153c2a718291cbe842845101de039c213843b23261bf432586bb0d7a1aac39782db0a7e3e342a7843d213e49cc4798ac111060a32479c3310baa090c3bc472f8d56192c331872f1c22295479e472f8ae619dc7bc8bd923ba14fc32586ab1e7a1a8421e44d98ce20cc41c7912e8893136447b438598320e1421d856f1eee01d433c9249210a131c87f8fc2870b0e1403a844924923eb476e84c70f6e1c1c5044449870a114403a80ef0cee112429f8a088893194c60c8385221e11244c98677210a11d403a80d1091a23cc7638b2b0e5d23ce27388d312b6282491c85010d06) (ReplayFast.packedGroup 6 0x3ab24d6c46f135a02547569193008e35cc0968b5d17c211d436f49ad8ae611bc8c642cb88de26b40c1886b08de3a1c79082cb00661104694841a9e6306640c6862e9da726bc8544e8780263df270ac2791d99377e424895b057e264257ac56315e9279602689e49a9b39447a18db0977f36bc7a18e4e97530e4416b486b90d611bc2e091dc82df05bc5df4a1980aa489a435c18310d6015423785731752280c5968a189753060c04b886b08de03ac2b9806b00aa280c75691dd23262cb41f181d10b8e37ac6ea4af18da61b9a435c86b030611bc04b89ad84623ab48c981c9008e11d49188f431d862bc2435c183226201542378f2110720b2a25acd7705d63a1a165c4471ef20b2c756447fa2860a32237c9ad175226b40c1809704b611bc43586eb00d201ac11886fd0bbe179432586530d421af435d843d096a025405480a101d2038c815909300ee47cc3c5847e896b10f485c84b51bb921ae4d3886a935b060c8988d4d135a194c28780770d7a1aec89f8dde9a9b060c04b8231226211bc2238ec3135a2ac47258e671caa36ac828912083571c440d54c6fa29a3b4a237c46f18dd2ea60ff8ba898df31bc1a381c9175131be637846f8dd6177c2f2846e98df060c04b8d4d18de08c435d898f19be14cc6c04d4d887a21ac1eb8a0898df31bc3d68183074e096c5d691a098df177c2f28c6f0dd611ba637cec3088e31bc5b8834698df31bc1a34d2384b6025a672c055107131be1c7839515611c063808ff497531bf490449e585322792531c3df2289297e5d4921887bf3f2452f40c9a35a032406683de935b0e542f285df1359297e70a92670aa63cc206ecf7f1951036e06e80db18dd24560cb891492f34294651485194be25e2168c2d114c5060e33c8850830306040c18ce48cf7039486144d9834a292a23fc67b08fe136417982e71a99231e1c78eac915747ec463467b9a4619ec4554fb19a060a8a649c2570496324a7c8ce1517e13e0e46a8ddc9ef33ab48c9839121d20e0a7b0c2570496323a7afc63d0c7e19348e64f49a3ba171c1464f279f923ff477a8441038e48c2792ca5f10913c7684f8bad08813c6e7e4917b13b93c5e4af89a5057e212a784c025005e31ca5fdc65320f12b6e6058adb17f53c0e133832d228933de6d28e5104a232a24c1c12919ed066e0cd8982883727fc5018573083647e42124935857e24d2780c0a30156006a768c2ff22c53ac617483a51b3d21467118851040e054c756ca031632464a73fcf3f1cf347bc084810b1ef52146711820702a6177c2f288509c47099c70ec8d111ad2146428886a9c37403478a91449c2f368c7228ca71c7a1fe4022914a952f121c7a14981952e0c144c04e159f92499c40e9241054538366748f4319fd298e531808c9bf7084c1334df19aea36026efcab11ba3100c442475f8a221d7a6e6c22f065a08aa6e4c1cf038e06aa6dcc4771c992b6e093812915b5335e66b8dab1cce0944657491f91a2247a6c0cdaf242a393a6bacdaf1cde09446594d57a33a298c200434d86020c0c1a68fd103bd34fe69f8d569ae70e3c1c8852c9ae32fc4113892700ae10926adcec91e9e127a6abd1e71139348e6b88f431a4534fe1b7836312b134a6063926c9287250c43c487186ba21c268ec6a1088134464ad8369110929f68d784408cd30f5c334447d88fa3442373c6e70961066e0cd818f03bd22be0088a7c873b0d841ce48ab9d5a3d0c6e6434d83be0d3439744ef915e13bc455446b88d643546874bd997b233f616c90d513a92f661ab91cf039e43545ec47fb8ff643d2666c671089d1b9e36d86e30dce25ea456c8ad05b5331e503855e98db06847fc4b6f96de176221fc43f0c512efe34984e4887f431c21f47e19eae1f8259dce2d242a368252fcccd01b60374636497999fa390406c8ca6916f022452f4847821a227a11ac2351a3a211a129c3dd07be15645df423584c622dc42383b10c2e08d42ee8b3b198d08d6423861f00ce25e411a825292f322dc42383b100ce0a2475c890d16b2094a11ac979046a20aa663c5b306420e4c7e190d70286331a159c84912b60acc48942598cbe0962688c41503bd188e3b0862301960f8a219c4331261331e3828431113d094e2d385b30e0a094c30b8f6080c30524065806084ab1e6c12a4b6f9e4a0ee2560c1d523a9293e2c98a20922b049c0c58001003522de4238d1d0e0a16cc30b856d0b4e17748168977124618e411a82cc908f098c129c25322bd1db643480ac863b3f0c1904313a1ae0c82129c2530762130c18982531f6e3f9c14a82910762169c3858f5512ee09fc18e853f039227ca18ec50b07050c4e2d385ad04a61c2c1d88313040e22dc0a9861b0cde283441984310a56293c18e8847038e14fc1489147051d0c7618988b70c3619bc2188253040e054c5068a4f0e1620cc3b6926886270c4c30d831d072a2b0475c431d84a60ec40338d108627094c1d885a70b5a1c2c03392531e0e404c5b7862b038a0c4c2f8897d12ee18f418e8077122a47f46638dd0987f205461f4d11921a49646524d0f8c8211aa423ca4d1fd90d5683f828506a9094e42382529923232443188ef171a23aa129c2530e3e0b346c2879297071c7c166425384a6211e42388b78b5a498c382925316de18ac7e292572191211e30d820702a6019c382866f141a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cda03dc1bb026e025c12f826101d608c4068807a837706ec10681f50dd6456482e41f5812e08c40fa82610b5616c409b80eb0376083c7a1847501fa276436e86a1082649cc31e91731d39083e202806701a2011c685802913b217e42098e971e22207c750420d83ea04dc0dd8097080a09842d585b101d601a403380d1244e2fcc1068271008e342c74b852b00523c441078ea084e3025c118921483eb07d40dd420f93fe39da0fac09704be43641308da100ce427c8d041bb826e03f4842407b83ea01ec90a8e1880f706ec2a3856b1a1637fc74a8e2d00f6083a0facda119d636246df8d9d053209c20ddccc119f6342c67a8d0d006215fc4f2413783ea42e409b8c1d01fa3e0c04b81f50375147e2e58281217906ee5c085ab0cde19d44bb81bb13960a420fac097012a098412f80fd03ea19bc28f8a4b0cea04dc60e85b121b216ac034806b0d82248c511864b1b1a295476089f3051e1afc7738fd91bb9288e04a8a4b012e01a403580670cae46e431f8c4d003633dc3c58e8e8d83025c04a80fd03ea19bc28f8a4b0cea03a407190d90b5601a44bb86530376272c147838320561a64819451f81d2038c04b806900d601dc53491110ca6126c370851f1ae62e1c87e8bdc87f3019c3c541f581c63ef209bc0970b6243642d5825f00d201ac84f80c307f20254074866f0d82006484981370f763ef40618fa300ce18ec325855d103e07d467b828e8d830fe404b80692055147e04a8b2314950fe60618097162242e45c080f703ee0fe42d8866f0cea147c25288331d821d2228fcf5f0d410fe604b8ecd07f216ac6c680970b563b3428f80971d9a030c07b81f721b2176e1488bed04fa0e0a28fc3f900ce207a07fce2d1e86368207ecff31636025c130825f0b5616c407e8067147a1c1c21b806714fa039c1d88e0b01fe147c0238a9d1312121c5498a870bb629da28fc09703fe0ec407f870700ce147c766828104f206d41e9451f861a0d7c285c117131210cc6aa40ffa1d225dc285851e81fb1c1c7f9843700ce29f404b825f182a16c460e8b1b01d609841d8823101a20a4414686c1165a3b2c0e88153008e288c30680fd00562b9402691a101fe2cd2572cb41243e2b92765c0971fe603ac14887070b62019c21b8a7d051a1b042f385c323f2116a107c57f041d1aa637a86a89d4f17942da85830dfa3d8a74ececb1d3a11e475346458daa1912863c61b08b529c608b8a709fd3140422f92070a7e1b6c7f450c3856a0c0c4ea50bb8706146c8188eff1df110b64c88849085a261a851c395071e243284bc25b213d41462f18182a017015485450099c4e328c1288d9e934b073c82848f58cd21a4a46fc9a512be265447a884a89e3237c46d84f110c11d9613e87a90ec9297e5f88a5e976f117c87e4307856a0c1c5db40f983fe030c21b80f89fa3154c2ab8b928b1316248044f6d80ce2b540c14e5f8aea060a2c4c5891ed9385e17f88ac99ef0a1470b420f8532013410746b18aaa15b472f8d7b036a1ac2669c56920163e7a5edd28d0d5a116a503c5770cee44145ed4943940e0f8a438c94306d221c226dccd319ed023e212808f09b63f42842c0670879420e8698268a0ff017c00d4b0ba32a437a26dc4db08011b6636c90828f7340343dc82668e532c2c8c544d389a61ca2649c1d1039e324a832c06720ca03d2649c4491d8d04be876812e900b324c4025071871e302c7a68f84a0cb4614078484583da07ac422505183aa046c6944f61834647ba78cc5070365334e7b08cd296f72dec6d285651ca1118e00c8463026d368e5668f18979b1c145e64ba985ce34d21d2cd39074a368a5adcba916b5294652884de998f272c6634fed831a04aa7aecfed1eba0a926e1cca901b233fa5e6cbcd0c5933e672584871a81278e67c83828faf1484292852713c5091e3eb82471b85336632687be900b201466c50259b1a06d4478501b807204c2693c1cd1a4d38165bc822e9a4b06d4708495388f23492341c6850d06254a005c56300151f3e11489271f3a1f3a6f2c2831bca02247024e83856a164c3494e099976095c7414dd5824e14ba6e3c24b04ae31ca5f1cc791ad6094468f49478bbe2f8a433c4bd10cd21f643e8363128d33be6e392151d3931be1718e8a83a707440e941bb8ab206ea005c02500151a5689e8c6e86ab1a541aa46a58da21a92334c5fd0cd1119e0a28466972f18fc5cb4a2380d63752453c709144506e61b781b883a7070c0e9400b8afa002a352c6dd19dd13be1b586a489d3229c27484ee87573c3c85d43a9875638241d448bd8252049c00d4181830222f2188cac1062131f60ab815918f9401e16d82d9022a3f02333c55b0cce43227fccd031fdf3ed477a452f840e054c2974fcf9e1e0d5a578c1371dae2bc2497c6d3125d3f3622482d69f97453c43c4f7f8aea1d7e7a8875e82cf076c37587608127059c0494f7d87260c0c4e54f798ec2107c2fe83e29e9321644ba82bf13b535c67f7838290133b3c4ee8d70830306044044eada02a060a72bc2bf10f1231e4638e6e9c2f40941c149ad842a425a332c66514f5231e6598daf1652395a435d097045d101e2038e168307060c165846f84c2025a165c2cb012e060a165c46f118e21ac23782cb135a02a47a48f791d5a076c5c0841b08793d260548f48935b11bc4d683830722) (ReplayFast.packedGroup 6 0x7cc37b8703030202541448bb90752244a0c0c4e71f2a263c0c083ad110a0dfc6dd899309d626321d6c4e71f2a263c27b84f909da26244c9898d075a070c83947039f2a263c37b81f324ee1f6c3ef87eb0fda42bc4899041193249ec4a488851722264a0c0c1b3030222121d7c1831cbe3d4443f89790ff63e4c1468ec3088e171c2f381d10e0622141d78181038a49743738a0892f31fec03381fd1f0e1c3c5bf81831cbe083c78690648ff725e40338991071e175414587ad06f60dc44c98a03110a252437881e3023e3cdc27c898f07620cbc3fd89b311ad25e61ad837d06f60dc41438979065e0ec41a784271d8649d40eb903c92f3264c4a48685110a21242ea88d714ba264415e8aaf131e25e41d84a5d91ae21245ac8a5d055e244c92f8fc924ea0d3a5acc1d713c929764428979929244c419592591262047c63a82c712f126ce0fe838f012e23447a68c0b0149247e35084a48f6b03045e1473ba3a61ed44d945fd89322eaa20ec1ed06d21cec52d43a790fe060a0b3c1670bfa1d840e3841d07ae16142c89231074e17f43b081c72462059c20e83d707b616142c884a5179a099c48f43a7993e099c1664167874e297450185fd02ce0d1a52ec5fd083a0f5c1ed8b648a87150c37c86f513b5150e4b986f112e90e9e1d385fd0ec2071c20e83db2462129403a823121ee01bc01b8ec319bd108614a8a5d05210e9e2fe841d07ae0f6c2c284a508422d645e685910b0a0e9c468824f0a860b325acc5fd083a0f5c1ed8b5916cb16145e64b598bfa1d8425284211a2a2ac2545d1350996157404584711516045a59bc60f0b4511b62b1846c966700dc826472380fa3e7c5b285b7147a13cc669446d8e46001c2364a1b808a2cda508c231012d2746251899e92f701ec03a4769804609143f287530e2e15f43b448f581b23d1246dc5f3134d1c5602287152249219647a897a90a320e489f804f00a2067a02bc20702a644f402b805b033d11fe8bd847e909b120c6dc484b81461262374ce731bfa3a443748e8c901b0b1c65d48018462025c4e8412d812e08d204cc8010132443c89140998cf2203403d80d11002054c04a8fe5008e04b404c8a1b07260e3c190480d90020e541c78679101a212c1278b5902b22842425c153040e08d2406c09710033f940238231012a4854096475b848a1d6c59946ef9072014c53046c19b463f5a320c99306d6256a31ccf2d00fa200230ec10b1fd90d36377834c8c2f08e48bc43fd823e21920edd06d101907263858f070392070c80985430bc2178c2ee81b503b6146c30b92a507f9185e31e84cd24e10ff62f1851b00ce17842ee81b503ae2ec430b82b509ca17d44be83fd0fe23bfc31f8f211f5234fc85d8851109612e4426461783ae3e5a2d4c4b911b5076e0eb85e10e1633620ebd02900ce16cc30f861d03923c1c0ed8395071e185c0eb842324ea24345b841d783ae16cc3dd85a883af18740eb8617210218e481645a98b0a187430b902d0c822fc42d44641872a1b040648641106d2d064f285870e3d2cde1248f449657052c53140998ad60262591c0eb19c9260630485a28ebf097c04b41d3935e013c00781d3032e18ba295c97b1285144605892ab0a560e0428782cb20c214446ee452b8162384216ac4270f163e2476142cb8bc6074405882cb0bbe179469241d183a243cc8bb42939f6a46d20d8c07b236102c62b7875f03620e0437e85ab0ca61b647b786c31f6e02c404a81a5051e292c4f940b18dfa1d7c1c0856f036216ac7b786c30db20b54287852b1f7e3b0c8318679052627cc13d8393177602c45b8452b83ee14aa3afc1b10bbe1b6632587488a5701ec83241d1930240520d8c2d50a1e1d7c0d880a903a21794828828906fe437c2238ec3070e0a941278b711d4d07461c082d50ebe06c405481d10ade143c325852b24e63ed48d286028a57111c33786790ade116c29586910b0e3b0c5cb8e8e89b3392c7348d411cba00bc5ef41d1812a136436c41b1870206c42b6829483630b5428791770362437c2238ec31d4e428c5b841b1870245dc2ef82d503ee1bf435d86ab103e06c40e8874c95cb0d747ad4a9383a23f823afcfb71fce15c43af498190fe3dfa2d4c67904690b562f1867905a90e2e4c08f8485ab0b542f8817285ab1bfc1c0838b20ee189c14a8e010b52069416a90c68717019c82d85a700ea08d4337838a94ef16bc91a496b92d60d744a749cd802e2732530c265012d28f6014913916d5288e014802318d12796118809704e512ae0ea84aa92c7437422248ad871e09841e5434d869a22b24a9c963090e254a4b1cdd308f6348247bcf4f21da42aa360d09f22d90e2e1038153071516ee3db91828b6306944b1453d899a23da21ec53d0a7e1c2c220440f8746103c22043a3965610f2193c2bb064e0e8a2a3c5950cf9147e1ba901e89af01a404b4443812e03d214cc1a51cfd09860fe8709075e00d486c8039065641c4130838f1e9a004414890350a3e19cc70e426180ce00f40c1420fa08e060a106c35f1fda16ea0fac02b0886413a07ecce319b901ee04b806b0b620f0c07e807b012e436421940fd812e097c1308d8501fa28220ddc0eb052104de32589fe80f704dc04b82610b5616c407580690462019c06881bb00f6489c5f9867503ea0a4429584d683eb011c5308ad7243e)) (q (ReplayFast.packedGroup 6 0x1c2b488f50092347a014cd1f005201261248d3880530ae46af87550ffa1d5c39687510f3607cc6b68d1f005215a40248d61151a3c8c6b140498572357c1c98d6b0ea21f0438980491ad23edc76f84750916003c6b387e702b207746a58d5304ba34ba024c7550ffa1d4438981f31ada347c3918d6308b2101402282b91abe2b640248d6688b307cc6b68d1f0ad209c477f84411a661814795439383e635b41c9859508c62f8c63c8d1f08b2168a231c2b92256357a1c9c6091a710ae615c8d6b1a3e34e4125921481f7159c3b180fa85730e4c15c875f18f10f6630385be872734e46978d1f046648521c8c5f70b690ae615c8d1e8087010c5b742b995ba34e2138cd391a3e0ae46af839104e231e21c8c2b91abe2b7468f42b9a1e6177a0f9c391208e357c15c8067041e06040f98d52872334e463c83d91ad6095c1c983911abd0f661ec8d650c3e15b40dc90f108c6357c7f3828c88c70f646b2861f0ada06e42f38d3907660ae40c18b7f1c1e0aca1ecc3d908c6019c0c18d5316fe07ca231c3d91abe0ae60c082b887b3109c69c8ad510fe411c792439595aa21221c9c87f19c234e48238c7901ae177c42442b99a7221244ad82b90723485468f42efa40a104c28183a285c30bb417082ef1a350a8e13b8ef50546085436e905f138a0d5a0edc27706a2073c0ed438f8afa1d6a18ac2151f610be67f3829482a715a42b28e70813b13c42234099813217dc2fa85730ca219542ab855300ce1d1c2788539013a054c1968e3f05f2015c11542f9808e1b743718315039a07544f88ef109ca291428d415380ce054c02b913d04ce42cc19841538bee08bc711409d808e19542ab809d05b61b8460289cc813b29246d1832d05fe23442d488dc81331b8c8cb4047871e0e5415980468097118c81540478dd63f9402380990b2a448a023c09d0722060c30282f902a602640238563159e08e4837804b0ea50e4617c8b7d008e295c04c856302a60e441ca838f159e0a4414a823920de454c3aa8b6d0ffa0f6217cc395071e0aca04cc2f90e5602641c98b51013a29cc1ca839122a630bc5f0838f10022c0451f8a3d02f221c21c9c09d07260e541c788450529027604a8b8081331cac17c8b35072a0e448a98b6d008e1f1c04c8a57005601f44868179013a1cb43ab804710021832486cb5d07220e3c43847c796ba0e441c7887115260254525472b8e5609ac17c920d14951cae13582f901320a3217cca9d05f21f1c395484583ae2ac23e3ca4b012a0e4c1ca838f15620e54525809507260e3c2d9890c8e570be4375ca8722122d541758ace8c1b41bc56742f9808e2a7417c8acf100248521ecca3d222a2d4a1c9c07b20310be64008eef008e054c1c886eb072a2114306802b05f22bec5c4856b0ea21d5c3aa8ee50f361cb43fe839318b21f1c5a6915318521cac7918c3a87270e441c782870d7a2d341c1817916250be6023860d0056200404c8abd1e862b4c33c815307260e3c56b82f90642011c0a9820707220e4c1ca838f04c601ec1ec860503ae2c1c148914922a62baa55ec483008d2a760238abd153a314c580880109063d0a55ecb01157a44241758ba08c1b18345c0c099149528962c38a2496e31d3433e4837846249623d9c63f06f115fe41b87b2847b01142bf823d236509161228bfe96df08f48c74b6b82aa329a5b2c1d72459208e930882296b3360c12b8c8090f70ad405b85550d39044603382d722e233f4088887a96432c845ac911318e92c862b88b2096b32d64590cd47164234625accd19049a4aa2590c23104a208e463a922b1a592abe73c8eba952307340e281d508920c047e082d694bb378c8b741d383a642a2529c09921c527660eb8bb08e4715a43914725807a1c9214cc0990531074e04c81d291e7158c529432783da0c9a231c01308c5211654e88f28daf026436b44ab8dc612aa0b8c32d012d03f61d980fc818f031c91240f382e203ca370c1c3192507be0f788448d4b1b8435249b38bc2397a1bfc06706fd25e6116855b0aa63fbc1134923832e026454844898606326a1c2c39307090dbe1b784888c471a8431149158ade248a46dc0391229202e78182688ff7159c5b747ed8722473a3eecefd1aad1f6e04c8e7e8e7f0d6c758470d8ade2762381c63b0b661b8436886db1592272c2b9855f042e236a345cceb242a342a315c1ff0a02491a2f2c0a90702177e033829506fe0a32159c2b300ce468227bc62d03ae18aa278c5f5074513b62fa83af80ce49d21d6c07b14c10ea6691909e86ff171c2b985e70b8e363435a86ab075201ec5bc904706fd0ea61d485c7075a1aac35a828920321d346c643ada07e0ea614385730b8e0a2407a901918160ea45bf826913ca2fec83c86bb0d561ad416583bf036a0ad4613880b098613c467742a981820aa21d4c5730b8e060c1d491dc86ff060c53041b9875a06e41bf43ad8bc6060c2f283a98ca60efa1bfc18112b6178c4c885e50bbe0dfc15d91a1057e235c42480c117861a2c37e902486ff1af4715818103e70c8c4ad41b98bc607cc0c18511037107ce0c081d11a2106e6688818192f21fec0c085e320ae1c344c982010372109c93a85f503ae18b20dcd0570402263c4fd888512120c5c59087dd0fb61ce439f81b920c649620c0c97910921fec2ea8991075e3e544c78ec3088e) (ReplayFast.packedGroup 6 0xafc4ab430d84ee0ddc34888a90dc20d4a11fc2b1023e20fc421837706d20cca0f1c1b1056207c40bc892912820ddc92882a306f620ea0afc30d02be06c4158817903e249441bd883b125a24fc37c811f086608fc2738701127a12f4329893882bf0b1c1b1815f0562078c08f813d06360cec19e82fd0d8a0e7c4ad433d86c61dcc3b78816866746f4014430d86c6057c19982b1070625d40d8894106320b1c08f813d00520cec85290db0a86019c5c580d310b106c60f88179065a084c3318803200a06c419442b183e243640f8832f030e0ca2151c0c1054506c6060909104260c3413c8bad1d9a42fa0d5c04702f20ca406081f1035646c480e8ae300d641a493586010562051450441ab808e43a40bc81f106520cf46be81f7018246c405481b100d241a483d81ab17821b942858cce867b07c40fb81790182424410982c11c2a0d82194cddf1932377c482817920820cf41d8832911362264217834e8653377c482817920820cf41d881f106520df449f8929127a31744a0437d9bbe24140bc9041067a34fc1d881f1065204f41be8955023e0c6c16380d3170a429454a437d9bbe24140bc9041067a28546ef890502f241041d8834e86f724d4496436d92ee01da1b3c17912e624fc4ab9101058e1e143c087750eee0bec84a908886cb226c72b882486c3098c0f84337928a21e44b8877d12e90af61b4835d11361d044ab42b1935a4282157cfc90745088e7f181d71e8107c646b82af109210e415782230562216447782bd03e2276a158c2b103e30abc0bc85f703e216b42d3833721323f2484f827b114e3b3c79786931e350cde2fb8b6524a50ac6157822302f20dec82088b3067a0af444d895703c60d9a157c1f1055e19e492442af80ce37d2111c04703e2088c0bc82af175a28347fe4223844607c40bc86a30bee16b42d385af1e5e3cf413d8f5c844707c433c890483e30ac40f8809711ae0d84111833700ee14741b2889911262b1c0918b5886cb147408f8b5907f62b1c9054223856207c446b83610446019c0bc8885131226444c981e305761bc44ad904106ca25221b0c097213a05e219bc1f1012e235c0bc80c11db63ff41bf9021066e07c404b817901823d2c6ed433782f203048108ffd050a3da4438887684470ac446b81f1012e05e4060862b1db63ff45828047204209ec26341f182f20cdc41588ef06f617dc916880f084e17542f085dd1e5e19fc1be88cf03e20db422883a311d63f2484f828704f20a2413b88c906c22d8478588e911ce3c64349822311791146023836d066e23bc1bd81790bee203c38290e91066459a1b6c33711de0dec0bc85f7245a109c1be88cf105607c440785dd0bc23cbc33f85d50e0a218c1b681b50cfa0c5c25b437d82f2497c459904119210dee41581790d4623b4459904110c6232462e88eb07620cac31888c509ce47ea19bc179066e1a8c4599041067a0af44ed889b12ae07ac1b3c36709ce13e431889d686cf047c8f0874306ce24fa19ec859104a20fc0f1811f067a47843a1883b06cf0b1435c433d89ce13e43188854866f05e422c880e85630abc15882b78dfe178c31342b1808e0abc0bc86fd05621a8c7c7809720920df492a890512220c5c4ea82b71056218c46488eb1e26231429090b6856f0adc15e889b12ae24fc032836310190ade41f882510760d8c1638e08856305e47fe826b012e030437e90490f5a46c42618871056e0ac4476886311921be40f1815f073e1e043bb833d066e19fc3db82c711890ac60bc80970f5a2eb41588ffc856f05e404b87ad175a3ff446782b184e6192c3288a4d06610abe0bc81e98bf617fc6c6417983d205e4033884911ae0abc48941e982f20acc0c3c32f1afd05e61598179030e215c43788ed03d2276c85a89d7056222cc44d42b183ca13e48689063065e07141b8811f12ae1d0c8fd82c504de24fa0f4c18702f2215c43788ed18c20aca0c3c1790566061c41a82bd117207a4630892083d3061c0bc8835057a22e415981e9116621b20f4c1e9120e0dc483141e998ba42d448e418782f20acc15b82b110560d9c412837b06b60dc41be883f10b20cbc378815f0d0a0ec442a81e9171a13e4305811f030d0dee0bc82b7056220ac83182b286cf22cc1594179856643642ab81790566025c228836706f62b6a2abc2b30aae1eb42df85a90cb6183447584f91ed2234c1b888ab11891836158860c8cb7247427c8f6911a60dc448091fb120d18364eb84f91ed2234c1b8893f23f6255a2d4c5a9124116fe02385570566493c0bc809701f21c3c85687ad0c1a22e4469862b0f9e16fc1c9460d808e155c08f82b3249e05e404b80f90e1e42b40f187ad0b52234c31587cf0c62139c2df83931192478446245bf808e19cc585887a8b53276c15888ee8aaf4364159417982f20acc86c915b06cd1146054836788a2218a0bcc2b30aae3da40bc82b306e20d9c48d89c7056243644734367856607f445890d12492234c33c831704520e4c1b345578f5a0aca278c5f521ed139602391ba8917011c79444639fd6320a22cc181087221221c9c231012e234215cc2171e1d09760868a8083e7011c26340498bea196c55b4029872635ac15c8d5f1fce0e4c6b582b91abe33840148b1b18f100a668f81f31ada00a442f8d3880531d5c39681f31ada00a46b28d1f1e6a))) (q (q (ReplayFast.packedGroup 6 0xb4e033818305a62954138473b8b8236348fc47278e4e1cbe92484328e570b048d4902a8e4f2dfc1bf807b01a236f47158cc311fa3a2c2b591c11d1a0f7c159471189be1054528470d948a0a42381c70b0c4d1bd60c182948de3055465746ed823e228a375c5eb22f91b9644489fc858f0b1c69a46e1887600d401c80f08d930bfc3234047808e2a2a362c04715211ac60238b708223011c08846a9808e2192353c0471fb510ee023843a8d47011c42845b1808e16c2341c0471e61199e02388b68a7b011c29e420d808e0832295c0470a550e2e023838a8cb7011c861462f808e250a1a6c04706990d0602383408c1b011c5384307808e0c1a305c0470d6111ae023846a8bff011c5ed45bf808e420a2d7c047140d16a602388fa8b43011c7e64557808e331a052c047014914760238e828a17011c4a344e9808e3792263c0470ed9129e02388da8337011c0cd4489808e2f6223ec04708f90d1e023834688b7011c6664459808e211a228c0471a1d067e023819e889f011c48a4449808e1cba21cc0470e1910be02389f287f7011c61043e5808e11220cac04703290f4e02391048323011c0c843cb808e3b021d7c047089d0e7e0238eb48723011c8dc437d808e3d1a1bdc04721790dbe023926486cf011c5684365808e12221b0c04716310d7e023926a86b3011c8294353808e3ee21a7c0471ef50cf60238eec8677011c78f4339808e3a8a19bc0471f090cce02384a68653011c51c431b808e29a2000c04700010c660238a0c85fb011c50042fb808e272a17ac04712b90b16023889e857f011c43442bd808e20ca15cc04710210ad6023874c8563011c39342a5808e1bb208bc047022d0a8e023862e84f3011c2d04271808e116a135c04707a5085602383ca83e3011c1af41e5808e0ad20efc04703bd035606a845f200105a6134804703ca15bc4f986750b6616ac3a488330c7a18fc85f8bc90c0627c40e181cd02d2098c59f92a3045e003c6ee8fc70ed907961428ef303ca19d40f88077251a18ec31f866724860c8438f8f5723ed07c6023856f050a07944f98bc90f664a320f3c047054228320f2c0470ade22c41c8891483c713a44f7892b13d613e44f441b185c60bc46a741ab9a3234f46a38b2918e906167da8ffc82f3011c18b800d03820cb439e89d50cfe1fb20b0c6db07c9057e1d7878a82bb294c04b413d808e2aba064c0c90562256a069c277051d032606482b103e205e409e831701a6057c0b080c102ba2d14287915d0a8607b41cf416182be04f418b80d301920ac40bc81ed21823d2428787410e760d7415e82bf107d057e09e831701a607c4158817924a2078c8ae81ed100e264a09ec0c903e205e40f381aa81a7011c06987830fd61e143ba877101920ac40f88179027a061437a815f03ca06ac0d880c103ee46c4054816102ba01a4035871122ba4a0427385050d061a9a0d8c2b11e2e0dac09181b105e90796023815f01a604f40f8817924de414c564415f808e0614069813d0f061fac06482b103e205e4874815f0bee1c149378ac90cba078c15a85d522ba0e8c33f86a91f92427c2738279050e0a2410a81db917a06ca0d8c0c902f20b1416382b906ea076a0afc17903e2032487481ab02ba057a0c2c0d3027a264a0aec0c12362425c571413d8f021ddc06482b102f2143c3a082cb0dfa3d94329813d12aa2b944e9413d827a12f44e1413d8f021ddc25e896b1eb6253a064c0c901a706c449840c98562256c0ae80c900ce0ac409e854302f203040f881ed063e0e7c3c2877502c2034c1c18827023e01dc138416d80ce180460890bf00f609920b0c2772046305436e8207042a0bec16283591d4a05b48158c0a82bb032415881f102f20d6c1518870827b03240f8830d02f1034e438806702f2226c43c887303da0c8c09e91d3058e1e143c087750eee0bec17e82070d920ce460a40c9856203241b280d30d3e0572069c04703ca0324158826b06320dec0d08329062e0d9408f813d030a1b4436e8161070625144ea82c71716034a0b0c6dd056205e434d90211f9625bc057852302c1079606482b104d60c641b281e50342150c7a48329062e07c40bc8f71057e1e0c3f581850cfe1b7464683671e2e0a9434c821712ed0c6615880c906ca0ca418b8f4910863dc43c2877104d620ec0d08543023e06141b7881710a61a6c41f42b9863620fa152c17904ee0a9436e818484d70324194832d03e108fe2ee85e10bee09dc8108eb9039e085c2af8a210c863bea0f3c0470b662b2438285f7106640b410b8264819305e40f881e324a219742d9870503ce032433e41e782ba22720f1c0471592178432e85f70e0a0ad413b8f0f042e3ae2064c04702f207c432e85f70e0a0ad406483df0e050326023817903e2494415883170342208432e85f70e0a0ad433f8ac90bba17842ea926f084e09ac41990530e06131c25b8bc301920cdc0e381d5154d061602381f102f2057c2fb87050cba0ad20afc2b11bbd0576023815f056207c40bc81e3047e06844ac827702ba3d242fb87051592197475c82b50bc20ae20aec17904ee0ac44ba831903ce019c8118c1513b6150c36e820723a6047c09e87850e721dd452d82fb00c60b141ac815d181602540c2423f83e205e411f830d8ca2192c3da423f82f207c492881b1056208fc18689450637) (ReplayFast.packedGroup 6 0x1e743ca919b0799022e00087270bfe05ac343853901160bbc05c817f1565000639385ff02d61a1c29c85370822134c56f80008117132c045860c84a702e41778aa502ff121c343816b0a461134343816b0bfe149428084cb133a267a0b5d2a105de05ac30885ff01721e0c1298abf0a522b0c7d3878f0e2605fc55282390e9a28143af8a7e82ff17fc393841102fd094e177816b0c2217fc34387270a4e149433d8989154a0fd4208899682d71a1c393817f086a10dc0b5417f8c220bbc05c83b30a4e26dc3a1849e82d71a1c30885ff0e4e148c2208413082205ac259825313861c1c330846705e905ae0bf86870c62256c06482ef0a4a4a9c4e7816b05be2252129c52307ea26320bfc6110bfe1a1c39380b90a4e13f41ff85c5078a05fc62a87a7182e104412991a31fd226520bfc6870e4e17fc2e283c51fe218443c185230a4a05fc449889707ea22521ffc6110f0602e401585230a42316c62f83ff0fa63eca27ec6110bfe02e429185210a52316c1ff84fd0faa1e543c6452983ae14a233dc0b90ac61e0c015867b07711846177866d017117fe17780b90c2217fc336c48709062ae22ffc7830c2217fc944879b0f1e0bbc05c8a990d1629e22ffc61105de02e43c185230a4230ac55485ff02fe13f43ea879515322bb2308c6872542140c28084e705de02e43c1866d251203243cd878f174618442438a888c231e0c05c80c90d0e1c9c01586cd0d96149c3b789b71392184421a89c68cdb1a1c95085010bfe2622226c44d138517fe17780b9090e2aa2270c09716810b7e3c181bd0d9a05fc0be8c1705be1e1a1ffc2ef0f062b0c0bf8c5a85df1a1c29182ef0936263429283f513150bbe291898d15fe148c4c682ef00ee459480842ef8d0e0ffc17784af8e0e3fc403b43ff85de1c9c2918521092a0ffc2ff866d082212b425786db039a13844e9466d8e4e0bbc24a83ff0eda17fe2938523096610444dd83f59fd21b4c1fa44b3895a24bc25743ff8a4a262a1e2c5730d6a18842f342ef8e4e126c51583ff082610442ff8435078a0bbc35d85c523b90f1605c87270ec611e49508c1309a20b7c1388c4a85df1c9c1ff84130bfe14dc15e8a2b09360f1417784b28bff149429089ab0e4e0ffc2088a2b13390ffe51585ff133a0ffa2ffc76d0e4e134c56f85390a6e0006000833c89671e0c05c802b189e2e9c62f845d08f23e2c7d943ff8a4e14944cb43c58e4e3b241e2866d07fe28ac293852509663c544cb44b39456148c29285210822432c4d48aff13550ffe3938ec9078a148c29283ff21da12cc2ff89a887ff3b241e2866d07fd1db62938521137919b62918525093612543e744b38a4e148c2928f1513c10ffe1ff801120e90ffe31f8ec91bc219b40a583ff082212ca1ffc3a307fe1c1c1e545ff8822432a177d28d05de17fa36cc4950c7a439216fc783017200ac16f468b95fa1a2c57645298ade17145968675103e1aac15a45058b0e187c4c285c50db243d21fac6d101a90f5e5f9867c818f031c3f940b98a4a02e44c5416b8a0a05ac0fd81ac81731ed405c8a9f0f060f5c1fa8bfd02fe22121fac3d70f6a02e41fa844d13122a7c0928884889b148c59243f587ae1ed405c8a9f0a46149429089b107ea11d422f8bf925061f0c3e584be87eb148405c87b5153e1e0c447817d171e2f3a1ebc7b501722a7c29083d7131e148c282850d024626821ebc521131e1ed429181fb035a05ac4c640b9889a1ed429385230a4a14842bb80b90a52139c3b687c51362266c4d58a8502d60fd435081ad07ae345a3e2c0b914d607ec0d6816b0aee148c29289a9077e2b646248f548edb02e42738a6b0a461494546876d03f606b40b589a915b212ba3b6ca8d0172139c53585770a46149429083bf13624a6c4d545298f6a0fac55c857722261db205cc7830aee444c291852507d60efc1e18ad908ea004c29487c7140a2acc3e28a8f0c7e02e416d87cfa1da3c544d447c58a4e148c0838acb15061f1455287ab151a4a2455447c782fe1db60aa8a3a8a530fac2bb85270a4614942908887111e222c446876d07ae2a3426e444d8f6a2fd4556844d187a14a40aa8a34889b2ab43c184850f8e28d458d8c4115e61f3c3a8844c8f9f1f049418b3118711f1e0aa8aac8f6b3f940648b628f673f945f446378e9a08e458e875f144d15ae89b823914810fb62b5803107d9117631b810708b91e9e33d8b5e8f17170c1384783819229623bec48f182d1dde028804f12451d0604380850e811dce5028aa9000608e23b8c025005e28123b7d28b0f4e3e823b6d0c50da63fa23b1c5270a4a27044db841113391d6e29385210fae117c4ef47558f9a1fd23a6c5270a4a20f2345c07d0a4e148c3e8868a8e9311bc5e542df8cf60b7a3a1c5270a4614944dc89bb08be26da3a0cb3d07e62fba393c0c916e51a2e2918521250911362268b728cf73ccc89b450b8c920e4a264c02b05bf159c1dc42398a4e149493f404d8af6149c2928239009a081426483d48467149c29282331b15011659d868b05be035c2858dbf1b82372c022918e8a1748547508e950ad2286a16fccc5242a322a169c07b00ce21fc0c182630516028405480a716fe290c169837f14c6161c2b6873b1ffa142c1178b2d13fe005c16f907d0cf61c9c38387ed0a590b7e5bf837f1f9e0b7c0d082b315f1)) (q (ReplayFast.packedGroup 6 0x160208067008e186419c86ab06b211d42b987050ce20bec145828905fa157c30f8591000a1f8c82c9057227a071c4bc4005812e0cc41b282ab056600148c8915d1f360682002c8cd000a2392023c5dd13b1010630f861905fa17543828067058621fc14485e30bba0a2c81690630cba27641ac804104b633942c9404188ea08c41338a63042e0acc4f6915d03423e6c8748d5b1b4607bc2738178801345741d581a0800b0dac4f640038ade0af42af400180060024581867900120004002811d141d00260028047000200241788a1c8013000c00080470cf22902001c001000a0134243815514161b7c509400180060004579400380120014026848700020104620400180022c8c001400980060154000803300f601ba001c003008e28b4002804d090e2b9c0ab8bb508de002460d404d8006000402690f317d10136000817f17ea011c5918a26808f0554002c001000a011c8798a9e808f00140238001032e0132023c0050002212c023804d9fca2fd43ed8000808f011c00080390a4e14840d284a7223210ec7f28bf917ea2ff420c8477095e277a023c0030f6500160018001000a18f40238039092a3784026806d010a0afc04084a917a6068c7ee4085800200e424a810f174a006a040c001092a18f46f080390006149c043808520ea0afc2548b9516860cd4606406d83f63f72026c001092a043c036804d032e3aea036c001021e2c7c01c8003010234a400d875b00b2120c3be404d8002125431e8de1009a00e40368083031602b2036c001092a18f46f0803903be04cc76b404d821e00e47ee818b032e027c875814903bd011e002800300022ab4552804701da039408b804d00da11d4336893b1b26133c254834e80db148c292852113561cdc4d8404d8002039407680eb0a4e148c29280f9132e266405380a108be0a944ca84cf0cd9011e023804d0116000c5528aad0a4e148c29285211356266c4d8841700da0ce2045c5251316011c026867700062a9455680050a4e148c045899908be265433685390665022e023804d00062a945568523082e0ce44c6806d800a117c266866d1311013650281591529011e0018aa519ca0002002c00300020014552804d19ca001455984790a4a1484023404d800a2acc23c8aad0002149429080eb008f1dc402640058a4a1484023800507d9011e57985250a422bdc23c804714160094026c4bf0a4614943e487cd0f821e5422a85490775011e001800101d6402c57340418dbe2dca004c6df16d100160008479008d000e2928005001201340018041146e312c2d2825115ed010600480030ad61c4c3c7804d000201046208a3501be204c5568483021e2a0461e404181be0104045806d0012000c0268abf0ac602e206fc003009a002424381550f4e2902036c003009a1dc4004856b0e261e3c03685630cda0eea036c003001201b2045c003009a1dc4004856b0e261e3c23a83bb0ac601b655f81551481010603680008007002400280010a4e1494019808b0006312c55f8495021e037c1e780410266006a06fc0090002000c0458b03157e0014625804d0e261e3c54c848f09063152001c08b000a000c61c911b1559000e02691370e261e3c04580050002000c5598af71532011e2418b0d188d000e02691370e261e3c045800308ea125454c8a788007022c00180010066445c53c40038c7a013489b87130f1e022c54c848318622ae402391690006000442d8c5a8117013400484870f4e2c0c02684870f4e002454c878f02ae1c4c5e2874d1a462cba026c17f000a2fe4000804d144e055454f806d80724462026c17f17ea002460191370f3e1eac0008741000a2fe407591ff009a2a7c3bb89f6809b05fc0028bf90012300c89b80010f3e1eac3a0806d163a2b842b2802d009901b65fa800101d600cc0458053153e055c036825b175d002600480df0c7a054462281bd83ae06de0de8a55036d06f6501816a836f1aac138415181be18f40a881d714aa05ac2ac858314060f1435581e482d729542b7878b0abd054600480df02d6291c0a88ac302ae1d220b5c00901be05440aa8ac282a318f42b78001007212540878679183e2f2c58482ed17c9037e0048005189e001406f8a3704721e7c3d587a50e4230e4000828916ea2d2411e83f3164e141461240df83ae00142b7800105123ddc5a48af7164e08cc5ba400981be05fc0048bf50006308c000807b0d2a021c01983c90cde0e648669298808f000455480471571037e004817f17ea28d42b382cf047100262ca800881730004023848f0ee5022e087852f204d00260008095037a1b3429381b7037e1b1c290898f130e032421a84371322212406f86148007149c29285672516000c3cd83cf0f1e3aa2002c0050002002423a847708f602e40b5845d01163f9414c8bfc8013001400080090f861e743a6816b02fe2fd454f8b1d02aa289c01980eb02a105fe2bb8f0d000105ae3e1879d000a3f9489b86371805002629385230a4a115c22a80090a9a0f543aa87a08173000481b8a9e800b149c291852508f202e422b8455000a05fa05cc5270a4a1f0c38c879d0f2a0f341e78545145d022e0008b9b04ba30f2000c08b0002094c3c180b90056149c291852508f205ac22b845502ff00242a48eeb079d05ae05c800104a6022c23c87830056149c29287c30e32) (q (ReplayFast.packedGroup 6 0x390c4ec82f912ee43a42fb8705057a48b472189fb07460a7e84f8fc9053e085c19842af85f243a42fb922d0e0a390c2e382ae85f31c1472185f705eb0adc1ac922c85df2b3478a833323da38fc41888fe8087035c02142df836e193c4ff42dd819234da16acb9f1dd245aa0f4c67103d203e2168d1070161023e0e7808e859f19bc1e58002859700ac012803118c90b0e6e38462856b075c17c427b84f60ad42ae831713b10ad613d8317056a15644ec42b5a05a09ee0fc831722bd07e618b81f90b66130a135cfe703c710e414841918dfa151a0bfc37f1ff905a60b4847b090e33420b4cc7b08f231fa079c155194502660b680990bf20e8a04cc6dd0daa15bc0b685810dc625dc6c6855f0c7a05a40bf80f3013245ca0bfc07703ee1b820b4c0670186030413540f38b0201ec2b7816d032203948d8858100f6019c36e86d502fe15bc2af863d02da19e40c8874709ba36344bb81690c7e30dc0f180f31f4a14b40148e8105ca3a4a079c06700f61b7436a817f0b0236342b7855f02da19e40c889770c7e30dc131838301e6029c7708ac51bb906462af863d12ee1b5462186e71bb904b60b683a30bf204b20b6c1ff086e160436e86d500f6019c2b7867902fe30dc29f873b032205b4329850d12ee126c2fd868901ca1cac161416d8b0210dc0ff80670daa14fc0c886790ade1b740bf873b04f6039415a80a7002e0b2c0b68314859701ec03386790dba1b540bf8581086e07fc29f81910ade1cec13d80e50e5616c461b82c2856b019c33c807b0dba1b540bf85810ade1cec13d872b0b6202a461b86e3056a004c00c839f022e05bc28d830d05870acc15fc4331f5d09ee2c0807b00ce09ea15ac067205609ee4f3919883231b541f083dd2436005c24683331b2504b62c089771f6d026620983a2810b44f4028819080c3267431e8fd880af018403383a300ae017635190e7227d015e002805d159201841d182c30b66019c042826700ae4552042c05d000a43da030c05d000a13c202ec00500ba1c143138edd000a0174931880f00ce018489e8dcd00990186055870500ba0014877862700ce27ec05185f5101e10fc03a81fb1fe239ec3868193035202648da838b05a225f202ec67900c2186c2d380050e0a019c4bb805d0746103c03a83b1227a08d480b837d010a09ec4fa8faa80bb01842d685a70e0a25dc2ae861b00ba0ad4096405780ae439c89e42b5856a0f2c2e684151faa198c77a9242856b10944ee8a6c8557198c921429388a6121469d419f81923602038cc8318f61b7c639405d800a498c02e806700e243a421a91ea80e300143828067013a10fc87b80710cf20a4a02ec05d00c3169c30d844e80bb1c1402e9227000a189a02ec0670e0a017402c913d033e3fc40308ddc855319e4133406180be01540304071806601c2152c6db0cc218ba14cd06b0f6d0a4e2d685b304bb08d418c8f9084a7013c21240b58192256c4c98849131622144c68987016a0e8211ec023244108e6055803e8323013c0c840ffa3fa03fa119c0c901fd04668f68a16817b194405e40bf86be039c0778ea5089102f60df80bf017a18fc34888a105520b7400c904b051d02f637e80bf037e1b0c08c80bd037e03a42ef411989ce046405e81ff037e3e340568067062e18fc07a910b23e2194c19c86a11f6a0acc214815f19f1046605e81c3038a0d3c11c40bf817a07140e181bf0c7e1ad4355837f200e0d5c17f865b14aa04641c981ff04a603a412e40bd837e019c31f823d017a1aec35a86ab06fe08cc24486c506060bfc7be855703ca180c1c980bf03be04642a0825301c6097613386531eb1094e0b880f482330d3c2ef40bf85fe0dfc0e78115089202fc81d8c0a80c301841d140bf9a26025a05ec1bf0c7e02f42248abb06020d240ef40bd837e02fc05e823901ca029c815828f0232194c1e98ff315e2377211ec2a90182385a11cc1bf0bbd08ce35080c3069908ae181830b04c506fe31f86bf0d6e1af435786530ca208ac3db897d1f6a08cc11c8f15052206fc7fa8ddc8473046475b86c10b1211c2119c63f067e131400c829284570ddc88341d18b361b920dfc3770c7e02b48f2417f8ade0ad42da417996f208aa0a8d2151b6505261c981d88267099413480531c0904767148db305d63522000c0010fd103e635b86af03c903de90a8d1881bf0ce413440b9817238bc6d240b9806200b469d40b1874a1cfc5d48d18815b03241c082cb0a2202b414787d922f619143478338815b0b2c1c085110ce2194c28480ad163e143c14a80ab14f63772056c2cb0162179428780ad0dfe10fa056c5e50a1e111c34f850f03a20b2c16a84d8813f1a0c854408b94ee1eda042ca7706f9020607b80c307f101361c988d680132b1c4da888f09f6268a002c1d7001200145de4009800a15cc3828679009a0a241458fe3245a1efc60085f30c7a1fc490d8081030217cc00482b307a2471c2034081865e0cb400482b307a22544203404d8e0a19c417d85730c9625f41a94041801a12dc0e0400590fe019c023861906721aac1ac84750ae61c1433882fb05160a2417e855f0082187c0028393103a269c026833100da3d5c05180ab081e129c0468ed507b6106400d819f1e7101b615989ec809b187c0028393008e15cc382867105f60a2c17e855f00823e4c1d186690599) (ReplayFast.packedGroup 6 0xa440d383750192454c4bf819f186a369467f87231ca501ce1b2801d06fa030c039805504bd01ce00e835506ca0df403990d90186097c5f9838b162242e4353911109623de41f18559162242e435384992222019c577849b030610040978294871700741aa836506fa01ec76e8fad093612542528b8722f60d941aa801d06fa01ec24a80c304be3f2470d8a6086fb0df4826825e870317e4846436586aa0d9474386ce86fb032c037436b8b56113a1b2c355003a030c1abc07703ee10ea1aac0fd004e00748944353892e4a3a19bd29d07f10c0663180fd208e009e6718ced004e348216fd12b13d900265db800884c30c0486b41fd8c9a1a8413841f18e16072429d41d58bee17d48224111992e3d0c66a40f183e21b5c76680f081830b7c4c78f6906e24364088915b01820cac31884e704c1030619b859503aa0cac38481fd1ed20dc406090d9012e03241c990091d9e0d360d582eb1fbd0cde0ea832b0e1207f47b4837101820324163c6791ab1098646188ab10c104468ad82df0f5a07f41958f690e120dc4060894d136a224449b81d5023e032416340c1822203042d041d5a1b23da4195915b03fa019c1308499115a187446b81d501823fcc19b834f0c620e4c2aa860b20690b7e19587ad132622cc4428f6906e2252427c91fb12610b6e1758c74857305546a442b59dfe174423e426b9fe60fe212fc41f21c2108a129c0c902c5091e01491f705e20b946db41e780aa094a0b1c1631a82079c378423b802e0ce476d915483cf44ac0e7c16317ae19e40b18bd71b56392c67c81cf1a460e4c7a141cf82c6392c67c81cf1b56335c7a141cf82c619e45eb41639fca058c0f381cf1b563d0c72541e78462025c66b41cf9b56079c725848308f2399473181cf03ce392c23c8e630906240c73241e788ea48ea0b1c1e71cc6058c23c84771c9644ec73241638cf236ac8a08e4b02c6091c7a141639c6215bc0f38e631b5600d417182ed1c4a3904086863f1d9213147fc82f71e2a058c3dd8df30476084472a41e79b5619e471882e305da389472084950c7a06fc94641e383ae04da0e7ca2b1cba39a42db8b1f09822c543c7879b07e201f42478d00839b1d846358622836f31f4633416f8fce3e2c54c416b824622220b2c07710360b720a1cecd01c60f9209bc137036d046e08d8143002e496c118912d02c9046e00c856f002e496c2c3822f00260f1c33a866f0c9a079c248897703c60bec1e58fb5039e174c08d9087220d059616e8a0f02aa3d0c6624143802e161c1178013028615bc23a8587078e079c6aa82910c7a05aa0a1c0170ade11d42c3822f002600640a18fb511820cd46aa867504e2235434984508287050c00c80130812070c0b284c68287005c92d8587045e15bc060816f028635520b7c63d1785050e23a80131181044e2b782990b69035e31e893b091a11cc2af85c91671016e595900c8033035c12f805b1e0a07540e281cd0b0e006418483e51e9e0b6c16b85bf029a190c13b8fc90ef500662b780d7038a3c142c390d102de478c08982b503aa07140e6801300320f1c41387bc82273c1406b81130286161c0e281d504be05bc8f185b30cea43440788231008a17540b582b30c7a0af4325864d04d6079c6aa860123b6457446f416f81ae07142c390d104623c140e681090e4a09ac15c814b16ce0acc0a2cda11c5a09d4719414380b6161c88f8df71e2a0cd2089cf0505be04240098587038a07540e680190f7a050c0a281130ade035c02d8bc30aba0d540f381e30c963f2475e8f6b1aaa05bc4a542df81ae0714868805b1e0a3c0479f91e3056b0acc135c56f00b607541098bc3029a0cd431e899c81af09ac15a80d70b0e016c11681430296405c78281c505ba368449d82df1b8a1b542fb8f6708f642c216fc587089d035e135858700b608b418481431e0a07540e28097056a0b748f182eb1972092406b8f0107f9035e04b8cb901e2342406b812310590ad62c3805b045a050c80b901b0532079c4c2829084d7016c80b81d503c715bc0f3864d1fdd00be0188f08805b00bc0168c56838f14041fa412d825a186c16f8571078600447f3827105322fdc15a412d8cf2078c1d886790ae2444c09683870e3e071a096c571077e16ac4bb855d025a0b7c135412d8ae204b468e41c78cf215c41df81e30e0e43a423a83c30026004483387a30aaa0e1c32983eb15b2491c53e8f57038607140e3866b084a3b1c1908401025e1ba20f1c6790ae20f0c0088447074602640f187a30aaa0e1c82e81b508020efc88990c51705078e223809905be3f9c2d581e28693310c25842df8ae20efc30f82de866b45140f38a6286670324733431583ca0d0c1624303931a22142798992860346ac17cc1431b9d03ce0798d34856f403413142af8192329214fc5b312f50a662fb8705047e075c2d3925300ae0abc4bb8299053d0abe11f85ad03ae1c142fb829f01161edc31d8656853f08fc2d385b30bee10e47ae423f8e0a17dc72182f50e0a390c023823f0e0a0d84721423f8bee48b43828e430ab2197c47889d905f20abc14f83a30a7230fc11f82770662088475c42af8bee48b41578067056e1f8c92f9099065e146484f84d110110be63828e4303021c1472180670ab227642fb922d053e0e8c21e81c7104e332c198429f8ab60a7a157c2af0e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x53e0e78e5102fa39bc19980670906053c17e864d02c64a3c600842a829f073c728833306523414015817d1cde120c338867705f60a6435e83371c4e15cc4be833906921a74260827916f61b641de814f1cd50d262b9833312fa0ce434d86bd02fa39bc1ba8302866f073c0be83330ae618fc4be83371c8a439419c834323d10cde31f817d039e41448b38d5b06561902199c1cf030505f60e7818302fa058c0e482ad89da2d920bec1cf0d76060c0eb83291a0a19dc33882990c320d640f284750936351c13c8e4502fa2214555864084f339446d88f431ab20e4c1a18ed084af08c47a1424f9d0e42a43418388835f019c08f82ac834b019c4ff8a030aea45841e1891f1fa5068e342839c807f00fc4d241979bd6006a0b9c27902e61d120c5c6ad0a2d04c665082570496325a01cc0a90072015c0d290e7088d00e60d181a50316065c01c8a75026206bc199867901520d241988353049e0cdc0ef43498346065c0d28131035e062c1a482a31e010d26098867906910d4e38280050c4a193432a897c86933754133433781463b52199c1a3103104c601c91170262378c53a8ddc8653001402b8628849f340c694824f02250c9e14781a305210c762138336862b1a645bb416f88f205ba08cc48d0231091603d84468103109c04040498b6601220b0c6d102c100960128244854f197c358423d8da20a9a0a1c0c1249103f60a18096804f03f4013408589ae0212018c03104790c2e37c832683ab019c0ea42cf819231b2165c5bb03c90afe191841c854f1b7429e42a5862e0c72141c7650fb9097e8cf87b881b7036c6e1423f96b60c2c18a41fd935e00f42fe41cd8e1e030461b41b7888e058a0b3c11f05b9035606a812d1f6e0d4c06a867501aa3edc8a08b1b025a15c456c864d036e057c0fe86a102ce173416792690b0a4a7476141678d42059c0e640d58aee3f9456c90f3224e444c1e18497002208fc06a870904bd03563298fad04be1b4c06a82690985035616e8a092546035453290fd02aa332212fc67d0cc2282211fc57722263f9406483e9185a0afa0e7c0c90aea073c096825f1ea20f0c0098707047e3b741f48c2d16b609ee21991e2847f060412f8575077e43a44428707078600447a881cf1e1a04b482380c908b6019c21a85e30bba08fc8bf81b507d62b64201809f070640c405a425f839e411c2ba8f0d0786003c56c825f0da61b5435a862114064584223908b06920f8a12fcad9039e15d41e1800f07460efc096904704be0a0c223823f10162674504425f839e15d47868f5107d604b41df83c3001e0a94223825f084e032411f81811092256c4c7891318da235c059827b106e1bea152c3a30507019c0618653075e0a9420d425f819202b435e8dd0841f032420181b31109073e0e7870503ae2f9c31682fb0be640e20e7d015072a034406481630aea470c32684910ab217042e281cd0859072e3ae85dd065e2762043c0a1012e012c18b803300d2006c07480e30582012c18b872e8097025c02580870d2a038c07481430636072a0a1c0e90285072e0258695012e072c12d80eb1eda01ec0e781631ab237a410782eb1c520f648798e1e841f35241ec90f31a75073e02580870d2a025c0e5825b1c0e030415941cb81d203ac03480e300f6021c11880330036050c529811723c643cc16e83e71e761d4c38b8d55041a072c59b8e9e809744fc04b803300d203ac10791a7143e073c02583c0839f025c03d81cf0462032490a8e50841f073c03d80eb0e3a0ccc064890f130d08361068f42839f44fc87980970462073c064820f242a38b2107c067012e08c41d392151ca5073e075806721e6400c06481ce841b121c16e41e98c3609c20bccca91e863222089c4451d86058a04fc4ad1e2a202c198403d813e00e40088113052a0a441e9803d03d2108201ec09f0cf2032401e803902260a5460480351be205e409484951326221418184f921da263c318838282f300e40898295181201dc8738c708227027c33c803d007200440c189b320a208fc0898c0909fe126c3f9837900ed044e5148035019200f42ea8679030237c44c9895b109a13bc4c4867f06c217cc19c409f806a027c13482630b0e00e41068291052a004408985cb217e147c1b641138072083401a809f04d2098c18c8290813f00d404f82730e3e161c0078113202d027e0078013007200f4064820d02f22cec3c9809f098505e614886d50dba43fc59d87931f860a840bc420d83c600d40b8c27304d2235a097d1511b49042e25e896481e302b48de409f8e12244435c87b70686116202dc65f0b4e0a9a00ac355003a00543d7801f859629bc647801f19d9005600a8e87002a0d5400e805b02561a0c037405b80b60a5200ac05b002a01cc1aa807b018603bc04b806904623b747f2801d06ae0c6c4c1812e80b7016c743801d00b600541aa904d1a5246fc20d85f5084a17144ec405b80e600541aa801d00ce0eb406180ef012e01a41bf831b065202b402d841a802b01cc1aa801d002a04ac4d7810b02120d7c854401586aa0ea40788015041e0a34033809e802b11bc691837f0b8e42a400a8055012e0a0c10785e10e0a17d432e8a4e81e301cc1aa846f1a4605c400e8291052a03c4341819900de030c1ab820d0cd216a2078c097025612644d78e87018603bc078412f852a) (ReplayFast.packedGroup 6 0x2b418b85d504160784196829905ea45141b08669001a1cf40e0404185160102002c333002a17d401f85b3000a372421282f51e3211fa002c0050665023e06580170bea079c17d84248083017c00a80ad06660d64199805f0c4217d4020803f04b626cc2ee85b32496023c3548a08811f0ccc2fa801506ea177405681f280830ccc2fa8059050e3f2402f8621007e4a44183801506ea26cc2ee80ad00820f0c0498dcd08ca3e72020c3330bea01641438fc900be188401f9291060e0054047835b13f616cc92580ad062e175411c83eb14d6484403381ef0cfe0102049c3071a52006c04983f70691023e7e483750bea02b4033803d2152069c0c6819925220c1c0478127117a34a4049838507ee3e74435408f915e445c21d87111f3a373202fc1830665016602c8333002a27ec056803f0b66197414c82b3020a0d6417e8361043a28c202cc333002a27ec02f8059026a1c1404784f7056602741cc84ec811f0054056833300ce0d6420783db06c1009600a8333007e16cc4fd87050cba28c415e84ed0566027200ac3331366019c0478f5123de00f401280c7040626bc095821503aa2d941d180cd016a373400a80cf8af2076a05ac08f0666019c01e80c7004a080c10a812b03aa2d941d180cd083200fc196865d0e0a01dc4d985b3149e071a012c08f007a00fc19985b300ce492c012925f0402033a012c03f066626cc2ee808f007a16cc925870b00ce3d442f1909b0b7a04ac084810f0dce0684012828707063be405a409fa4de1c141968e04811f023c199803f013e023c082c33302c607c4156409f839649bc159408f834a11d40e4822106c215e4047803f065e0ccc00286050462318c159814f22a204146d2408f8666019c01f832f065a197411081c90c3218842ee85e30b663bdc48c8b9d1016003c0088013013e0534112924b011e080c0ef871121fa0acc4634225866600fc77b80670b66088419781c90bc62e74008880b12320e8c8bf843d0386137c1598303118d088619986210c32411c15e902d0af200fc0e48005065e0c040edc2b3007e0ccc2d986050462053c5bd859d0fee1d643f28bc71b49071e01f83330b66019c1b08619134e0cbc00285dd0bc6259c0f981c70746080c33484e90519071e199803f0b66492c0e3825e83930a6419941a58666069430c803f0b660bd20d2c989066600fc80a85e324de48bc1978ee30566058c2cd81c909d904a61439188818f0cbc01f405b8afa2f1a01fc03f0e0e016c22d8ead00b700fc02d80c70c61033e4d782150932033a063c1a50c32178c158805b007e080482b83710bba0bd428081f280b7075c063803f0e1604a44d985dd050e0c3c30c848b00b63e4419881db159a1b6c18786192496178c38583831ea602d202dc0c7050e3ae44d981d7061e186401f870b0bba122c92585e306620bd40ed83610706016c1a18a5e818f075c110803f1366178c18781db1a4608947ab80251ea2031a112c30f0442076c69185e303420a64159919084430c3c1c985e30252076c7ab803f00ea00947f280c683b700fc21a8129081e143c1ac41a583e200fa063cf13005100fe01f8129088e0694129409d8c32058a01fc3370c4204a404e85dd136600fc43f83c30026031c19888bf058a076c14c8e3f0599076e09489b3007e0cdc04e86210bba031c19888bf0cfe07bc1df85e30cf20c5c2ea8393060a48440068d910381031e01f80c706560a6476c40c78cf2013201fc12900ea0cdc31083a3013a17744d9867911ae0e4c24586db03020cc400281db06ae00fc7a98693068e08842c880c6807f00140948337074619e41c982ff013a17742f185190a260a64246849b03e62fc401f8375050610920edc129066e060433c88d707260cc404e89b30c42177424586db0bc6139c1af90fd000a0bfc31085dd0bc60bd417e897703e608dc112837506a209f40ed435f82520cdc0c0800507460054198809d136618842ee867911ae0e4c245807509b6181434985790442120c1598105029d0d5e4028d7486930af434e434782520cdc4d9809d0bba188424584cd09a219e42f18d710a0e0bd219bc679061d06960af81291d86109c0c1c5f516c904a6033818306920e9c0948443202a019c1d1838120ba0d1c8b04129866e019c0c19015069203041bf831707be1e8c5f88653034a109c09483930fc10d4e62192a2869307fc923833780ce24640c140038cea000a012d24b00ce18140648ca71c8a38ec0128b0f1bda1e4493387171c7a20dc479409185fa40b2044c08901221092187cbbd066e48b4414830e866f18a42f1922d0bee0cdc187c6290bc217747cb8f2f012e08d446b86290bc60e4c1878337840e18a418b806706562d942f4895b1226212432089f8861f1c1445a42c58da21a9458b82c485f74a4411c907e856f0494430429388a60a4c72742458b6601720d6c433056638aa09bc7bb056d03fe2d9813680bb06b407f807b00b903fe09b807b0ebe3c841228291052a427c1a28271026e01ec03a82950ebe2c6c122909f052206b423783b104623c8437185cb219e093c18780c9086603fa122c0c9088210b40b141ad80f63b0c064824502c504a60fb80a9214e025c60591b1035a04a487542ef85de0cc213cc0a9009501262d98bf1009105f63398430829f0ccc0eb83371c4e053c72282e71b61)) (q (ReplayFast.packedGroup 6 0x49cc05d828f18220c4a065c3210dc643242c582a4818f144432980770132050c000806900ce031c3318661064200340b281d90576301a063c5110ca601dc37e80a5000203e40f2828f0d1a1a3c348818b018e2eb418c867c818f2f241074099818e1bf4329867d01320daa063c0690cde09a205dc14705f102d609186ec814b02d407f80a4816b029404c817f0286019c2b68387130a2ad403480050baa109c1308b410ef10296002806902e101fe4f288d680db07dc0009064804b43cc56c806918864a8c0008a08800704c466d4001800201b400181cd086e01a421380670566244c4c3895b132202ec0f6802511ae02d4261830b0b2a16643c287890f022f0406a87390efe1dac4c5900f053a4154104813f040e0e3c03f8b471c2609040ad817b03e9009621381cd0006000403682b3122610dc4c385ef12b607b4033899100d2034411880d506463fdc7168cfb08da3292000c427086e07340368001004a0acc118831700ce262c489898712b626440f689250bda02ec30987850f123fdc2b087750efe0cb4205840d126216dc2bd814105921542012c06900da000c0ff843700ce1c1c3389247014a0794012848d24362672012d1950722292401284e4814b019c38381ff248e19c43568353091a133441784e4800307fc92380010e0e0734698848d05dd000621b81ff0e0e491c052806700da031c2738317039a109c1598543016a235c489898712b626444c589930b320e342f680bb124a165c3c487810efe1dac205829b03461d3c34086590001031e40a8aa108d50296052862b21d23a6c03681cd086e03244428913130e256c4c58993131a02ec1d040a5931219e405240b58566019c05a88d6814b449c1218069039a01b40ff9247084e019c052895302d2094412480b59226256c4c885ed22f9029662880770a1e063c45880a50c823272036c00303fe01a44f3401b949a2eb2001c0c9000619e400d400380ce26440548885039a000c4ad4059857232da001c6f900063a6c04a862b06060622001c069000604f44c481210355000e21b800324ce013200dc003039a10dc213801b0baa02a4064805913ca019c47188cd10c223642f584c31969016600d800303fe019c30592468037000c0e684c3000602a400d85950fb60b744f28f128037000c0e680c90036130c71b401b8192000c034812d0036016403480030036019c0e683210f62098202cc1cd086e01a4213806701a238e4716856700b2261c4ad86eb132101666528c331c59000e03480030cf2099c21b800300d203940e680a903fe00fc93390f30cf21c1c196853f1576016414286bf12ce3be428d882705660d340794059800a08c4033828f18220ce435681a10052048c03688271311000e034826901960b4c2c3843702da01a405480e503fe073406680cf0006380c02c80c70169000e2c38002819f02a41c186bf0e01033607281ff01960b4c2c3843702da029c05090230f7a05d47b983150005032e034826280b301646c640c78b1a1caa05fc03d1755028e14b880a810f02a4043406b99e233cc3048ce880d301a405180e701de2aec04b806b01ce03bc21d912b046203244c48933024603da051c09701ce03bc03480bf00f60cb416083e91d9a199c0a58ddc80d3025c86c912b046203ac07380ef00f611d432a8069248e1c1c24d8827014625dc0da85790cfa0cb41aa8abb0566339c6a640a3812e039c03490d9104e43a405f80a300f60f4c13f83e9070602d629681ac80d3193432a80bf00f602d476e80c71faa25dc04b806900d6019c8458281032e44ca063c0c700f602d404b90d914c2025c10d8432818f02d423a912b012e08c411940b5817e44ac04b80eb01de01ec0338d230b520cb41e981770dea02d41ba80c709d102d607580a32256019c04b80bf1a461bd405a86770ce243642ed837b07020e8a063c669074502fe0dd80b580ce028c2b9837f000a025c034807b016a02fc0c28a03045e298205fc0a300ce27fa05ac067014615cc5968097000a0dfc03580eb0cc62b04188863f017d028e32580a30d56001437e82a723e902ae2cd8988814703bc07380eb012e01ac03480ad0636194c328864b078202b45e185df05220ddc35786bf22a6138c06481d1022e364a04fcd2b1b95027617882e31aa1026e00282688127001414a409180723cfa047c6791de5022e0eb81e90c760a442e79268811316ac217897680bf055416e40598d1a09c2020cd191e8634ea01fc03d0429001e003809a805b00b4690402595423f6200dc56f0b0a16d430d825c802b198c7e240118c3e186c37f85b301160a641b7897b1f8a08d2006c077114a0b72002c00506660054056803f0b66003414c805900223e5c1cc809f00490046033840f06b10036002833313660054056803f0b66019c3828059067a18ec7cb840f0cad00161998005002a00e402c8041007e16cc2fa828d001a022445e82f4801b0ccc01f8067000a00f402c806f2522017c2c88090800b01041998015007e017c0028411001a21fc14480ab01462c8c7e4808f00364a4470d8591201a11a4816400d808200540d983eb066600544fd803f00be17d40068621008200144d985dd00b214ac00e80110472096c84f87f3019e0582006c33300be18842fa8041000a26cc2ee80590a5619fc00a81b309ce00fc2d9924b13f6) (ReplayFast.packedGroup 6 0x4377406180023d8202ec0011d0d015600091ee80a7000492c405180024a52027c001227900de0008838804b0004790401b80024532006c00121b90026424800180ce264400d802502be000400480f5018600240008c0f001a03044ad898f0dee0254012853303122212006d249003600940338991001a0254054888512b61be44c78533031100d66ae809d013d0076004913e801f002403a8245001e1954326803512fa007201ac0c9001e013c01a800900ea00dc002825b0672013c019800900ea476487b847504623c841488f1d068a0b7a01bc00900ea42d474383e91d8e09ea00ec00f00120e04220400f809e00d400e800900ea08c40078a191dba096c064803702d634646a391791a5900de371870724060184441400f801e011c381400f8192002403a8f211d0e1c1c027800f00a2014c923805d006e00d400e823100aa106412c867d03ca096c11e89891ff648fc8bc848080ab002403a90b5084e015202ec41516ae0b2c3db8339056a3bd4099405581160024031842513ba02bc4ad884912261be42f687311ffe081c18b826480a7013c01b80350a72032404c405180121102027c00900ea1c1c790806f00aa013c05985390546014c002867100a20ce487b84d507f63062028c009016614e402886550c9a0e044be896280a300247438053000a01bc05985390546014402780c72256015446a893b00ba06540c9829480bb002403a8231019205ac68c8d3b04ea350a029c00900de014c05e805d14c102ce38380091fe23c848ff800900ea0914383853f03863fc4895800900de014402a88d500a601d41188e8704ca19c4095802701920a4c055863d127611cc32a851d01ae35342bc8af5025d02860048b32811701cc4c84015802a2892043c0c9194d02061758028800f008c06c800711e901963828047232e3eb472182aa80230044040832b07610046008831700e602044fd8909120a0dc41928c908023004404389fb004a21040f5896500e623340648065015a25a437984bb12c2022c07087330fbe14d425e854f211e257a045c025108202cc14c890a810f020419580730192009403a86b9194a07f40b388228103256c008c011131e020418b807304a610d404580a10116094c21a8397004a03344108081062e01cc0648663019e0e6c3c4873524b2032404340cf82e621c2066c073002203344708025109e01940408317019202b44da904301660a6448b40cd80e6020418b8253086a143c04580a18192009492c89871d66264a045c0251091021e75f89868103198c12980570e0a022c33e40118102004412940818102198c043831703f2465a043c993019218cc275898d0192264c31984f50a6226248478a08810314c41cb82ce8023011c008929e80e716cc02380670e0a01cc21f407b80ee05ac0144073808e1c142d99297008e43dc93185f112ee35fc18b8605008e43dc2f485b3065201cc0c387050462019c064912700f6068403b816b137e351c69d8bff109227e44ad407b8192480c87384e71326256c3209223131901ce0238ac9122500fe76181b6801b0034004c025019201ec00480a9012e03a407190f3046201cc18b800504b609e4066803f017101ce00480a101fa03240438da11b3e05741728d1880130004012826b012e08c48eb807b000244ac04090b901862f54039802512b6033c18f8edd1f5a24c418e8a670cc6435c79e900d1c363eec004819e819f475c0648001225642e42028073004a03447168cfb00560edc5048e3518e212349514073a2560094000826b00020324002809704b601ec1c9802500e6033490a8e5122f237ba040c0c90002058c0fb8399010103366d88d871b6636943038bfe814b011c05240cb81923912055c49f0155031e24d819a817b0a7c023915e817725f427b40a5884e0294761924d202902962ba8ef723f243c4052803700263b0c43f8005051a05c46bd82630e0e08fa05ac27311ad029e00b8deb07c50296002927d014a091c0538001208e40ba053c00524fa011c05282470d7a24640538fad016a111c61690e7248e070c09440b58e524a3c76140a7a282011c00280a501fe091c35e8d7a808f001402340a585c20b7417982e91b69023633c871e80db04e409d871a80d30a7c02e40258002094a00dc0011fe5003607a8001801a19bc00686e30db601a406f800d000219c44f28b4a801b01a400d806d084e00040a1800d059d006e00d828502860034054838301ca03b40008069004a14644f18175069e02ec55d402580360a140a1800d01520e0c00080bd21fa02d40468143004a0cc4118819e811b0034054814300360e0c14280bd01ca03b401f80a1014e009476a8341069e0234574821f043238fc1b382b3014902f603481751df20d3c05d88f6816b02a407280ed007e01a40648c06803702a400681430342039405480ed007e01a401480c916d50036056865300ee006c00686bf01490036056865300ee003400d80bd062e050c0008427018e139c05a80290a2a1ea443840b5816a18cc40d40c7815a194c03b801b014b009404cc2931311006e0a182b30c9619440068143061a06147da801b0661003604c814300021444440842700ce1944329864b00ee031c37185e91f6a029416e800d02ca06bc0c88ff6814b192c32880c71f6a02640a180a500d2019c19080cb037e))) (q (q (ReplayFast.packedGroup 6 0x19e406a403b82b2017a006c1fb001900a617880288047183c01140079f92001a008c011132100be00880b6803f00442aa400d80220032005c0110b690026025803b00ee010424a849d08ea19e4002800b1a46007c064800302c6002442e802f04ae036a00fc49d0016348c00f8041020619e40028d8f092a126c23a80c90006011c118885c808f2efc6a68e0d009236b46d28d9f1f66041c3c788f90f8236a4023911c80933d0c10287510f82393470f8723223a3924023c4a11535002e33c849d08ea00ec04a801f00160324021c3931e86353430b8dee801700441c9826711c600140358047008604446ec8de700163662021c6091bae365c0218c94808f007c1c98d4d1b0e016c6d240418076025433c8005093a11d400f80c9000601047d0878f0f321c4c3ac80471b4e32ac3fc8e58808f127433c849508ea01440238d4d1cd601246d84051893a125423a8679191232c40bc804982de0e4c0819008808f2ca45cf8dac808339446d28ca91652391a01dc0c9007200142cf90e7000100be00890031b6100ae04e80238c0e000a00ace9905fe00ba000c0110001001e00880748007000c0238e52800736cc0018cb7002a025c88d823104ea39b2001c0411a0e00ac6d981530046018c0018e7100761fe4594861722a21d443ab8e5b1bf2152c3cd872d000e058c5468e6124ce01f41f740479fca005201dc02b00c6000c01d40418056018c001803b002a012c06a402b8cf238e40158db3049a00ea015d141002b01646a4802b023a348c6fc8097046200540508e5b00ba2cc47638e6d05ee084200acd491ca6121c00a402b9c720bc46d94015812e08c47a18db280230144015895b019200440398053002a011c3028cb7195a31a464485b700fa288c2b485d90c720afc03687fe80570324008801500e6011c3028053196e32b463485b7008232a401587fa80830324023807300a632dc0088cad002a31a44fd88850c0a3224136811f1fca2c82008c05500ae01cc14c804100923f14213801080830144020823480ab010402b805100e6492c02a8c87236e0b3202ac0550083015c2fa80650e0a0102032c0570bea0054023817d0532480202bceff002a011c148405580e6019200ac01500a301cc04b4015802a19e4194401580ae08d43828073044601942d680150c7e02ea027c0f100a2013c3288653077e0324149405180a21afc32980ad00f50146027805501060da404285030972014437186bf0c9602b4438896d023212c452e8d26810b020c1b480550216013a041c0ad11090156325865100a21b8c35f804f0ca602b40478d95065e015404188670c96194402886bf011e1f8c7da86e30ca6365419789270725020e35f8f9280ab1afc7c9836300a21afc04787e30c9619447da86e30ca636541978927009e015434b80850726020a042ca1725260dca041c4bd1195015602886bf011e1f8c32586511f6a1b8c3298d95065e249c0a440518d7e1ab419c927b0ca21ab437e81e50cc21afc02780ad00aa0d741b48051097221d202ac6ad0dfa079433086bf009e19440568051097221f2028c7b703ca1fb413f81b4809f194c4c4404b80720152020c0470c4d008643b9190802711e44e8400f830206e402385730bce170c4ff81bd00421c1c87891f9008200147938133008e00842b991f921e2464c7938707075e179c2e189ff037a43a45968a030082004c002822901920e4c7ab800f0386071409483131c55003e3838047000a14fc918800d093612ac189800f1f5d01060238005004227fc0de83e88027012c7638013022a005c025804703c60104017822d044e22a4501404180ba026a009c0131dee0084002805d00963d3c02080c90e3e0512020c0410096001413183208097001401081e307d1010600283b0807f33a46d88da508c2369a01bc60122a90086023802080632fb405f402f85ae0b6400b9180805b00bc018802c80430324000401b819219e4194801b0352439c000401d810a00da00dd0f301920154002801b023a00841968679003a008400d803f04ce03241188055009e08bc8aa85530ab615e42c780f90cae11d44998af51ab1006e010801d0cf2099c064801b009e0104025803f852e0a147e4802104ce01440648055017208c400289330106366c07d8da9018a3be401f869f12cd020e02a802104620324133805100f348544994051803618d2025cec51da1010600d8005062e36cc025863504cd00fe05c803b126648542dc8bb28077054472940218192025c02a801b007600fc33c802100a200140a980b9040a1d5c3cb80410c6a21840d58125153224ca028c03b007e19e402a8021012e0a14359804181ba2a5c63a8d2d0ed2351a010d10b004100fe04b80551fbd00ee04b80551fbe025c02a801b0cf20e4c31a900900820b6a010c09700aa0a1400d80c9007e014404c803b00f24a1c0108679206e12441c9857f0c6a06ac17590088043322468c8989004219e424883931b6215fc6d68da70202128c38a40519fbe010463a80ab05d6328c33c850a8083094433c83930c6a356201fc0c900aa00fc1498f13008100fe02880990076020c943803f110a239c24884df11d213cc32988ee807f015406480971a8a05546594001800200fa04ec001014902660008f98812b0004769408b8002093a03ac001022501be00081d280cf) (ReplayFast.packedGroup 5 0x1c00e8019008a09bc19a401b82b239d2006c00500760082002c009001a19e40028231000e485425a4017800e0b1a006c009000a010400380c91ab1001600d804b002e003400382310ff21d4c38b80b1000a00a44c0802680530b9c0404027800e3a141798d508037024c00bc0090462005c064800700f1005e004801b003a165413380050522005c10b82a10b5d005e002801705d6007456c859504ce03242ca801d1c3606aa00bc231003a318c3f28007004e005c5cc8ca2804f08c400e8c630fca1d4c38b8595000e202c59485a31c42182474440218042001c00e82af05e231da010c2e305d60b7200bc007003a321200ac007003a32fa006c007003a021c17982e718ed001e00680070082007405a800d002a001c019801b0082005c0264015801a001c0208015009900360068007008200741348267002f18d400b82ff220e001414780d30696455419c400d800e010400e826904ce1b2417f863f0aee06fc31a823b0cad001e00e8007004e002433c800d04620e4c0108f7505e60b0c0d5400d91ae009c33c8005001a001c00e8dfb01a6441a013c033000e0094006801d04c6084c7648ec70052046a012c01d02e1003600e800d004a00b40138031011a235a018c025001a00b4013804c805b003433c800d00120094064800d003a00b4021844b002e18d2012c00d004a009c00e82a8804f11d417f8fd1009e2faa012c00d004a0434002800701220a52012c00d0cf200740168231001a001400382671b1e2f4410287531e861c5c01282f31a7601c46b78d79154635da012c01d010e032c4f68eaf15463aaa006c033000e0074134800f04c6161c118863f172608ac5198031005208340124007800e3b2400380090066001c0048007001a066400e822b001e098c5198309017e199c193400d83fa001e00380270cf218fc00e802d0cee03240068ec7220e191c34b8017067618bc1c9804303560dd415b400d85fe0132003c0270cf218fc00e82670d92228419f8679003a099c31a801705fe192431f86770672297470280371db6067406481ab02d600340034027804e00ce00e88d704e6002e5a0856f0015009e0df863f003a09a4946847504623d0c012c01d1f020abc0ab8c7a803b009489580c91422485400e8d3b05e638ea012c06f001e0a5400ed12b003a0094045801b001e11bc6c78a11004e08143ab87970192009c1dc8932803b0074045802500d2284400780350ad2009c10280331732011a019d1e305c60bc469a402580ba009400d8048804b0174763802500a200cc0338ed50ebe435a028c05d0093003c87f402985da00a2023c1b11175005600280148083)) (q (ReplayFast.packedGroup 4 0x4a3431e8665000e04dc00980148017010401486750cde16ac23a808912ee125424d83b500360f2c00380250f1e0954005400581920004013867902ae0072000c0c9046200b400081cf00061584002800d002a45ac3f78713002e008416a8155000e124c01340178192096c00b81dd1662001a006c005065a03240168011000200ac0b180a104ce3b842c885af14c50016000912b04d10006064802d046200a40008015000a15ec3a58bc7004201bc05c400180020cb40648011005a003c0118163000600a411880191646099c051859114c60034019828505a10066064801912fe132402d878f002e1e6c9338b4f080a1d9c0054001819208c4134800100ce0012000c0c900620002019c0390122029c03b40318e0e0f5a002c005007d00b60028db0805300146d24027800a3462012c0051b5d00860028c88803b00146d0401b800a366a00cc00519d1005e0028d86802b00146d3400d84ee244a005c0051b51001e6d68005800a235c0068007000a0074005400d804a001e0068009000d003600288d6800f19e4003824904960052003c679000e007400b900904a20b6a002c231003a00141348041001a485400c82e718dd00660038e7d05da39d2006c00d0462001400e826904c603fc030804100320b8c90a801d000e006c65e40198082) (q (ReplayFast.packedGroup 1 0x142af400780060024000807e800b138446b400380020324013809702aa0082000c00f0192000c008804f1326175c0008679000a00f402080290016) (ReplayFast.packedGroup 0 0x80030012001c017801f0ade)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29916 : (runProg 6 (evenMask 217) (s29916,get4 s29916 0) p29916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have u26 := (R (R (R (R (R Z5542 u36 36) u38 38) u90 90) u100 100) u102 102)
  have good : Claims4 f s29916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z5956,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6558,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),Z7336,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z5144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1059 86),Z6108,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2145,Z6744,Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z7584,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5434 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z6222 u82 82),Z1370,Z1370⟩,⟨Z2375,(R Z6952 u88 88),Z2375,Z2375⟩,(R u127 Z3293 127)⟩,⟨⟨Z690,Z5740,Z690,Z690⟩,⟨(R u86 Z1546 86),(R Z6396 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),Z7159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5986,Z961,Z961⟩,⟨Z2027,Z6596,Z2027,Z2027⟩,⟨Z2899,(R Z7492 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u86 Z276 86),Z5173,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1168,Z6132,Z1168,Z1168⟩,⟨Z2189,Z6776,Z2189,Z2189⟩,⟨Z3197,Z7650,Z3197,Z3197⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5480 u38 38) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1402 12),Z6260,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3328⟩,⟨⟨Z713,(R (R Z5769 u36 36) u100 100),Z713,Z713⟩,⟨Z1630,Z6438,Z1630,Z1630⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7203 u82 82) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3647⟩⟩,⟨⟨⟨Z88,(R (R Z4849 u36 36) u100 100),Z88,Z88⟩,⟨Z978,Z6019,Z978,Z978⟩,⟨(R (R Z2079 u100 100) u102 102),Z6643,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z7515 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z5219,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),Z6160,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2295,Z6816,Z2295,Z2295⟩,Z3223⟩,⟨⟨(R u15 Z531 15),(R (R Z5624 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z6314,Z1479,Z1479⟩,⟨Z2504,(R Z7088 u88 88),Z2504,Z2504⟩,Z3454⟩,⟨⟨(R u15 Z741 15),(R (R Z5796 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6480,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2727 113),(R Z7229 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩⟩,⟨⟨⟨Z139,(R (R Z5063 u36 36) u100 100),Z139,Z139⟩,⟨Z1016,Z6054,Z1016,Z1016⟩,⟨Z2112,Z6704,Z2112,Z2112⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7544 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z378,(R (R Z5273 u36 36) u100 100),Z378,Z378⟩,⟨(R u26 Z1289 26),(R Z6195 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2344,Z6890,Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5711 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z6362 u88 88),Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z7119,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨Z758,Z5823,Z758,Z758⟩,⟨(R (R Z1814 u97 97) u100 100),Z6522,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u86 Z2792 86),(R Z7279 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5962 u82 82),Z922,Z922⟩,⟨Z1980,Z6563,Z1980,Z1980⟩,⟨Z2872,Z7374,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5150 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),(R Z6115 u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2154,(R (R Z6750 u82 82) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7603,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5451,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6227 u82 82),Z1381,Z1381⟩,⟨Z2384,Z6959,Z2384,Z2384⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z697,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7176 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z965 u81 81),Z5992,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2038,Z6614,Z2038,Z2038⟩,⟨(R Z2908 u88 88),(R Z7499 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u86 Z287 86),Z5178,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1180 u88 88),Z6139,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R Z6796 u88 88),Z2230,Z2230⟩,⟨Z3201,Z7685,Z3201,Z3201⟩⟩,⟨⟨Z503,(R (R Z5589 u38 38) u102 102),Z503,Z503⟩,⟨Z1425,Z6272,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7050 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3372⟩,⟨⟨Z717,(R (R Z5774 u36 36) u100 100),Z717,Z717⟩,⟨(R Z1653 u88 88),Z6450,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2680,(R (R Z7207 u82 82) u88 88),Z2680,Z2680⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,Z6024,Z982,Z982⟩,⟨Z2083,Z6660,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7523 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5249 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1239 26),(R Z6172 u82 82),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2319,Z6825,Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6327,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z7093 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3462⟩,⟨⟨(R u79 Z745 79),(R (R Z5801 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z6486,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z7235 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3725⟩⟩,⟨⟨⟨Z173,Z5070,Z173,Z173⟩,⟨(R (R Z1022 u82 82) u88 88),Z6064,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2125,(R Z6717 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7550 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,(R (R Z5280 u38 38) u102 102),Z390,Z390⟩,⟨(R u26 Z1294 26),(R Z6200 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2349,(R (R Z6903 u82 82) u88 88),Z2349,Z2349⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5716 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),(R Z6367 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2548 49),Z7124,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3525⟩,⟨⟨(R u15 Z762 15),Z5843,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,Z6535,Z1885,Z1885⟩,⟨Z2806,(R Z7307 u88 88),Z2806,Z2806⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u17 17),(R Z5974 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨Z2881,Z7395,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5156 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6120,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u122 Z2170 122),(R Z6757 u82 82),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3154 127),Z7637,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5461,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z6240 u88 88),Z1390,Z1390⟩,⟨Z2393,Z6979,Z2393,Z2393⟩,Z3317⟩,⟨⟨Z705,(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6412,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7181 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z5998,Z970,Z970⟩,⟨(R (R Z2051 u36 36) u38 38),Z6619,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R Z7505 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z5209,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1189,Z6146,Z1189,Z1189⟩,⟨(R Z2238 u108 108),(R Z6800 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z7714,Z3211,Z3211⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6284,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2454,Z7065,Z2454,Z2454⟩,Z3392⟩,⟨⟨Z721,(R (R Z5779 u36 36) u100 100),Z721,Z721⟩,⟨(R Z1657 u88 88),Z6456,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 Z2688 124),(R (R Z7212 u82 82) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4868 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R Z6036 u82 82),Z986,Z986⟩,⟨Z2096,Z6668,Z2096,Z2096⟩,⟨(R u124 (R u122 Z3002 122) 124),(R Z7528 u88 88),(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨Z353,Z5261,Z353,Z353⟩,⟨Z1274,(R (R Z6180 u82 82) u88 88),Z1274,Z1274⟩,⟨Z2329,Z6842,Z2329,Z2329⟩,(R u127 Z3248 127)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R (R Z5674 u38 38) u102 102),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1494,Z6338,Z1494,Z1494⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7105,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3488⟩,⟨⟨(R u79 Z749 79),(R (R Z5806 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6496,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),(R Z7249 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3742⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5128 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6088,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2134 u97 97),Z6728,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u124 (R u122 Z3101 122) 124),(R Z7564 u88 88),(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨(R Z400 u88 88),Z5292,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1302 26),(R Z6206 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2355,(R Z6914 u82 82),Z2355,Z2355⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5721 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),(R Z6374 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2570 113),Z7130,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3566⟩,⟨⟨(R u15 Z766 15),Z5854,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6540,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2834 127),(R Z7311 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,Z5980,Z951,Z951⟩,⟨Z2010,Z6588,Z2010,Z2010⟩,⟨Z2888,Z7424,Z2888,Z2888⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5161 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1130,Z6126,Z1130,Z1130⟩,⟨Z2180,(R Z6765 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3165 127),Z7645,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5470 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),Z6248,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2398 u102 102),(R (R Z7039 u82 82) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3324⟩,⟨⟨Z709,(R (R Z5763 u36 36) u100 100),Z709,Z709⟩,⟨Z1617,Z6420,Z1617,Z1617⟩,⟨Z2660,(R Z7186 u82 82),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z6008,Z974,Z974⟩,⟨Z2066,Z6631,Z2066,Z2066⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7510 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5213 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1199,Z6155,Z1199,Z1199⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6806,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3217⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5618 u38 38) u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1469,Z6304,Z1469,Z1469⟩,⟨Z2495,(R Z7084 u88 88),Z2495,Z2495⟩,Z3434⟩,⟨⟨(R u15 Z731 15),(R (R Z5790 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6464,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z7220 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4875 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z6047 u88 88),Z990,Z990⟩,⟨(R Z2107 u33 33),Z6694,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3030 63),(R Z7536 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z366,(R (R Z5269 u36 36) u100 100),Z366,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6188 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2340,Z6878,Z2340,Z2340⟩,(R u127 Z3252 127)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5679 u38 38) u102 102),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1499,(R Z6354 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z7112,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u79 Z753 79),(R (R Z5813 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,Z6510,Z1809,Z1809⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7255 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3758⟩⟩,⟨⟨⟨Z194,(R (R Z5139 u38 38) u102 102),Z194,Z194⟩,⟨(R u86 Z1052 86),(R Z6103 u82 82),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2138 44),Z6737,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 (R u122 Z3112 122) 124),Z7575,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨(R Z404 u88 88),Z5304,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,(R Z6212 u82 82),Z1343,Z1343⟩,⟨Z2364,(R Z6946 u88 88),Z2364,Z2364⟩,(R u63 Z3273 63)⟩,⟨⟨Z671,Z5732,Z671,Z671⟩,⟨Z1536,(R Z6388 u88 88),Z1536,Z1536⟩,⟨Z2594,Z7135,Z2594,Z2594⟩,Z3593⟩,⟨⟨(R u79 Z787 79),Z5910,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z6547,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z7318 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z5958,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1923 u97 97),Z6559,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2855,Z7340,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),Z5145,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z6110,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2147 44),Z6745,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3127 63),Z7585,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),Z5436,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1371,(R Z6223 u82 82),Z1371,Z1371⟩,⟨Z2377,(R Z6955 u88 88),Z2377,Z2377⟩,(R u127 Z3294 127)⟩,⟨⟨Z691,Z5744,Z691,Z691⟩,⟨(R Z1549 u90 90),Z6402,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2622 113),Z7167,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4758 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z5988,Z962,Z962⟩,⟨Z2028,Z6603,Z2028,Z2028⟩,⟨Z2902,(R Z7493 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u86 Z281 86),Z5174,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),Z6134,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2191 44),(R Z6793 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3198 u58 58),Z7670,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z5488,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6262,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7046 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3352⟩,⟨⟨Z714,(R (R Z5770 u36 36) u100 100),Z714,Z714⟩,⟨Z1631,Z6440,Z1631,Z1631⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z7204 u82 82) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4850 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z6020,Z979,Z979⟩,⟨(R Z2080 u102 102),Z6644,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7518 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5237 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),Z6163,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2300,Z6818,Z2300,Z2300⟩,Z3227⟩,⟨⟨(R u79 Z550 79),(R (R Z5653 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z6315,Z1480,Z1480⟩,⟨(R Z2505 u108 108),(R Z7089 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R (R Z5797 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6482,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R Z7231 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3699⟩⟩,⟨⟨⟨Z141,(R (R Z5064 u38 38) u102 102),Z141,Z141⟩,⟨(R (R Z1017 u82 82) u88 88),Z6058,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,Z6713,Z2113,Z2113⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7546 u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z380,(R (R Z5274 u36 36) u100 100),Z380,Z380⟩,⟨(R u26 Z1290 26),(R Z6196 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2345,Z6891,Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5712 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1506 26),(R Z6363 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),Z7120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5824,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6524,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u86 Z2794 86),(R Z7280 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u17 17),(R Z5963 u82 82),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2001,Z6564,Z2001,Z2001⟩,⟨Z2875,Z7380,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5151 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),(R Z6116 u88 88),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2167,(R Z6752 u82 82),Z2167,Z2167⟩,⟨(R u127 Z3151 127),Z7633,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5454 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z6228 u82 82),Z1382,Z1382⟩,⟨Z2386,Z6972,Z2386,Z2386⟩,(R u127 Z3298 127)⟩,⟨⟨Z702,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6407,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7177 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4775 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u81 81),Z5994,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2039,Z6615,Z2039,Z2039⟩,⟨(R Z2909 u88 88),(R Z7501 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u86 Z290 86),Z5183,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1181,Z6140,Z1181,Z1181⟩,⟨Z2235,(R Z6797 u88 88),Z2235,Z2235⟩,⟨(R u122 Z3208 122),Z7688,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5598 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u124 Z1427 124),Z6280,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7051 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375⟩,⟨⟨Z718,(R (R Z5775 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1654 u88 88),Z6452,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2682 124),(R (R Z7208 u82 82) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4861 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z983,Z6030,Z983,Z983⟩,⟨Z2084,Z6663,Z2084,Z2084⟩,⟨(R u124 (R u122 Z2992 122) 124),(R Z7524 u88 88),(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R u79 Z344 79),Z5254,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1242 26),(R Z6174 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5665 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6328,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z7096,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3463⟩,⟨⟨(R u79 Z746 79),(R (R Z5802 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z6487,Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z7236 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3726⟩⟩,⟨⟨⟨Z179,Z5091,Z179,Z179⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,⟨(R Z2130 u97 97),Z6719,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3062 127),(R Z7554 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z392,(R (R Z5281 u38 38) u102 102),Z392,Z392⟩,⟨(R u26 Z1296 26),(R Z6202 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2351,(R Z6905 u82 82),Z2351,Z2351⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5718 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),(R Z6368 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2551 49),Z7125,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5846,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6536,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 Z2814 63),(R Z7308 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R Z5975 u88 88),Z948,Z948⟩,⟨Z2006,Z6579,Z2006,Z2006⟩,⟨Z2883,(R Z7400 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z244,(R (R Z5158 u38 38) u102 102),Z244,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z6122,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2171,(R Z6760 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3162 127),Z7639,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6242,Z1392,Z1392⟩,⟨(R Z2395 u102 102),Z6985,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3318⟩,⟨⟨Z706,(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6414,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z7182 u82 82),Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4802,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z6000,Z971,Z971⟩,⟨(R (R Z2052 u36 36) u38 38),Z6620,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z7506 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z5210,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1190,Z6147,Z1190,Z1190⟩,⟨(R Z2240 u108 108),(R Z6802 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3212,Z7755,Z3212,Z3212⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5610 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1447,Z6288,Z1447,Z1447⟩,⟨(R u44 Z2465 44),Z7071,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3395⟩,⟨⟨Z722,(R (R Z5783 u36 36) u100 100),Z722,Z722⟩,⟨Z1712,Z6458,Z1712,Z1712⟩,⟨(R u124 Z2691 124),(R (R Z7213 u82 82) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4871 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z987,Z6038,Z987,Z987⟩,⟨Z2102,Z6690,Z2102,Z2102⟩,⟨(R u124 (R u122 Z3003 122) 124),(R Z7529 u88 88),(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨Z356,Z5264,Z356,Z356⟩,⟨Z1277,(R Z6182 u82 82),Z1277,Z1277⟩,⟨Z2330,Z6845,Z2330,Z2330⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z5675 u38 38) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1495,Z6340,Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R u79 Z750 79),(R (R Z5807 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6499,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2750,(R Z7251 u82 82),Z2750,Z2750⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5129 u38 38) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6090,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2135 u97 97),(R Z6731 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u124 Z3106 124),Z7567,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z401,Z5294,Z401,Z401⟩,⟨(R u26 Z1305 26),(R Z6207 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2358,(R Z6915 u82 82),Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5722 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R Z6375 u88 88),Z1530,Z1530⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7131,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3574⟩,⟨⟨(R u15 Z767 15),Z5857,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1897 u33 33),Z6542,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2837 127),(R Z7313 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3880,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z952,Z5982,Z952,Z952⟩,⟨Z2015,Z6591,Z2015,Z2015⟩,⟨Z2891,(R Z7489 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5162 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1153,Z6128,Z1153,Z1153⟩,⟨(R u122 Z2181 122),Z6767,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3166 127),Z7646,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R (R Z5474 u38 38) u102 102),Z455,Z455⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6250,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R Z2399 u102 102),(R Z7040 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3325⟩,⟨⟨Z710,(R (R Z5764 u36 36) u100 100),Z710,Z710⟩,⟨Z1627,Z6423,Z1627,Z1627⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z7188 u82 82) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4829 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,Z6015,Z975,Z975⟩,⟨Z2076,Z6638,Z2076,Z2076⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7512 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z5214,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1200,Z6156,Z1200,Z1200⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6807,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R u122 Z3220 122)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5619 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1470,Z6310,Z1470,Z1470⟩,⟨(R Z2501 u108 108),(R Z7085 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3437⟩,⟨⟨(R u15 Z732 15),(R (R Z5791 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6466,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2713 49),(R Z7225 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z6048 u88 88),Z1004,Z1004⟩,⟨(R Z2108 u33 33),Z6695,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3037 63),(R Z7537 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,(R (R Z5270 u36 36) u100 100),Z369,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6190 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2341,Z6881,Z2341,Z2341⟩,(R u127 Z3253 127)⟩,⟨⟨(R u12 Z586 12),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1500,(R Z6356 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z7115,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u79 Z754 79),(R (R Z5815 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1810,Z6512,Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7269 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5141,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),(R Z6104 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2140 44),Z6738,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3115 124),Z7576,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R Z405 u88 88),Z5307,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1362,(R Z6218 u82 82),Z1362,Z1362⟩,⟨Z2367,(R Z6947 u88 88),Z2367,Z2367⟩,(R u63 Z3274 63)⟩,⟨⟨Z676,Z5734,Z676,Z676⟩,⟨(R u86 Z1540 86),(R Z6390 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2597 49),Z7154,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R u79 Z788 79),Z5915,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6548,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),Z7320,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z887 u17 17) u22 22),Z5959,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z1977,Z6560,Z1977,Z1977⟩,⟨Z2859,Z7350,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z6112,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2149 44),Z6746,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3128 63),Z7586,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),Z5440,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,(R Z6224 u82 82),Z1375,Z1375⟩,⟨Z2378,(R Z6956 u88 88),Z2378,Z2378⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z692,Z5747,Z692,Z692⟩,⟨Z1553,Z6403,Z1553,Z1553⟩,⟨(R u113 Z2623 113),Z7170,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4759 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z963,Z5990,Z963,Z963⟩,⟨Z2029,Z6607,Z2029,Z2029⟩,⟨Z2906,(R Z7494 u88 88),Z2906,Z2906⟩⟩,⟨⟨Z284,Z5175,Z284,Z284⟩,⟨(R Z1177 u88 88),Z6135,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2209,(R Z6794 u88 88),Z2209,Z2209⟩,⟨(R Z3199 u58 58),Z7671,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u26 Z478 26),Z5490,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6264,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7047 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3357⟩,⟨⟨Z715,(R (R Z5771 u36 36) u100 100),Z715,Z715⟩,⟨Z1644,Z6442,Z1644,Z1644⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7205 u82 82) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4855,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z6022,Z980,Z980⟩,⟨(R Z2081 u100 100),Z6647,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7519 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5238 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z6164,Z1235,Z1235⟩,⟨Z2313,Z6819,Z2313,Z2313⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5654 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z6316,Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z7091 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u79 Z743 79),(R (R Z5798 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6483,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),(R Z7232 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5066,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6060,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2116,(R Z6714 u82 82),Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R Z7548 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,(R (R Z5276 u36 36) u100 100),Z383,Z383⟩,⟨(R u26 Z1291 26),(R Z6198 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2347,Z6894,Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5713 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1507 26),(R Z6364 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2545 49),Z7121,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3519⟩,⟨⟨(R u15 Z760 15),Z5827,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u97 97),Z6527,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u86 Z2797 86),(R Z7287 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3854,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z939 u17 17),(R Z5964 u82 82),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2002,Z6571,Z2002,Z2002⟩,⟨Z2877,Z7385,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5152 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6118,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u122 Z2168 122),(R Z6753 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3152 127),Z7634,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5455 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6234,Z1388,Z1388⟩,⟨Z2387,Z6973,Z2387,Z2387⟩,(R u127 Z3299 127)⟩,⟨⟨Z703,(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6408,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7178 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4777,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u81 81),Z5995,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2040,Z6616,Z2040,Z2040⟩,⟨(R Z2910 u88 88),(R Z7502 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z295 u102 102),Z5186,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,Z6143,Z1187,Z1187⟩,⟨(R Z2236 u108 108),(R Z6798 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3209 122),Z7690,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5599 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u124 Z1429 124),Z6282,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7054 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378⟩,⟨⟨Z719,(R (R Z5776 u36 36) u100 100),Z719,Z719⟩,⟨Z1655,Z6454,Z1655,Z1655⟩,⟨(R u124 Z2684 124),(R (R Z7209 u82 82) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4862 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z6032,Z984,Z984⟩,⟨Z2089,Z6664,Z2089,Z2089⟩,⟨(R u124 (R u122 Z2994 122) 124),(R Z7525 u88 88),(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5258 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1251,(R Z6176 u82 82),Z1251,Z1251⟩,⟨Z2327,Z6832,Z2327,Z2327⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z5671 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,Z6334,Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z7100,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R u79 Z747 79),(R (R Z5803 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6494,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2743 113),(R Z7241 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5093 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6080,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2131 u97 97),Z6720,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3063 127),(R Z7555 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z394,(R (R Z5282 u38 38) u102 102),Z394,Z394⟩,⟨(R u26 Z1299 26),(R Z6203 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2352,(R Z6907 u82 82),Z2352,Z2352⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5719 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z6370 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z7126,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3547⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5847,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6538,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u63 Z2815 63),(R Z7309 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,(R Z5976 u88 88),Z949,Z949⟩,⟨Z2007,Z6580,Z2007,Z2007⟩,⟨Z2884,(R Z7404 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z247,(R (R Z5159 u38 38) u102 102),Z247,Z247⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6123,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u122 Z2172 122),(R Z6761 u82 82),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5466 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z6993,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3319⟩,⟨⟨Z707,(R (R Z5761 u36 36) u100 100),Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6415,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z7184 u82 82),Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4804 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z6003,Z972,Z972⟩,⟨Z2064,Z6623,Z2064,Z2064⟩,⟨(R u49 Z2929 49),(R Z7508 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z5211,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1191,Z6148,Z1191,Z1191⟩,⟨Z2241,(R Z6803 u88 88),Z2241,Z2241⟩,⟨(R u122 Z3214 122),Z7766,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5614 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1452,(R Z6294 u88 88),Z1452,Z1452⟩,⟨Z2478,(R Z7082 u88 88),Z2478,Z2478⟩,Z3397⟩,⟨⟨Z723,(R (R Z5785 u36 36) u100 100),Z723,Z723⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6459,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R Z2696 u100 100),(R Z7215 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4872 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z6040,Z988,Z988⟩,⟨(R Z2104 u33 33),Z6691,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u124 (R u122 Z3005 122) 124),(R Z7532 u88 88),(R u124 (R u122 Z3005 122) 124),(R u124 (R u122 Z3005 122) 124)⟩⟩,⟨⟨Z359,Z5265,Z359,Z359⟩,⟨Z1280,(R Z6184 u82 82),Z1280,Z1280⟩,⟨Z2331,Z6846,Z2331,Z2331⟩,(R u127 Z3250 127)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5676 u38 38) u102 102),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1496,(R Z6350 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z7108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨(R u79 Z751 79),(R (R Z5810 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1791 u33 33),Z6500,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2753,(R Z7253 u82 82),Z2753,Z2753⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5132,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1049 u17 17),Z6092,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2136,(R Z6734 u88 88),Z2136,Z2136⟩,⟨(R u124 (R u122 Z3108 122) 124),Z7568,(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨(R Z402 u88 88),Z5295,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z6210 u82 82),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2360,Z6920,Z2360,Z2360⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5724 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R Z6379 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2573 113),Z7133,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R u15 Z768 15),Z5865,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z6543,Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z7314 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z953,Z5983,Z953,Z953⟩,⟨Z2024,Z6592,Z2024,Z2024⟩,⟨Z2896,(R Z7490 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5164 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1154,Z6130,Z1154,Z1154⟩,⟨(R u122 Z2182 122),Z6768,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨Z459,(R (R Z5477 u38 38) u102 102),Z459,Z459⟩,⟨Z1399,Z6255,Z1399,Z1399⟩,⟨(R Z2400 u102 102),(R Z7041 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3326⟩,⟨⟨Z711,(R (R Z5767 u36 36) u100 100),Z711,Z711⟩,⟨Z1628,Z6428,Z1628,Z1628⟩,⟨(R Z2669 u60 60),(R Z7190 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z6016,Z976,Z976⟩,⟨(R (R Z2077 u100 100) u102 102),Z6639,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7513 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z328 79),Z5215,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1201,Z6158,Z1201,Z1201⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6808,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u122 Z3221 122)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5621 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1471,Z6311,Z1471,Z1471⟩,⟨(R Z2502 u108 108),(R Z7086 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3451⟩,⟨⟨(R u15 Z734 15),(R (R Z5792 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6472,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2717 49),(R Z7227 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5058,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z6050,Z1005,Z1005⟩,⟨(R Z2109 u33 33),Z6696,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7539 u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z372,(R (R Z5271 u36 36) u100 100),Z372,Z372⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6192 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2342,(R Z6884 u82 82),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R (R Z5709 u36 36) u100 100),Z618,Z618⟩,⟨(R u26 Z1501 26),(R Z6358 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z7116,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3500⟩,⟨⟨(R u79 Z755 79),Z5817,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6518,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u86 Z2783 86),(R Z7275 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z6106,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2141,Z6741,Z2141,Z2141⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7578,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z406,Z5432,Z406,Z406⟩,⟨Z1364,(R Z6219 u82 82),Z1364,Z1364⟩,⟨(R Z2370 u38 38),(R Z6948 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z688,Z5735,Z688,Z688⟩,⟨(R u86 Z1541 86),(R Z6394 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),Z7155,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨(R u79 Z792 79),Z5942,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6555,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),Z7332,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,Z5960,Z917,Z917⟩,⟨Z1978,Z6562,Z1978,Z1978⟩,⟨Z2871,Z7359,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5149 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),(R Z6114 u88 88),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2151 44),(R Z6748 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3136 63),Z7594,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5445 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R Z6226 u82 82),Z1376,Z1376⟩,⟨Z2381,(R Z6957 u88 88),Z2381,Z2381⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z694,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6404,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u81 81),Z5991,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,⟨(R Z2907 u88 88),(R Z7498 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u86 Z285 86),Z5177,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),Z6136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z6795 u88 88),Z2229,Z2229⟩,⟨(R Z3200 u58 58),Z7674,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z492,Z5503,Z492,Z492⟩,⟨(R u12 Z1411 12),Z6271,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7049 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3359⟩,⟨⟨Z716,(R (R Z5773 u36 36) u100 100),Z716,Z716⟩,⟨Z1645,Z6443,Z1645,Z1645⟩,⟨(R u124 Z2678 124),(R (R Z7206 u82 82) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4856,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z6023,Z981,Z981⟩,⟨(R (R Z2082 u100 100) u102 102),Z6659,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R Z7522 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5248 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R Z6170 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,Z6822,Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z555 79),Z5657,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,Z6320,Z1483,Z1483⟩,⟨(R u49 Z2510 49),(R Z7092 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u79 Z744 79),(R (R Z5799 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6484,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2733 113),(R Z7234 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5069,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6062,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,Z6715,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7549 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z386,(R (R Z5278 u38 38) u102 102),Z386,Z386⟩,⟨(R u26 Z1293 26),(R Z6199 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2348,(R Z6901 u82 82),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5714 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z6366 u88 88),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z7122,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3524⟩,⟨⟨(R u15 Z761 15),Z5840,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R Z2800 u102 102),(R Z7290 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u17 17),Z5968,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2003,Z6572,Z2003,Z2003⟩,⟨Z2878,Z7392,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5153 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6119,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2169,(R Z6754 u82 82),Z2169,Z2169⟩,⟨(R u127 Z3153 127),Z7636,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5460,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6236,Z1389,Z1389⟩,⟨Z2390,Z6975,Z2390,Z2390⟩,(R u127 Z3300 127)⟩,⟨⟨Z704,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6410,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7180 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),Z5996,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2050,Z6618,Z2050,Z2050⟩,⟨(R Z2911 u88 88),(R Z7503 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z300,Z5189,Z300,Z300⟩,⟨Z1188,Z6144,Z1188,Z1188⟩,⟨(R Z2237 u108 108),(R Z6799 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3210 122),Z7695,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5605,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u124 Z1438 124),Z6283,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7057,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3380⟩,⟨⟨Z720,(R (R Z5778 u36 36) u100 100),Z720,Z720⟩,⟨(R Z1656 u88 88),Z6455,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2686,(R (R Z7211 u82 82) u88 88),Z2686,Z2686⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4864 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R Z6034 u82 82),Z985,Z985⟩,⟨Z2095,Z6667,Z2095,Z2095⟩,⟨(R u122 Z2997 122),(R Z7527 u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z349,(R (R Z5259 u38 38) u102 102),Z349,Z349⟩,⟨Z1254,(R (R Z6178 u82 82) u88 88),Z1254,Z1254⟩,⟨Z2328,Z6836,Z2328,Z2328⟩,(R u63 Z3247 63)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5673 u38 38) u102 102),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1493,Z6336,Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z7104,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨(R u79 Z748 79),(R (R Z5804 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6495,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2744 113),(R Z7245 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5099,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6086,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2133 u97 97),Z6721,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 (R u122 Z3099 122) 124),(R Z7561 u88 88),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z397,(R (R Z5284 u38 38) u102 102),Z397,Z397⟩,⟨(R u26 Z1300 26),(R Z6204 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2354,(R Z6909 u82 82),Z2354,Z2354⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5720 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z6372 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7128,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3564⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5849,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6539,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z2826 63),(R Z7310 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z5978,Z950,Z950⟩,⟨Z2009,Z6587,Z2009,Z2009⟩,⟨Z2886,Z7411,Z2886,Z2886⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5160 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,Z6124,Z1129,Z1129⟩,⟨(R u122 Z2179 122),(R Z6762 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5469 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z6246,Z1394,Z1394⟩,⟨Z2397,Z7018,Z2397,Z2397⟩,Z3320⟩,⟨⟨Z708,(R (R Z5762 u36 36) u100 100),Z708,Z708⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,⟨Z2654,(R Z7185 u82 82),Z2654,Z2654⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z6007,Z973,Z973⟩,⟨Z2065,Z6624,Z2065,Z2065⟩,⟨(R u49 Z2932 49),(R Z7509 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5212 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1192,Z6154,Z1192,Z1192⟩,⟨(R u44 Z2243 44),(R Z6804 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u122 Z3216 122)⟩,⟨⟨Z512,(R (R Z5616 u36 36) u100 100),Z512,Z512⟩,⟨Z1468,Z6302,Z1468,Z1468⟩,⟨Z2494,(R Z7083 u88 88),Z2494,Z2494⟩,Z3399⟩,⟨⟨(R u15 Z730 15),(R (R Z5789 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6460,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R Z7216 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4873 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R Z6046 u88 88),Z989,Z989⟩,⟨(R Z2105 u33 33),Z6692,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7535 u88 88),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z365,(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),Z365,Z365⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6186 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2338,Z6866,Z2338,Z2338⟩,(R u127 Z3251 127)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5677 u38 38) u102 102),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1497,(R Z6352 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z7111,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u79 Z752 79),(R (R Z5811 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,Z6504,Z1808,Z1808⟩,⟨Z2764,(R Z7254 u82 82),Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5137,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),(R Z6102 u82 82),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2137 44),Z6735,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u124 (R u122 Z3110 122) 124),Z7571,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨(R Z403 u88 88),Z5299,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R Z6211 u82 82),Z1341,Z1341⟩,⟨Z2361,Z6929,Z2361,Z2361⟩,(R u63 Z3272 63)⟩,⟨⟨Z669,Z5726,Z669,Z669⟩,⟨(R u86 Z1535 86),(R Z6380 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7134,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3589⟩,⟨⟨(R u79 Z786 79),Z5874,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z6546,Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R Z7317 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,Z5984,Z960,Z960⟩,⟨Z2025,Z6594,Z2025,Z2025⟩,⟨Z2897,(R Z7491 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z275,Z5166,Z275,Z275⟩,⟨Z1167,Z6131,Z1167,Z1167⟩,⟨(R Z2184 u108 108),Z6772,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3177,Z7649,Z3177,Z3177⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5478 u38 38) u102 102),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u12 Z1400 12),Z6256,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2401,(R Z7042 u82 82),Z2401,Z2401⟩,Z3327⟩,⟨⟨Z712,(R (R Z5768 u36 36) u100 100),Z712,Z712⟩,⟨Z1629,Z6436,Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R (R Z7202 u82 82) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4840 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z977,Z6018,Z977,Z977⟩,⟨(R (R Z2078 u100 100) u102 102),Z6640,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7514 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z331 79),Z5218,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,Z6159,Z1202,Z1202⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6815,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,(R u122 Z3222 122)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5622 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1478,Z6312,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z7087 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3452⟩,⟨⟨(R u15 Z739 15),(R (R Z5793 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6478,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z7228 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5062,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z6052,Z1006,Z1006⟩,⟨Z2110,Z6703,Z2110,Z2110⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7543 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z377,(R (R Z5272 u36 36) u100 100),Z377,Z377⟩,⟨(R Z1287 u81 81),(R Z6194 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2343,(R Z6887 u88 88),Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5710 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z6360 u88 88),Z1503,Z1503⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7118,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3505⟩,⟨⟨(R u79 Z757 79),Z5819,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6520,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u86 Z2788 86),(R Z7276 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5143,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z6107,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2143,Z6742,Z2143,Z2143⟩,⟨Z3124,Z7581,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5433 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z6220 u82 82),Z1369,Z1369⟩,⟨(R Z2374 u38 38),(R Z6949 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u127 Z3292 127)⟩,⟨⟨Z689,Z5739,Z689,Z689⟩,⟨Z1542,(R Z6395 u88 88),Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z7156,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u79 Z793 79),Z5954,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6556,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),Z7333,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29916 ok29916)
