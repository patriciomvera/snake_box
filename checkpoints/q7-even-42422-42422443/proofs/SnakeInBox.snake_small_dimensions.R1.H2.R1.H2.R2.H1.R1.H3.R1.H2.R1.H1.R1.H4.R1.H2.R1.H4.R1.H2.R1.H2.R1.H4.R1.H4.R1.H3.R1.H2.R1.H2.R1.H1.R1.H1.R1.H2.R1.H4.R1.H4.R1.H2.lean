import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s27450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749701120606252) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 8855220874082240544808) (lf 57727649128487) (lf 57727649128487)) (node (lf 12765696389844703002650) (lf 8559919828922833928200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658034801) (lf 8707908131370195288106) (lf 8658034801) (lf 8658034801))) (node (node (lf 9740061028098951421956) (lf 136352529055840) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26941189333009) (lf 102266795671606) (lf 26941189333009) (lf 26941189333009)) (node (lf 108203214782563847118569510) (lf 765688905285795852) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244337) (lf 8707908145663846449220) (lf 3244337) (lf 3244337))) (node (node (lf 44533509398541) (lf 837748703850086416) (lf 44533509398541) (lf 44533509398541)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 8707628896098669903892) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 6107144219) (lf 16107044888) (lf 6107144219) (lf 6107144219)) (node (lf 63228026216531) (lf 1004400584847409194) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 891810587452260388) (lf 8121147479) (lf 8121147479)) (lf 10938974232))) (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 58827026554891) (lf 9150666016837537234984) (lf 58827026554891) (lf 58827026554891)) (node (lf 942183) (lf 74772159692808) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 108857020432432) (lf 3293449) (lf 3293449))) (node (node (lf 9597722763) (lf 963849490866044944) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 136351925076026) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 13282160193960349040680) (lf 7305676342096147333132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178821)) (node (node (lf 3422773267) (lf 79173159485456) (lf 3422773267) (lf 3422773267)) (node (lf 12027736550504854511682) (lf 1004400582834143244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1974385) (lf 8707664924895688933396) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 188431) (lf 136347495694360) (lf 188431) (lf 188431)) (node (lf 14564352149) (lf 129757338239024) (lf 14564352149) (lf 14564352149)) (node (lf 66528306077785) (lf 129749620490276) (lf 66528306077785) (lf 66528306077785)) (lf 10939531288))) (node (node (node (lf 4630683653) (lf 1116994973108994106) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8855401020266358947884) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925315) (lf 891787497708060680) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1098993765584617520) (lf 3424537) (lf 3424537))) (node (node (lf 9887652997286160605188) (lf 6346436645261274316816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11437512784544503480342) (lf 786522) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925227) (lf 882782498147827724) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 1946361877) (lf 963862685005709336) (lf 1946361877) (lf 1946361877)) (node (lf 1053955576127045770) (lf 1004418175557320724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175186152) (lf 9003056024455457079316) (lf 16175186152) (lf 16175186152)) (lf 3506557)) (node (node (lf 303139) (lf 11677319196) (lf 303139) (lf 303139)) (node (lf 16443285653) (lf 1062972120760156228) (lf 16443285653) (lf 16443285653)) (node (lf 8389615723) (lf 972868784883105830) (lf 8389615723) (lf 8389615723)) (lf 107214866432028))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 15906709733) (lf 9002893888271801679880) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1044932977064804402) (lf 3195173) (lf 3195173))) (node (node (lf 11745239183) (lf 8855211853688846254096) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957909018) (lf 1080981566635507798) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68726792478765) (lf 882786895388770324) (lf 68726792478765) (lf 68726792478765)) (lf 3359067)) (node (node (lf 14429642887) (lf 95663954444312) (lf 14429642887) (lf 14429642887)) (node (lf 61028197556239) (lf 127558314950692) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315731) (lf 93463857414180) (lf 16846315731) (lf 16846315731)) (lf 89619861536784)) (node (node (lf 88859811120685952352403462) (lf 117654187327516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8191327264458147414166) (lf 1004421478253002834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007735) (lf 93463857463338) (lf 1007735) (lf 1007735)) (lf 819747502097350696)))) (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 113260972589096) (lf 57727112224777) (lf 57727112224777)) (node (lf 778331) (lf 6124985639985762959368) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 97861903990832) (lf 3187075) (lf 3187075))) (node (node (lf 79174032212100) (lf 1117024662070427760) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695672361) (lf 12214599734) (lf 62125695672361) (lf 62125695672361)) (node (lf 15638257831) (lf 891789696731217932) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 1044946171204337738) (lf 3359031) (lf 3359031))) (node (node (lf 82209907429036952849072136) (lf 9664462864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1663171) (lf 1004400582565707784) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 891794094777827348) (lf 7449927727) (lf 7449927727)) (lf 3342697)) (node (node (lf 12550627475) (lf 113255738097688) (lf 12550627475) (lf 12550627475)) (node (lf 12470512453668972421186) (lf 1004418177033715754) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 1062947375842476068) (lf 16712130803) (lf 16712130803)) (lf 95668450738200))) (node (node (node (lf 1335443) (lf 100066497658934) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 8855220876281263800364) (lf 102816082665643) (lf 102816082665643)) (node (lf 942115) (lf 1098953083654012936) (lf 942115) (lf 942115)) (node (lf 3244301) (lf 1098987168514752560) (lf 3244301) (lf 3244301))) (node (node (lf 11476787339) (lf 1116971880478343184) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 102262903668794) (lf 3422855189) (lf 3422855189)) (node (lf 136905372803303) (lf 8707628891700623392780) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 10403094675) (lf 92361661317144) (lf 10403094675) (lf 10403094675)) (node (lf 118211393151111) (lf 1004421473555382284) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722499121) (lf 8560172037099036901396) (lf 62129722499121) (lf 62129722499121)) (lf 3309943)) (node (node (lf 1269903) (lf 136347764326424) (lf 1269903) (lf 1269903)) (node (lf 16443400389) (lf 122607492530226) (lf 16443400389) (lf 16443400389)) (node (lf 13872496543863466164312) (lf 1098997064119549988) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 136350381572120))) (node (node (node (lf 13221568645) (lf 13825761358) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 1116987273641672748) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929278100447367282850) (lf 972852292208689160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 1062977062656868400) (lf 3391773) (lf 3391773))) (node (node (lf 11611021453) (lf 7895963147455695224848) (lf 11611021453) (lf 11611021453)) (node (lf 12282290327) (lf 16643981408) (lf 12282290327) (lf 12282290327)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 10000416900) (lf 1116985074618007576) (lf 10000416900) (lf 10000416900)) (node (lf 1941707) (lf 1099000914557960212) (lf 1941707) (lf 1941707)) (node (lf 7852679219) (lf 801731996492808228) (lf 7852679219) (lf 7852679219)) (lf 3408255)) (node (node (lf 1368227) (lf 95665833492508) (lf 1368227) (lf 1368227)) (node (lf 65426915254355) (lf 1004421477447696454) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255135803) (lf 9002812839971183280166) (lf 8255135803) (lf 8255135803)) (lf 117658683621404))) (node (node (node (lf 13355835527) (lf 113260637192270) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906676933) (lf 1098953083654373384) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 8707908135768241799218) (lf 3162407) (lf 3162407))) (node (node (lf 11745222791) (lf 783705506442493968) (lf 11745222791) (lf 11745222791)) (node (lf 16845856947) (lf 136347764326496) (lf 16845856947) (lf 16845856947)) (node (lf 13429788193594314408036) (lf 1044916484390027284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 48929945346057) (lf 12214255640) (lf 48929945346057) (lf 48929945346057)) (node (lf 1071978770998051014) (lf 122606686961702) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 1098971775351734308) (lf 2007157) (lf 2007157)) (lf 774708755769425936)) (node (node (lf 100617059360903) (lf 136347495694364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777753) (lf 1044957723592818776) (lf 1777753) (lf 1777753)) (node (lf 974943) (lf 1098971775351783466) (lf 974943) (lf 974943)) (lf 11275624488)))) (node (node (node (node (lf 1106053) (lf 107213927219244) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 8559955857719852957704) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 1098976173398310960) (lf 3285391) (lf 3285391))) (node (node (lf 92368641532036) (lf 79166716444688) (lf 92368641532036) (lf 92368641532036)) (node (lf 11216124826914795126824) (lf 927841587118587958) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577781927) (lf 1062926485121433612) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 8707908156658962727000) (lf 3522871) (lf 3522871))) (node (node (lf 9731948684) (lf 8855364976076177129488) (lf 9731948684) (lf 9731948684)) (node (lf 178125514752004) (lf 1004421473286946824) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194319) (lf 1044916484390125588) (lf 16175194319) (lf 16175194319)) (lf 3342701)) (node (node (lf 10477894764999764770828) (lf 117654187327512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16309215443) (lf 122608700391472) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 1044942872669356068) (lf 16577880279) (lf 16577880279)) (lf 102265520603160))) (node (node (node (lf 872488965) (lf 1116999922186387510) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 113261241024556) (lf 102816082649227) (lf 102816082649227)) (node (lf 1990885) (lf 7969741112153366380552) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 1062960569982206000) (lf 3408145) (lf 3408145))) (node (node (lf 1155085) (lf 783705503086903312) (lf 1155085) (lf 1155085)) (node (lf 169332575715348) (lf 13825163342) (lf 169332575715348) (lf 169332575715348)) (node (lf 136904835899561) (lf 76971183046668) (lf 136904835899561) (lf 136904835899561)) (lf 3227975)) (node (node (lf 14161207443) (lf 6442680344) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575395639430) (lf 1004393986301149204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225344864161882050265136) (lf 8560199058696801173524) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3449251)) (node (node (lf 122056126677134) (lf 1080956277062172700) (lf 122056126677134) (lf 122056126677134)) (node (lf 2007257) (lf 1062972119552196658) (lf 2007257) (lf 2007257)) (node (lf 16712130793) (lf 765703199339659302) (lf 16712130793) (lf 16712130793)) (lf 8322048024))) (node (node (node (lf 882786900221427845) (lf 1597530) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59926672416781) (lf 1080958476891324460) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047258181) (lf 7231925392399170682888) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7969876243231931924530) (lf 3522845) (lf 3522845))) (node (node (lf 1140973575) (lf 756683910557270032) (lf 1140973575) (lf 1140973575)) (node (lf 2039991) (lf 16644014200) (lf 2039991) (lf 2039991)) (node (lf 16040943819) (lf 1062926485121794060) (lf 16040943819) (lf 16040943819)) (lf 3293521)) (node (node (lf 5838675991) (lf 963864884028997656) (lf 5838675991) (lf 5838675991)) (node (lf 1613965) (lf 14965669924) (lf 1613965) (lf 1613965)) (node (lf 8255332403) (lf 972868784883023908) (lf 8255332403) (lf 8255332403)) (lf 3539327)) (node (node (lf 88255274378863047984037892) (lf 1080966172666970140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834326425623) (lf 1004418179181199434) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 8560199068592405823526) (lf 68727732084845) (lf 68727732084845)) (lf 13087014940))) (node (node (node (lf 1122313) (lf 117658683703382) (lf 1122313) (lf 1122313)) (node (lf 96218677297294) (lf 11677958190) (lf 96218677297294) (lf 96218677297294)) (node (lf 7449944167) (lf 666609713080860684) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 8707755023276515573828) (lf 3309867) (lf 3309867))) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 14965792804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13429788193594314358828) (lf 747678905225494548) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3490145)) (node (node (lf 10330320810210796666888) (lf 927843783054671896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8781650092016033906830) (lf 1004413778718703654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131109) (lf 111055640854564) (lf 8121131109) (lf 8121131109)) (lf 13087408144)) (node (node (lf 8486285992611741450374) (lf 6420241649148895789096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66526963769369) (lf 1099005867393450088) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056431) (lf 7453367404769078444074) (lf 2056431) (lf 2056431)) (lf 963877533915988008)))) (node (node (node (node (lf 1597573) (lf 94568939749420) (lf 1597573) (lf 1597573)) (node (lf 25841543503883) (lf 9150548923247225389096) (lf 25841543503883) (lf 25841543503883)) (node (lf 106390194929471083827036192) (lf 765686706262540296) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3350935) (lf 972885277557686320) (lf 3350935) (lf 3350935))) (node (node (lf 5033271307) (lf 819734300642705424) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 66528037642343) (lf 8707610877302113878028) (lf 66528037642343) (lf 66528037642343)) (lf 3506491)) (node (node (lf 1812111379) (lf 79171280388112) (lf 1812111379) (lf 1812111379)) (node (lf 1876165) (lf 1004384090159480844) (lf 1876165) (lf 1876165)) (node (lf 16040911055) (lf 7305712375291212873748) (lf 16040911055) (lf 16040911055)) (lf 3441009)) (node (node (lf 270359) (lf 131948912263192) (lf 270359) (lf 270359)) (node (lf 1089988771729391762) (lf 122609640030256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1098987168514752548) (lf 16577650871) (lf 16577650871)) (lf 1597464))) (node (node (node (lf 1409392645) (lf 927843788759089210) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 136350985551916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1990887) (lf 8560054936911655288840) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 129749620490288) (lf 3326229) (lf 3326229))) (node (node (lf 9887580933094851559428) (lf 79171279880208) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633159703) (lf 13825441870) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080992019110461608) (lf 1098955282677366796) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 774711497837576216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 50033081278475) (lf 1004410478975811604) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507192107241) (lf 1098959680724140052) (lf 132507192107241) (lf 132507192107241)) (lf 3375485)) (node (node (lf 2214797329) (lf 927836086473162780) (lf 2214797329) (lf 2214797329)) (node (lf 16443449493) (lf 122608700489796) (lf 16443449493) (lf 16443449493)) (node (lf 16712016089) (lf 891803990382477350) (lf 16712016089) (lf 16712016089)) (lf 107213926793244))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 15906218155) (lf 819750796135940142) (lf 15906218155) (lf 15906218155)) (node (lf 7315693605) (lf 882780299124572168) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 9002902918560800620594) (lf 3473695) (lf 3473695))) (node (node (lf 5301723143) (lf 94567664025616) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 9150666037728258162766) (lf 1531963) (lf 1531963)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (lf 3342675)) (node (node (lf 84023517546404981246148614) (lf 837765192095219736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1695823) (lf 122609103093796) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 93461709930532) (lf 16443662547) (lf 16443662547)) (lf 94568939282476)) (node (node (lf 56628540203047) (lf 16107044892) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441649815) (lf 122610042732624) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438235534573676) (lf 8707908129171172032550) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 136352529055772))) (node (node (node (lf 9739988966106397196292) (lf 10939760730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071952929991475342) (lf 95665833902126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449927751) (lf 8559955859918876213260) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 1044942872669454404) (lf 3506479) (lf 3506479))) (node (node (lf 26939175854089) (lf 819734305340571664) (lf 26939175854089) (lf 26939175854089)) (node (lf 516151) (lf 122610042732607) (lf 516151) (lf 516151)) (node (lf 132507057823917) (lf 8707610881700160389140) (lf 132507057823917) (lf 132507057823917)) (lf 3260771)) (node (node (lf 10330573015638421438472) (lf 13825064984) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 62128917192721) (lf 1044957720237375526) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114405) (lf 127550328537124) (lf 16712114405) (lf 16712114405)) (lf 1080953530431176720)) (node (node (lf 26940786663461) (lf 9150359772062875484200) (lf 26940786663461) (lf 26940786663461)) (node (lf 16711885015) (lf 630578717843881992) (lf 16711885015) (lf 16711885015)) (node (lf 137455464202462) (lf 8560199070791429079082) (lf 137455464202462) (lf 137455464202462)) (lf 1116985077504344104))))) (node (node (node (node (node (lf 90117) (lf 11543085091) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 9150368779262130241576) (lf 57727112241161) (lf 57727112241161)) (node (lf 12765696389844702937114) (lf 8707493781512778776584) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658034785) (lf 9003074050948594499626) (lf 8658034785) (lf 8658034785))) (node (node (lf 92918464454791) (lf 10939760736) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688745) (lf 8855274924974350483510) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040927463) (lf 76969035464716) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 9003074065242245660740) (lf 3309873) (lf 3309873))) (node (node (lf 44533509398537) (lf 113259361976336) (lf 44533509398537) (lf 44533509398537)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 9002776801278559600660) (lf 7584211023) (lf 7584211023)) (lf 3211625)) (node (node (lf 3959644179) (lf 16643981336) (lf 3959644179) (lf 3959644179)) (node (lf 50033618214931) (lf 1004410480452206634) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 97861903990820) (lf 8121147447) (lf 8121147447)) (lf 13086457880))) (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1080956277868068904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 843843) (lf 972852292208590856) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 972886377069330480) (lf 3326217) (lf 3326217))) (node (node (lf 10403029131) (lf 79170877194256) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 12483264570) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 13282196222757368004648) (lf 765688907835981836) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195205)) (node (node (lf 5570256915) (lf 9150666003643397701648) (lf 5570256915) (lf 5570256915)) (node (lf 12027664488512300269574) (lf 1004410478438940684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856913489) (lf 9002812830075578630164) (lf 62129856913489) (lf 62129856913489)) (lf 3277173)) (node (node (lf 778263) (lf 8322285592) (lf 778263) (lf 778263)) (node (lf 1728709) (lf 134155384815664) (lf 1728709) (lf 1728709)) (node (lf 70926621024345) (lf 134148203872292) (lf 70926621024345) (lf 70926621024345)) (lf 13087014936))) (node (node (node (lf 4630814725) (lf 1116999922454822970) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925283) (lf 909801896485978120) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1044953867785797680) (lf 3490073) (lf 3490073))) (node (node (lf 9731940491) (lf 6420223621556246741008) (lf 9731940491) (lf 9731940491)) (node (lf 12282388647) (lf 16107044954) (lf 12282388647) (lf 12282388647)) (node (lf 7315742795) (lf 7969876222341210996748) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 1677893637) (lf 92365016858648) (lf 1677893637) (lf 1677893637)) (node (lf 1663173) (lf 1004421474092253204) (lf 1663173) (lf 1663173)) (node (lf 16175169768) (lf 9003074038853966594068) (lf 16175169768) (lf 16175169768)) (lf 3539325)) (node (node (lf 319523) (lf 95663954444316) (lf 319523) (lf 319523)) (node (lf 1098997070428668052) (lf 1099000917779185732) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389615707) (lf 1044926379994775590) (lf 8389615707) (lf 8389615707)) (lf 1335324))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 837765194645454894) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443580645) (lf 8707754990291166740488) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 1062947375842721842) (lf 3227941) (lf 3227941))) (node (node (lf 13892722831) (lf 9150359758868735950864) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957843482) (lf 136347495694426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68727060930661) (lf 891794094777729044) (lf 68727060930661) (lf 68727060930661)) (lf 3391835)) (node (node (lf 14429905047) (lf 1080959575597105176) (lf 14429905047) (lf 14429905047)) (node (lf 100949364644900102929465358) (lf 129757338239012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 972870983906312228) (lf 16846315699) (lf 16846315699)) (lf 107212047581200)) (node (node (lf 100617059377319) (lf 1117010363385823260) (lf 100617059377319) (lf 100617059377319)) (node (lf 9076798002144061571222) (lf 1044957723190165586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007727) (lf 972870983906361386) (lf 1007727) (lf 1007727)) (lf 878301994170105896)))) (node (node (node (node (lf 155655) (lf 927836092177694764) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 778327) (lf 666607514862911496) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 972875381952888880) (lf 3195139) (lf 3195139))) (node (node (lf 756683911430455428) (lf 131952335093872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672337) (lf 131953610063926) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040911047) (lf 76971182948364) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 1062968266563715152) (lf 3408183) (lf 3408183))) (node (node (lf 79724190736521) (lf 131951059927056) (lf 79724190736521) (lf 79724190736521)) (node (lf 1728707) (lf 1004410478170505224) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 909808493555744788) (lf 7449731119) (lf 7449731119)) (lf 3178861)) (node (node (lf 12550627467) (lf 113256140750872) (lf 12550627467) (lf 12550627467)) (node (lf 12470404365078690807826) (lf 1044957720505810986) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 1098976173398310948) (lf 16712130791) (lf 16712130791)) (lf 107214061027352))) (node (node (node (lf 1597587) (lf 107214598307894) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 100067101294636) (lf 96218878664843) (lf 96218878664843)) (node (lf 106994141370981130044981282) (lf 747672308155727880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 111056043720752) (lf 3293453) (lf 3293453))) (node (node (lf 11476885643) (lf 79173158895632) (lf 11476885643) (lf 11476885643)) (node (lf 7852154917) (lf 9150666026733141884986) (lf 7852154917) (lf 7852154917)) (node (lf 132506789404841) (lf 9002776796880513089548) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 12013707411) (lf 95660598853656) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575865442498) (lf 1044957718492545036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 70926084153425) (lf 8707745989688981749780) (lf 70926084153425) (lf 70926084153425)) (lf 3375481)) (node (node (lf 1237135) (lf 774711497837576220) (lf 1237135) (lf 1237135)) (node (lf 14161584277) (lf 1004418177570586674) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259417176) (lf 1062977062656868388) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 136352529055768))) (node (node (node (lf 10000375941) (lf 13826023502) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1080958476085887020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1876069) (lf 1044909887320358920) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 1099005860212703280) (lf 3440925) (lf 3440925))) (node (node (lf 11610988677) (lf 756683908678221840) (lf 11610988677) (lf 11610988677)) (node (lf 16577388711) (lf 1015904) (lf 16577388711) (lf 16577388711)) (node (lf 16846266603) (lf 8560199054298754662412) (lf 16846266603) (lf 16846266603)) (lf 3539279)) (node (node (lf 1237015) (lf 92367298560024) (lf 1237015) (lf 1237015)) (node (lf 1663117) (lf 122606686879780) (lf 1663117) (lf 1663117)) (node (lf 7986896979) (lf 882796790993436708) (lf 7986896979) (lf 7986896979)) (lf 3441023)) (node (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 48934106587159) (lf 1044957722384859206) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315707) (lf 882796791798988838) (lf 16846315707) (lf 16846315707)) (lf 117660831105052))) (node (node (node (lf 11208417415) (lf 1080977171206242382) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 11677728814) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 9003056040948131495986) (lf 3309863) (lf 3309863))) (node (node (lf 13892706439) (lf 8855220860888101011472) (lf 13892706439) (lf 13892706439)) (node (lf 12550758555) (lf 1117024657305698416) (lf 12550758555) (lf 12550758555)) (node (lf 13429734148749317144620) (lf 1062930883167944724) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408225)) (node (node (lf 48930482233365) (lf 100062001020952) (lf 48930482233365) (lf 48930482233365)) (node (lf 999912930287337614) (lf 1004400584578973734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131123) (lf 97859890708516) (lf 8121131123) (lf 8121131123)) (lf 819744752043212816)) (node (node (lf 127005875364007) (lf 8322285596) (lf 127005875364007) (lf 127005875364007)) (node (lf 66526963769431) (lf 1062972122102333528) (lf 66526963769431) (lf 66526963769431)) (node (lf 909375) (lf 801734197529428010) (lf 909375) (lf 909375)) (lf 13087604776)))) (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 11275305000) (lf 15637749897) (lf 15637749897)) (node (lf 70925010280529) (lf 8707529810309797806088) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293443) (lf 891820483057057840) (lf 3293443) (lf 3293443))) (node (node (lf 1138699) (lf 756683904919994384) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 1080963973644025910) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15503777959) (lf 1098955282677268492) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 9003074085033454960744) (lf 3359035) (lf 3359035))) (node (node (lf 9731948680) (lf 9150512881256066826256) (lf 9731948680) (lf 9731948680)) (node (lf 1459221259480481796) (lf 1044957718224109576) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 1062930883168043028) (lf 16175194287) (lf 16175194287)) (lf 3285391)) (node (node (lf 1279039888305635348) (lf 1080981565829988376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14430134419) (lf 122608834625584) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 1062957271447273508) (lf 16577880247) (lf 16577880247)) (lf 107214866432024))) (node (node (node (lf 1409359877) (lf 100066497888310) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 117659287601196) (lf 129205167055019) (lf 129205167055019)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1098989367538040880) (lf 3457297) (lf 3457297))) (node (node (lf 15944059559947) (lf 819734300642738192) (lf 15944059559947) (lf 15944059559947)) (node (lf 169332575600660) (lf 13825212494) (lf 169332575600660) (lf 169332575600660)) (node (lf 136905372803241) (lf 972854491231944716) (lf 136905372803241) (lf 136905372803241)) (lf 3260743)) (node (node (lf 12013756563) (lf 131948911755288) (lf 12013756563) (lf 12013756563)) (node (lf 8486466157489704943750) (lf 1004396185324437524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 111225898279995991998988336) (lf 9002920916466635718676) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506553)) (node (node (lf 2214830105) (lf 1116985074618007580) (lf 2214830105) (lf 2214830105)) (node (lf 1777813) (lf 1099000916571226162) (lf 1777813) (lf 1777813)) (node (lf 136905641238745) (lf 8707628905994274553894) (lf 136905641238745) (lf 136905641238745)) (lf 13087244312))) (node (node (node (lf 1105927) (lf 1335392) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1116987273910353964) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047258149) (lf 801715505831755784) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 8560172053591711318066) (lf 3359007) (lf 3359007))) (node (node (lf 3154255887) (lf 6420241635954756255760) (lf 3154255887) (lf 3154255887)) (node (lf 16711606441) (lf 9150548944137946316878) (lf 16711606441) (lf 16711606441)) (node (lf 16040943787) (lf 1098955282677628940) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 3691175955) (lf 1080958476085461016) (lf 3691175955) (lf 3691175955)) (node (lf 15906414733) (lf 122607492284452) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 1044926379994693668) (lf 7718199347) (lf 7718199347)) (lf 89619861889040)) (node (node (lf 1368103) (lf 13825064988) (lf 1368103) (lf 1368103)) (node (lf 65426781003799) (lf 1004421477716131914) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926889558125) (lf 1044926379995037734) (lf 70926889558125) (lf 70926889558125)) (lf 131952334995484))) (node (node (node (lf 13745036271623) (lf 117660831187030) (lf 13745036271623) (lf 13745036271623)) (node (lf 130853629149350) (lf 9150512897748741242926) (lf 130853629149350) (lf 130853629149350)) (node (lf 7986815079) (lf 6272559594774731063308) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 909834882237677636) (lf 3326251) (lf 3326251))) (node (node (lf 9346855575561) (lf 819734303461523472) (lf 9346855575561) (lf 9346855575561)) (node (lf 1532077) (lf 122606687084582) (lf 1532077) (lf 1532077)) (node (lf 16175177963) (lf 6567788569145960087572) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 10330573015638421454868) (lf 102261024309272) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 62128917192783) (lf 122606687223846) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 5369102372) (lf 8389566565) (lf 8389566565)) (lf 927831143100301328)) (node (node (lf 8486322021408760414342) (lf 94569274638376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1549304248956297302) (lf 1099008066416705644) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2023663) (lf 882798990822244394) (lf 2023663) (lf 2023663)) (lf 92369916264488)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 1080956277062631464) (lf 58827026571307) (lf 58827026571307)) (node (lf 843877) (lf 74770012209160) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1044942872669356080) (lf 3178761) (lf 3178761))) (node (node (lf 2885902347) (lf 837748699420622864) (lf 2885902347) (lf 2885902347)) (node (lf 133603213631667) (lf 1080963974449463350) (lf 133603213631667) (lf 133603213631667)) (node (lf 66528037642281) (lf 9002758782482003574796) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 3422724115) (lf 1116971880478883856) (lf 3422724115) (lf 3422724115)) (node (lf 1613957) (lf 122604942032908) (lf 1613957) (lf 1613957)) (node (lf 16040911023) (lf 801722102901522452) (lf 16040911023) (lf 16040911023)) (lf 3457393)) (node (node (lf 221207) (lf 136347495645208) (lf 221207) (lf 221207)) (node (lf 1777875) (lf 122610042732592) (lf 1777875) (lf 1777875)) (node (lf 9150697582724241866934) (lf 1044946171204288548) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 113262784528408))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 11543740460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1892547) (lf 8707628889501600137224) (lf 1892547) (lf 1892547)) (node (lf 3326231) (lf 134148203872304) (lf 3326231) (lf 3326231))) (node (node (lf 9887652990688889487364) (lf 1080943082922541072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437260579116744491030) (lf 14362083414) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117020816129425576) (lf 8560090967907697573900) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195211)) (node (node (lf 1220629) (lf 783718697226534936) (lf 1220629) (lf 1220629)) (node (lf 12175328513094792527882) (lf 1004411578487455764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507124990184) (lf 8560262109091584475156) (lf 132507124990184) (lf 132507124990184)) (lf 3391869)) (node (node (lf 6509830169) (lf 1080958476085461020) (lf 6509830169) (lf 6509830169)) (node (lf 2007237) (lf 1004418178778546244) (lf 2007237) (lf 2007237)) (node (lf 1121531563521933528) (lf 909818389160394790) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 100066497314844))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 8855256906177794457646) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8560199075189475590194) (lf 3490079) (lf 3490079))) (node (node (lf 5301985295) (lf 7600833256674315042832) (lf 5301985295) (lf 5301985295)) (node (lf 67623924883483) (lf 1080981565830070358) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224444023324234301610) (lf 747678904554389524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)) (node (node (lf 12282159251) (lf 11677319192) (lf 12282159251) (lf 12282159251)) (node (lf 44535523139655) (lf 14965932068) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 801734195516096548) (lf 16443662515) (lf 16443662515)) (lf 102265520676922)) (node (node (lf 88858040197222780681601030) (lf 16643981340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 135804250415255) (lf 127558314950736) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711438235534524524) (lf 882798990016774186) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 10939760668))) (node (node (node (lf 9740061023700435124228) (lf 131952334995552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189365801) (lf 9150666020136072118318) (lf 26941189365801) (lf 26941189365801)) (node (lf 7986798663) (lf 8707529812508821061644) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 1062957271447371844) (lf 3522863) (lf 3522863))) (node (node (lf 18143082815497) (lf 102264245534736) (lf 18143082815497) (lf 18143082815497)) (node (lf 516143) (lf 127558314950719) (lf 516143) (lf 516143)) (node (lf 16175177901) (lf 9002758786880050085908) (lf 16175177901) (lf 16175177901)) (lf 3309923)) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (node (lf 1513271052884099088) (lf 1062972118746890278) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136355885498596) (lf 129749620228132) (lf 136355885498596) (lf 136355885498596)) (lf 1116982327450206224)) (node (node (lf 22542605918217) (lf 774711503206318120) (lf 22542605918217) (lf 22542605918217)) (node (lf 16644776150) (lf 6567671468958578475016) (lf 16644776150) (lf 16644776150)) (node (lf 8658067577) (lf 1044928579018293290) (lf 8658067577) (lf 8658067577)) (lf 1116999921246863400))))) (node (node (node (node (node (lf 286725) (lf 11544059948) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 882803388063301680) (lf 8657969249) (lf 8657969249))) (node (node (lf 92918464454789) (lf 1117024657037197347) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 113261912113206) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577798375) (lf 801717702841630732) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 1044943972181082182) (lf 3375413) (lf 3375413))) (node (node (lf 82208726765350394861289480) (lf 117657408552976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1614019) (lf 74771018940424) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 801722100888240148) (lf 7584210991) (lf 7584210991)) (lf 3228009)) (node (node (lf 6107389979) (lf 1015832) (lf 6107389979) (lf 6107389979)) (node (lf 63227757748243) (lf 1004411579963850794) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 972875381952888868) (lf 7986667575) (lf 7986667575)) (lf 92369915805720))) (node (node (node (lf 1335435) (lf 927848737836482614) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1116985074887098408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 942187) (lf 1044909887320260616) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 1044943972181000240) (lf 3178765) (lf 3178765))) (node (node (lf 11476770955) (lf 79171279847440) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 1080966172667281466) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 13282196226605860044840) (lf 7969759128750899150860) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227973)) (node (node (lf 5570453523) (lf 1080943083728535568) (lf 5570453523) (lf 5570453523)) (node (lf 12027736546106338197510) (lf 1004411577950584844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695761) (lf 882786896194338836) (lf 62129722695761) (lf 62129722695761)) (lf 3309941)) (node (node (lf 86441664369572614215221262) (lf 1117024657037197336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 2007251) (lf 1004410480989077554) (lf 2007251) (lf 2007251)) (node (lf 13872528070710259515496) (lf 1044953867785797668) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 131952334995480))) (node (node (node (lf 9463472261) (lf 102265521143866) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 94564443177004) (lf 59926672416811) (lf 59926672416811)) (node (lf 1990851) (lf 74772159791112) (lf 1990851) (lf 1990851)) (node (lf 3244315) (lf 1062968266563715120) (lf 3244315) (lf 3244315))) (node (node (lf 11610988683) (lf 6862945479326081286160) (lf 11610988683) (lf 11610988683)) (node (lf 12282388631) (lf 16643981402) (lf 12282388631) (lf 12282388631)) (node (lf 7315742763) (lf 8707745985290935238668) (lf 7315742763) (lf 7315742763)) (lf 3408207)) (node (node (lf 1946329093) (lf 92365419511832) (lf 1946329093) (lf 1946329093)) (node (lf 15906463941) (lf 1044957719029415956) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 765703198936973348) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 352291) (lf 1080959575597105180) (lf 352291) (lf 352291)) (node (lf 1761367) (lf 1004413780866187334) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1062940778772693030) (lf 8389615675) (lf 8389615675)) (lf 1597468))) (node (node (node (lf 13355786375) (lf 1335420) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 9150422825756193669166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638241477) (lf 972852292208951304) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 1098976173398556722) (lf 3309861) (lf 3309861))) (node (node (lf 11745222795) (lf 774698309066784784) (lf 11745222795) (lf 11745222795)) (node (lf 12550824107) (lf 1117024657037197408) (lf 12550824107) (lf 12550824107)) (node (lf 68727060930605) (lf 81369229459476) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 963870385950048390) (lf 1116988373152940056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100949364644900102929432590) (lf 134155384815652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 1044928579017981988) (lf 16309182643) (lf 16309182643)) (lf 89619861569552)) (node (node (lf 96218610196615) (lf 6443188252) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007711) (lf 1044928579018031146) (lf 1007711) (lf 1007711)) (lf 837761900606865448)))) (node (node (node (node (lf 286727) (lf 94568939470892) (lf 286727) (lf 286727)) (node (lf 11342766217) (lf 11275075624) (lf 11342766217) (lf 11342766217)) (node (lf 778319) (lf 6567707497755597504520) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 1044932977064558640) (lf 3219847) (lf 3219847))) (node (node (lf 92368171745412) (lf 131954482577520) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695639569) (lf 136351656640566) (lf 62125695639569) (lf 62125695639569)) (node (lf 16040911015) (lf 972854491231846412) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1098997064119550032) (lf 3424567) (lf 3424567))) (node (node (lf 79724123619464) (lf 136349106503696) (lf 79724123619464) (lf 79724123619464)) (node (lf 1613893) (lf 1004411577682149384) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 81369229557780) (lf 16175194347) (lf 16175194347)) (lf 3244397)) (node (node (lf 102264984453258) (lf 1117005965339246616) (lf 102264984453258) (lf 102264984453258)) (node (lf 12470512451469747699730) (lf 1062972119015325738) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 107757508788260) (lf 16712130775) (lf 16712130775)) (lf 100066497314840))) (node (node (node (lf 7158066364012550996100) (lf 1080963977066709046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 8855256905078282829868) (lf 129204361732267) (lf 129204361732267)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 972888576092618800) (lf 3326221) (lf 3326221))) (node (node (lf 13624500363) (lf 756683904920027152) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 1080966173472718906) (lf 7852154901) (lf 7852154901)) (node (lf 136905372803301) (lf 801717702841729036) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)) (node (node (lf 14161191059) (lf 229400) (lf 14161191059) (lf 14161191059)) (node (lf 963883583311200390) (lf 1099000914021089292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454063665) (lf 9002893894868871446548) (lf 62129454063665) (lf 62129454063665)) (lf 3408249)) (node (node (lf 1826967) (lf 783718697226534940) (lf 1826967) (lf 1826967)) (node (lf 16443400341) (lf 1004421476105519154) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710125199448) (lf 1099005860212703268) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 8321785880))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1116987273641721900) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315726437) (lf 1062924286098276360) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 1099008059235991600) (lf 3473693) (lf 3473693))) (node (node (lf 774698310208405636) (lf 8855193839290336739344) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107986125593821334) (lf 136355548954736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906726091) (lf 972854491232206860) (lf 15906726091) (lf 15906726091)) (lf 3211601)) (node (node (lf 1677910023) (lf 783720896249823256) (lf 1677910023) (lf 1677910023)) (node (lf 15906463885) (lf 122606955348004) (lf 15906463885) (lf 15906463885)) (node (lf 7986896947) (lf 909818389160312868) (lf 7986896947) (lf 7986896947)) (lf 3473791)) (node (node (lf 1466531) (lf 1080963973643681820) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1062972120894373958) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250171) (lf 8560172046994641551398) (lf 16846250171) (lf 16846250171)) (lf 10939482140))) (node (node (node (lf 13355901063) (lf 113260637421646) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 131953073193006) (lf 131403384971407) (lf 131403384971407)) (node (lf 1099008067021611204) (lf 8707908112678497615880) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326247) (lf 9003074055346641010738) (lf 3326247) (lf 3326247))) (node (node (lf 13892968591) (lf 9150368766067990708240) (lf 13892968591) (lf 13892968591)) (node (lf 16845856939) (lf 122604673818632) (lf 16845856939) (lf 16845856939)) (node (lf 13429788193594314407980) (lf 1098959680723779604) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440993)) (node (node (lf 48929945329673) (lf 1080963973643681816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1071978770998050958) (lf 1004410480183771174) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 107756703318052) (lf 8389566579) (lf 8389566579)) (lf 837759150552727568)) (node (node (lf 6715398561535624495238) (lf 1117024657037197340) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53332287348761) (lf 1099000919121363032) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138689183988937637950) (lf 8707664936990316838954) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 927833893154439208)))) (node (node (node (node (lf 1204357) (lf 1116987276527599660) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 8855364989270316662824) (lf 127554691580040) (lf 127554691580040)) (node (lf 12987084341976450662432) (lf 9002677715489687502856) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3318163) (lf 107757508788272) (lf 3318163) (lf 3318163))) (node (node (lf 1812045835) (lf 774698303697911824) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 1116992771199860790) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076870068535266164902) (lf 747674507178983436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)) (node (node (lf 9731932296) (lf 8855401004873196158992) (lf 9731932296) (lf 9731932296)) (node (lf 1459221259480481796) (lf 1062972116733624328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 1098959680723877908) (lf 16040943823) (lf 16040943823)) (lf 3375473)) (node (node (lf 1279039888305635340) (lf 117656066375704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16309182611) (lf 122609103093808) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 1098986069003108388) (lf 16577781975) (lf 16577781975)) (lf 286744))) (node (node (node (lf 2483101701) (lf 107214598537270) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 11543511084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1876131) (lf 8707610875103090622472) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 118753162035248) (lf 3490065) (lf 3490065))) (node (node (lf 15944059559941) (lf 837748699420655632) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 1117024664621465828) (lf 1044912086343614476) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511)) (node (node (lf 14161240211) (lf 136347495137304) (lf 14161240211) (lf 14161240211)) (node (lf 1663051) (lf 122605479002132) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991730552880) (lf 1044916484390387732) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3187075)) (node (node (lf 2214830097) (lf 819749693805658140) (lf 2214830097) (lf 2214830097)) (node (lf 16443449541) (lf 1004411581708681284) (lf 16443449541) (lf 16443449541)) (node (lf 16712114409) (lf 801731996492890150) (lf 16712114409) (lf 16712114409)) (lf 92369915805724))) (node (node (node (lf 2617319431) (lf 1597536) (lf 2617319431) (lf 2617319431)) (node (lf 11068262641749675245580) (lf 100067235512366) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7852630117) (lf 8560090965708674318344) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8707746006181656166450) (lf 3408159) (lf 3408159))) (node (node (lf 5301739535) (lf 6715389541134645952528) (lf 5301739535) (lf 5301739535)) (node (lf 2039977) (lf 1117005965339394126) (lf 2039977) (lf 2039977)) (node (lf 16846250187) (lf 8707836057283482812428) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 3691175943) (lf 1116987273641295896) (lf 3691175943) (lf 3691175943)) (node (lf 1941645) (lf 122608700391460) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 1062940778772611108) (lf 16577896691) (lf 16577896691)) (lf 10939293724)) (node (node (lf 30239724216359) (lf 14362001436) (lf 30239724216359) (lf 30239724216359)) (node (lf 103367511432038939215151126) (lf 1044957722653294666) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619436) (lf 1062940778772955174) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 131954482479132))) (node (node (node (lf 22541666230281) (lf 117658683932758) (lf 22541666230281) (lf 22541666230281)) (node (lf 130853629149326) (lf 1080959575597514798) (lf 130853629149326) (lf 130853629149326)) (node (lf 7047274567) (lf 666609713886167052) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 945863679390908484) (lf 3375405) (lf 3375405))) (node (node (lf 26939175854093) (lf 8855256889685120040976) (lf 26939175854093) (lf 26939175854093)) (node (lf 1523884) (lf 122607492390962) (lf 1523884) (lf 1523884)) (node (lf 15906726061) (lf 7453232284685629177876) (lf 15906726061) (lf 15906726061)) (lf 3539297)) (node (node (lf 10330573011789929414664) (lf 1080966172666970136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 53331750412305) (lf 1004418176765280294) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681444) (lf 115454224236580) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89619862077456)) (node (node (lf 8486322024707295297670) (lf 7600833269868454576168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1549304248486510616) (lf 5460866824533992112136) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023647) (lf 8707746001783609655338) (lf 2023647) (lf 2023647)) (lf 1080956280485314600)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 1116985074618466344) (lf 32438747488267) (lf 32438747488267)) (node (lf 876645) (lf 801715503818375176) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1062957271447273520) (lf 3211529) (lf 3211529))) (node (node (lf 5033385995) (lf 9663873040) (lf 5033385995) (lf 5033385995)) (node (lf 133603213598867) (lf 12483035194) (lf 133603213598867) (lf 133603213598867)) (node (lf 13282196226605860044900) (lf 765688905688498188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 5570207763) (lf 1080943082923098128) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 1004393985764278284) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7969795161945964691476) (lf 16040714415) (lf 16040714415)) (lf 3482023)) (node (node (lf 221199) (lf 8322236440) (lf 221199) (lf 221199)) (node (lf 14564352197) (lf 127558314950704) (lf 14564352197) (lf 14564352197)) (node (lf 2039929) (lf 118753162035236) (lf 2039929) (lf 2039929)) (lf 117658683621400))) (node (node (node (lf 4630618117) (lf 107214866694202) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 8855364991469339918380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1892515) (lf 801715503818473480) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 1044950569250865200) (lf 3375385) (lf 3375385))) (node (node (lf 9887652997286160605194) (lf 1116971880478375952) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11437512784544503578662) (lf 131955757547606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117024664621465768) (lf 8707664920497642422284) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3244363)) (node (node (lf 1677893651) (lf 11274616856) (lf 1677893651) (lf 1677893651)) (node (lf 12175328519691862294538) (lf 1004413777510744084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507124990184) (lf 9002983966861419020308) (lf 132507124990184) (lf 132507124990184)) (lf 3416479)) (node (node (lf 6509830161) (lf 1116987273641295900) (lf 6509830161) (lf 6509830161)) (node (lf 1613973) (lf 1004421477313478724) (lf 1613973) (lf 1613973)) (node (lf 2056315) (lf 91264834207782) (lf 2056315) (lf 2056315)) (lf 107214597963804))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 9150404811357684154414) (lf 15906218125) (lf 15906218125)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 9731956875) (lf 7895981161854204739600) (lf 9731956875) (lf 9731956875)) (node (lf 11584834533905444192282) (lf 117656066457686) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1941613) (lf 765693303332306964) (lf 1941613) (lf 1941613)) (lf 3211609)) (node (node (lf 14429642899) (lf 927837185984806936) (lf 14429642899) (lf 14429642899)) (node (lf 61028331806795) (lf 122609640030244) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 882798990016725028) (lf 16577880275) (lf 16577880275)) (lf 10939531331)) (node (node (lf 88859811084653856798556166) (lf 1015836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116066455) (lf 129757338239056) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 891806189405732906) (lf 1056887) (lf 1056887)) (lf 13087244316))) (node (node (node (lf 9740061028098481635332) (lf 131954482479200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189365777) (lf 1080959576402952238) (lf 26941189365777) (lf 26941189365777)) (node (lf 7986798631) (lf 9002677717688710758412) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 1098986069003206724) (lf 3178801) (lf 3178801))) (node (node (lf 26939175837705) (lf 837748701971038224) (lf 26939175837705) (lf 26939175837705)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 15906676909) (lf 765693303735009300) (lf 15906676909) (lf 15906676909)) (lf 3342691)) (node (node (lf 1946378259) (lf 737304) (lf 1946378259) (lf 1946378259)) (node (lf 1513271053890756624) (lf 1099000915765919782) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023543) (lf 134148203610148) (lf 2023543) (lf 2023543)) (lf 1116999919636250640)) (node (node (lf 57727112241189) (lf 95668786282536) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033349713947) (lf 7231754255613330292744) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067569) (lf 1062942977796210730) (lf 8658067569) (lf 8658067569)) (lf 92369916493864))))) (node (node (node (node (node (lf 548869) (lf 11543273516) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 102265856147496) (lf 57727649128485) (lf 57727649128485)) (node (lf 794719) (lf 666607514057605128) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 909824986230177840) (lf 3162371) (lf 3162371))) (node (node (lf 756683911430455428) (lf 1117024659922944112) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055115281) (lf 117659958689846) (lf 26941055115281) (lf 26941055115281)) (node (lf 15638257863) (lf 882782497342259212) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 8707908146763358076998) (lf 3391797) (lf 3391797))) (node (node (lf 82209907429036952849072140) (lf 9664413712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1630403) (lf 122604673695752) (lf 1630403) (lf 1630403)) (node (lf 7449960495) (lf 882786895388868628) (lf 7449960495) (lf 7449960495)) (lf 3309929)) (node (node (lf 85232590957988797898440714) (lf 963883575726948376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 63228026183699) (lf 122606955659306) (lf 63228026183699) (lf 63228026183699)) (node (lf 113038991888536552793096246) (lf 1044932977064558628) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 94568939094040))) (node (node (node (lf 1597579) (lf 963877534855512118) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 95669054717996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 876611) (lf 1062924286098178056) (lf 876611) (lf 876611)) (node (lf 3195149) (lf 1062958370958917680) (lf 3195149) (lf 3195149))) (node (node (lf 13624254603) (lf 1080943082922508304) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1116994970223116346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13282196226605860028456) (lf 8560054939110678544396) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260741)) (node (node (lf 10134659219) (lf 1116971880747565072) (lf 10134659219) (lf 10134659219)) (node (lf 12027736550504384708614) (lf 1004418175020449804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695729) (lf 7969876226739257507860) (lf 62129722695729) (lf 62129722695729)) (lf 3252619)) (node (node (lf 1269911) (lf 131949717749784) (lf 1269911) (lf 1269911)) (node (lf 1728661) (lf 1004411580500721714) (lf 1728661) (lf 1728661)) (node (lf 13872528070710259515480) (lf 1062968266563715108) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 131954482479128))) (node (node (node (lf 10000343173) (lf 107214866972730) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1080958476085837868) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990819) (lf 945830694041813000) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 1098997064119550000) (lf 3375389) (lf 3375389))) (node (node (lf 9731940485) (lf 92368640737296) (lf 9731940485) (lf 9731940485)) (node (lf 16577388723) (lf 16107044960) (lf 16577388723) (lf 16577388723)) (node (lf 7181262891) (lf 8560181039900245147660) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 10182728842672787832836) (lf 1080956277062172696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624713357) (lf 1062972117538930708) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 91262686642212) (lf 7852679251) (lf 7852679251)) (lf 3383707)) (node (node (lf 417827) (lf 1116988373152940060) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 1004418178912763974) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332443) (lf 1098969576328527910) (lf 8255332443) (lf 8255332443)) (lf 113260637044764))) (node (node (node (lf 11208351879) (lf 1597564) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 837765196524503086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443613413) (lf 1044909887320621064) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 9002983983354093436978) (lf 3326245) (lf 3326245))) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 12550824091) (lf 131949717749856) (lf 12550824091) (lf 12550824091)) (node (lf 68726792429613) (lf 972858889278357524) (lf 68726792429613) (lf 68726792429613)) (lf 3318163)) (node (node (lf 48929945346069) (lf 95665833492504) (lf 48929945346069) (lf 48929945346069)) (node (lf 131405532717255) (lf 1004396186532397094) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 1062942977795899428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 756694357259911184)) (node (node (lf 127005338443943) (lf 131948912312348) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 1062942977795948586) (lf 974959) (lf 974959)) (lf 878304193193394216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939520044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 131952670539816) (lf 15637749927) (lf 15637749927)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 1062947375842476080) (lf 3227907) (lf 3227907))) (node (node (lf 92368641532038) (lf 136350381604984) (lf 92368641532038) (lf 92368641532038)) (node (lf 11215841098488869093392) (lf 12214829110) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577781959) (lf 1044912086343516172) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1099008059235991632) (lf 3506487) (lf 3506487))) (node (node (lf 79724123619464) (lf 9664692240) (lf 79724123619464) (lf 79724123619464)) (node (lf 178127595151426) (lf 1004418174752014344) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194343) (lf 972858889278455828) (lf 16175194343) (lf 16175194343)) (lf 3309933)) (node (node (lf 10477894764999764770828) (lf 113258019799064) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12470512453668770955282) (lf 122607492284464) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 972885277557686308) (lf 16712130743) (lf 16712130743)) (lf 107214597963800))) (node (node (node (lf 1089541) (lf 1116992774085738550) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 819749698503360556) (lf 102815948431499) (lf 102815948431499)) (node (lf 1925349) (lf 747672310303211528) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1044946171204288560) (lf 3375377) (lf 3375377))) (node (node (lf 7453250302387237781643) (lf 774698303697944592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852040213) (lf 117661569302606) (lf 7852040213) (lf 7852040213)) (node (lf 132506789388457) (lf 882782497342357516) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 12013723795) (lf 117653515763736) (lf 12013723795) (lf 12013723795)) (node (lf 1035941177349128326) (lf 122605478903828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111225898279995991999184976) (lf 9002902902068126203924) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3424633)) (node (node (lf 1826959) (lf 11274616860) (lf 1826959) (lf 1826959)) (node (lf 1777861) (lf 1044957721042681906) (lf 1777861) (lf 1777861)) (node (lf 16712130805) (lf 1099008059235991588) (lf 16712130805) (lf 16712130805)) (lf 10939760664))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9150666019036560490540) (lf 59926672416805) (lf 59926672416805)) (node (lf 7852597349) (lf 1098953083654111240) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 882803388868755506) (lf 3490077) (lf 3490077))) (node (node (lf 1171471) (lf 9150341744470226436112) (lf 1171471) (lf 1171471)) (node (lf 1499305) (lf 16107143280) (lf 1499305) (lf 1499305)) (node (lf 15906726059) (lf 1044912086343876620) (lf 15906726059) (lf 15906726059)) (lf 3244369)) (node (node (lf 3691192343) (lf 11543085080) (lf 3691192343) (lf 3691192343)) (node (lf 1941701) (lf 4228251684) (lf 1941701) (lf 1941701)) (node (lf 8255332435) (lf 91264834125860) (lf 8255332435) (lf 8255332435)) (lf 3506559)) (node (node (lf 3020234789) (lf 12482723868) (lf 3020234789) (lf 3020234789)) (node (lf 65426781003847) (lf 1099000917913403462) (lf 65426781003847) (lf 65426781003847)) (node (lf 138004951548090) (lf 8707745999584586399782) (lf 138004951548090) (lf 138004951548090)) (lf 10939531292))) (node (node (node (lf 13356032135) (lf 113262784905294) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 1892455) (lf 9003056017858387312648) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 891820483728162884) (lf 3162411) (lf 3162411))) (node (node (lf 7600842263877932630150) (lf 783705508321542160) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845856923) (lf 122605479125012) (lf 16845856923) (lf 16845856923)) (node (lf 13429788191944845590572) (lf 6272640663966070390804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473761)) (node (node (lf 48930482233353) (lf 12482723864) (lf 48930482233353) (lf 48930482233353)) (node (lf 1071978770998018190) (lf 1004411579695415334) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 108856349163556) (lf 8389599349) (lf 8389599349)) (lf 10939924496)) (node (node (lf 8486322024707362447522) (lf 131949717749788) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66526426882073) (lf 1062977070374420584) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056439) (lf 9002812842170206535722) (lf 2056439) (lf 2056439)) (lf 927848736896958504)))) (node (node (node (node (lf 1335429) (lf 1116999921515298860) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8855401018067335692328) (lf 1400875) (lf 1400875)) (node (lf 12987084341976450596896) (lf 747672307484622856) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326211) (lf 945863679390810160) (lf 3326211) (lf 3326211))) (node (node (lf 2885787659) (lf 783705503086870544) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 100063880413238) (lf 1466419) (lf 1466419)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 1204243) (lf 9150548910053085855760) (lf 1204243) (lf 1204243)) (node (lf 1459221259480481796) (lf 1099000913752653832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 7231925398996240449556) (lf 16040943791) (lf 16040943791)) (lf 3408241)) (node (node (lf 1279039888305586188) (lf 6443188248) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 133605092909203) (lf 14965932080) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 108857020432420) (lf 16577781943) (lf 16577781943)) (lf 1335320))) (node (node (node (lf 4630585349) (lf 12483584058) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810658) (lf 131952938975276) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1925351) (lf 765686706665242632) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 127550328799280) (lf 3522833) (lf 3522833))) (node (node (lf 24740957921293) (lf 9663905808) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 136353267253326) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150666052579048063144) (lf 1062926485121531916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663)) (node (node (lf 14161436819) (lf 8321728536) (lf 14161436819) (lf 14161436819)) (node (lf 58829979639883) (lf 1004400583371014164) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279994892218925104) (lf 1062930883168305172) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3219847)) (node (node (lf 6509830173) (lf 11543085084) (lf 6509830173) (lf 6509830173)) (node (lf 14564237461) (lf 1004413780731969604) (lf 14564237461) (lf 14564237461)) (node (lf 16712114393) (lf 882796790993518630) (lf 16712114393) (lf 16712114393)) (lf 94568939094044))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (node (lf 11611234445) (lf 819750795733286958) (lf 11611234445) (lf 11611234445)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 9002893911361545863218) (lf 3440927) (lf 3440927))) (node (node (lf 5301723147) (lf 6862963493724590800912) (lf 5301723147) (lf 5301723147)) (node (lf 16644489384) (lf 113258019946574) (lf 16644489384) (lf 16644489384)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155)) (lf 3293523)) (node (node (lf 5838921751) (lf 819750793317302296) (lf 5838921751) (lf 5838921751)) (node (lf 129755929673868) (lf 122608834625572) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846332147) (lf 1098969576328445988) (lf 16846332147) (lf 16846332147)) (lf 92369916026920)) (node (node (lf 56628540153895) (lf 786460) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311441748167) (lf 1099000918181838922) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438235534573684) (lf 8560262118987189125158) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 136350381572124))) (node (node (node (lf 79790579942186610048679940) (lf 10939531354) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130853629116558) (lf 1116988373153349678) (lf 130853629116558) (lf 130853629116558)) (node (lf 7047274535) (lf 6567707499954620760076) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 972885277557784644) (lf 3359023) (lf 3359023))) (node (node (lf 44531361898509) (lf 9150404794865009737744) (lf 44531361898509) (lf 44531361898509)) (node (lf 516155) (lf 122609640030271) (lf 516155) (lf 516155)) (node (lf 16175177957) (lf 8560036929110215540756) (lf 16175177957) (lf 16175177957)) (lf 3162467)) (node (node (lf 10330573015638421454856) (lf 1116994970222805016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 62127843434513) (lf 1004421475300212774) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114419) (lf 118753161773092) (lf 16712114419) (lf 16712114419)) (lf 89619862126608)) (node (node (lf 1384489) (lf 8855211866882985787432) (lf 1384489) (lf 1384489)) (node (lf 1549304248956297240) (lf 630578717038575624) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1958111) (lf 8560181056392919564330) (lf 1958111) (lf 1958111)) (lf 1080956277062393896)))) (node (node (node (node (lf 1335431) (lf 878304194132918326) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 92367299018792) (lf 58827831894059) (lf 58827831894059)) (node (lf 876647) (lf 882780298319003656) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 1098986069003108400) (lf 3227913) (lf 3227913))) (node (node (lf 5033517067) (lf 927820693310210064) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 131953878499386) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 108807751488355205487820840) (lf 7231889365801174908940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 5570224147) (lf 1116971880478933008) (lf 5570224147) (lf 5570224147)) (node (lf 47834057990151) (lf 122604942131212) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 8560090972305744085012) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545)) (node (node (lf 778267) (lf 131948912312344) (lf 778267) (lf 778267)) (node (lf 16443449555) (lf 129749620351024) (lf 16443449555) (lf 16443449555)) (node (lf 70926621122649) (lf 127550328799268) (lf 70926621122649) (lf 70926621122649)) (lf 117660831105048))) (node (node (node (lf 2483200005) (lf 102265520914490) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 927836089560449068) (lf 1417261) (lf 1417261)) (node (lf 1990891) (lf 882780298319101960) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1062964968028782640) (lf 3408153) (lf 3408153))) (node (node (lf 9887652997285959254020) (lf 79173158928400) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512784544503578646) (lf 136353804124246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117024664621449384) (lf 9002812825677532119052) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293515)) (node (node (lf 1946329107) (lf 927833887449874456) (lf 1946329107) (lf 1946329107)) (node (lf 13893197963) (lf 122605479264276) (lf 13893197963) (lf 13893197963)) (node (lf 16175186156) (lf 8707908119275567382548) (lf 16175186156) (lf 16175186156)) (lf 3441021)) (node (node (lf 1335331) (lf 819750793317302300) (lf 1335331) (lf 1335331)) (node (lf 2007189) (lf 1044957722250641476) (lf 2007189) (lf 2007189)) (node (lf 8389615731) (lf 945847186716229670) (lf 8389615731) (lf 8389615731)) (lf 102265520603164))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (node (lf 129753983303820) (lf 819750798014988334) (lf 129753983303820) (lf 129753983303820)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 972875381953134642) (lf 3178789) (lf 3178789))) (node (node (lf 9731956871) (lf 774698307187736592) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957909034) (lf 9150666042126304673878) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68727060930667) (lf 81367081975828) (lf 68727060930667) (lf 68727060930667)) (lf 3277145)) (node (node (lf 12282159239) (lf 95663551791128) (lf 12282159239) (lf 12282159239)) (node (lf 61028331806791) (lf 122610042732580) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 891806189405683748) (lf 16577880243) (lf 16577880243)) (lf 10939760707)) (node (node (lf 88859811120682653817520134) (lf 963883575726948380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798002144061571270) (lf 134155384815696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056879) (lf 909820588183650346) (lf 1056879) (lf 1056879)) (lf 774711505823563816))) (node (node (node (lf 9740061028098951421958) (lf 136350381572192) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688749) (lf 1116988373421981742) (lf 62125695688749) (lf 62125695688749)) (node (lf 6912794663) (lf 747674506507878412) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 9002983993249698086980) (lf 3211569) (lf 3211569))) (node (node (lf 44531361882121) (lf 9150422809263519252496) (lf 44531361882121) (lf 44531361882121)) (node (lf 581699) (lf 1004384089891045384) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 6567806583544469602324) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506535)) (node (node (lf 3959660571) (lf 786456) (lf 3959660571) (lf 3959660571)) (node (lf 1728595) (lf 122606955397162) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 882803388063301668) (lf 8121147507) (lf 8121147507)) (lf 89619862355984)) (node (node (lf 26940786663433) (lf 783718700582027304) (lf 26940786663433) (lf 26940786663433)) (node (lf 12765570287405265141786) (lf 7969624018563054534664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8658067553) (lf 8707836073776157229098) (lf 8658067553) (lf 8658067553)) (lf 107213659013160))))))
set_option maxRecDepth 524288 in
private def p27450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd436945ed8e9a17b237ec7510bd91bee3a485ec8df31d3c2f646f78e9617b232ec7450bd9161e394858689031bfc240442b8df210aa32dc6f70855196637e842a8caf1bec21541a58cb60692329c6590349191632e81a48c77195c0d246178ca606920c3c645030d056631d8158801f185c00746138c26003a307c60f001d182e305800e8c0f181c0074649836e101c20b86eb0e7a19240bf81930e7617142eb86e90e8e1a4c15682e085bb0bdc16e42e185ee0b82171c2f705c51006204840087ab102c1ea4365881a0d9219ec30106790e3e181838e882b101c20a4f4f83923d3a7abc1cb1ead3c8e2328f229e5306f4794466f898e19ba789c5651e253b3617e8ecc9df70bdc77d4ef585fe3bd21b8c41106e108d60e582348473072c11c4237839608da1a0c30906813a9e0e68ea686d710441b5436988220da21b7c41106dd07ce0e481f283df07240f741f5839207d211dc1cb04750a7e0e6829e85470734151439986160e620f6c1c903d90cc6183833087cf103c1f343e5881e0f921f1c40f07c50a9e0e682a68543073415042a5839a0a9211ec1cb04790cce1838332865f0c1c197432b860e0caa196c30706590f7e20783de87c3103c1f04f6f860e3dba764c40f1d913be60e68ef889e307242784f8588c615ea7c1c5130a813e06089806703e13dfe0b98f7d8dda190639886409ef707b40f9848d04e93de613880e901c2021a32ac65503493dde02083149eeb10e42bd468d8e621a327b9c5130a791c9635487249ee317e413781b09edf01bc24983329edb03a4072802c862b0bf418a4f6b887600840f84f6981c23af27b3c0dd03613d9623084ba9ec706dc37a81930ca31a7c3284419880e10627b0c48909753d7e287850d08913d76376872f8e621cba7adc30b060a0f0a3bec7fb0f5601d43be4f59930601d44864f57861213642244f5580c6021a339c69d0ce53d4e00c8021010d3d467a68f4f80c607ca7a6c491091a17e27a5c4a300fa3d2638386218dce18827a3c307090e0cba7a2ce291c660d6c71d4f43839212240f74f4181a6099a15bc47d0a9a0adc21581df0c321bf279fc5fb0ade175a79acf3512a13cf622884a28447071404b82229e7309cc521c51b0a2e11224f1c3c707e925460e28097044d245e48b8f3912a20fac4bf431784960c5a48bcf3b122e0fc455d491793c6290c05b89169e770fbc1f68ac892a324bc45080b712a13ce649a88a9016e255279bc45106293b9626281c5012e3b941138f359d6e1892799c5570ab60bc230ac301098e18543374313807a0c4a337c1c5013e089a18bc457098a0bf40e28097007a089c33783168d531b9c3544f3188ce15ea31cc69d0c71173e21b84390b9d3aa62498ea89e5f141417d828501a6099238bc73b0e7a1c5a796c0e102213cae28284e50a653ca6203860506f2105a793c2fd0627115c1894ee5812e3b92792ceb70cbd3c8e2308d929e4331642948c3e9e3f0c1c208840f06653c762d885f89e37027c1124f199e32117422c8e829e33364c22a8d949e2f08140ff8d4a9e2b35b40fd8db69d1f3c5473d845b1d1d3c5622a84571cf93c4e09b8398857f0be415f4f118c3a1a8a787c03706253c36183806901da0cca33bc7470ced3c2e66f81fb19e13c263758f078e7a192275dc3f11d753c1607081129e0735cc6de81fb188907c60e481f09d5307247544f018302100a77fc505050614d21b6c41101da0db2378c6f30de13bf6025812700593bee2e4818505c13be62b2813705453bde070810c9dbf10ac76f84ee9deb11fc02e83269de73a64778c07b1ddf198430ec7370c393bb6289853e9dd7012c0a44ee98e1a198a773c2091d313b9601880ff01753b8e10382411d313b862158edf8e161cd437b4edd8a4e13aa76dc5251db3130c2754ed780c2017c76ac2eb03613b4e18984ef1da31a94386c7270e1919be33787350d413b3e00d80130111074601e81c5048e117c0e84ecd88b6010418b4ecb8a7217e2764c59902c60f8a763c1a50dc61cf432a4ec582a216040bb8ec38b563b0632186f30e653afe288853e9d7b144c13b4ebb85f2053c2c182c10b561a243a3872a9d733ae4127824d18053ae65fb8251184d024605280cc811f0244008808e89e3122410782c900d607ca276c4f1083a13b2758c127029104a626184ee824f04a409381b086db14741b64e9b882214741b846b9839a3a6a003c00700063ac2336c41106d9186630c866c8d6b1b9c35a46ad8e6a1ae2304c6090d590016002800108ee077275bc7350cdd1abe35786ba9d6b001400184c5044937c6066802302911b5626284c31be1184630886d48e07001c00084750649183630687029d67128c21085748d5f18343574eb189860cea30ac33b0c2a19c235fc6b90e6a1c2a30ac6150d7d19a639a86689d5f11dc2514ead8dde18ce38e863282bf05740b0802c82b7057c0ad802c9d5714fc23085409d5301bc0f94ea782560a8a752c083010a00b2082c0b7020932766548c9d04a6379a654c24f049a09046544ea3990635ec1258d589d43369c6bb825119193a7e6d78d7d04a2324a74ec253049e32e274dc12b0ab60a8a74cc1c103a13a5e74b8e0f0a5a39a274bc5290a4a383274ac06700d606c2188c2fd06212fd674a8bf5006200d46384bf59d2a301c01d8bf49d2b00cc01c803f17ed) (q (ReplayFast.packedGroup 6 0xfb44c150738b02169a09ac14f20d904c609a8131036126564d483eb132941c6024808ca0df004c00d808ca0db180c0dd83f11fb1401e2e585cd1d56112256cc2390a2a401a55bc373156d244e4898ae512460dd456c491392260de41bb8ad49227247c1b98912a0d71474076836e949b29345275069921a41a456647258e4a15d2818c157206141a61bc8ac8a0cf02948324a4d949a0de4471500fa01e0c52832c4cf0471418e11c80a9014a0442830cac9097f24341ba8ab6897b12f421684bea0bf03540da83751fba3ab67568106a0bb03a40f482769ff73fec083505b837a101c084862f0c66185c377816708313c5602280cc81f3101c1f681511e2a106207ac17f05ee06d407c818f01ea03f431d864102e103e632586470c82185c07c8170a0b301540ef50338a3a40ca82bc27103560b3282ac4d70475414e0c9819b02e141460a081b30325413e2e185d8a09b0a14299504b8c861a3a824c6950c7d3f167e28196937b26f40c950478556313a822c0470111410e36386ee9df70a6477d440b82ae102a820c299154140fe095829ea07b058c1f249f9851a0a2c4fc503b882a40e67a085d68817102c17b8585053240de15f86910df93ede2ff8fb683cb09dc0f281e905ad40d67b68276a06703b413b50318b0a0afa817c6e9082d178e2f18ac8a05b011c044902b803a0522390c5fd036a139405b8720a0530a2c51c501b8c8a1b2a7ebc651032926f6327869892ab190431d474f8e86064a2f1d01b12aa27b445e82f3137a139414583790bfe3ca47eb86ef0bc61d3a4aac9551219409e228831492ab406c56682f3033a29240ce8f290dd606dc783818112aa064a812c04b0121408e02580cc9f873f0c0ca501b93b6406c486502185c64084201501ba0362b32810c69d0d31406e2ff83792035407e0c0840092ab05044aa501d8bfe406e3248aa0a033124c0378330a02f08a47c8c0ed1f21405604c803d062a404e05d90118c5a1aaa7d3c13f1f4d403e251900d8c1a1a8a805c0471e1e00b2804c1a90225401e26c866c9f37123c19841919f360642802cf070329400e37186eaa00303540834fff81aa1c827fec5110a813f6e0bf8fda9ff718cc3294ff98dc61b127fbc4191efa05e27f4c50501a61b2c36186370cf61c547f44ff58a0a034c37486ef0cee18cc38d8fe99e5e3fa40834ff38c5a1c427f8c5910bf13fbe28583629fdb157c2fc4feb8a1609927f4c24b0a653f9e2518fe58c1a19827f1c6f108313f8603280889fbf135c11e4fdd8bfe105a77fc6ef0e3618cc3748677051a034c2828eff0e46080c0844fdb8b8a0b8a651c24d19453f6620c8f7d02ed3f5e3028f511e513f560e982149fa709c413b851704753f4633386aa9f9f19dc3174fcd81b60d927d3c17d032506760db8379051602dc7948fa70dde067431981069f9713ec2a14fa18a063e827e4cc8b19460904658429d8b960a727e3c0df02250a760c4829d05e13f16325864102e53f0e37086468e873c1c32a46518ca21d0a7e0c1951f16041a7dfc21704bd3ef603181f09f7714440718ebf02220d343364fb9849236c27dbcf51082d3ed624481f09f67140c1b14fb18b86100a7d7cee909dd3e9e0db8fa69f5b1c7c29a453781920442298c5370bbe14c27d5c1b7082d3ea607082749f4f3ca47d2cf0903293e8e0708f929f4303541b14f9f88c612ea7cec17f03293e6e783863e9f330114787808a9f2f105c7cac6f10e3d3e4e28982749f23147413a4f8f8a16099a7c6c4891e9d3e2e319864c9f1318443534f878b86100238bc7170bb13dee38986fa9ea317647a0c7130dd53cde7948ead02113cae1018d789e370c5478bc6a90cad19ce33986589e2b185c3744f0f80be01840d84f018c26195a772c461096d3b8e0d286f88e43041c29986370e413b4e288836e9d8b170c3734eb39ada116c6be47518bfe10523a7c71b0a651d3628982728e9704dc2b282a48e93175c22a85d88e8f0bf47694745889e3aca39ec1c91ef50ade0e182b68e7707247a8473787de3b1239acf171e291cc62fe8f2a820b06d4082472984963b92393c0371e6d185604f86148e470bec7a0471d85fa3c3a379c4c71e351b9e2048f008dcb114c771426585f60992113c1c5044d08960e28224882f101c20b432185fe0c82193c2ff064d0b0617c82c083bf070c0ef41dd838607720edc1c303b507860e181e084cf0bec133433b86020cea15ec2f905790aee17c82ba85bf0bdc16f469f80820c42187c2fd061d0e36181838c86470bfc191432585fe0c921c4c30307110e2e181838a87ff10241ff44038812100a1b1c40d06c5191634f86448d371a7c34d46918d3e1a4233dc69f0cf518de34f8636834b1bcc0d2464f8de6193a364c6f30d911a7637986e48c6b1bcc31a46438de6190a0acc69d02b1003e34e800e8ccf1a74333462d8d3a18b2311c69d0c45184e37386128da31b9c368462b8dce18aa36bc6e70dad1c6e38e871a8d8f1c7436346db8e621b6a389c73d0e751b8e39e86e28d2b1cf434a46878e7a1a1a32ec7470cb9185e3a386168dc31d1c37046c38e8e1b0a349c7470d251a263a386888dff1c4c39146df8e261b7a0c3c727030d1b3e39386ce8d7b1c9c35e46818e4e1a02314c7270c511b7639b86dc8d9b1cdc366467f8e6e19fa32dc7350cb5181e39a86068da7) (ReplayFast.packedGroup 6 0xfdc5f8899b0b76170c2ef86530bfe0fac49a87ab030206dc3d68be307860f2c1e4813b0326191c37086170cba0d8420147ad881e3c4c1d38baf055a2d12392c40f070215245f18f13175d194e1fb8bf10bea0fa42dd915e87ef2efc06c91590ad20efc1d28b4517c60f1c1e48bcb0d3e1a8435586a70d4a18b436f870d0ca6265c1fb85c30bf63cfc39f872f0b49194e5df8041081e10443298bd506920d2c5ed832b17de2cac21b8457068202b45c5824b098a43541bc84ea8ca710442078f6f16f2070c08e8bbf00820bf43298b2b0132181c029832c8ca710442078f6f16f2070c5df82fd22b217dc1aa8bdb0a760cac5f7846f08ae130c32d838113120dcc4cc45df8822263206cd16f168a45b45f7915915f61014208899d0f5a1ec44c789a3126e06040db872507760e941d88bbf17c62fa40208f27023a0f1c1e586a101ae185c32986e90d8e03641b285df082d03664d18411131e17dc1b9853b134d035e06b80d90c0d1c964d18937036e26748b78b4522da2fbc8ac85f517e211544ca859d0b760ebc1cd8bbf17c6051479383810e4926564d19159081e26a44ca85810c061054376872f0b5545be20785f507660efc4d18be90b7626524c6c98b07d626324cdc99722b217d45f485bb133545b65ed8355035e10444c789a306ea0444455516b855e2d828b4c40f22a5459e207841106560cb421b801b068145961268b9ca2c7103c2088be9078e0cac5e5499b87d6266a8b0c1fb2131457e4d1856f13413fae06d8fea8dbb1b74351515d8822103c4828abb06ea2aba8adc60506f23ca4848cf950a693bee2e490911df54566207897aa2af00c407e824d218e02028aac59d081e0fc480f4b1fa2aa0efc58f5151856a0b5a7ffc6ab0c463ffa8a6c06301193ffe7ff90dca293098c0ee4b1fa2a22ca45958b2d0b42114458f91490e0e1aa48a68314a2ab2c648aa8b2d055e2c6a8aacb19165645542ce804108a20c54351860d163e45228aacb191e62156c59082a9163545468a88b2aa2a70c2c7895151a2a22c7e58d8207163d4456250911500f545468a68451062a1a8c3069149224f103c2ce83fa9fff1a8c30686ab0c461a84304847521fe449c02b84a100f6140c14581b91ffd453e5928f6f163945360218b1aa2970194196514988a2103c20890ab164a3dbc7578b1ca28f11441038fd0a28b130c8a1c457221d45067ae8414a11b42344e9513fa01a1282867c20b219d44f602e81dca27712248915139820202ea89bc2b503b540de2c19036983b1a541704c0d981a0aac1568c06981b30341578c1ca263133c898513585ca0b0c14f5133871a002c1934ee19dc242f2898c2e5047544be11c843703e143f622690fd225b3f9474c512b841635f2894c0990175025604a8606a24b0264892512788ea015c192512589860cea87ac47521e92546262824b12a1448e16181f2a0b311dc82c46598c321962890c4750945447e16182a2a0fb166483e4bfd807600d45fe4f899f120c5288ec1f91d31446e0218f40a23304942a9838ea18b431437c511782da01f288ac28503b9444e26284eea20f441c38784eea22319a40ee510f862a443676884eaa2170c54884cf890719441e3548ecca20b008c14f510384c60a42880c2531d3143fe23a8057094201ec1bb83249dd33ba427550f580ae43d287ec47521f7149425050f980f63d2425050f78a5a128287ac35b06491c0e0898ab48d5f0d6c00386af0e053fce23a84a0825302fc7f98128a1e7018c82250f18c4a1ab419d49118a8204442968101122143be357833aa1db19c431590b2a1d703f444e50e98b6612d2873c037062a3c4403d50e58d6a195a339c4c70ce619ba31dc68d0c75438e306849ea1c3054483990df9d8205ca86ec05700f9436e21f857aa1b30a8414f843921af00740fa50d5812e02ea869c60d0941434626c80ad0479433e29384a0a19b131432d50cb898e0cea7f1cfe30d1d432630886b2a18f3bbc74c50c5881a036c0d250c38b42260a860c49300de07d285fc01b03e942f629284eaa1770194198433d813e131c19e50b9826e15941534fbf81623efa85bc629017542d62268edca167025c05f46298c52198a858c0a5046942be330860d0cc61c34229824f0a4e13ac20f849ea15b11d402b8326a15711d479e50a9890e0cc2853c553024a0e32852c06303d94136282904ca1470bdc2e2865c956b2ad44818ab306ee2422481c37906e6240a55ac90b156a0dd45634fd180860c3c7e88e98a14310e41978396a13f072c0e48272872f0e5c1f34fed8ac63fb215ec58305320af284ec5c50bb1426e20a8f5d0b593fbe06d8feea073170c2ff81b720723f7284cc055006e01f484bcf11062140ee2ff903aa12b037406f802ca12705fc2e282e0a00306f41ba9000a1231a5437d4c6d9c9231b41028daa9e83117c18a45e79e82176a297c6ed0dde1cbc38d85ab0bce14ba77ec0a503963bf2847c5830b492ade55b8acca11b0dcc4ec508b87d20fc41f583df12f542260db81811f4b3e9420a5087829e160c1605085a10a094c1288d78a10b32d41278c8ea10736ac724824d19ad42064bf901f9e762aea750c5c3203d33567508cd504a6093c6594cd59c8a093466a507f89ca176a83ec16307cd3f660dd8fd8a0f7170c7db5079837605da83bd075157e0fc44bd507587d6))) (q (q (ReplayFast.packedGroup 6 0xefc1d9831517862f045de85a1215d043e087891102d60c4c06881c108a600ec5a286650d520ef418a8bb7093e2f02189c10f122205ac01d8b951742130c12983bf06262e8a24fc4c3074e0ef41df8aee82d70d3c01d80d108a617d41df83b30b762cac2908b8b040e2d1433286610d5218340b5831513be2f0c2d0849e971700ec2298b9117362e8c18a8b8b0b421a8c583860d0412129a595c34f0076114c05881af08222cac18a86ab0cce2d145d18b9b0b422e2c0868913172d2e2e02382ab171e2d860958148968b00ec229824d040e3a62595c03b08a62e444ef8bc3177a093410385a115f73f9c74c491195f615a408780b101a217dc2fa8911076616ec2a081af082204444898b5a932b0d6c4ca4b13a01a0c5257dc10f077e2d92442c57509ca129a18bc3170d450c4e08783bd01a211341d3888517a22e545db83030a4e443418948858bea15a408783b30b760ef42fb84dd0a7a03441d38301110a45142928527172d22162268bbb13be2ef45c885470b423b74293870b110a196a577c3010cbe1994354831517762f0c4ef85470cb52b8e3d88b5695c3114c7734add88a63a6256ac40f0822015c02a8ad3979a3dbc5bd49118b421a761d98b5e8bb3133c11d457f88ee11d41c3cb4b1ede2d5a0b5c3151779043e59e810f167e0d6c59f80b101a217dc0d7841112222cd2087cb3d01a22cec087816b16720e1c1a78b46870f10442078f6f16621ec457f8055040600c41d18b410386026418089e9089a130c1c3870121f62cfa1c3c607070e196a0b5cb3d007a034422883150d421ab43548b3b021e10442078f6f1662070c04c830113d22b5432b833b0afe2cf4068803d0bb205ac8a245d98a4e2cd22bfc5c70d461834355862d007a114404c89e915de103c2028b3f06ba2b4c25184a10c0215fc1bb86f90cba02e434e8739030210042ec838106e62b7256ac03d01a2114418a810f1676130426184c7066e2d1c5998259167e1a8c366840f08222b541bd852109fe10b41954ad581fe1ec457f4ad383fa2cba4f4c40f082211dc23a8b311ede2cea087c0b1035e2cfc4f48b3b0f62043c57f49e988220d6c558410f821e03fc48349e5881e2b2483a8abe93c3406c1b14425884a107c89949df881e104423b8475133b2db47b78bb49337082c5cd4997881e10445bb8f6f179124de10490dc8e4b011c106914c8deb103c2088b7d1ede2f3a29dc40f07f50ff626784fe8793081c59a43178c1a12720b5c253165d059e09582a481b30b0c35c40d182ce03444cb8bbf07fa2cac01e83c916c2117c06c8b45075a2f8c18a8fd10d421b4c88c8baf0d7204ac1618937029103660b5814101b105ae4cb8bbf16c2117c0b58b4501a2265c5df83fd165600f41e480d9074a0ec45f18be9023a0c5435086d307160fb44f2416b877e0f22068c3c901b20efc5a28141132e2efc1fe8b2b007a034418886ab0c5a026405f816787fa1c9459540d1879203441d28be281a30ff45958bd50ca62e2c04b81c5132e2efc01e82fd0792036457d8405077e0ec45a28be902d6059c08e834917de3c9c35086ab0c0e18b404b803d04960c5c05f80bb030a172437380d11d8d0ff61e483fd07622fa2214cabb06e62af21fec3c901b20efc5a28997177e266c350835517de115c1d28be307d20bf42fb840f08220d2c5ea8bdb0a76130c1fe83ed078e458c5e5846f1ede2de40e1865b070205044f243fd932e2efc4cd86a10da60f241df8b45074a2f8c08e804101b22bec207838b07fa1bd4214814113c11bd620784110282277a214c11d0da60e34214838b081e101437a837315c1266e4cb8bbf07920efc34f8b44932f0eec1e4499580ba11fc192498f8aa60e3237ac5c30bfe0fb40dd86d3060604740b3838d01ae152c32286f50dfa0d747ee493796f2011c49b8b128f5b0dcc56743c987922efc3d683af17d217d42dd898f06862f524c7c7b1179603641d18be3078e263c1ad8bda931f103c208915515a51eb658983c9177e03641d783bd17d205b45a2474f8c1e1af489243c98792010c5b043c997e245ac1e443fd87fa06145ea865306920d2c5c58bef062e2caa1e4c3c9168a2fc42b780d9081e0ecc5f483ef08270fc456e43c9968a2fc43d68547131e116c18a86a70dfe1aac31686a10da60bf406c8afb080a17d4208857507922fbc1d98be90b76104c08b812b071a2ebc0a883ed038e2b544f480d7036606043a7441388b60524025804716c22cac58982ab04a62ebc7e881f703f60b5c1618b7887932d142e180d90bee17d426e83c917b606cc0c083b303262fa42dd864f0e8217642fe84130a822b921e4c35506922cac5ed8bd501320f2405c498f931e1eb65f18bf106161eb24c7cbf108b60c5435386ff0d421b4c06c854707120e3c08e8b45131e15d41f783b317d1263e5a28bf101b217d44c683b30ade16ec571498d82a206ec1f685ff1efe10524c4c0651e3d24de0fd8b608f63103c208914a8e4b45945b046538822177e05684d906810fde2ad82a4879304045ce4383956e2b2206cc0d917d20ecc5a283b122d62fc21b0c01b019903661f49159081e104406c8305077a0eec1d18351069e0d0c5a28bf113362f8c5958bef17aa1c941818383078e00e404c84c308aa2f2c7b7832b065a2de4237805303863c0206cc3e901b2456457d84050bea) (ReplayFast.packedGroup 6 0x156c2bd45a385ca08d2212cb6304122c521afcb5d040e2e620b5c49706be2ddc0b5810f07922c745a5804b07722df41558b6116d505ae4268b7b0702168c5b6899d08a20c54350842516ea0d7c5bb83b116fa151c0b58b710d5a17dc0d78355163a2dcc04c835b067613042638b6704b224fc13b8236927f0b941568b6a909b10945ba83810b462db44ce8451062a1a841af8b7707622df42a3816b16e20bfc21084c30cb607045a5416b87020bfc210865306922d9c0b58b7a8b470d7c1d78b76884b0d7c5bb840f06163c4c5b5839f12850d7e1af894116d90d7e1c083e9084217d424b8451133a0d7c08783c9163a2d2c0e0842516ea0eb42dd893f13c9109617f83c7062a1a8430486d3084a196c2a98b7f16d50d7e4ce845107022bcc17f8421081e101420883150d421aac35386090da618e436f8ad3132e2dd41e3838d071621345578abb064e152c2e380d700b60d7c0a089de86bf051c4f185a3030206dc0d286170df21ba41af8416932f103c1858f13074a265a569c40f023a046c5ba915316d5277e1c0840f092e27541f485f5078e3cec5ba83a50b7526760218b4a932f2dac4a1c2ad16f925061c083e9081e17d424b83bb0b7624fc55f83a3078e2dd249fcb7d0b422dda488c063041a0b0c891843905420b0c0d78910910b06bc15782a9110a2df45d98063041a0b0c891843913bd221615483bb16da2e94106855b0bee06bc03182c303da0a84372c2e504e915fe35a866487030e041c3c40f08220e1a1c0c3810dea1b942bf8bd10842125c49f888505560abc58f8bda927f00d422990cf049e1c243338ae0910b103c2088ad287031b945e58bc7060615fc5e880350412114c210849707020f2457783c1110a1c9c35586a30c46199c3068ae10942433c1458ad500f51b96207841117263dbc5b443818702108e2db853a870315fc5e8820917962f1c1818453038210842078411092e265c0b682a917b6156c2118f6f16d208548ab8943127e25144a08bbf07d60e0425187010cb6130419b899c884715fc5e880350412114c5b78b9308460b0c8ab843705422efc05382d905ca2f145c286e504823c943374bcb881e125c1858f1317b62f2c37a83ad05520f225e5c40f06163c4c1558bda933b029c5b84885881e10444ce457f892e22142bf8bc9877e0f222bfc7b116de2d5c031857f087206bc1548bdb058608344efc2a112230b9439e48858f622d5c37a82af16de15fc21c849707920aac5ed82c31d4d15fe2bf8bef17b515fe4c48b5705522dbc24b88848843125c237847708ea10845e8898916de15fc442c725079115fe23b847508422f442378b6f0afe0aa45f48bda88431084104857e884311bc23b847517c611dc23a842117b6106c2078411092e3dbc2bf82a905560f245e486f512220f044ef8fd1049e2e4a35cc01d054510865f883e908ea11dc2fa8497084205b435c86f50b76430a35cc55b08ee11d42378bcb084717dc0d78b6f05860a8c150801d05ca09d40fa442188ea11dc237849707922f2421086f50d720b0c5f14421892e15fc01a891108ee11d40878bbf17e2108c2d084210e4e2f72210c41b08421aac35386a30cce1bfc30688851d312fc623a8477092e3b7437a8bf1021e0f245df857f00960aac5b08bda97e311d423b8edd17e21bd25edc40f08222f6a76ec47508ee0ec44cb4bf1855e15fa5f7c7b116de2fa6106806322452f8e5e58b6e97bb0d444ef4bdb974e2f567b78b6a978f103c2088b751ede2f1a5e8c40f08222c347b78b029797103c208832a97932c7c57780d108ee11d42bf86f517920aac5b54bc981a211d420784111ede0aac5d34bbf881e10448a74b1f879204ac577810f163e3bac5964baf841a3d3a5cec1fd04122c0a58fc3c916fe2bbc1e4810f01a217d458f8b23076e16ec59485a113c915fe20784110afd2e5605282389717081c1048b0696ff012c5b04b2b8c461ada577c3c9021e2bbc1aa83c116452bbe0878355163d290658f8b2293d3018c83843c9821e034458c89e9165e114c1e48b4706a62ce402183150d4618345208b3e948f0b0c1504a41966a1a96229820721ed127e0218314814f1044053834087932cbc0878b1901a20f241a88b388793114c02183150d56199c1e48e99049e2cd2189d00d21f505ae0e2844d2199043e087865302d60c4c1a286a5093e2d32352c03d16a9127e5ad834501a22d5481386ab0c5a127c86a824316a1127e0808b5086270c4c0b5810f01a2194c5a684c5049611341a18b55007a0c54352870d217a2d6a189cb6302d7043c068831315de05ac5a3849f1223103c208847708ea2b4a24fc653122200ec24f8b1515aa082457086650c4201ec07f8bdc893f10442298653122200ec5208e990cca1984315860d21aa12840788521093d29060fe872516f505ae0b58b3515de043c3298313122205ac06880b10bee14f412f8a41074e2e62520c1c108a629048b38b929483131423a8b970606103c2928ee114820e045234aef821e194c0b58b7e9223094c1238b8c8627043c20884cd0682008c009816b02922cd20b5c03b01a2114c0878411049a2d14332862b0d5205ac266834506820c540499139177105ae0688b450cc61c341268453021e194c0b58b3306262d1a24fcab517b90c4e2628edc82d703445a286650d52081c01d8453077a)) (q (ReplayFast.packedGroup 6 0x28da4a6c2e5084924e61568d4891a727c4141828d11a5200e0258df08e77112c2f885f72212118c2329139042612f4168873b1005201e4a682831271200e57782131006201c4f9894f0506289c28e80e1201a44340228047136e28ec0a08ceb18e2338c6768ce119b6137c5f0847f0ada3c5a89cd10922720b548458463227e294a8a2c06d1fa73f4c76a8270a27f236482c851d14620ddc6d1856f147544e687d89f305063c145134ad595da0cac00d80e915aa3f4c1758270a26711fc02e82850372077439b91258cd61ad477a510d811a17dc00d8f0f221a3fea88cc2c903e5445616881f3129e00448508ce9028226da4f8c8c1050a27c2884d1150a52442288acdab0a5a3682886c2eb1fa544262938d9ea203147482c50fb93e60a3446c50f780ae439a870c6a10c120c9a845c42f085a422a867c10321cd43360198c1ea18f0bac0558fd2a1870bac11d50bd912a0a3449c50af8bee0a8c15082e7025e06c282cd05911b142ae05282709eff05047bf841893f327e44714a518ade2942850c5f71d61422e78290858226420e071851ea0ff3d2403d506788ee3b4a82cc285144d294e2f18a52a087008c066503d80aa439a7e2c14103663f1280dc62b225122be14688aea01f44a431686ab17c1030607e88d8817b160c2d540038182000c05e500d80ca3d1a51ec3751479401e788871c9ff703841384005840200127fbc26b0a3d3fd60d4810c9fd30194197400588ee128438087070cd21aa400283149fcf14745764f3b807a3c9689f83149e3711dc78d4f1f88ee1282773c42f085a3b9a35cc2c30d72448a78dc03717323c4e02a86a10d561a8c33486230c1a4452773c26b03e2006c11c4ee18402353a76eca271db70a0c51b4943806a250a769c451201d19ce18086729d8f0fbc8704ebb83763fda756c5f1200d03e60dd80f883cb03a40f24d1f85163fa268dc28b1fe91d1e22b87469a3308148ab4ccd889a43ea632c44d219d2ffe10390ae97fb117c7e84bf1a10a420a5f7c5fd20fd22160de888497d300ec8804be388a23dda5f0c03d06292f762268eda8e6309fc3984b938c063aea125c24b17252b8601a8ae097b3080c82c4bd380862ff21cbc591072d2f2e0db8fdc8de707143794bc984b6419a5bcc0e31da505ae0b58b78978f37ec1318dd2978b06a40884bbf8202040c5fb4b9988a21c725c9c097098a08925c5c45b06292dee052825700be018c76b8fd304692dc62cc903c96d7120c24285f896d3160c15f4ab1814a028413a4365882e410c1b249079582241c1ba8ab096cf3c3c58fc04901112c762f985f10ace3d7a57cc01d02ba428257bc4d106812bbe109808e95db122c1974ad58be6103c0b083e515a701a40d849df93be27964f280ff020632ca4f2cbff020231224efce3513ab319407e8ccc933b11dc0ee499b93360aa41578e64933734e41558d1a932f265c15582a91a5d265e68c82af1cb1263e4c78e6b055e347a4c7c2ab055235024a1c1fb218e01da4a0cfed05491e7e20880e303611e763ce879f089124fe2ce908081b30fac06c4937837206ec48f42b185320ac2488c541042a143c0fa45158a2a1122442c28501a60de47568f288e4f03541bb850306c91096052823a8847038c29b43cd8a06456a1d6c181036e0652092c1af02210366301907281af0abc1568b52814f0eec211838105fe108424b888508a2035c08783c915de0eb406c812516522d7c5f58be1175a070402185531e36130426180a717a50d7e021910a824b036424b80d707920eb45778885092e0f241af838102d60bfc392842516a62d741e683c70aa60494884442588a2010c18a86a10d561b4c3118937161e2c241ffc3c7214d0d7e228838102d60bfc8aa872506be1c1c354849f079b1c9c580435f88a21084855849d084a149c5c58b508237029412b902281b3125c06b83c901b205aa06bc885079a035c08d916908a2010418a86a30c1a1a9c36f8381063a0d7c8b485f507fd046e442845100820c54351860d023610841548ba90d4a2e3a08dc38101ae22142288041062a1a84369811b16a5035e21180d70f2b2eb41548b5e81af05ac48880d687ff422c4bf435fa156278c1af411b82360e941548b5d078e263a1e8c11d02362eaa1e6c16b01ae018c44284230702114402083150d46183420783cd0ab20e6400a83d122aa02340fb90aa87a3114402083150d4618341e88794879b2214211845100820c54351860d079a0ffc3cac42109422d7c1038b9a87ff0f3421183d1973614b45ec43cd910a0e042288041062a1a8c30683cd07de0f1c1af90aa879b103c0a089d486430a3408440d7874a035c1c0888508a2010418a86a30c1a1aac31186a10da6182420783cd02da2c3c1e3811d06422aea1e6c60900821144211838116220f3487f8bd8879b108c4cd432183760c7421084050bea422c0b683ed093a2c3c5768321071a140c1b986050a96153c32e902e81af108c1c0888508a2010418a86ab0c4618e4350816b081e10444bd897d12f225fc3ca83a501ae045c08e811b17560c7e2ad911e81af0c7c17f8405028e035c30381b703020ce41e68af916222f8486e807907a2082c1ba80b31ff50f3620283cd078e2bdc76383fe910b108c1c0840f177a24fc4428b0b02da25ec1e383a51775221649f888516a924fe24b8bc8909b) (ReplayFast.packedGroup 6 0x37f42968e009b6741640fb844b0a3a36cc2328e691d6b28c41bb88d89cd33f4473d4db383ee112c1a88fd11cf614b47404d3f8e161c4475b86671d6a3a624a9c47f227906660cc89531b0133e60238cf5855231ea679ccf3055633ea608c133228919fe33f86611d31294601d862921a9000e01d80030c5318a474c4953833200144a9824f048229440fc8205182245ac217842d172a3ef46d94a5194a2283a677ce69055234fa528c95304fe066452889fc982706047eb904e982330ec7738c3492a733e400289f303f206644dd8c1305ea0b64217842d0a3e038c1ac8b95018e422c7de895321420504677834b0c2a33d2606cc0d182a0aa462b417982f2304267cc9f30506289c609c19914a3031c886908a91ab16e425e464b8ade17f4325864f0e5e1d0479f85db0bc242aa258c03f1d31066600284b111aa07e40cc824f195209347738c98833328dc0cc88d48b4b15bc5e58f5d0b49066614490fa82f30aa462a417582f206640ba48d591aa28a44fb824f049a26c44a38141077e31ea516cc790a4e31ea46dc1b51796065c37686eb01fa1904783905291af066c0c948d591aa23361278ca9049a23341728cd9055632f246aca2913ed2336218842f049e32a4126823b19b2008c15582a5197912c600288d31006304c10382050962118c46b81cf1376233446a895291af118c102820710060a2445788cd217a23560a08c108963304c10281f911a6200c25881cf137623545278a51119a254c0a08c1491ab23840da82d1145a23344a9814f028205c460a863d05561a2415d44b1982608140fc820711a610c4144828d115e12c428e88da8963200c46a88cd217a050460a8c111812303417384b091ab235c40182d111aa0a844668299181a315a609c80322e2118c2358a2913ee093c12089b111a6112c4668947028234fc6958c131a023c6c7738cf8a2e3200c2178a2913ee093c1208f099e120abc1548e03129a39b2784cd431a020aac21282e51a41065e5e58f09032d42ae29385a491b722bc144828d217a27e446f88db028218041f883731d7528a685589f2935739bc6e58c5900ae11fc0ee48af93560a2445749ab915a0a2c4d548d39186234c4fb88e1050228a28b7c5ff0c9145b619780e904e13f9e5df806f1fcd2b7e57289a507da2b7a842c47f00ba44940ee508387f60e6c1f3418983123a9253dca7b04fa248a648c8cf0516288239dc8b10282225a0c3c06b03e500160c380050e7636045774c819902324239dc187000a0114109842f085a023c046810b221a01948b7851e800b001439d8d81885e10b479690830221305e02e899c8e7742140c38005010a083439d842f0216442416a8c17172a36048b3915e9b330ab466e4c17816210cc2fb81431ff606c4052814b02be260455e8acd07de305a6c0c3b106a211b2671cd9919c60ab46c04a7d94fa09f44924b6781460332002c187210a001439d474b8e960b32002d109041a112c7aa8bf122ae3d542fb826102862d9c0024f559d9e3c525bdc93d028226ba466c0451eaa2dea461c8cd051609fc14488c2a10b061c842842f085a45b428f80e302220114046806522df0d2c1b5516da2d63cb2886c0e1221945ae0708045221b45348865085811e061a002d08504a2321c0028c7ea10b364c0028d549aa336841288c8a830f10bc21681871aa242128b1c0e3022544665358a6f12b629d452a50a39f8a283c13d8a6c9f8b09fc14489fc9aa33c140c34c1793b23f144c04bbf80de07c252dcc1704023092475c06b2231061e39d88eb030e428a258c5f10bee17cc2788f7086c7308c0ff8d50830f061c1b1916309620b3c217916b177e296a8b5c51d156a36748b3c98122cb2b341f88ac691d71cec47590a3830e242a475c73b085e458c10a90a3085e23ac10a50a382062efc13590a2a2c70a1c0c38a0ea2bf369c1228d62a18f05046734d678a3a239a0c3d0c7051209fc145844b2212119410788e70a3a2ad40c34c919ace090c64850c7851242ae14588c6a07b1a1c34546c981ca42aa1b1c3630d92118c2dc903d22be2ad25dfcbbf02062e54851cc271833091460c503d9b462b3c2b78acc8d930d8c218842f0d920854475903d22ad32061288245190140f610a82cf04de242c8578bbf02060ec44018f23981a30a2475cda10bc609441358b9519151b261b191548bc736841228d6086c744242dc84bd041e442423282890516112c0c385291e46309c81e8d54830f30846c6903d1a9d050e0d490c704e104662f18aea813b15bc2fd80d5081a06e42d387330e56190c36481a5214619740b9817706c6046404e85c30282050c03981870c1d23368b188cd04f623aa8b1c27d050e28028afc51d22ad4566453827d12c5455e485827d14d9451617382a49fa70fc45664f0d951629d60dd8f0c94b709f453d8a5b12c629d40de8f0d87e2160c0a7860322892b5656a8fd31e1945564858287141d451620c86ed0c821a343979154881717142054f0d8a3a17dc1998f0d003645128aacb6902e60ab42d3514f8a4e39ea69bd14f1a6d2b5628e8ad49fa714742fb83d915da006c0748fd2a29f14b42948d3e9a6f34dc2938d34a27f17ec2b785a6a2732dc416b4f17a0de08e25bdc5f7008a021c5bd8f789be336941008d509a9313c40d849f18c0606ec1f8841886c300441b0473b8e76)))) (q (q (q (ReplayFast.packedGroup 6 0x242c54589d9016e064267ac51d156a10c42f885f700e208340a18f0f0112005415182f104da06c40a5906d158d33a61678cc899c722ec13e89c49993315409a800508c2234c047851d156a294c5074c878486321a09ac1351992335e87d8a29851228a2664c135197a422c8b58d80998b0ab41578d86997b3f144f98283144d04d662a813505aa240a0ccc27f051623b209acc55033201c41678c990a3a2ad465e828b146a04d45154cbd91e204d44844c99a0b2318e13f828b11cd3156002842f085a318a399c14f0c0204d483c852d017b190c39980bc984b30941558c548333422c0028461042a074c16a82cf0332240e814890c8333066413f828b11ce2424478851d120629d20ccc60111b228d451583790331318e631851f18cf038462e4c6381c631761aa8110987336441028c5c94a7294c1058207184130060a78b6897a701ec305c61d0c15294e6cf820518cd26664cf8933211226624cbc603033106460a7814103211cb6389872c833306ec0cc46c98c0a1062341c98f19d1109e30286488497265c6714191836606440b94199a10e0fc47f1415382c207d2002c435086610c42fb80050332054c600824f049a092c5298083010a1b2407082cf042608348578ffb1302109c65e82a91d6231ea213cbd305523a5c7314295828606c2125c435000a30041268241049e054c078819903ee10b421386c904c2147414a867d0d0619a43548f05041a3fa41258c9912a63322125c20d085a14747f4821301c209840fb844b18be30e4235849f049530e62178f08986b015c60bd07f1fe51b2621a8005180209041278153033210c4217842d0a3e038c52982cf215e3604042842f085a147c0718b95214237b41548d00884f10d40cc82d5186a300413f8435000a0934120824f02a606640fb8431085a17dc1678c17084e147407090af1cd2020c1068fe9028606c43648c99197a33244a9866b0d6a0aa477a8c7b078a049c0b246c9841a021421a84330d92057c1fd901f1d1614b47484427980210d4002824d0482093c2178c39084e2e546fe4c5f8096428261ac43503320b5421a8005180209341278153033210cc21885f7186a0b3c62f80e1215e318c10a8ffb0286020c04281b10296331483a83f1151a2afc0af86c90462410465e4cc580e2038428e86051fb241e42968373156e190c7968a850e662f4c157908e98c70904127820d1cd1317e21a8199000a300461a82cf04fe0934120824f085e446461cc52d084e2e547004c35886a054c0cc8c178426422a4aac95502e530066008a36980704cc0d84c01886a0664529894f00e20b541678a39145618042c1814f146a28b41f890790a5a3b0a5e9c5f71dfa34da529c4352116054a516ca3505aa0b3c4a78a3914ea28aa4d5c03515c2015c77848cd885e10b410a826b04720b3c85f46f387e2180c0bbc1771d82169a0a9c005033226ac21781530a3a1bcc1278ca9049a08dc11c82e50026008c65e814919e9054e00281991356054c217842d0a3e23341278ca9049a09ac5168cd114a6084c75c4a538206242a516cc99085e10b428f826103ee112c5f882151fd233244f0cc170cd21c047f948cd800a06644d586f3946e054e3798463119a054a379c153051609fc1268ca9049e359c218842f085a17dc28f826b04da08540a182cf215e3c3c65e8cf90111109e66b852d19a1092e73886f31d01054e0a98213089607dc0a9846517a63a6433186810cca1aa412591010a5211940fb842f085a147c130828f084e03f47938f20884f11942318cd317163302125c1530426054c23281f708962f4c74c865f0cc619a4340824b220207dc217842d0a3e0984147820f15aa03f463189531869092e6018cd1020623620a9c1f70896054c21389e100762fa432f86651d6e19a431585270a523b3c2178a2d0a3a08e46fd809704960a1405d4a2d885e10b428f8fe904c23a141258dfb04d6254c6e949e18a4e14a4667442782a610b4213807103ee23644a790590a3a3fa4743820d05aa294c6ec86012265109e2138b450cbe19a4296815303ee236482c82850a3a2784024808900a6018c4ce8dd493c310b47f481f708963f441068e710de7305c6e7442783ee10c42258fd1059e331423586f282a707dc225821502a614a42938c010cbe198c75b8681199e4164130826b051e092c07e8c3882a7054c8808eb482a7109c235844b03ee37d474c865f042a074c16784310de6140446c8a2b20b20a1407e851d1b66054c51846f399b20aac1578cbd1d4e28b2213d101089607dc6fa8e990cca1aa410a842f085a147c135831518bd088e888865e82ab007404441539d6e00ec74c86650c560be420681c10de6025c11190b314a208940bf81b501aa109c4f0815302aa181a600ce9917d200d46004df5806a00ec6014c5f9bea331462f80fd14a126ae0cc80051eaa26ac73991570a3a0b3c16a8ab5159a2a2c4c08a75158d39ce7aa89ab146d36ce61d826b186926ae6d9824f20b236cc2938529049e07dc2258e891fa2119413081f7089610b479080351d32197c75b86691ce637cc1358ad5135539ce379834b1ce53a2613081f7042a319c13580351bf63a6432f8eb70de63a241a38fd11cf136ce6d9828b04fe09044738431085e0b3c4018ee7042a118c7844ee784d609bc68090af055237b2734c21504d6) (ReplayFast.packedGroup 6 0x23c22d3c72d0b4d192e09a828b117206cc0a0864b12310f5648189831206144c4c089030a3a0f544bdc37312f10f560028903140604d4144893d1bae146c28e85f30f32290c1ea83e920ea37c44bd43d59bae1e6452182cf12d2180c070851b0bee3c140428baf1ff6050c0d8897d12f60f54376892d179626124bec9690b061e6430184070a02057c118896f192225f2501c51312062604481813505162272481ca290a262b344818dd7145237ec16786050a26147455b851b000a17cc5468863029e290c78280711fd23f641f4907514062afa481ca29120537ee09a8289142134060468045022128a651480e107e2180c0dd85f71e0a3cb40388045221a08340a181b1029639a483c4a298a3a144c5148d01059e2ad47864d018a2628a48aa8134945314742898ab5026a0a2c51482cf19f128a6514813495ab093c1208d0094671bac38986ed0e5e139446648bb839607240e69056915f22bc45d419195aa0642492c92505120a2c46849b595da28b41f341359dc20b5451a894f0be6001477089b50a1a1444287813507d20fb44028e63146504d609a8a27136e3bf46fd4f5d901220142244c2f985e08146a74f23890612e2790c01f065d30c61028c309e370d542a14685829e0ac414c82df0d09147e21c843f0a3d19460c085c30326194479f4f09829e160c6c149b5936a28da770c94f1dc228e277ec5ff19313b867708a349df706ac089495582a22552778cced03f233ea773c16307220b345df907c9dc328ec742c3f10c063a12761c1ab02213b0617a8dfd8be217cc14d8dfd05993a5e0b182cd145a41f41978fe900d2044a748c3f10c063262744c5fb1d1126d64da894e9d1306dc5414e87865e41f2734cf7d082926d64da813505aa32f26fec1a705e105ce0a0829902e6412c5b44c998282235a51fc1b30282360a517c3f1150502f61f881bb029e180453a81410a5a02f40b949b5947239a44da8a349373132427f49b5993226d41f886011d0e28bc3998dfd00e20dcc08980e3147d26d61f889b50e6629d403883730226038c4dc4e8787e206ec3008a829d0b06ec5414e7389a62e522d4cf5d0b51235e0d984150dda1bac3208f0711ae05ca541c56f1506105239cc7390bad26f6849817f137939c624184b49cd304d41678cbc8a2b146428a4c99993204d609a8513146d398e6ff8ce508910f5639783d50ad241ca6ffc3f91be137f60a781bb1efd37c61c88d8587c60f7c0b0832e99cb0c2c18383de945b073418585650891205e1f68a32826b147409a8815946a0dcc5184135945a04d2408c815102e112236dc80f102211222c2c04501190f562c281570be217cc36d868d07a916b61568d848b5708146d24135946a00142d68dd71012290c28d81350a3a28c44f98513146e253c25c80e10be618141b985ab05a215dc51585bb029e0fa47ec82050416445465445ab929e06ec30289f305ae28e424d83f119ca1bb439785ab0b0228cc1c8907c9baf072c0e48ffa8bbb17746f84a4f82be0f922eec2070bb90f561ea903106fe0a5c2b345dd83f2375a2d6c513149d16a62d685dd0b513686172829e949f335c51b4a0387220f7a4fcc9f9149d178e6d085e2919f233c143827b11d9233e501827d119d37b639c8f3e95071bb4375872f0e26169c2f08f3e8bcf02a411c40059bda179c0028a831bf728ec13d8a129beb29d45474da1849e36826f6c0050a26179c5384dd39ba6457a6d0cdfd048236826eacf7b209d179e0028a830bcd373e4a2827b12c1179e0028dcf0bce144c4ad827b1279373e0028dcf0bce00146ea8ded04f62a0c5064ded8a2629aa6eacdd5000a179c5418dec9223044c06f89109bdb09ec00284f70a86125c0dd85ff14220fc42b7909a9bab001454180050a26179c21789fd14de073c27b856f0a86118c6d78e9f048a2e546b448cd8ade233215fc68d057d374e120824f1bfd179e00285e71472373e2568a229867081c0fc8c329b670e741f34d539aa636ca2f3c94f0bce00142a184970ade28d42fd83f10376426a6d9cd9f03f2374a6c3cfbd1f01354e1038ee09953082c0ff82051aa530ee1208c3a990332a4640472d8e5a176a6c1d0df0b4d360617282369acf0b544864cf994ea23c267aca590532298a0cbc141032d33a6167911899cb0fc4301841885bf1a2416f4cc9804600740774cc5881a171414c814f206d0b7e34982bb04c60b7a541c4af144713dc2a148db8282236a4c7c8e704f6231a49dc1630599179e27b80048233180c2b785e6800b04640028980900f201c144827f12750016511827f0232256c66280e10862331454182cf215e00142308467131d3316511828b023222722f3c5e717952a0e08c8a23051224f2511c119129d22ee45d89b0924b288c14389248bab0fc430181bb14ea10645418a9b0baa1baa325c1811242192c0c945d58e2615bc2e285d499230be477d4c5f9ec6105a62aca7b149d26ee6b48243192522ee4dd82871175247648e828714952cae0dd81b911952b564fc82891921263e6c08c5f133614b4341c98f0d0633146d6499b9336368c67282ad1b05288602b90ad165601ea491cc0d1e4523362ea85e10b4d06465108287124504d67f38ad4823304d462a8a3722ae31546648ce908620014230813505aa28dc8b285f102320bd467a8215119a09bc85782f102f6)) (q (ReplayFast.packedGroup 6 0x14440c58ad1097e236c4ed41df831625744878a03116d068e02e81de82e70b3c0b9419f8bf60fc420a41738316065c28082f302e60afc0cf895705f2160c158893312ea269c14c85c50bf6068a158c285125625644b382990b8a424c3498dec833f067c15889cd1536280c54942b183720a144df81410ca1067e28082f90b060ac42f289ef13a217ec14c85c518021a2c34686950dee067c17045e585be2ab45148aa485bf05040a782de85630a1415889c91452270a158c2850bca02f40a0856f14c633d4158903d180117960a78a6702820b7e14c817f01ea30042f28c1d0d150afe3b182bf137a2a6215fc1b9057e0a144f68aab12fa2baa15fc14f14ca271c53f82990282424c07a86970bd20afa0b9c50111ee05cc45388991122226c455860105f2160c14c85c50347424c34b86950d1a1bec0d18b6882e723dc0b988f5116623e4479417391ee05cc1f8892111fa22e434288e882e7053c47b858302e622c445f88b5227e0a6416f417394ae06cc0a78173120123de3b188f7117a23fc52c89269507062c44e4a5d931e26d252cc1b312f927561bc898091f306ec1f88603150602f447c49778c920bcc4bb49bd850a29724d4c045011126961ba8ab892db17fc1b249659d122b3a4aec18b12191a162b78684926f14e449b495792da0a144ab4763934a259414288a887330e641e14733913a2604142895a8bab27944ea429b8a5a2e4a0c5c18b032e13ec14d4427853226f214dc95d0316084c2a1418b859e17544c0895d0baa1ccc4bd80830536062c49b819705e60964213876312b525ee4bd897e8ec726a45e3442793422adc21347338846065a395c5f70be60b340d88adb228917563959165031613740cb8733059e0bcc12e8ae71d8617545e2879f211a3bf456747338ec61cae4ae8071032e2a5416782f30e66275c5358acb14b22a2454e86858282171434242df8b8a0b7c395473387e21ccc5478e8913952a5616782f31806275c54a8aa715d206cc0a0814f053232f48494c0383762a345688aa113b625f614c897c95b717dc0978c028317065c56d82f304be3b0c0c549a98a4e25fc4c281191259109e4d089351352109c4bb4cc582822762573c9e715ce295c5494cbda09205c20c5c5f714e631ec7b3418983160622648c0e3022131ee0558a7295bf0fc442946f383761bca56dc0c9032d264e56f8adb1326267a56dc3f107de2b6a4c9c3eb132531766d78c5599d60ab46c44c3b8ab60a8a572c0e306d52afe1558d20956711d46324a87806a3bca53cc06b053529de1c983e294e7134c11e4a59959215bc5654a4f96e226d246bc60511ad28ce245832a944b0a6c10a4a1994ae2b2a4dad077210126ce0a8814f150d263e6728a4e92fb05044de495f8396097a4aec1971293032408a493788c239c2494c45721cd0e562f885f3088a159c1ca802c853717c42fb829a8147028c05081b0852b17dc135826d0529246e50b828b1191244666b915491db17dc4be85e71da9228e09982e7053d227e034832e912f296413e898e8ff730ec613478989a608e2325ca0d04f629aa1eac0ab03610a6e7a681f4832f04d414d83d5032e09fc4ad41978536260409a83d50536225c6e78197026a0a6c1ea88970a1a418c2878d870c96144400285f305ae3a5c3c4478b854a0b323c4c135000a0bd46fe879d07d61fec13d87890f1611223fdc9291d12252a325c96504f6252214dc29b0c9628cc3b1caeb13da2b947e98efc853728cc09a876304f60f54002889705ae26cc0a087f90ff63d7c28785f3144a0bd450e829b131a3b9c50c4897800a065c17a83d50a1a418c46781350be2228c2a18c810426031c08981490352227c44b82f107f63d6c0e69094914700140cb82f507aa143483188cf059e143c2f885f70be63b2c4888085114605241a78355178a225c1788a2d0785233e0158029053a3d7a451c3fb18ba227e286850f0a2217c42f981a90356037c4da82f0912f3ccc2bd476394660f545374197912e065c09a827d115622444528197026a225c13e88a90bf609fc4538511113e103400287610ec63d7c13d889305f614042f981b7059e2264744858307d20fac450839107c6228c0a581810b86431244bc3d5032e258409a88970516258c4b3892b0a2225741ba80b717961bac78383ad12bd065e5198135119e09f445e83d5146604d4467827d124e192c62a813504fa247c28884bf026a09f448f89371236065c128907a919f0f543258a3318aa04d446788ed07aa14445398a7706ea33a252fc27d12192966473828713f9295e0a081b30bf615bc784465194be194452b4a3394662b2c4eb81b3147f05043288ac094673a4474289dc945f33741228cea9453053c2c181bb0ade29d408186f294070fc474449ff8c0628ba325c3d5026a09fc3258a6e92fb134c11b464b87aa04d413f864b07e229aa325c601026a09fc144864b13fe29e41678a590b06053c2b78a3f1385192e65e82cf026a09fc3258a5f017a2722325c1bb0c0204d4519841487ab192c1ea897e8c970f5456483d50a26192c563493f849e093463d491999da093c6a14903953a2b2c5448ab305ee3312325c9030c96375c30083d5000a146c28e85f310aa2a244eb8acb1486160c0a781b3028215bc6c183e91be224fa481c2cf07aa04d41448a0c8c970f54325472d8516) (ReplayFast.packedGroup 6 0x7e46e64d4d9a9a081c0fc8dd09a9b366c1008d4c9f3f10fc7cf50138402323a808c45108ee3c92801c51300193fde2f985409fe3176411b80a904ed3f9e6ce852d1b493f8e07082769fc3038c5604fd793e6236403a894e9277166449d4f2b9c220aa468a4d959e5636527e6d0ed12a13e7e1168f38870b015c18186090c0e0e148564f97895a162a7cac439086212d27c7c1f31e86019c13a463b829e18ec60049ab841226aa7c0c0a719393dfe2078ff09efb10e421884ba8b0f184c2c342dd82fe0b727bdc2f9029e1912201c4172006100a7b6c27d01a6041a7b3c2ad1af93b965b48ee49ec7262c7a185408a630de42988f2887ab08d405483d49867181461983791a353cce80880b89e5727ac72b82a91a5925e622889789e4314a476c4f01886e10bc25b4ef3887a10d425b4ee7886e10bc25a4279839609e2770cf5f0a793b5622c8ee914fd3b4680d86649d67008c00981489d4716cc7cf4e97878e3bd24d0c1c313413a5620784111bf93a4e1ad8e91878e2aba742d0130e3926c61e390ac928707fc4a1422384463a6239cc947028226c20efc2990b8a17ec2b787390d121a4c0ef4e71836e40ea602c5790aee11225fdc51b0bf12fde5fd8c0505562fda731cf5f0a8137f6243832a8baf3f5c2eb4dfb86d20dac2f981ab07cd2b06288866c881310242038ac08d9f12142c884488d7701247f046b18d9e1ac2113c6cd0d75060e30886a7061d026e75b809b044e060c3034df188be44726f6c03100f5124e03784929bbb12b425484489aff001475549bb937609341208caa9a2f3a540fa49eb9afe0abc1558d168927124c19745dd8bba27aa6e7ca3b0ade28e26d9c59507c9366617690549b1328442b78a129aff33841568d7e9ab710dc21784ba9aa33fb41504d49935e01d44964d219a923af267ac27304ea03a40f94ce9803603940f98ebc8ac301d4491455d8ac215742fc4291849a2d1410386630d020a4209ec13d00ed335e7a38487113e01bc75e467f8cfe0a4265ec48903e532a62448c8505a207ca64ec5570aaa17e2642c20f1ec131ee0da80b703291c8e06d8f8e83ab142c0ea87228b17162c2c48448986718140de83790831307663882ad190902066cc8d5a80ff16341f240018102000403f4c17891e17e2601cb6b09692fa607f8cb89467406413b851d14652f1e84f802d1eda018c13b4279839209e2045c017003e022a5dfc43d1e412e4e402880900592e2e21c889e96d310b421b84fe95f30cc4034866c95d306d405b8c1295cf132c27f474b82c62dc476486c90e952b5e2f8853e814f029c0684ab789661502556c48709712aae1028a7e9553015c293844d0416305a553c4c3049e42d2532c30714c92a9665a82471bc92a66019831494b7320452d49c389a6270a4b9c45f12e5236e26e88da952b142c7e64a938b222be2541c037171529fe22c8be88d93124c5df439782ba0e5a34dc69b0d9112362468fe6926714e44994a6787ce0fea532c48b0891298e768830e94bb005400e808c94b73a8c4df8c9d048e32da528c48308ca12e24e3cd53138d28a600b801f011927be1b9885893db019457649eb9aee390c0fe8dc086cf122c1b38fe893a3018c4b549cd9e5a25aa4e4ccb503fa32524e3cd731c6e07f46de498b891a07ba299c6051f2e14ca4aec98b12b9270e2468ff6902b205451b49bf9d46092464e49bd98da269e62682091af526964bd89809347027c86549a180ba3c024c5cca91866296a4bcc45b1b5925de22e8e4c92eb114c749497388ae11446d5497188a6116422f8e8092d712340f849679d66117422f8e1e92c3378c1248e4492bb2584625895d183525864b08f2b1a8d258610481fb1b85257610481fd185525666268c1b049230da4abcc491b82250e0fd8d76926b38e41248de09267120c23084b892633bec80481130f3e227a495c0551285240e6248d770412390a480ca11141a0fac50548f9942228341f8893c91ef130c6ef48f580ae01546dc48e9807e303a46dc4571e3122fe6a8824f19a209346a848b99ae6094c65848b59bd209246be48b39af237941248e489163320409a47639bb609246b646f79ade09246ee469b8c0a424234bc6771fd51a466d983fa8d0b17cc2458d85146517a66598e431aee378c22985e88ca338645fe8d768c930f944da45319f2a14c22f4c24714a117964eb83f11259170651a83f1129d16fe06483568b4b0e4c1fd4501826e0f0a0bdc17b031d12fe1f48a5c882b119c42642bf8bee134c11e8c7b015206c2158c2f70b060a6437e86910d36077e5b4819b05c1062e044821482e70a640d286992125036627d895e801b05cc2888197001a03644d0898b12c2103417d82f3134624c4280897303160b3c4b5418b8b8a17ec2c182990df61a5484940d9832e05cc06c800d0316144456485fb0a020bcc1678902813b0fbc2c081510139062e0cb851113d62b5c20682cf02822a5c0a780f505e62aa206cc00d03162422006c1730a22065c0ef8a83130a0ac4006837512f100362888521125a17fc0de81f70a02192415f80d506ca0bfc5e586eb0e263cfc2e085bf0bc204642b786ed0e5e17fc06c85a508ea11347f987010c12196c0068326857f0bcc4b842b18bfe065c0b98511031612fc4bb893483bf0ac474281df02e614444d282b1059e37d2158c1df02e6))) (q (q (ReplayFast.packedGroup 6 0x642e585cd1bb9009e27d853e8043058c2cc908316e1006601382d5084e1fac010843b03e6009c3cc80210032023418285b912b9109e16880268643095c6cc430b81a61d0c63d4307806e0c82013c02710cd035666e8cff0556340a015c1bd1865009e2b080270fb200ac0dd85fb0f321f148a0913e80571f44013c445086615ec013879b04c203547b58863003200ac0a4814103660b5c15a85fb0ade34547638ef10f9503563cc8efd028206cc16780d514ae20aa06ac831084e0bcc4214027888a10cc3cc84410876009c40887b91d121b6a013c7990ac2009c4408efd0fb1009e2fd87990ade009c26e85db0e7e1cbc89f85e10f820c1a013c433088a15ec013844101aa08e43c1830b0a7e065c45a47839c9a380c1208dae8ac31e643d587831d121e8a185c4e50ac10c1e183830b0b02160c43947cb860e0c2c3f8907d0fc51f16183830b0b02160c3e547c18f3239c481d81bb0f051ef612f82f304791e6642a87bd109e0fa4825879910aa0fc443147bd87da1e623d9c1fb03f230f23cec78f1aed1e4e6e989611aed1e3e3c78ca5049a378a3c7c241048e32ca3b8c03508b23ba474c43058f1e218c3b8844508660c14433857b0ade39fa3c7c3050ee2363c3c782d30f251e3e182877118b61e3c3f582051b1d1dc606a881d0f1e00ac010802700321dc45c9827b0fd60b54433886310aa3a243e247718f1e00ac00c823f0f8a25243b8879d17fa1e640a490c68f4f17fc7d2479d85021e6e06a881c8f270c14222802b0546394415582a91cfe0efc693478f9aee31243c787930f36382c15483bf1a1d1e6e222802b059e0a8a3c9c0191c8e0aac1578e0b16c2343a3c7c021086610ec3f58d77128608246e08e431ec2448c2da8e0b0556391a1b1c36303f230c23bec45f1d310c86803807c861315bc72341a388fe068a17bc4dd137d035606a801905ee008421d830905aa0b440f98ffb04ae023477b430990c61114219857b003200ac0a482f705e63d6c1f483090f061ecc3c985c50ade39c43d14309888a10cc2bd8019005605247ad83e905ee0bcc01083091dee01c404682cf064205047fc817502fe18fc783905086431f043ee81df0f790c2606482f78642038418482f704ed1586446887d11121e9c50187d486430384184827700324534089430981c20c2414a85f30056008419082cf05aa059467283e91046218c3e2886714ae1e62190c01900420c82184c01901c20084138830906430234089430981c20bde106811281ab03543e24193819a296a0b9c1b900ea0c820abc2cb03e503563b88309088a00ac00c8307061606d440482f302ae05cc15281490ac21df4412881f081a03540a082f702fe17140c986470c9e185c3a0814b02a23cfc41388310b1a0f9a3bec445036a0c242198307061641f416782d11ea615ec3c780750efa1fbc3f387f107de103406a82f702fe05044aa478f803200ac0a48445054a248a2b0c445086620d416782d11ea61ffc2bd856082e7055c40482f30ee20c240158445056a0a9c0b9886f1f66211a0b9c1b502e620ec20680d50f1e060441e478f829e0be43a1905082e706d44be41578ee20c240ab80d50f35055e40482f30ee2055c3c782cf1ea61e4c0bf87b30b8a06d4222802b08660064152814905a21eac2bd85fb0ade248c2eb80fd1e5635f20abc30902e60bcc0ab817f0f2505ce206879a82af0bcc17c81b50f661e4c0b984450866110421d83070616052c0ab879d07ce16340ef87aa901320243b8830910aa212c43380b706ea2f2c3758f07075a21427c5cf8b075921ce415907d10e53fe640f87931086295c42347cb8f7a41f43e54fb3881a0a643ee802b00321ecc0a4814f028203d468246e79f663fe4373504b8b1a3392184c51d060e0c240768370a00314441b44fcfa0023f3c7f5504981da3a6a770c42d087212a477050418ade26ea81ecea9206540de03285849f1b0b447c65031a0662bb413b4edd869219b24a0c08f00ca16147968941011d239e14188e69d570bbc2e74d1d8a7e15042438f649a03283c14289fc92832504680819700ca161468e90371a023b740cb8d1d0a7a3aaa76ecd01032e019483785851a3a1b2463f9031207a14f476e503d9a0234740cb80650b0a40de8209037085a40f2820c437207b32447f450378a8213fa818c24d048609448188d5492831b24680806514ba1ec421182f322962bb416b894112753aae7558a0e935b09fc4d64eab9f8a27ca62fc1b718bd347668084bd090e347475584ba9f6f06dc7db5031a0ca35141008d64a02701948384c7f98fe07e48094c7f992e081c63f4d0180ca40c40718d00a06340c41fc914aa06301942c28bc51d861e7c80682451b2b452c2dd8d3d874a407a68ec51113d927ae4f58d948993132426585f894970fc40a7907893f334f467382ab1a3913f627e84f5089106460c889f8947b13242678fa891c3238451e8a4aa05310bc86d4d939b3217e26c8c15d203d25ce2c68a7692e325c44b98d93089a36427f2c661083e434a740ce810a5a453a740ce790a523a026ecc15d07c50916247858d0665089612282249b571a947f28b44844b098c262899d001208926aacdab0402081c6aa4dab9b5607e46ec501f8b1a0f8a80dc2771d7a3fc600289b89ba3133c7f84dcd84b241926a5cdcd1a9608046c84dcd840e) (ReplayFast.packedGroup 6 0x1bc420b405980b21f0a04ec435039210f410a82d5096901663bb802500b221240dc82850052005c04e81450ffa17840a481950f5d05162238029086a005c16a81490f5e15ec0ca409d83720a1404e8145088e00a421a801705aa0b3c0a4857b032a1e340ef87a8832b07340a0818f9a2a34141558cde828b111c0148435002e0b540a487910af621040a0856f1a290276290809d0fca022c15b8278813b06e42fe80d3050a1414290801f002e02741688087028a09e424b85350e3e1c5431a867702e607543c641458052005c0a481cd0fc21e1414c81411a09027622381cd005210d400b857b013a1fe409fc56f01f335f406dc1491e55027677987b880b7053c0a884a480b3219401285fd05b206e428282f3013a0a1406981b50e42202c3ac880d081a06042e18fc10dce02cc02c87270f0e016c828409d8bfa06e43ba87690b86139438b873080b717f40dc850505f6191c32786770dc219743a08f2f1f0e11ec3a4854b0c7501660c081b901a60bec0df86c50d961b1c78386e30e2619ec32285ed1f4e06547c38f3f04ce016423e82b9016a152c1e98586804b016c06d802510a608fc0dc80d3037a02741798839108a142c5e5896d0dd21bac33b86c31e0e3fbc7d3813f0fca0a0482f8723016602d407c413f85aa21044ff879081f31d6c0dc81bf00ba184c33586710cde3fac14087e503460b544208a750f21027617987be804b036c0dc8025101e1f3c05b81b51eda21dc31881811e0e31ea012c025002e03340dc80db039606f404e87b704fa1f343ed82f720f502760de81b9013a203405b8f6d0c661bbc5e58878813b06f420381b901a60bec0c080f910161d642858819179617fc83d85c312da40e4374840318be130c32e8573013903e60de81b9016e3e2c7b640db80b606e417d87650ee61d4c3bb876d036e103406d850b0eea060417987690efe2f2c2ff907b0b8625b481c86e90806317c27384e10cba02762b687ab0672051409f847b1341016e02d8765109e1dda02dc09d0d7a21640dc82fb037e034c4298407037a13ec4af80b1020e18bc31886330cee1b0c78386ef01f205fc5e583ad0c2e063c436875f028a04fc7f78a951fd6016c10e860e81f306f40dc87c70b9a1f6c0ea85ff0f76106416882b0813b06e417d81cd037e07243b782810b9a03e4434875d0fe6142c16a887f0f42220c0ef809d105224ec43845cd83720bec0e681bf03921f1c3aa87b50a160b543ed87d70f02077c04e87bb12761f2207cc1b90ede0a0406982fb039a07240bf916f0ffa0b5444787af0c060b7c07c85cc909f45bc3bf46bd85b20bd2307c60f0d7a0cf22b0c5610429212e10a87de908f118427f484380da2b4a41fc0ad09b208e241ec0eb005920ee364836d0925100e0c081b7080520d61bc81bd1e6d20c61278bfc9057093407e80351da22aaa2c8c3df16e2164415146fb8b860c9c191847906b61bec3718fb0864b4394192438f823a0e3a36bc43d086a12ea253c6d70e1d129689281a28837129c20d84a4904f00cc88b44fd8916305a00cc01909f9209600c8ee09047006481a481f80323e5a40ec0191f3d206e00c8c048d9f006436748118032398a404c019178d162e00c858a8fff00646ee41898032062228ac0190a291fc600c8b1c8fdf006484a47eb8032290a3f3c0191d591f8e00c900a8fbb00647af47d980323ce20adc01902b5057e00c815e8e970064752402d803200b2224c0190891163e2c783f90e9506660cc8a7a8fab1f541208ca28fab35841218c8a8f8b1f1474f47d198e60abc65547cb983a324a3e2c24d049e33623e0cf671ad517862f087b983ee0724514895c8f5707340e482af12711e9e0e681c919e6336a3d1c84913de214a3cdc5f10a811e660db87a68ed700f41884743808637c20eac28103a90a5614a876a8b1316243a1473f87221cfa36dc2490db51df6021877c8f070fe44b9477b88be25e2190c0a506411de62fd88cc872b111c1ca476b89a623b23b0c23f12211d0e21c8dfe8e7f10e474346db88b234fa339c257012118ee0e28672833f06cc0cf45e1888e10d42da857a8bb724d46b942e381c619b2015c3f100550b861bc80f8843f0b8410f82e28b9b21d449d883285f33bcc4ae42db8ede0b6c3f442b7886a10f425c421f843e0ada16dc0750f2d0ac63c083f10fad09e60e4895c832708fc01281cb002e064a0dcc81b03720ac46eb85cd04f20dd42f08778856306e42ed881b0562375c84f87670be622ec3b582d50ec229d43bd42b18372176c40d81cd0392072c84f82710be206a417882b10fca1ed48b787fc8563206c84f81cb039217c42fb874d01e210d416a85611806085213cc2790392072c3a6886a8373206c13c88690bb61fcc2f0887b0a0610340e681c90396375c84f82710eee17342f985f1019e06a445d82f1105220fc17c82d50f4221fc0dc860105620a646f582db0c7517860e481cb0e99176e40d81c903961d3440d82791bae176c2f085cd0ef20dd443545e1886a10f40fb81c90972271a2edc81b1bae07dc0e481cb002e21ec3bb828d0b9a3de478145cd903609e42ed85cd0eed176e40d827906f20ddc43445cd86e61dca13cc0ed0a3a09e22b0c017003e0222222c2d5011d110624482111e9d10ee1fc807e886711dc22981fd0945109e22f84511af10c162f985ba82c7)) (q (ReplayFast.packedGroup 6 0x4ec14b81ad01a2035c1d883a5014e1e545ae843515c62c040df8055104e188c3558b9907762d521f5c0d1160e2e445cd805508a22a647888826835b0aa409d829701ae0ec42da84630f2a15ec0d6849f163616d40d7840f160205b45a8810d01fa229445083eb115106b61dd8b5500820e945ae85530b6a0a5c0d685f508220d545b18457062a1a8435586d30c46022c1ff847d16ae074c8068447059a2c0402982d703ee209a09fc297027e0f2406b8b2f0b6a118c1dd857b1672127c57f849916322cd41aa820510622d1a24fc2131ef912661dd8b3915fe2cd4126817f840a2ff209fc3bf093204fc5b283a716ba1a740bf8b1b077a2d5422d803d0306111c26f8b5683070044815417f86aa2d8c22a83a716ba3bac1de801d16aa111c5ab818307fd04fe1df83a7052e0aac09f83b317da0ef45e1845f0086127c0bf8eeb003a111c5e784df9f120ffa24fc3bf077a2f0c22f83b317da127c35086ab17461b4c333824d07fe1d0c37a4499821e0efc14b8499055605fc26f83b317d9137e1aa83bf174617d41f485bb01a217dc2078bf30a7a149c4c944998d3a0efc2fa83e90b7603442fb840f16a22d6c2a0852d132511f65ae83c7070d111e20784110667121c1994435878e3a5c86490a6882f093c1028770881b2e941548b38880f011c0a4440185a2052400881f287a7118c2da8c84879b122425c43ad88be0aa41d68b091752015c5c78205219d0eb659d82a9174d0e1620789b483ab0754251433d97ca3a5c5e643378a4a2e8210ecb73172e07e410e42f996222c0c74b8b0e85ef133c12c84fe85c32dd458781fb12a50b6e07f8e848573103c06b915302522d0213cc40f04f1099e2a3854904ce2d72158c4c3098a2d643298b4c84f316e41fd4267a2d22d4a10fc201043e2e0c4188b8c843f0804120826317fa2f0436a86db216908765dc8b5b170e09045fe41d5840207f45a841bf83a62e741018b00832b2ca45af824d1735064e5d583c7174d05fe59682ab164104fe5f382ab175504a65f382af16b9035e06b8b49165e0aac59b40d781ae2ecc1548b648213015402b838081f3287c2b78a1c81b7113c2298b64813b31541578abe813713cc27b8448811704741c640878b2205741f0402b88c616d442640258b420c3c35386a30dfe18343a2401f803e022c16d8025039a00a400b81491245007e00f81c9005612cc2b0402b859e208442f8797004a00a400b802b02921f0c0dc819505be09f441b82f3100900ae01281b9039a00a40e58017005605243b2814101aa098c3d3405983024142015c77f004a07340148017027d007e3b78059013a00ac41782cf003e072400b87f9010e0be2015c09d032603e408481b9013620b43c6802b1051026e04e819301f20424012809b00b206e40e68029003e06fc0e481cb002e0b3c0438ef30252257406d87f50eae35f46ac8d790ad615c410d84990cb22f62084c025003e005c40082cf010e042409440f9832602740dc80d3004a0bec0e681c905e6075430080f90ade20cc42287db127605fc441887505c21eba07cc1cd0052005c07c41d5839a00a400b813f1115064e04e81b9050a0a0441682cf0fe9027615a8059003e005c16b80890139062e7048e3b055635ca0a2cc83195a0aac65c409b839a072404d40db81b60aac15781491a0904a60e6810682131e1c03a87de80b3007c00b82d5010e10d40e4843d097225743f44025804a04242888145025201620a2c7e90f7216d436b4109828a04242f084350886062c27f81930fbd062e3fe82f30fe608743da4145803e10d40e4843d002e04a425a818a8253007c0e48017011216d410a4109804a04240948511156e0162094c8590ede0de44294109821204a43dc85b51de504a63fa876706f21fca084c0250a2201642da854080b3111c798853e804b009402c876e820f306c8238c3c813736d46a382ab1b8d0166424837510a500960dc802500b2075410f809b037a034c1428605080e141436586c31a3e19ec31b87151e5e099c0848107209a14d402a8031098a113410184ef0e161c3c75b86690c4218ac4a88bd900fa42cc0bf8f7a813700940ea821f10da01640de81b9050a14147d08727028a09e429981b902520cdc19c830101a60a140df8f29106a22141e686e90062015c22684750dc213bc76f870b0b8e026c1c2840082530ce40de80d3050a18142828f2f1f9e19e433b86f10c6a1c547d58109209a14d4018844d025109e602c821f037a009430282b10371051610f802503aa21b47d08059037a06e414286050a0a051433c871f1e5e413429a844d04f20ac668d841684f3444c35f833c828b06f43028144843f1dfc0eac02500b207540dc876517961bbc38d87310ed20bcc8b7876c83ab01640de80250372075414285050a6507560ea84e509ba06e444280b101a60a1441a80710a0a456c24b81bd0c0a2f2c77f81c912be212a10ed16f0fc907560dc82850a0a18143e381d51f5a06e414280d30a0a06f40ea867904ce3cbc26f84e309ca181420381c9092e087c36586370212041c038820300aa087410a8756843f06e414280d30a0a075433c82671e5e137c27184e50c0a101c7d087270602017410f821d1109087e0dc828501a620d210ec69903720bec0df803104063f3485985c50c4a1be404d821e83ab06f43788fdc828b) (ReplayFast.packedGroup 6 0x2c041c38b2f006605b474a80d10842036c10185a11e95035e045800b01ae3a54087c07d021d029e045800b00fa029c06b8447021f2cec1578bce81af064c03e840f0bea16ec4da40a7881e10441968b568117002c09f813b0306022c5a98b5716fe0652045c1250326002c1de818300fa022c58b8b0b037e11740218b128117002c1de818300fa04fc0458447174e2f3c5da8b7f16c212645418b2500262dbc35581fb0cce0cf45fe81d1179a08fc8988b84811704940c9800b00fa103c2fa80d10b7608241c08fd51201002e092847d00fa04fc045800b17560ae40948b0f03060ef45bf8b61006a2eec59380131e82043c35086ab093219a43338b7505c207ec1308bfd03a208fc2d18b88801704940c9808b028e11f400580a701ad05be03e8b17055e2bfa06bc07d01a226c458b8b0b055e0ef457f40a7828e064c74b847d024a022c005813f014e060c1de8ba509322db2053c147032611f4092808b00160f1c03e80d70246029c0d7835b0646014c02b816e835f06bc1578343167906be03e834317ad048e03e8bc3055e2ce2053c0a7167d002e03e830d0786010c7a086a10da63a5c1e3813f0276060c0d78547071a002c193842101a2048c584816f89320be2091c3c700863d0435086d30a8e0e34005832708420344191812307121a9c36f86ff0d56188c74b845f027e103c10d816f0626126457a821f064e11ec23c8405066d0c4e193847b08f210145798313066f0fcc2ba85c30bfe197437d902e8627103c10fc56f0825086e1e3840f132224bc03c89e306ea167c62f41af80fa04fc5d98b1716fa26c424c80d0828f022c09286090d42051c88d821e828f1acc36f86110d6e188c31c8193078e022c0e082ff024a01f4207841101ae06bc5a48b17023a05b4019814700ae003c1c6838b1322261c03c89e30672153c1ba8603080506be3598611078e17dc0d782af08ba151c57f83c9071a045c10d8b310586083c14f86e51e85086e02b80350d6e199c30c86b503820bfc23f81fb0cae077474c84c104c2086c11f8d811665087e35b86670c321ad40e082ff00fa04fc09d8183077a2f0c5858ba508ba151c01a805716fe2c8c087849916da11fc0fd865703ba3a642608261043608fc6c08b828117064c23e807d16ca099c5ae83c701162d5410f86b30c220e3408e83bd165d087e0c981251602015c23e8b5d078e04fc5a985f7035e3a5c4d883271696034423782c3041e12640f7801d1b4209d2045c193024a2c0423e8b5d078e04fc5a9807d16ca099c54186a10c121b4c74b89b101162d2c0688b2f03ab060c24c41bf97a22c3422380d10b4210ca0cacb1b088e043a0c9c13f175a06fc5a1812b024a2c445af81831dd60ef45948bbd021e12645bb81fb032904960c9812500fa10440ea80d705722d2459783c90606151c0e0845d201a137c59d8b3100ba11fc10f8b39008643847a0421f88220f248068b3b069e0d0c5a38b3f167a130c1ad832483ab11f403e813f008e05245b083bd022e2ecc5a98bab174a151c22e835e832711f403e813f082207540238b61077a2ecc5a98bab175a2e940c983c7008640344c48bdb01a211bc0fe821d8b423b4a0eac125168601f420882b907920f1c8068b3a824b11f403e813b037e07541e18411201a01f423e812906a2029c10e83c7024a457210ec07d179e0abc57140a780fa029a0eac07d0bea16ec1c281bf80fa2fb41578b5e814f2f7c1578b5a80fb0e941d884e300fa0eec10e802b01a2029c2108b5d16be2d540208451062a1a8435586a30c12188c3068e9716ae06fc4c4842d03a906fe0df8b010212209a10ec13f16a601f61dd8313043e029c068821d09c600fc0e083b1074a0cdc1a48a41075a2c2c5dd8bbd176e05b40848303023a0264305807c875b087c10e83b109c603440538313066e29040fe8bfd049a0faa19bc1fd08a60cdc1d68afd165205b454c8f1100f90eb60fe833d162a2fac0b69098867b094c5fe433796162c8c5de8bc102da29fc777807c8627087c05380d103fa08741d883a506260eec5918bbb177a0cdc216846713122f045da8a7f0afe3a5a19bc313027e0eec5d2821d1646087c06880a703fa114c210884d0b3a128c3848667168a2e42189c21f014e03440fe821d07620c4c0cac19517f90c4e10f80a701a207f42298421043a138c01f83a5062a2ff435086ab0d461824333860d086612842ce852106261054426842d13120cf41298b271d2e2c92189c21f014e03440fe821d027e2c8453f824717622e0417bc46705ed087e2da84630af6127c1dd83bf0056103422f821d027e2c841d88bad09c62c240b68d19171d087627183bf076204fc207841106a2087401583d116122eb4206816d075a45845ea421d86960d541a880d1014e25c421081fd043a2f045db8bb90a4a1284382870d154e2e4210ec313014e074c06881fd08420d541a889710696138c5f18bfd0d4608fc30682f509420b9410f833704390c4e05380d103fa10841aa835112e2138c01f83bf027e10345d88ba906260c521e8c35109c600fc1df83b1074a04fc20885b508c64034015857b174e2eac5d6840d07a215141e3845f2215138e1df813f079200ac59b41d5909a16740ea44df80c6126203ec03500aa07ec03e4499841e44ea23ec37f074a0e9c15c41ad8b3a0b5a09fc13f0552))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc11f81910bf615bc16b8ec7027e166448d469f91260a2c4a3469d847e038480d826b0a8208fc070901b0bf204a40368b6911d519ae28982610372162c09f46598206292a322c3e9149d18d60c981f28c17232c1458a1a810f3be404345fd990e35722edcc890486357a036cf8300d9165e565859715a116b67bf85950891165e6fa89848b2739541548d2a880727e420185ad1b5115ae21f823a8acf077c5644303930a25bc0ef896882cb22dc487889d14062432098c56702620e440b242c1844204e2118c303065d07962cb8593089101b632c85fd047e0b540cb81e500da083481989a90ce1079e0f3814113b20a2c45b406d85aa19642fe823100da2fc475c8cd50c1616843e281e702da0efc31d41e7913a0a2c4c0406d8bfa196416a8231047e065c55882150cd609d415c857d06420334026801503ce074c0f282cf05ea0bac322812908da052c03685690c6a176c1a582c11d361a2c55a87130ad62fbc8b346798c1615bc2ed4671956a22fa118c5fd0cf20854640826905aa08fc0cb83fb0ce208c417a46718ce20ae233cc23f05aa065c5588659042a17f433c866b04e91a664ec8141130119e616a826905720fec338c3db02520bac17a466f95aa28ba28dc2610372146c28b881b060919ae0768269156a178a32ec4d5027d196611f8f05059e0b540cb8fe303ce2eba329c6010c062b1a322c261037208cc175844902523dfc0b2463b927e31c41288cea8c7316bc09f4637818e00b2318cdd104e517f616a85fd0c6208fc167860b032e07dc130820d2066050c13981ad1d9e0ae42ec89a901120b940238b690bb60ff4197856f0862119c2cd824b078a42146ab824d193518d63968a8a8c6308fc0cb8fe303ce078c5d785fc8b3f11d42cf462f9aca090c64746298f1e32341218d628c33090412687d08c2704040818bf68bfb0d5410a81d3047e3c1416a81970c16183c2fe823f04ea17e409485db0ade08fc3098ab520d60db403680ad0571184e669824d1b4517f607682690bf9183e7c08f308c1724341458acc8bfb2ad420b45f985d602ac2ec45f785d604a214dc29b132d0f3e10585c480db01b41e745f5834e062415845ed8b4a299a0abc49102ad00060b6869f1e2200022f0c065092640c22edc90f05162b3a2ebc6b106f517360b2812887a32a0c2d083d10d45024611f8b95086e230c10a82cf03ea004404845c7841a3ef22e2c4511e49168e2a082d5032d167e2288f3a8b23015423b90f88b0f064c0fa457f80ca26a22bac12b005913ae27b84f30ffe204222bc45714c613aa2b9c9b50f2515c60c085c30bad14ce29987c08adb3cd486a456b9d1636741278e348ac310fc150455d9afa3a7472645058a0a23622a7c8bf117238e2057c0af0059152e255809a87d701841f580888a7717cc29f4535831a04a2282c505146114ce1578f2a8a471bdc713450586ea28d223ec21308f9138e061874a883b093420e44df849a138a20ec4e3083a137a27ec1ad011113be22c845d1a85138e080803b0c52132226fc101013243c4264c03b2251127e12984c31da91276053844888fb023c1a88478814f1434053447ba0ca08e43c484370a7e12e223cd07100be0442223cd9d1d1a0aac72f4441941628341f6893c8843178c2ed44179f9202c43ea8d73048e3782209c1b10545104646383751411103e4788375150910364878ab906ea2b2a0b1c163027d10166bb8d0f0552382a201c9f9055e0aa473343f382222f1409c87ee87d7032476143dd8a223c8a1eac20510610f46306841a879f0f747cd43c98d9e263a1d6cf57099e0d5a1c7c46115590e2e1938205040e31ba035c06b00ce04a21c4c1370aca447a16dc03705b50e1e2278eae870b011c0924381891211043f384490b2604fa1afc51301c20d7c133854086bf3e8c28982eb01560ae42ec823b1ee616c46ad433985960b2415c8337815604a2193cd7d1c960824627432384d629ca189c10b0249002e0058842861b002c7cc4303801613f217cc00b1aa10b8600584c88573002c6c942b180160f5213cc00b17f5099e0058d208147002c05142218016157210fc00b1939086e0058d16837f002c5b541b180163fb2098c00b026106be00587e2835b002c787419580163dc20c9c00b1e9905be0058f1c82d7002c765414780163b5a093c00b024d04fe00585f88253002c0d8412580163ac2091c00b10860cba08ec529082d043e03182111f69042621c84310971036e23f865a81af19843068ff281a310c425b40a789e614fa045c5b9190901f615a81ac8017002c1d9800b00fa0ae404580a716ca2cbc06b859d0b72034406d8b5b084204745788267075e2d545f186a10d4e1a8c36986ff0c1a0e3c1c68575093a0f3c2fe85c3080a148c2928dd481af14ec00540a78016029c15782790791029e00583af001609e403e80d1014e081c5d140a780fa048c0688b4917c61a8c30684210016449c79e40938432181a045c00b00fa103c208808b021e3dbc74a87b102d603441e4816f03f6108406d82af007e0ebc0918b991e262e8a045c07d05720c0c0058b6504ce2d5c1c38b2f1d2a1ec408e80d11602036c10181090066022c3508b99075e2d52045c1c30c0e024c21081c30cd2196c303899d056208841308b631b9a2d32005c07d024a064c005808b014e014c06b8b6516ae) (ReplayFast.packedGroup 6 0x1b41c084610a72067c04881b9022a08fc5e2806d14522974837847b05a216d40d7824284f70e4c1f0419f80da0e0404884dd1eca06fc2de864b0bee09ec4ad8a6f1382067c53845f7927a26bc5088a13033f067c3018f50870306e4048823f022a14fc837878911610a76224829d0fdd06e611f806d012206e41c085f701463ea4190816e8bef065c55880e1032e0b5c13b8fa905960ae22d1c0a302dd0e060dc8dd700da08fc7d18f690a2602942d18461147a17641c08f048b473bb40dc440788c209320dcc0910372428a1e4c4bd00d906e61e48407047e01b404885b10a720bd40b181b904f61fa2203c06d0792024411f83ed85ae031c06182f508c23d9436b8f61037e056c35e43c98bee08fc03680910a7e065c2dc87930a1a35fc2d1804512822974837840714520f243378b7b04f6256c53583ed14d1168e2fb823f0a7e35fc56b811320120bd417888cf039a168a2fbc09100da08fc1908b951ce6178e0b78d5a8147001479140918bc6028c025823f05aa065c0368b7f0bee049477581a90356038c01480911dd604b40c1806d047e3b9c0a38f47172a15cc1d983e08123024429f45f781c20492051c0a30bc701b4158c2130229028e051823f05aa01b415881468bb7116c22f88db1b5d168e06387ee8273118c10f857a81470b54036823f032e083c7f182b1014604e4337821320123bec2f1879f07060fa405885a312f6176c30189988b4705043614139847e04e403640a3847e0b540cb806d041e3f8c05190b11ba60ac40368213049e19bc0b690091df6178c3cf89a482733b9c5ca40a3856201b410990091df61e7c051824f0cde374c2f1816d1349028e03682130226037c77d80a3201208fc16a8197041e3f8c16781cb06420ae45ca82e5037e10fc2cd8637072604e2158c35504a308fc16a81970a7d051e2308b69096902f62438db281232f242a582f50b960bc2036c091017a023c0368091017a09442a1858514ba1b9c77581470dc909461aa806d812202f4036808e848317dc158406d848202f4048806d047e29748378a29190208e411a843705d63ef412885a30d8e06bc31d45a38a86090605e806d012225048378dcd21463f14120862f08ea1864008802f009217f42a089cd0b461712121c4130485186605e8091145229742d2c7ef022113f62c585ba87b7297c53740bd847e0b540cb854101790b8646787ee817b0b5405e424d85c213fa05ec0bd00da318c27e41e787f62f1476181110f3e1fbc7f485a507cd02f60f3824d07b63354167916717e214b403680bc87b7079c048823f049a01b464085f5039602140cb83fb027e0f6c15882e507663b0c08883f30b4a1fba2fac4d70dc513f60369156849b13f412645db933e05044f3424d8122011411f824c8a53030c0af44fd847e0bd4048810b03ce08fc0368197059e13f429480450ae6030c2ed882d110e1e943e9888b15be295a2edc18902be04a227ec10b008a072c19085f5172a029409f8129086e10fc0af859a83cf01b40f380911d9e373403681e704fe13f411f8199032e1b2c82044fd847e079c7aa8090849b2d9c27e4243937618643e58243010109062ed8241049a32820f3c35500da044406e8dcd0c5e105c361852d0db6079a186c04516ce0c32378c467205213fa31dc63b028226b439c46e7812201b411f810b070a42c4372c06d0a5219bc39c827b12c605044e246cb843e3cc22d1c62f18fe081c10082431a89024603686cb112e024411f85a28bfb17f4120824d193d1b8e17682368c5f18bc120824d194d159e54e856715111b2e0488543022a02440368bc9047e19e617a8a230186031c804879b0a82044c17888cf01be0734016428ba0121e6c1678699042909fe53e828b04fe23ba307c6e30cf1024603686cb11860b3c11f82f500da1b2c461860f012119e68ac814119c5183e365806d11860b5411f860f05e90246048806d042a320417582ed0d31183e11f8b69032e01b44618091042a074c10d860f05d619e44dd46e3851609fc39d46db959a26045018ace8d97024408a40bd8d86079c05e8acd1e1a260205ec27f12b6295405e8a6e8123024403682cf214514a621091090a5214b41208e008d7f2b3c54f8a8b03be2b320f3ca6b04fe2b1a048c06d0d7e230c10a823f0d9607d4401809116d2079c33746cb80222d9c03546c7900e251a362c06b03d91afe35f806d214515ce1fd85728d87270413f89d88d7f01b410a90c1047e0b540e490090226086c135849116d23bec05180c7210612fc3c946bd8bde0ba416646998326086a144d0d70545093e3fd824f183109ae2f38437043501b67c1806d0ec209ac036823f01c23ea47fd81971fe20b4439e81830cde2dec14486988d6b079409f46b3847e1ac65b48ff119e91a7e03381f28c1715bc3e242878d3e0a1c14488a684d701b4135860b1e5a023a128cc7f04a23552305c26b00da08fc0228585229a050c0d6400b80160cb2135cf050c1609ac136853d00da1d82135c26b00da3c1475e876084d7182c036826b0a7a3c143b0469d892207ca305cf830d3a01b430582870512229c11f83fd000a249417a88af05da05043588191027e163448a898d12391ac64538a031239182e34f823f07fa001449282f5115e0bb4358813f0b1a182c0a086b30516263450b46b3931a2322358c69f0282)) (q (ReplayFast.packedGroup 6 0x12a414583ed0b12201424e43fd87d23fdc2a085bb0a1a143c3dc881a87db32445bc903722c50bc604881ca8517253c40b8a3484cf253c51d8a351dfa26da0e5c5c11471056e0c981ee821f00f4799876a8123024411f810f02b6072c0e6879b05ea0bc4514900882b7043c0ad823f09e63e0c1338113022a179c33c426782b60a2c27584391f7602448378fe902b6043c1458f831b9a024421c8d870a823eec29080f10aee0c1457b83e907b60d5413342eb9d860fca133c417000a0bac1338d591ade089c6b843db935e24f45098efd141909f650989fd140a28245038a0d141617fc285840a84cf07f4133824704fa331a133cdf904ce37da145c10f047e0a2c2a08f05022a39cc33c43c988a20c5c187427b82ba09ea1c0c3fb07220f9a1bdccb906bf35f41238de88517043c5118091047e41bc514828b06be144c4e887dd0f123b021afc541021f056c087830d86aa0452087c10f02b614e42308091047e13cc17a8a290b16058a170cd6d1c3e0aac702410f82b60b8408742eb9b7636e41138db085c308fc04883ec84871cd461f410f84860454796810f1d86024411f82f50d7a0b5a121c15b0122090a166c005195e35b41238dda82b7056c2a142c1800a3ee46a342b9808611dc15c427d84fa333a15cc1fd0b8909462298250856300841fd4251806a0942143c2030b2109f664b8267199509461048c3482b7056c25482510a7e14444f6893084a309441a5827d1dda08fc12880050a4203c429f8e731ade35c46ac8227084109f6776825101220014078828705621b2415c83470a7e0d9c13e42b98562056c2548fe106562efc2c480a70ffd0ac614382b105720944002852101e2389c6f38227069638c215cc15b1dda12b411f809104a2029423d42b1850e001471c428782b60a1c75f8bbf09520cac256853f0a1a1624532428784a20d2c124815b095208fc0488251000a1484078853f1dda39cc29184211bbe099c6c38db084fb38741588c4c844f0d6c1bd82271345099e4ca835b0bad056e12883510122099c7d1828702b6001413e8d7a84ff131c13f427d84a2056c13e8267000a2b5c6ac8d47098a14fc0df8511069635c413f8523201a24c213fc09f06b643bc4ca415b82b6099c7d18091050d056e0ad827f04ce03c400282330563371414ac45f00aa07ec873415b84ce3e8c0ad810f0461056e133823104a2024436b8f7d0a7e042c022906f0516056c395428b81220b5a13fc2671f46024413f82878912361a13fc52104ce3e8c13e827f050e03c412480051b6208cc02a81fb12510a1e133823084ff092400280f1021e36c411980431e4e1a8435186090d9a0dec1ac900d0a463bd41e2857284fb1084133c09104a2356c11f8eed172908ce002823284a3024411f811514b609442568eed20de11ea128c23f14b6024479681151ab63c5a11bc08d20de06b41758234846708cc70e4231800a25620f3cce9046d024616a823101223e8c14581e706aa08c480484af03ce024411f8ad7018e0bd4178853f039a0b84089424f9396276c53a892c846700143b1423183ce084c78d41e7822a0244109879b178a021404182cf0a82324411885f30a1e079c0e682f110be219441081df106d079e08880dd097e079c0d3c0050f39065e228844d1c3902460cb83550121065e08a823f0122133c1068f690bce0442051c04119bd02460488f69041e150a048c23f012239cc29f40918562150a036c45912ed001611f806d01220014051819711863b940d382d10d65069e11f806d000a028c23083fc832f028c0368005047e0b540a340a3814601b40cb800508c202441198896815f069c0d5815d02c20c6c05742339f261d340748ca88147028c002806d096614e4048823f07f608cc7bf81998b960bd2051c19700da083c3a681990966028a126cd85035619b2051c0a30c51065e002806d0a72024400f8461099e08fc12685f904ce02a46cc82b90d9e1764335813904d2065c0cc82d704260fec4da85d502c9093600284cf047e17e403684610122007c83285e70bea006c011816b03ca1b3c2e64243837e3d92119c01f0a9506e60d882c083330d540024139835613c413b40ab8156430a002c139000a02443b0400583720664002813900da08fc28984a919020b446748d9902dd001609c809100da08fc0dc81990b72200c00287930cde0b44186824f02da0a1c7c9874d01d232f2002c23f012201b42d885b5003e0c840b780050a2e1fac13684250ce60b44172801102620a520b2c165121106e60cc806d02723bb425e41998272024444b413985aa0664128809100da083c81981390ce1067e17282a1087e10920cbc23305ca07941664139847e02440cc819700da083c13b80e5204609cc81982511dce2ad421282e50272266a0ccc2d504a2067c0488199047e065c036827f0272182a0cfc09104a208fc401819f0c1e19ba0cfc23f0122200c0cc8b95085e10fc2bd860f04fe15bc48c40a38122067c05183f107b5028e04880a2833f024444e827d12b5028e484827d14d50246036823f0122067c051810d9dca11842d8824c8147090c048810d00da06e4070823f033e028c7c68276837306e4036823f1902090c0cf80910bea168a086c1b91dee06e4121806d047e04342d880dd19021e2415c4243833e02441e4419f833e024411f835e833f) (ReplayFast.packedGroup 6 0xfde63a8d070ed61aac31683c90c32435467e43c9907e0bcc86843658a3e087a17bc4d10cb90b8e341824b13d614b41e4424588260a7c1798134819f08fc37b40bf869217f2031c34300b501760a08174807300e4020803d18e9016e05f8a29011e29742d280490222033c363805d11aa018c4a08ae500e20b8c6a9800507d224f45078a09141a091428186050376016c7ec40bf80ba02fc1f483da817f28a40478a5d0b4a0124363805d11aa018c17183b1017d0b8e0478bc5035a3cb476186c700ba2354031894102ae4294168908280b7016c1b242459a9e2ff46e540bf848a040463f4063811e28a48378a5d01e22f1479685a5035e00bc02480631c56343405f8dcd06ad02fe6588d73082e3784263856d05520abc16c8e0907ee38ea031ca29011e29742d2804906ae28a40478a5d0b4a01245e2906f035e3cb402e806305a216dc8528dcd05c60fe405f406385ae023c761805d07f61664841808f178a3b0c3cf8a2914ba1694024802f20de06bc07886c71fd210b421b84ff047e1b9c031814113490b8e2fb85cb22361a8430486ad0c521c5215cc175037639a213cc43304cf114c8964245800a352c6a68c7f0ef64052087c2671af102fe8a590bb0a320b8a046c27911d6065202ec08f08f20d5c046808f1d86017405f894100fe2f143638461022203742da8a2914ba12e40d784390731023605f894114ba28a40478ec300ba01fc572800501e21b1c0468f2d05a21694371802f05e609f46a68c7f1a96026405d862d0d560c4205fc357017e01740478bc5145241bc52e893305a206bc20980f98b6a063a05fc08d00ba167405f8e1919663704721803d08ee114418a86a30c1a177425140bf811a01740478ec3178a1b1c07c8ae500fe1104514906f14ba0d5c36b89c70db6109c18a89a50d42182479681af1b9a1c542fb8141039e02fa07cc08f00ba019407c8ec3021e0b8c6ca410f89160c1469e90ba81f317cc1718244817335c470382ab1c650236047805d1e5a0b4485240639a0e31d46858427201d01760478bc500ba01240d6808c80bb1b1c047805d1282018c57284bd000a02e42ee8a0f141228347f3837317fa39da05cc64505ad018e031808f00ba25047618a5d011a011c7968fbd087236cc1ab8f310731017604780b9202611f40248ae501f21b3471a8d771966388c71685dd1b82070401d809905fe0d6c02e89950fda1adc2d28117001d03e64f480b98d8e12f41ab808f01e21b1c08780b90222038c34e40b99aee38646598e431c5a17746e080430572446c04c85e908ee1aac35182f70c5a183472380b91e7a0abc2b780f911ae252a34ecbc50d8e044406e8a2914ba23e40d789c70706269437391650282126c688450182561402087c08f1d8603c4363806310762b9404680470d3a38d470c8cb31c5a343c4d280990282043a34ec5910c8a1a72390c5bf05491b3636682d68e3735cc38bcd0d055e38ea38acd091a16265467842679a220abc725418f84ce063a387c07f05151bfe81e906a8db7010c36d43ad886e10bc1d646fb886e10bc25c46f98bde16ea379c583029e1bca37bc83f14b51bd62ef835681a310e406846e7a11a275a372c43109fd1b5e36b8e1a8dc700145138edb13e500e665780391a0d1b6e01e8c828daf36dc0fe8d6c8d9b404c32246c7804e023a22bc4c308ad1b0e6888d790552383218bc451062d11d66cd8e5b055234c218bc31706290f2623a83c88c530abc2db8628817f109c18a8bfd0d56272431690b3017e02646ef455d8f8a1572291c0050a451ace00288b28a970014881419f84ae067a135c26904d50246048854a8cff427c4114679885e2072338c0052169158e2d187d8820b00140824255800a0952147c005051d0a4e002829287db158c1f6466f836e1d4204dc0910135192e00287428bf309642fc464982ba1e0a048c091003d168e6eb801e861706d418544bf8b4612fa297c6010a5d18ee002867e8c6f094c76a462f800a258230cc61919bd18a67198f45134637a230cccfd048e31d209ac0050269183e7218d771c320ae46e0460b8472069a2eccd6f1a8e17646b845fd8b8a10fc1cc45f79ade35c46a38d730bb309fc6ac45d79b8a389c74b8e3e8bab341c6b682a91c09173612b8356875b10fc1d645cb9c3e35b41578d068b8b0d041ab45ab8b5631aa2e0c25f047a16fe172825e8b7b1cfc1fd45ad84420f8a2d1c85f15be1e5a2c8c3e90c91162e6dc81fb1add14ce29989da89d70a7c54982a0804f13ac01345678ace2b2a2b9d0c10429142e0af83e289d713ac109850a8a67273c4ee81df13950366568901d13b5024604880c901b10afe15f825e804f024401389488a17252404840279f76024483784eb08fa009c29c8af70b7d009e013809089d73f2c04844259e8e40347e3429d8b5a04fa048c091084a083c2a1820d0619099e09d85328123099c21284af0956084c7b48091022a044c17a80a7018e2e54402829c84cf099c10a842488f72b6c14f42f1929e28e45158a751469099e2a183551ed2109423d82f10a8602140418267012203c40888c9101ba419451184f30a82143c09a85e907f62e4c5498f5c88f70b54212c09104ce27ca205c51313150fb617482a084cf0fb4178826686c70d8c4ab43fd8416081c61143ed87da099e048826687db07dc04883fd095a))) (q (q (ReplayFast.packedGroup 6 0x2c06c8089049e0f641eb803d010a03241678c91177e0cc21f5c5670f5a2ae20a1c1431b190d9e3938566866332441d983f305e613aa127c4232295022606c844501b2157c01e403982e600e2032c41d1a6500e61278164801b2ff470d400b80160364006842313d90036005848b01b227b428e85c7003e019401e89a9011207dc02380190662111424580190ab627b41ac8367001a00e2198c6f707220f0a01cc23f077e00e42ea8bfd084e0c546b886a10d5a268c12c8d5880170cc406c80c9178a00f404283eb0a6e324400580dd1fd22efc3a5848f14ed0cc606c803d05aa036403284151e620b8c2aa8559065e0cc41f1872d83563b7220ac0d9007a01940448047059e10540b9899a8e570bcc150472397fa35e238acd290552394a0b8c1711a1d1bde24590ba801b25044f690330019002e3cf800a80ef00d403b46ef8ac64302366c20f0799158e7c88562865b28cc07480ed0659158e2b18493085a45b2320cc61055631422e7cd7d1b8e07ec62740d986aa045432080d905aa1184499816f09720bcc2e7464181b212f42afc16502e61caa298c5310c82247a297c1ff03f2308224acbfd0b95106623082e309690236150855f01190e2e1c58dad225630a2137d0d905f209bc23d40d984ba045406c421b859e06d610d821481b30bcc12c80d9156a3e440b9865d12ba1b240da82d10d9906d616b81650a5e191420c417385aa06d206cc4dd0dde03641688687127a284c50289af14b2281a06cc1650e4614bc0b980d907e21252377c2cf05aa14662cb85330ace146450180d8811b228c1f6808d21b1190645e892722de23fa298c6f719f21c52297c72d121106d616781650a5e459c1bc89d712fe2b240da8aca8a5f106454489d712fe2864564441986f22b3c5668e8913b105ce0de860507b6106437686ef0a5e1904319807520f205d40d08173198912564c08495051a14c2396ca0d158e25fc564807509360a34625452f930224f424a852f13051cae26e82cf049f165c12789d712fe2b240dac1b5147d093e0de824f023241ec56247278b2e093c08c8efd13051c8e5098a11141a04644d74573859e15ca38ac92111e6077c47e46f7913222a444d81df11551bd61678a248dcb082c1038c1e8db714b448546d7806e010460346d59ada386c1048c3e8d9f406476490c081d70dac1b480eb12d5158e7c884930ac62e2c13846cd83de173c0c946b799062ff4657469d8586063a20ac4151df20f0a343ca530cff35cc71b820918890dc65678acb06e62ae2033c6c903da262c03383708cbb231c50783791419181632985ff0c0a2baa316c0e710790dbe033836e8c5336346e581fb18b106364878acf06ee2ae2016c15f031a00b41f38069025117f64b4807511e117a65fe8e568a3f0a8428f82f8853b17bc2f9829c8bb3275c1ba89d28b5b0074854433781520cda2cfc015208509062f382408b0b04d429f457998b603f466145778daa04722b6c1b5114914d60de81b711211466496859722de25ba224c2a72172376205ec0bd08921b3c2d645158a2619fa281caf91bf9136e09782a28823104450643c7878e3a4455d8375120913562448f8e89a3454c1e144c788c23d82252c465079901e601b8078892b260424d898288f301ac7da41879d52061c03f443b88ca2ab21ffc0e10bcd0fe609782a487ef0a8c77c8d9081ab14541b4408181aa020415482af1bdd0d0621f86e4862739841548d9e856326940a086e683cb144c013801f09e6026c0f281eb09290a2e1e384a4846f31e41548cba835b3a0c1558e54828739f407cc2ab1c9d011616282e7025100f601e808f008a0c4c01e808f019200f40478585035a009c022914d02861b8c01e8585035a0ac416888a301f216dc0c740f9807a16140d682b105a2228c07c803d0b0a06b415882d11146101401e858500ca0184158807f035a01148a68143046e0a2c22089c7039e0d2c2ec42b38482136a158c08f05660ac40478027007a011452e906f026a202437142b186820b5c01e858500ca0ac21a0c03d0b0a01940478045229a0b5c01384bd0c8a17745bd8d0e85830b046e242f78a4a344a171c42d1ee90ace064803c810302046b4427d93e628e424d8a36835f114c57d4133987604be099812f025105c61578d76817f0bcc29a40639ade35d41ff8d6a80b70b9452d403d80c61b1c047805b0222037401e8c9105660d0201ec05b011e3cb40d7811101ba05c401e8941000a02fc36382e313ee09f474042e3835e023c796803d0222037464880bf1aa63ef421b85c48567134426a816f1e0109f60028bfd1b3e322c884859f1b2d00f60d7808f0222037479680f1017e385402d8cb1007a35cc13e862d0d56446a13eccb10a9e05c486a883f1bc1091637a825e835f0d2402d417184be13643de40bf811e28a452e85a500922f140d68ec30f3e41bc0d78f2d00b61b1c05f88d5134a1b9c0a081710b3a0b442db83f9214a452c13e824505c509f66838cdf1a22446c351860d086633c20b8c2d705620cbc21b8340817f023c5148a5d0b4a01240178ec3178a1e7c83781af1e5a03c402d86c700e22694373814103660fdc4a0847905a210ec85280bf0ad216d42d785790aee0bdc22486e3136611bc179817104fa18fc63f8687056607e46d58cf688f3001425e82d70c8a34ec693914719cd) (ReplayFast.packedGroup 6 0x844078825b21e615b212dc17f1cd6362c7088207000e395c002877d0cca1aa45cc8c568203096c2b14007800e39b41088e111cca040426340078422362c708817f1cd6081c002828f000e3964732810121fa32fc35785bc800f0a3c73282931cba362c708817f1cd6081c0028bdd0e16001c3884293842238447328101068e32fa147cd8b1c2205fc735820708a600147e88e56842308442118c56800f1ab4333849315ba0d64003421180e208440bf81b51b1639ac70880051356396457086610c1a198c3868681040e0a3c7368c65083e19c2147c00511b20a3c1308572851f0a4c290818c8423362c0bf8e6b1c2200144d58e5915c2198c34082070d920984147417f9c2205fc65f82110c26315a108c211007905fe0bf83511cad05fe1078e11007a315c002817f1b15035e229820901ae2b82318c45301ae12c2309c6131cda362c10280050c620d3c72b46b18b723d92318cbfd1b15184e07e8d8b040a001401a84591556199431580bb00122a1a2dec3471cb90f3e293844d000a0f3c20f910e8adb3ddc69144c786a632fa211c20d007909ce53f86370cc2107c871424f804e032451b41eb80d632f209cc377004e04d400282d1007a1b2c09c895d05863f5c2b682071b9e30a209cc1350272093c17a4139827204d416886cb000a26dc1bb8027007a07ac09d81831d663ed481184fd1276184c46e88e511c622540a883ef0b0217ec2b781b31b0507ae1bb803d004e00147eb892282730ddc09a81eb0a82133c09a82d1000a1484211846102721ad464286bd0c6107ae09a8377007a0b447c8827303d6131c09a905d05a200140e5809b082b16f41fe4377800a1d4446987531f221ac41688ee5007a0ddc20a8a5286ef1d4446987530d6200f400288c113ee3e444fa837713f60b440c886f10ade3f5c6344753807a133c423875312ba1d223a9cb690ea2234c13488eb0bf204a23a8c03d06191d2600289f28b5327c41f885a88d7336641f9813e885b10c421686b88e8b40cc66b47439ad61ecc6da44fd89fa3c0a3a0c21120651cfe03a803d18910c8619085608e7700f4089473982760ecc39c8441004e24f45078a0d11ae26ba39cc72b074e3b2416b8d9102911cc601e81148e57011c02581148bbb0d04151456b853e0a84011856a8513032414443d387a61c9c39285dd0ca10f4e01c865106c60f4c0ea80ee8e4f0ff4328436fa1820dbc0fa46f7946e23641bc8a348bcb383461e82091ad5171e7eb827d189512462f289da87b30f641fd424b8596171a0dac2d5022a0d5410d8efb201204544a481b50f3e3c1408982cf1dd6009c77384250bce0ecc13d89b5049510a62148aae843704540da804b0192030c092814916c206a40d580e1059e08542b9821b03a6124425f86830bda03ba372c005146d1a6626b82388b371d1c6bd428981c640cc14441b585aa25240da8027028e04541678949036a0b540fb802701e23b9c1a890091df6044c78285db0f3e179c21286990b3608c20dac1b502290ac601382b08513029456c425d885a10c414441b5836a08541618f0506c9092e3c98698836b092c013825d16d20b3c78281b4849703c4782857306a2092a36ac3af06ad1afe234800a8d070014341424b831e0014491818f13d600dc125459b8b3608ca190c5f106423ea2341c027145628e451a894f053628da125c9230d06092c4d58aa918b91a66013881505e119e617f805717a5186600282f08a5f131447b41b5a01206d227ec52f185d11b623684fc8a6f14dc36a45ab898a16aa04ec09d1cda36bc1548d428bb7176c78c437395220dcc54d4605853a0f9a2e3c9c3027d16ae22a91068b3743dc2914079806e425c03c457998d230841558c528aeb2b344ec8965158d0ff648183fd0b5515b66128c6e8ac33fd477b86c48abf16fc2b085c08ab338f47128e931c5d0e5e1cb8b2b128915560d9856c8487090c39a8c1f03f230b229bc6e5187114d65528d788a3f008c1c9850a810f2dc404344eb83c640ca1b3cc0b06ce313a077ce471c160aac6bb40a1814203ba245c4fb0015113e2bc8e18844b001430c420184020892135c1a904d510f621e8824888b168c33c43f389a60fca213c1cd0ae9108e00f80271025107600f80270fe904c60d5813088030b54200432585fe0c92185c2fb06150f3e01b83ce882b3ad44704025889e009213fc27f1b8d06562cd819487e709b42f343eb825e0a7a1cbcb2b0a690d9e1578c1a80cf3aa4824806686cb0fb4451869881d70db436480ea866338ec15cc2af1ae509fe67882af1a8d09c66f48dc71c5209fc719418d869e002a0b9c2ab1c1903666278be91c75002e06c800b0073084c01e40298e56063a005c0d9001600f200cd11f0872448a005c0d9041a002c16a8f310032108c12c8ffb06c9006626e82cf05aa00e2005c2cf05aa05cc0c6800b04ba0bcc648851f0a6632442b3899b0706269450183ea80170b3c16a80d902e60214005807109ba04ec12e82f31d8632440a4802904e20fec2f683970b2a0062138c5670c0a09ec4da8367057226920b9c0d9088a0b3c0aa82f3053e40b4167827102e61c6a138c99b0d0614b435f418d81b2083481982591ff609c402f9045088a0b3c1798155053e1a0c4cd818f0a5a244c0c68a8b03be2a7a0aac01502a9093e16382e9027d02263918e1a8017)) (q (ReplayFast.packedGroup 6 0x3342192c203070d0c6602b847f03fe4522175c54105a716e404d42bf9a9222da06dc2ff01b50ace1ad84c306490ac602a820321cd0a5e0758ab484f7343c2d0827b1a0e10c42258cdf0086446c35086ab0d461824311860d086633c4686829708460b0c605820921fe342437782e5148d0a5e2b4818e84f7337c13d81f7041200f4605427b88d2344c66f834306a2342c68683f318e909c613c8d86830b17240c24225802a147a0f2c2d3007906de0db8554831313e435f4085804e02120bdc4f703c905de68e81378a82024429f40ef85e60afa042cc67031a133c2f38bc90221020e01e894880cb121c048846680bb04dc01e808500ba05dc07780270f462054041806502ea042c01e812903120bd20bac0cf06ad04de0bb8083004e00f404287a307ca008c8328815000a0b541c1820d16d20dc408e8fe90ade0d7c138834d1971020e0bb8027102a001407783c501c2178409b405d807a0b541d08027007a0834041805d009205dc07789a500e21b9c0d9806507be0cbc57684371fc60f94011851f056208e41f483b702ea18fc783817b044a20520bdc0b1021605ec09440658a523b0a02ec03d01de009c18c805d0f460a7202ec0270be603bc2cc8595175e3f8c7f4858d070601240bb89a500e2110c37382b107ca05741c9827b07d20ed41db805d00ca18f42b7868905660bac14b8c0106e62a5a159c5f30bde042c1a3835305650f9627185a487bf1a441f24177807a0b54077803d010a05dc1d08083004e0c641c180c91d86169454983930af6091415883b7018215bc1b843a1804e1e8a122c3e307c2123c19741778192122c12240ef804e00f416a8383085216044d281510ca626d41fd8085010601c437382b1036605dc39b856901de14b42ba40ef9a1e03bc133ceb3084d04de013906b085200f42d18085041a3f8c2f981370046030c2d24137807a02143a5898f02be17b42db83e7026e0e840c7424f989603fc71b41fd92fe275444e40cd805e03345fa41b98372367c2288d8c8373114c22f8e7882ff242c5368281141d030668a817f018233b20bfcced1a2a08141038406818300142238ced069e13bc0dc8039182a34e423280c10d9a33ec68a80550206099a032c1b90072305423280c10d9a16e446a8d1519f612d40fb8055090e33b4697817f09de0d141278064837306e41a88c7c837306e460a8ced009235041ef81f703fa453467d43df9a720f7c6998d4119da114c26f8d1487bf0d146a18d4119da0f7c6a08d390a4a33b42298a7f1fca18da0dcc1b91a29093e1ad8d32837306e40818d38837335040dc8c7d06a6350c2938005049e030448541b99a8202c407e8071018234e408a86da818306e460a8d150182350c2508d2d07aa33b2250cd150182350c2508c7d03723054676882b068634ca252c05704cd128667681b9182a34541028005018213bc01a8e990cc61c346a1852109423b6469944a189420d1c69644a18372305468a80c107aa350a060cd15018207dc0dc8c1503fe082c67d8d41093f1224233c6b10135030668a8005018231f46768353088f2ff469640c189f606e460a8027018106e62238467037231f46968d150072350467684531a72150c26f83451a65119e01c81b91a5a0d4c2a141b9888e33b40dc8bfc888f00e46a083df19d9101e60a80391a810fce292849e87bf081c68a43cf83ee00f2032c353068a019463e41b9800a3452060cd15000a03020d8c0ff150d069e0d385350b420dea048c35501360ecc0484119878a429a048c091004e0d3c5778050812302441a48539004e007c08c866d035206ac0dc862c8233009c04d8539096613ec04884dd076204640d8850482330ec40d889b714760f3c522811914910f3e2e18fb7146906c600281b1031d0dae0af860486b300dc1e74185830a4082149c5f30a72101a13cc0e10e75093605486b8844302a41f9869902dd087e1b483f306d500ee01d8253216e29fa05ec1fd04f1026e27d8349013614e42308027003e02442798221043e0a7405e83de843f14e404d8091043e06c41a484ab0966009c2819001049a00144da80ee849b072c282844683330a741ef409b89f6009c04783550332026c2448027003e13cc3ff8293049a44e4013801f09e61ffc4da424d93be09320ccc4f3033205ae2308027003e05ac0df881f097509361b188c6817b121c281824d01790a4e149848701350a4e243846109760a4c21f8539004e007c2d88461044202f43968d84852714e424383490a050a3e10784a484cf00141028a8684b7118c87442118b422ffa08ec46715ce26e431c86f0800f362c10880430076395c65f800706a639b2003c2111b1604747358453000e372423b81fd1cca149425087050e1a362c01d8cbf0086395c08e8e6b1cca38440028bdd0b7908460038dc9023a39ac23b8d8b03fa3994708800504ce1a9209ec0ff052904760038dc9027a315c02a8d8b03f6399408e8e5708be0844873411d877a0472108c1031c2104f609e847d1cad04f60038dc91b16446c35586670c96384208ece11000e37246c5800503f217a46918039000e37246c581f9000a399462b810300aa0d0c72e813d197e0d4c73684c3023904f6180803f0382026426486250c4e181c30e813c82ff00140818a86800f05fc7358d8b08a6384410380071cae00143be86650d52) (ReplayFast.packedGroup 6 0x12bc05289b50a760d2c05c80cf9b0a0f8c0d58ac0817326d4013801f07221272052c0a500420244722852103ee35dc1a88cb30c6e130c1a18e2c814b00840488e191aee09c466a80211aee024411f862f080a0294172819f046a0b1c0f181c4816f0b3c0cf40ad896602b44da80210122009c05c83bd07a502b601084af012207dc013801f0a4202dc7228d77017202b43b88213189102b626084c3098a0a747168de3015a0f4c1d5804f0a1502e60cd8cd4816f02dc25580911d7e060c19740b7819e00840d084b30122009c00f8521024605848228eb302be012c0278491010e0efc2ed82e1028a02e4083871d02ca0e9c35080b70c12115c2eb412380420e9c1f040cf86960684259809102461d1406781cb0792097a091c021095e12ac013801f02463d5c26c83910331048e259809114b6097c0e540c5800a39341248de8805b00d447440218966092c04883af07620ecc25784b3005a008475f802706961c6c2ef825f14b61412010c3b107660e6c36a871b2002028c29d85db004e007c7768137014e031473985050466148c18a86a107f600848418609078a29e477a81ce818b0314065836b07f500b60488ebf0956024429d83b107360ecc0138f47003a006c008801f031e0cac09182e700590d76259824a869b0d341af41a1896612bc642419b847e40943c94075851a0de40de860300ea0fc434d906d1d7617ac0d0819b20b50cce10281ff19b5089e2ec88b6806f00dc6b68e1d006a089a01bc03717fa166a0f8c19303e10c465fe8d7a8617383c6bd82a91a250c062048ee285ff102418540f5881203d2160c4090ca9069620481a48573102430b40a38572028c6b642b9808600fc68342b18572343214ac3e90e1e072a088c10b0429038e08a811101c60172143c00506f509ee09a854101361612138c1f717f909ae01a81fb1d3109562bd82e30aae3614288813e82d702440b54251800a081474c424ba00604da11ec06b0c6908c60138039036a12f2113c4591f5e3a62003c2a9000d088616183ec843f105c898854e83c3078451b4219800a289c46c8285146d080619b823c83c302dc4ec41c18dd63c1c374869303823e720e2cebd01ca1ae20e0cfbf1fb505fe688827b018104b60fb817f051a239a08bc1f7007a257206fc3b10b6a026c20c40dda0d620fc10f40c79d6e19a4100409f869e122a049d0ad21ba0fbc890407b809e2d8202bc00b023901360138057047e01341ff80e104423b9a02bc04d000a042c05880571ae635ec6bc852501ba038406f823f013e085c00280e3004e031c12a82150cea280434b8a1480af001403c81c101ba038408580df047e013404f83ff098220fc11a82170812038c01380f100ae2c146268c4b188a310c292830105ca031c61e82151856280450a84771e3e3fac1ae87010e0e1c1433d865b0da21c342a8854d06fa13a42ff86fc80f311642298e4880af08fc02683ff086e001408580e10126045c03c805700aa389c6e2857304e101e6002804d0126045c71c803501ba038408580df047e027c078807b00f2186a08bc0e1047e037411a8005021603c408b82e5018e38246de82b10552062c70a83c11a19045e29280dd01c2037c11f809f004e031c10a8a0e818f038406e869901c6009c063409381ba038408580df047e013404f8699046a001407180271c920b9404980551b86031e125826a813f07dc897895c8127383407889290d860aac70d83c11c9501e63048035047e01341ff843701c220fc00280e301e2082403d861f0c461c3438480791c6243d444f8e2680f3082401a823f07fe10fc21784c101c2037c08580dd01e21494143841b09d21674002823f0ade15ec0da912f1b8d0136002810b01c203c405884210462027c03c86b3009a1b242918057012600d4104845304a201ec29585250c363ffc30490f51c62446c1a382328127042c118809f01c20134364852300ae0bfc0e4842100f21acc002802701e235ec6ac8525089a07141138d71068e031c11987ef006e1c74536811701261a82026c10b0462108403c86b3013e001401380f112ba073c0e1847700aa07846bd8d59125214942268ccd098a08cc3fb841d050e1c04026865b0fde00cc66f8b7f025a35ac2a98d7483c3015423b80f1006a114c03d861b0c4619a43848bd900fa128a03cc09f021608c4210800501c603840d480f108f2073c02a8079084a148c1a385f7006a07ec03d861b0c1226546ef82491c6101e60858231013e03840d48479039e01540e1800501be038c01380f104660bf401b80c700f20a543c98d7b1ab216e47a38f271de6148c35087ef08fe19a408b8607043245440f04079806e03840d48479000a037c07180f100f20dcc5bf8149025a0c4439c86a10da607ec6b580631aea046419941cf800a0b0203cc00102da001403c81cf00aa351a1b9ccdf052a33c204fc1f7021608c4210800501c203c406383830d6608540e487ef022e15cc291805706e608cc1a38387038200d42298679186a14946f3809f1c610e0e085823101be038c078838306a208ca1c3c421000a038c0708d7b1ab235c41c3820f084a17da1c3c0f10d66149411385730a450e0e0fb800506e6015c7a3852286e724a4873845f1af5026618080990e9d0dc6801853c86bf32dc07f8e3886b701542d08ded1e920c921a6c0fd0206)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac13e82d71af20b0c2f286c305560ee4193404d800a00ac07180050056030c042804d0226108c144805c830f0aa46054111983628846b740c38186044452d804d02250446061830c82171a7413f40c3807a00e416a810b14b6030c2118111070a1acc002802b059e0c2c0c785250ad2009c5638981159a27645458fd30c0606ec0a08f0881870734061410b800a00ac1aa80e28187030c085417588b209ca024c0490d763b3c25f416388c60432049cac913b60674566402b82ea38ec1dd802b012634346b98191012635cc70a8d0d008238dc81386a30c1a058c0ba8e3b0ab6108c6de811708662ff42ce823f1e6210842a790291299058e0498d0d1c2a01040c38e35188a05b40158e37173235cc34386ab22c20aa45fe86231b7a382411f816305860bd417286ee8057024c01541758562024e1de8d73032638dc0cd81871c2a446c351860d00862ff411f819902ea36f435586230d4218242298e350e4a31140498e21034238ec0c583d10256447c290834083430e9402b80db0d9d05d670a804308a6061c23b84331e3e05d42ce85210de238ea0cdc1f7007a1a1a0ccce151ae62ff42a783bf16fe062a0c9c3bf00720ef470a8c451ae6062c0c981d51b79064e095911b0d56199c22f826b047e3bac759821e80df01bc24c4191855238220c3c3b31ae60ec438b402b80563432045c4610115058e0b18c4482eb385410e8e3480570cc46b982a9005638220b1d0dd1c41058608b82970d0d057e230810c825f35ec1558e0e82171d2c085812e82b7010c36b403f808200fc8664139886e10bc0864131837e0432022c04507f1043625d80210969040e1ee836881cb232c45688d1118a070433740db9f06026c77640cd9a8e35d421a8d6e8157121c048c25b00423a8a035c06b00361d22035c00513e60244002806b051a22540358091000a0a344728091000a01ac14688df0a42064424d856f0dee16a2048c06b0a4204d43718fe31f52038419c82d680d700144f98005146e006c09a82d7027214fa033c1f7007a019c4ae85b101220434084806b049a06ac2dc8363003616d42e780cd02de0fb43a184fd01b602ac24382ad05560a5466f8a5b009a200a06dc109056e06ac232843b052a296c1a3804d01aa2ad2066c1f7007a2574084848314a202ae0fb803d12ba16e42da85cf04860bf44b380ab0e86071c2a482ab1836351c6ac8d7b1506131435086a90cae036c0eb8d6f126217f2055cef91d4e0f0a035c06b0123019c0fb803d003602440fb803d12ba16e404d853e812325742568027015a13f2035c06703ee00f44ae85b50036044c27e806b0dfe02440098ad903ee00f44ae81090dee136c0c78803021a296a048c1f7007a257408484db024a063a035c1f7007a019c38184fc80cf07dc00d806b012206a40818067031d02460fb806b03d608f404883bf00cd024600d818f07661be2035c3ed114608f2033c1f705ea02ac033803d003616742da8131047a01ac2f882ed064207cc13a846f05d21b0c07280cd077614dc18b8521012104c62d781c905de04fc0c985171035040e0c18eb30c6a366439e4091956a19fa033c06701223e44055c1ef0d8a3aac0ad409189b202ac176823c8037040c00d81f705a204c437f809082630bac75f4103803614742888091825a006c0fb803d22c5006e0af81f702c210f400d81171ee60b440f7401b82c2009c00f815f087a07dc16885b10036102c7a18cbd09e21a7c0b784d502c633a400e84d7017e024200dc16102be006c2c240cb838a1d3200dc16102be3bb40af8161019616d42d885b905a212b4013801f03ee00f41b1819b0a7e2b5c27e850d0fba006c0818ef906a20f0a081c923020605b444e401b84be1ef4179801b066e02a423d8130819716d425681831d66009c00f853f0a1a1f743de80cb084e0e520b0c15f03ee00f40b082d102ea1bec0c381831d6632f40d087bd019206620d0c1f7007a09e40cccab509f9061e0ba85b503ee042446a82d1007a06640cd8489197a0a3c0c3801d0731066e1998c0703f230220ccc1750b6a07dc08488d505a205840af803d0332066c491840302da26020cdc2a3054214041a885be833307dc01e828303323c144ad8141138106660ba85b503ee00f455a84fd079a10b44cd417582ea045c168816103ee00f4064856082eb07dc01e8ab514a5058616881f7007a00140b08a530b6a13f47a183cd1e0a10b47eb857882c3001440a415f83ee057c1bb818d02bf13ec09a82ea82a740141604123825644d205cc00501fa24aa056c5110a1e14340918411022e12ec2dc85b506c602e408380ad145a021c62083c7188d048e0108214817314441828021082202b42c583050a22008420885cf015a143c28680b91a8e0aac6da8a2d010e0f1c6df40b9860a14440108411015a14e428785f303f602e46c283c71ae902e6288841103f623d400f87dd0a8a173c6bd845508fe070c1598d710a2615940c783ab0e6a1c741e486a11ab2131406d40ad895a007c3ee84a90b120caa052c5890ffd02460f3823a80a326d432281530b2100862598021049602b2010c35d0966029401080b9095e12ac048820f042626d4013801f0a7608940af835700a2145409181750722072c7ab825e82bf26d429d831b0746048e013801f1b0a142c19f80ce817312cc04880210956) (ReplayFast.packedGroup 6 0x3fdc27b801f00923d8c40882c905a20e02025c0151ffa00be01780158096005446a8048802b01ac3a8801f09e6019404d849f05a605ac04583fb019617d400a8353068a02bc348404b83121d4424584fb068a2ad432e80eb0126045a017c7510cba2ad408b834901d5005600a86fb0016211a00ac4fb0056125c00a8355005d0126006804905aa0b44025834f09160242049c38f0205024603580670221012e02482d109f6019c16a800d013601ac0714049803213ec13d809b009200ac00685410a2241842828f831fee007c27b881109e6148402584231d9e183c78a8239136a069c1c88254809709ec04d800d003e204421c8f830f363fdc2a0802b009602b41b086f503e1012600c84fb04f600ac006809b0a821444282801f09ee204421c8f831fee13cc1a9804b1d9e0124305404b8096038c08b83fd091a23ac2c8404b842a15cc028804a80d33e5404880d48033027c00c404b93be059200cc11d0096003408c80c9000a00640cc846913720452025c0c9000a00340cc804b137201a2025c11901920014015800d02fe07f400281650126050402584910611032600686f7019200aa034c349000a0464006866d06da0da403480e720ca03b44d48165034e024a08ac34506da0da435d80ed8ae603b200cc48b077e0e9c1a4800d205a04640c1811500320db45b4821901da0b3c10a86f506dd046604d88470526132c0b78138822b006404281988033007c27b827b0a823e0c01587f10dea02b4095801881db0584071c1910055033e06782f88097012c070c00d121d012e070804b159d038656580e101c60b3c2ce859681c70dd409b85111571038650980e100d60a0453884fb1dd9038656583f10e7e284a025cacb0b3a0de40258a13059e165a06fc42f087e133406a40cf853e011c1f54015869e015c0158349069e122c06f8ff7074a033c2db82eb1ffa143c3428d850029033e1d280df06aa32d41a48ff7004e0ec41718e43019e245a066c5270dc9025e22c89748123121c0af408b890a057a03ac5b305c60242039c9a70416081c613402f80ea01cc0178e1b01360b342dc8dce805f01d4039845b012e373c0458021005d022e6e78075005e026c49b8039011605dc0668bf9190632540fd8d88819b03346ac8db1027a30da066c247069217da04bc075004e0bac29c8cb51bca025c047802f049e236204bcbe10d56199c0fb81d11af101ce0398e1e80eb01ac09a8ab701c101ce0138cb91bd2259c725809700420a1c04782db189d013e12080c301da0662025c49b00e9010e01a8250805b010c0164047804e038a01bc03d0b8d00be0028534804b0ccc78540178306004413340158ab2390a009cdcb034639ba008c3b30096045400b8013004a04e400881f7097a3bb43de40118022005c11f80e5009e23e41e94011802e00940258115077e08fc00a820f00423e5439080e5009e259c01780110ca20b8418a8bfd0d4235ac36983a7019a35d408c90a8804b012c08a825f002e039402783bf12ce08fc023802f002a004c00881930e4e00dc35b80890b42260c430885d13b628440d981b5042a243409180b305c2041c0978025062a2ff4769807302d203cc2e885d30d562d3c2388473001e05f4180403783ee257416b815705e60b24191813f1fbe09a405f4025804a35b461f8e1b006e168420f81ae804b009439141939afa393470f8cb9064e0cf200bc04f09160efc027804b002e097c1d98193045a11b41d9819301b6039400882d505a21cac65e903303332ad401541938326012c12f801303161ef20c9c3b3077e08fc072804f00220b4416a81ed0b76045c2c6844107a5062e26984d702dd04ee3a182ab0b9d0456027848a81cb013c089848b008e012c09d8113009e004c12f83ad07660b3c16887bd01ca3bb40c583a7097a0b2416583e3136a0ff2072c115059e0b44179839711f2277c07241918cba3ff4208413b822604ec0c881990326013c245837083330ecc025804f02260644023813b03260bcc005872b03ee00140cd819d0a62113c5fe8198833b27940b2419b85e614640fe856702ca0de48b241999b4a308c1ac8da68327012c027811302760084005820f0326004c0c54193832204e4089804f02760084005804b00261ef20c8c2d50275062e22290330b89058e47c83da8277044c16b801b05e61cac09d8a05118e281c4d7893d029e03d2089c06b026a04dc06141118cba00aa078c4fb00d5038e289851119910386125806a819301ac167861881870034042c06b0107001416a82cf0dee0bc2026c2e302c50036026800d010a020c16782f30acd0216026800d010a030c16c80c90a660b3c39840c385e6273a042c04d001a0214179896f1546280c5504085809a003404182cf010a03240714085a2de165a041c0830019013600682d501050036026800d05aa0b4402ec06713e50036026805d001a01c401e82cf1b9e28d44a78a2b0de628e202ec0271f2a3e14118400d809a072c02e89f3059e08540e98683009a072c02e89f3043603c400680851aee0fec1dc83b5078a028c0618110810b01340e5805d13e6086c00680f1010a31244d58e2301873c142b9408584360b3c02683fb07720e7c1da83c501462b7432f86d317fa03c461f8e171356429c7098e050ae60384099400d9af2390c1da800c80bb009c0fb895d07fa)) (q (ReplayFast.packedGroup 6 0x5404f88c71426281c5bd89af127a03d4060814f02a215bc5028a0b0b1e284200fc083002a01ac7e581ab0352020c00a806b00160bcc04f801f08f214fc29d8ebf008e0294286801b010a0f6a052cf7d0f160b5a040c08113d60274262815b2285027e041809b80163bb2041c0150106026c168816281370054041806b118e0bcc5038a05135e24f40a780aa8107005400d82d701360a34041409b802a283c00d8acf159a27644c08a03158d020e168890b121a180444e890907e2326445b401585aa092c00a809b05aa0b3c04180150149026e00282f31469020e002894f059e0bcc16a809e802b0b5404182cf05e6027c16782d5002a2ad404d8a8d15162a3c4f886eb0e261bb439783f10ade1de429385a88137005455a82d501060b3c179809b029e29d448689db0157050407a409b954229d4540401581860b5400a809b202e13ac04f80a592122a2454e8ac905be275a04fc3031305005604d8f91042e40cc0e9901709d600544b4896f05320b544c182bd0d1624b434a82dc802b026c81981d3202e13ac04f801511e20a6c6b34015813613ac80b903303a6027c1bc82d50029027e4858a8b153e053c14c82bb0d1e190c04f82d51599027e32c899681371ccc16a809f05e60b3c0a0809b014a03d40a78a55050a2a2a052c8f1121a23ec0ef890e813f22dc4ec82851381026e54f88fb050a2982049c2c5026502460b68a990dba0fd203fc2cf187501a6101835a80af35ec72682af1a25014e0398c6c80a300740ae8244809f11940864013877a00ac009807f1282316402b826100a2121c0278563065a08a4034808b089610c42318e7d1b1a0814021865f0cd2024425e858d0126124c1978dcb00a6076c15a844901f1024e03f805100ae024425e82d10dfd0246009807f00a2121c02b80690116118475f8cd68117036c25c406980ae013c009856304560cb402880ab01160ca46c68e7d009e050c0348011084d022e009805700fe014466b88d480ff015c130801300a2121c027802b03ee008403f8c59001601341078d8d1d1e372c819804300aa197c33486d303b60ad404883c5065e158c00e8229011616e41eb8f951cea0a9c8538e4e8117014410780570026121c0279033113e09dc2b18dcb00fe3164015800b009a3a3c6c68e770d0a024c05c808a812705b41d38d248123015c028820f002640cc6fe408b84ae330203fc7412019015e028804d1cfa363402b8069855e349202bc05100ae008402682d5059e3e54753814280af00ac009894118b21b243148dcb001a013c46389fd01fa098c66082571be501460278fcb0056014402b8e7900d23304130802b05223632034c013001a15fc0278d8d00ae39e4015801302023a0403481f71cf611341308c59006a18ea034c01300562504507820b18b1015e02b80130ae6083402b802b00163a0473d81f71cf2013c6e580691be60f242e640698a96031c33e4057802600ac3648117141e01460058e808027013c01580690016004c73c8fcb1d02283c1038d8c802700ac006805700d2004c096807e8027004c73b800b0a762b5c0348057001a007c015853f037e1434288803d18b202140ff801b00a2372a042c441014a23e2009c0690b720b5c02785b905e60ad4026800b0072316474780690056363410280430cbe19a47be8013148e050a03fcd01118d01a603481f71cde0034027802b000a002c109820d1cf63a046c68e790372372c7f986310e021c2469280c70cce00446f98b450ce63302034c00b1cf639bc62c802b1b1a116403480fd094901a60fb800b1cf6363422c802b000a316401a8e990cbe19a40348e6f009e330412b8df30632083c6e54069801600ac73c8c591cde001474080d71b19015e02b8d8d04c207dc737802b001639ec22c806918b2010c32f86610cd218344a98ab31b96083c73c4069801639bc0158039084639e474089e11b95015e1308e6f0056363401e8c59040a002c73d84590086197c33489531b9619843068ab31cf213c477680570b7201fc2208e7680af12f473c404f809e00ac035820f005601ac0fb8135000a372c0278d8d00ae0984819827701d2002c02682131d1e316402a8035044611fc7a38e6e80af00ac035804f00ae008410c4057807201340da404f809e002c73d404f89ba00ac73c8543019901362da804c80930044092403f801202ea017c03f19c1009e60782a918a1006632490a8802b405c28c400b8016005401384dd05aa0b3c09b824b0a2200ac830840d005e15bc2fd80490b060fa42d3400b80320ecc0058019009e0ed402b400b801a024455a801505aa007c2308069028e0d14005404f801a024455a801505aa00641fd808b009e002c12c839d068a3e442b98dfa809f003400a8091156a022c167801f010a013c7c8857301be13fc10a825d031d013e0068091156a006400a82d5099e03742fc83d9009e04a2048c00d005606340424019802a0b5400c408b8092003400a8ecf05aa007c1fd808b0312002c18d86bb073a13d41b5408b876604740068015059e02140aa85dd031d012e66f82091a210056025818d00d60054015406580ce0b5a025c01501e200aa00ac349002900be2078a88802b00bc00a87510096104408b883b00ca13dc279879b0cd6045c3a8808f05ae19140bd81e90829019600a87510096104408b883b005e) (ReplayFast.packedGroup 6 0x1401b40718356024a034c00500d200ee296803a80df062c6ad400580160014000804909ca0032024cacb01c200341bc804880633e44018400f9f220054018400d801a003a036c00d01c501a60068a3680cf00340694037801a00da02dc00d1f29016600686cc80af00340634053801a0422027c00d015100860058971022e3a6432f866917fa08540448c3f1b6e008405e4047855e000a01dc5250001002600688d4800700ec725800300120f3c1c54009801a002c0008a0f0a4a00aa001cd7d031e000c0048e1e8077000c70f818f1afa00ec004c1f70016000419e8cb900122ff201dc00d11aa002c6be818f0006387c0608e47008e313c0b6803b22c21574062810b033d011e027800d097a04240f28046809f021c268403b801a000c7238d7d031e259c70f80c100e205b454c8bfd0d4e023c36f848900de10b41c484b71c52020c720400380a611f46be800b009e00ac00183511971002600580b70189000e0058d7d00da063c62780c101fe000c0fb808f0d3a023416c82e501e1000e1298a7f0076000c33280090282188403b40538056003400580010132392a019c5bf0065010600684bc80670b0c0464031801a0372000c031189a037c0004031808232dc0198d7b00f201c40298e4900622b84332862b007e00aa018c0591c8a00c472680010082296c0198e49196e0d340348dc5024604ba018c057000200c41df8e4c806335ec70e911b0d461834020803300e2014c0748a5b00b239147248001025e03d4018405987660002020c03300e2014c0008351008203a202bc3c1000100ce000804d1c9a00cc097800d0082296c11f805b0ad6059c16782d101a100ce00680331c3a35ec88d86ab0cce01342ed8e4d0efa09ac0fb812f1b8a10b43664041847e02b2019c3bd00030004724804f1af5000668980011c9a0abc6bd40018082125c4de8d7b00ae38745fe823f0616156c000803301860c7a019cd13008231340198057032e38747bb86a10cd2125c6e2821520ce008603e8bd88003000402b8041189a32dc02d8021148e3712000cd1300ae38746bd804100e60abc7268c4d00020ec472240579af6344c15783bb1c99013e689804d00cd010618584231b8a00f40208e4503ee013c04f8e2700ae03241d48c3b1c7e0ad4145404f807a07dc02c8056808300e401e81f71a2635ec02086ab0cce03ac157830b009e3932020cd131af601041da8067855e393202ccd7b1c3a2ff4185804f8ab608fc06480d500b60a92020ce1d1a2601047668e4d00ea39240cb83148063048c6e2402188ee03cc07d80ff006201540e18b9f032e387417e8ed30e3a404418386010d4219a45ec81dd029e413438c871f0d1a0694600812101290036027804d010a0164010800d002a012405a80ef01b1008602782d10042005425484ad009a16e4045806705e6033c053800d00161ef4759818e80cf0164168802100ce02ec024400d804200f40108f1b001a16e416b809b1e3600341d9804d002a1a7204dc0211e3600342dc8049009a005402c80bb01ce036c2b785ce801b026c024805906a2039c78d804d0162003406580ab0306028405240ab87860dfc05581811f863a8207ac5a1064903b60058720806f12f401b401b84be03b400d40f18e5237a2077c0db0ade039a017cd37005e3442076c3eb04da0be2017c2f7005500b60ad802d005d03ae03c84b081d30c4470e400d801a089a073c00d0819038e006906881bf003481640dd801a066206dc00d20c1035e006811a81ab00347aa40a1801a0282069c00d0ded03360068b1e806f003401b40cb801a06da064c00d02a9031e006865c818700342cf40bb801a104205cc00d1eb102d60068164816700347eb40af801a3b3a056c00d100502ae00689068153003452640a5824e3baa04fc00d0d750266292800e812f107c3b8403f806a03fc01f81b0811f173c1b382af0049021601086c680b3002c75f40218042013a007c00d158627640c08ac7121606f456785ff10ae216c0248ab5001e28dc0f08c7b15d215c43cc86470c9a193c27384e107d21b843198ec51d420cd41bf854706da29b406982ff020a052c08f83cb010a05a41c68abd0db218446fd901f07c60564215831d159a15f40ec85090b421202007cacf121627640248ab51586060456381bd0bfe08fc02c8a6d001e0bec069808f1d8a3a842b881530f32304c22a8547023e0f2c76c84a70719023e0de8fc280b30bcc1b68f91153e0cd410b8184801f242c4ec804901ee2b1c5618181037a29b417d800f0572191c4c080591585003e56389d9159e242c0de804906ea08fc05980b501ee29b4007866f1302053c8b282d11515003e17d8ac313b206045638acf0bfe215c42d80150dd21bac33b86e105721c4c7628ea1023e003c042c14d1301003e04c800f213a1b0430a833b0a0e0992041c59d13c50206235884c809f002c2a14049802a00aa023c2a307ee16b2022c45d012d007e1898d348037157c12f822f220900560068083002a01ac7e5801f0016027c00a806b05e6095c00d81ab015208040778fdf0bc5006e00f801500d6095c179809f009a023c024804700360b5c7be8139008a080449184f1057e0814199814121d61f2a00fc00b01060054035808f0a420014179801f0092150c29f804d0a1e011c00d82d71efa013c0228080808f))) (q (q (ReplayFast.packedGroup 5 0xb4003800503ee005c5fe8714805b01344f5809d07aa248a013c017031e0134361401f877a007a010c01700bd007e01480070016001400b86c3003a00b422c80210086198c1a3870d003e3c8423a40218016001c014802d000a07dc0138020805b005c67740278052007400b845914fe1994315803f003d008600b8236800f00140fb8017000e00841df8bfd005900960fb8015004d00860108007877a00941dd8006805b00541704027802e00040a2833d05c10086005800503ee0084002802f005a2b74330860d0cca1aa400b8b990baa164c293809718c9001e229800b002e00bc003809d0806248c0c780c10422010a010cbfd004100961d9800b03ee0d441da8005005e2fd456e86630e1a005c003809d031e030429382ab18ee05d42b784ec8043005c0178026803b005c0178178802f005c1a88017004a0074040802100b9009600b83bd003a005c014802f004201ac01840218066007600b8029005e085400e8025004100de01b826e8043005c014802f00160b3c10a81f7000a09bc16c82e505e601ec5fa80450cbe3adc08980208067005c014803300ad00c61b3810f0412014a012c351002d007611082c300520ed4040831f0c72007403040218002011c67e895118e9005e00b8021004a40fc1728b6101ca00c200bc021004a0164025801700ca014a02ccea70872060c0fa404b80420094753843107da00bc10a82d50261005e00b8020804b0b3c1618053022e0b44020402180960014012804d005e00b400a805118760fb400e863500410146161805680970094026804b0ab600bc10a822107120c7c1618a4705ca01a4426825d1f22014402c4069809a00bc10a831f003a0b0c31c80618a36161a01bc2f3006d016603882e30ab630440178215059e08840ca836480970ec4012c005005e00542e58367008e2ff402581f7005e00540238367004a10b402c405f82e6392a017c0df00d20eec0174007855e001a017c06906a201a4039802f019202bc066806100be02fc089402f869e00a41e780010006043c02381710b4231d4017817480e70ebc034c06901be005400283cf17fa1752034c0c9079e014c03f80df079e001400a84948067002c0194057822e014e00289f300ae283402489af22de0bcc503402980d20ef402680530082016c16780150051014e02682d505a20054029802880d300140338113005501160228e98809f02e45084037809e00dc027805d85a2001402e404f8186002c05682d5059e013c0268c3b02261b0c034802a809f02b4005804f0226063a027c0c305ca104c09a8001000600141a58351005614bc05185cb009e15bc3a3403780d6) (ReplayFast.packedGroup 4 0x3b3402a80ed0b7e1a8401182a10cd200c489b40078036013400a800b0002006c014802d003e00241d9802708aa0c3c35086d300220e9c5b0814903060064003401b802a002c006802f007600aa004c00b05aa0054000800308aa1674012818f003600a40048039005a05c41b38091078a134200dc2d5002a063c028800b00a6045c01b82f300360b3c0284007800e018a018c2610b8100be0038d78805b001c6b64027800e35da012c00719bd00860038c1a803f001c6be401d800e356200bc0071a8d004e03382f0801f01242b7806c800f002c003800f00d6001400e83bf002e00bc0598106801f0054009801d003e001c12b83bf004a005c0178107041200840c1800f1f69007e00e83bf0026005c01781070412008401284f10912001c12f806f05e6080413481270802007a012c017005e04ea00fc01d000e0efc0098017005e041c104804100410076009801f009a009410282070039009600f804d002e00bc01385e50412061a00fc017005e063c1028c0c8027014c003c00b000a07dc00f8007077e0094009802c804b005c0178bfd0c81004e005801f000e0efc2ed800503ee00d474c86650d521c74012800701ae0efc00f801705c20d2c2bb8012804b002c00f8007077e0092016cbfd002e06b2003c01f000e002c00b802f004e)) (q (ReplayFast.packedGroup 2 0x4020802f001a000c01080090936013a004c00100a5000e01e8001800200540014001877e0002001c01f000e003c01540018036013400d81f70426083c00a800b0052001c11f8025005a000c13f800106ce002484c8257028200744ed856f0b550026003800b0272016c0148025005a005c001818f0042) (ReplayFast.packedGroup 1 0x3000a0b3c16a800080070014003803d00060082000c0010025001e000806a800702cc000c015000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27450 : (runProg 6 (evenMask 217) (s27450,get4 s27450 0) p27450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h76 h82 h88 h90 h92 h94 h96 h100 h102 h104 h106 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4262,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,Z5219,Z977,Z977⟩,⟨(R Z2318 u46 46),Z6728,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3269 63),Z7486,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4716 u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1188,(R (R Z5588 u36 36) u100 100),Z1188,Z1188⟩,⟨Z2619,(R Z6902 u82 82),Z2619,Z2619⟩,⟨Z3547,Z7766,Z3547,Z3547⟩⟩,⟨⟨Z369,(R Z4848 u126 126),Z369,Z369⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z7080,Z2806,Z2806⟩,Z3793⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2095,Z6300,Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z7218 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4050 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4430 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z5310,Z1039,Z1039⟩,⟨(R u49 Z2515 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R Z7532 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z221 65),(R Z4745 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R (R Z5670 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2670 u36 36),Z6937,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3632⟩,⟨⟨(R u1 Z423 1),(R (R Z4900 u112 112) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1786 u36 36),Z6052,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2859,Z7105,Z2859,Z2859⟩,Z3832⟩,⟨⟨(R u15 Z735 15),(R (R Z5052 u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z2166 106),(R Z6396 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3085,(R (R Z7276 u82 82) u104 104),Z3085,Z3085⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5405,Z1077,Z1077⟩,⟨(R u113 Z2535 113),(R Z6797 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7556 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z273 u38 38),Z4768,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2700,(R Z6994 u104 104),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u26 Z471 26),(R Z4931 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1923 u109 109),Z6148,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z7171,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2182 106),Z6564,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3126 63),(R Z7315 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4583 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z5444 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u113 Z2568 113),Z6847,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R Z7615 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z334 79),Z4796,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1470 u30 30),(R Z5861 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2762,(R Z7043 u82 82),Z2762,Z2762⟩,Z3733⟩,⟨⟨(R u79 Z556 79),(R (R Z4962 u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1993,(R Z6224 u82 82),Z1993,Z1993⟩,⟨(R u113 Z2955 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3974 u76 76)⟩,⟨⟨Z943,(R (R Z5179 u78 78) u112 112),Z943,Z943⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,⟨(R u63 Z3237 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4276 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z986,(R (R Z5269 u36 36) u100 100),Z986,Z986⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6732,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7494 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4724,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1195,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1195,Z1195⟩,⟨(R u113 Z2624 113),(R Z6908 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7800 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z378,(R (R (R Z4864 u36 36) u100 100) u112 112),Z378,Z378⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2824 63),(R Z7086 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3800⟩,⟨⟨(R u79 Z656 79),(R (R Z5031 u76 76) u109 109),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2104 u42 42),Z6328,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7225 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4454 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z5324,Z1051,Z1051⟩,⟨(R u49 Z2522 49),(R Z6763 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3375,(R Z7538 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z232 65),(R Z4749 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),(R (R Z5704 u112 112) u126 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2678,Z6944,Z2678,Z2678⟩,Z3639⟩,⟨⟨(R u65 Z437 65),(R (R Z4904 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1809,Z6084,Z1809,Z1809⟩,⟨Z2875,Z7134,Z2875,Z2875⟩,Z3856⟩,⟨⟨(R u79 Z748 79),(R (R Z5056 u76 76) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2170 106),(R Z6424 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3095 u28 28),(R Z7286 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4558 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R Z5410 u109 109),Z1083,Z1083⟩,⟨(R u113 Z2540 113),(R Z6801 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7564 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u102 Z289 102),Z4778,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 Z1375 92),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2727 113),Z7007,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4935 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6168,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u49 Z2921 49),(R Z7175 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5101 u78 78) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2192,Z6584,Z2192,Z2192⟩,⟨(R u63 Z3140 63),Z7331,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4634 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5467 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u113 Z2573 113),(R Z6868 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z7630,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z343 79),(R Z4809 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1480 94),(R (R Z5871 u112 112) u126 126),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2774 u38 38),(R Z7050 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3758⟩,⟨⟨Z574,(R (R (R Z4981 u36 36) u76 76) u100 100),Z574,Z574⟩,⟨(R Z2024 u104 104),(R Z6240 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z7201 u82 82),Z2965,Z2965⟩,Z3986⟩,⟨⟨Z960,(R (R Z5188 u78 78) u112 112),Z960,Z960⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,⟨(R u63 Z3242 63),(R Z7410 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5275 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6745,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7500 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4733 u76 76) u78 78),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1204 u32 32),(R Z5631 u126 126),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u113 Z2635 113),(R Z6915 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4880,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6012,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2840 127),(R Z7092 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3817⟩,⟨⟨(R Z693 u46 46),(R (R Z5043 u76 76) u112 112),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u106 Z2112 106),(R Z6364 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3056 127),(R Z7254 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R (R Z5374 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u113 Z2527 113),Z6774,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z7544 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z247,(R Z4753 u78 78),Z247,Z247⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R Z5763 u36 36) u100 100) u109 109),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2688,(R (R Z6952 u88 88) u104 104),Z2688,Z2688⟩,Z3645⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1815 u100 100),Z6108,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2882,Z7149,Z2882,Z2882⟩,Z3861⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5070 u78 78),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6444,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u92 Z3106 92),(R Z7293 u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R (R Z4119 u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4572 u36 36) u100 100) u109 109),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1092,(R Z5416 u126 126),Z1092,Z1092⟩,⟨(R u49 Z2544 49),Z6808,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7592,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z305 15),(R Z4783 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u113 Z2738 113),(R Z7020 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3694⟩,⟨⟨(R u15 Z519 15),(R Z4946 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z6180 u82 82) u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u49 Z2930 49),(R Z7183 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3886⟩,⟨⟨Z887,(R Z5135 u78 78),Z887,Z887⟩,⟨Z2204,Z6608,Z2204,Z2204⟩,⟨Z3182,Z7374,Z3182,Z3182⟩,(R (R Z4176 u78 78) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4678 u112 112),Z141,Z141⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5472 u36 36) u100 100) u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u49 Z2595 49),(R Z6884 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,Z7739,Z3524,Z3524⟩⟩,⟨⟨Z353,(R (R Z4828 u36 36) u100 100),Z353,Z353⟩,⟨(R Z1499 u95 95),(R Z5886 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2779 u38 38),(R Z7054 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3762⟩,⟨⟨(R Z586 u28 28),(R Z4994 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2029,Z6264,Z2029,Z2029⟩,⟨(R u26 Z2980 26),(R (R Z7207 u82 82) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z966,Z5193,Z966,Z966⟩,⟨Z2261,Z6708,Z2261,Z2261⟩,⟨(R u127 Z3254 127),Z7445,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z5301,Z1026,Z1026⟩,⟨Z2479,(R Z6749 u82 82),Z2479,Z2479⟩,⟨Z3328,(R Z7526 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z201 1),(R Z4738 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),Z5650,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2652,Z6930,Z2652,Z2652⟩,Z3595⟩,⟨⟨(R u1 Z411 1),(R (R Z4894 u109 109) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6032,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2849 127),Z7098,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3828⟩,⟨⟨(R u15 Z727 15),(R (R Z5048 u76 76) u109 109),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2135 u109 109),(R Z6380 u88 88),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u127 Z3063 127),(R Z7264 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4482,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R (R Z5380 u36 36) u100 100),Z1072,Z1072⟩,⟨(R u113 Z2531 113),Z6790,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R (R Z7550 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4764 u78 78) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1361,(R (R (R Z5767 u36 36) u100 100) u126 126),Z1361,Z1361⟩,⟨(R Z2696 u100 100),(R Z6958 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3661⟩,⟨⟨Z455,(R Z4921 u76 76),Z455,Z455⟩,⟨Z1886,Z6132,Z1886,Z1886⟩,⟨Z2886,(R Z7157 u104 104),Z2886,Z2886⟩,Z3873⟩,⟨⟨(R u15 Z763 15),(R Z5080 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2178 106),(R Z6544 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u92 Z3117 92),(R Z7311 u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4578 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 Z1111 94),(R Z5439 u112 112),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u49 Z2548 49),(R Z6841 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7604,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4789 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3706⟩,⟨⟨Z536,(R Z4954 u76 76),Z536,Z536⟩,⟨Z1977,(R Z6204 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3911⟩,⟨⟨Z935,(R (R (R Z5154 u36 36) u78 78) u100 100),Z935,Z935⟩,⟨Z2224,(R Z6636 u104 104),Z2224,Z2224⟩,⟨(R (R Z3201 u30 30) u46 46),Z7395,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4706 u109 109) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1181 u95 95),(R (R Z5505 u112 112) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u49 Z2606 49),Z6898,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3542,(R Z7751 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z359,(R Z4837 u126 126),Z359,Z359⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5934,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2792,Z7066,Z2792,Z2792⟩,Z3771⟩,⟨⟨(R Z591 u28 28),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2050,Z6284,Z2050,Z2050⟩,⟨(R u106 Z3005 106),(R (R Z7212 u82 82) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4038⟩,⟨⟨Z971,Z5206,Z971,Z971⟩,⟨(R u106 Z2271 106),(R Z6717 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7465,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4273 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z5220,Z980,Z980⟩,⟨(R Z2319 u46 46),Z6729,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3270 63),Z7488,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z173,(R (R Z4718 u112 112) u126 126),Z173,Z173⟩,⟨Z1189,Z5595,Z1189,Z1189⟩,⟨(R u113 Z2621 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3550,Z7768,Z3550,Z3550⟩⟩,⟨⟨Z372,(R (R Z4860 u36 36) u100 100),Z372,Z372⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z7081,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2096,Z6312,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4432 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5311 u126 126),Z1044,Z1044⟩,⟨(R u49 Z2516 49),(R Z6759 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3359,(R Z7534 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4746 u76 76) u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5671 u36 36) u100 100) u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2671 u36 36),(R Z6939 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3633⟩,⟨⟨(R u1 Z424 1),Z4901,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1787 u36 36),Z6064,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2865,Z7106,Z2865,Z2865⟩,Z3847⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6400 u88 88),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3088,(R (R Z7277 u82 82) u104 104),Z3088,Z3088⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5406,Z1079,Z1079⟩,⟨(R u113 Z2536 113),(R Z6798 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z7558 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u102 Z277 102),Z4769,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 Z1369 92),(R (R (R Z5780 u36 36) u100 100) u109 109),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2706 49),Z6996,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨(R u26 Z473 26),(R (R Z4932 u76 76) u109 109),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6152,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z7172,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5098 u78 78) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2186 106),Z6568,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3127 63),(R Z7317 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4150 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4584 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R Z5450 u112 112),Z1130,Z1130⟩,⟨(R u113 Z2569 113),Z6854,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z7616 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z335 79),Z4797,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1471 u30 30),(R (R Z5864 u109 109) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2764,(R Z7044 u82 82),Z2764,Z2764⟩,Z3735⟩,⟨⟨(R u79 Z557 79),(R Z4963 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2001,(R Z6228 u82 82),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z7197 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3976 u76 76)⟩,⟨⟨Z948,(R Z5181 u78 78),Z948,Z948⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨(R u63 Z3238 63),(R Z7406 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,(R (R Z5271 u36 36) u100 100),Z989,Z989⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R Z7496 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z190 u100 100),(R Z4726 u126 126),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1198,(R (R Z5614 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u113 Z2632 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,(R Z7825 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z380,(R (R Z4865 u36 36) u100 100),Z380,Z380⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7087 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩,⟨⟨(R u79 Z658 79),(R (R Z5032 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2105 u42 42),Z6340,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),(R Z7226 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4456 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1052,(R (R Z5342 u36 36) u100 100),Z1052,Z1052⟩,⟨(R u49 Z2524 49),(R Z6765 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7539 u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4750 u76 76) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1297 26),Z5705,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2680,Z6945,Z2680,Z2680⟩,Z3641⟩,⟨⟨(R u65 Z440 65),(R (R Z4906 u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1812 u100 100),Z6092,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2876,Z7135,Z2876,Z2876⟩,Z3858⟩,⟨⟨(R u79 Z751 79),(R Z5057 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2171 106),Z6428,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3096 u28 28),(R Z7290 u82 82),(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4560 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R Z5412 u112 112),Z1086,Z1086⟩,⟨Z2541,(R Z6803 u88 88),Z2541,Z2541⟩,⟨Z3454,(R Z7565 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u102 Z292 102),(R Z4780 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 Z1376 92),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2731 113),Z7013,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩,⟨⟨Z512,(R (R Z4936 u76 76) u126 126),Z512,Z512⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6172 u82 82),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u49 Z2926 49),(R Z7178 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2193,Z6592,Z2193,Z2193⟩,⟨(R u127 Z3163 127),(R Z7355 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4638,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1168,Z1168⟩,⟨(R u113 Z2575 113),Z6875,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,Z7631,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z344 79),Z4810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1481 94),(R Z5872 u126 126),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2776 u38 38),(R Z7051 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3759⟩,⟨⟨Z578,(R (R Z4987 u76 76) u112 112),Z578,Z578⟩,⟨(R Z2025 u104 104),Z6244,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2969 26),(R (R Z7202 u82 82) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3998⟩,⟨⟨Z961,(R (R (R Z5189 u78 78) u112 112) u126 126),Z961,Z961⟩,⟨Z2248,Z6684,Z2248,Z2248⟩,⟨(R u63 Z3245 63),(R Z7416 u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R (R Z4216 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1016 92),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2471,Z6746,Z2471,Z2471⟩,⟨Z3325,(R Z7522 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z194,(R Z4734 u76 76),Z194,Z194⟩,⟨Z1205,(R Z5647 u112 112),Z1205,Z1205⟩,⟨(R u113 Z2636 113),(R Z6916 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,Z7852,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4881,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6020,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z7093 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3823⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z5044 u76 76),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u106 Z2113 106),(R Z6368 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),(R Z7255 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4466 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R Z5376 u36 36) u100 100),Z1064,Z1064⟩,⟨(R u113 Z2528 113),Z6776,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7545 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z249,(R Z4755 u78 78),Z249,Z249⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R Z5764 u36 36) u100 100) u112 112),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2691,(R Z6954 u88 88),Z2691,Z2691⟩,Z3647⟩,⟨⟨(R u65 Z449 65),(R (R Z4918 u76 76) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1817,Z6112,Z1817,Z1817⟩,⟨Z2883,Z7151,Z2883,Z2883⟩,Z3863⟩,⟨⟨(R u15 Z759 15),(R Z5071 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6448,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3111,Z7305,Z3111,Z3111⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4574 u36 36) u100 100) u112 112),Z88,Z88⟩,⟨Z1095,(R Z5417 u126 126),Z1095,Z1095⟩,⟨(R u49 Z2545 49),(R Z6811 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7594,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z308 15),Z4784,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 Z1429 92),Z5826,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2739 113),(R Z7021 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨(R u15 Z524 15),(R Z4949 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1969 102),(R Z6184 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),(R Z7185 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3895⟩,⟨⟨Z917,(R (R (R Z5149 u36 36) u78 78) u100 100),Z917,Z917⟩,⟨Z2205,Z6612,Z2205,Z2205⟩,⟨Z3188,(R Z7380 u104 104),Z3188,Z3188⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4680 u112 112),Z146,Z146⟩,⟨(R (R Z1177 u88 88) u95 95),Z5486,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u49 Z2596 49),Z6886,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z7741 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z354,(R Z4834 u112 112),Z354,Z354⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5890,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u102 Z2782 102),Z7055,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3763⟩,⟨⟨(R Z588 u28 28),(R (R Z4998 u76 76) u112 112),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2038,(R Z6268 u104 104),Z2038,Z2038⟩,⟨(R u26 Z2983 26),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4018⟩,⟨⟨Z967,(R (R Z5198 u36 36) u100 100),Z967,Z967⟩,⟨(R (R Z2263 u36 36) u42 42),Z6712,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3257 127),(R Z7446 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4238 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4330 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R Z5307 u112 112),Z1027,Z1027⟩,⟨(R u49 Z2509 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z7528 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z211 1),(R Z4739 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1274,(R Z5651 u126 126),Z1274,Z1274⟩,⟨Z2665,Z6931,Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u1 Z414 1),(R Z4896 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6036 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2850 127),(R Z7100 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩,⟨⟨(R u15 Z731 15),(R (R Z5049 u76 76) u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6384 u88 88),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3068,(R Z7269 u82 82),Z3068,Z3068⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4484,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R (R (R Z5381 u36 36) u100 100) u126 126),Z1074,Z1074⟩,⟨(R u113 Z2532 113),Z6791,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3430,(R (R Z7551 u88 88) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z270 u38 38),(R Z4765 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1362 u28 28),(R (R (R Z5775 u36 36) u100 100) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2697 u100 100),Z6968,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3663⟩,⟨⟨Z459,(R Z4922 u76 76),Z459,Z459⟩,⟨(R Z1894 u38 38),Z6136,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u128 128),Z7164,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3874⟩,⟨⟨(R u15 Z765 15),(R Z5085 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6548,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3118 u128 128),(R Z7312 u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4579 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,Z5440,Z1112,Z1112⟩,⟨(R u49 Z2549 49),Z6843,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7609,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z320 15),Z4791,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1467,(R Z5857 u112 112),Z1467,Z1467⟩,⟨Z2750,(R Z7037 u82 82),Z2750,Z2750⟩,Z3719⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1978,(R (R Z6208 u82 82) u104 104),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z7189 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3927⟩,⟨⟨Z938,(R (R (R Z5155 u36 36) u78 78) u100 100),Z938,Z938⟩,⟨Z2225,(R Z6644 u104 104),Z2225,Z2225⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7401 u88 88),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4710 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1183,Z5506,Z1183,Z1183⟩,⟨(R u49 Z2608 49),Z6899,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3543,(R Z7752 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z364,(R (R Z4839 u36 36) u100 100),Z364,Z364⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5942,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2795 102),Z7067,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3773⟩,⟨⟨Z618,(R (R (R Z5015 u36 36) u76 76) u100 100),Z618,Z618⟩,⟨(R (R Z2053 u36 36) u38 38),Z6288,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7213 u82 82) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z4042⟩,⟨⟨Z973,(R Z5207 u126 126),Z973,Z973⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6718,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7471 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4274 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z5237 u36 36) u100 100),Z982,Z982⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7491 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z179,Z4721,Z179,Z179⟩,⟨Z1192,(R (R Z5609 u36 36) u100 100),Z1192,Z1192⟩,⟨(R u113 Z2622 113),(R Z6904 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3563,(R Z7779 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z374,(R (R Z4862 u36 36) u100 100),Z374,Z374⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5973 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7082 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3795⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2099,Z6316,Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R Z7222 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4440,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5312 u126 126),Z1046,Z1046⟩,⟨(R u49 Z2518 49),(R Z6761 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7536 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4747 u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R Z5702 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2672 u36 36),Z6941,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3635⟩,⟨⟨(R u1 Z426 1),(R Z4902 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1788 u36 36),Z6068,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2871,(R Z7130 u104 104),Z2871,Z2871⟩,Z3848⟩,⟨⟨(R u15 Z741 15),(R Z5054 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6412,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3093 u28 28),(R Z7284 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4510 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,(R (R Z5408 u109 109) u112 112),Z1080,Z1080⟩,⟨(R u113 Z2537 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3445,(R Z7559 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u102 Z283 102),Z4772,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u92 Z1370 92),(R (R (R Z5781 u36 36) u100 100) u109 109),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2707 49),Z6999,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩,⟨⟨(R u26 Z476 26),(R (R Z4933 u76 76) u112 112),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u102 Z1956 102),Z6160,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,(R Z7173 u82 82),Z2912,Z2912⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7318 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4586 u36 36) u100 100) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,Z5452,Z1153,Z1153⟩,⟨(R u113 Z2570 113),(R Z6864 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7617 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z340 79),(R Z4798 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1478 94),(R Z5869 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2768,(R (R Z7046 u82 82) u104 104),Z2768,Z2768⟩,Z3739⟩,⟨⟨(R Z562 u76 76),(R Z4964 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2002,(R Z6232 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z7199 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3978 u78 78)⟩,⟨⟨Z949,(R (R (R Z5183 u78 78) u109 109) u112 112),Z949,Z949⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨(R u63 Z3239 63),(R Z7408 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4294 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u92 Z1004 92),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7498 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4728 u126 126),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1201,(R (R Z5615 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u113 Z2633 113),(R Z6912 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7826 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4866 u36 36) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R (R Z7088 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z5034 u76 76),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R Z2107 u42 42),Z6344,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,Z5349,Z1053,Z1053⟩,⟨(R u113 Z2525 113),Z6769,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7541 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z239 65),(R Z4751 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R Z5706 u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2684,(R Z6946 u88 88),Z2684,Z2684⟩,Z3642⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1813 u100 100),Z6100,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2878,Z7136,Z2878,Z2878⟩,Z3859⟩,⟨⟨(R u79 Z753 79),(R Z5058 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2172 106),Z6432,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3097 u28 28),(R Z7291 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R (R Z4117 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4565 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5413 u112 112),Z1088,Z1088⟩,⟨(R u49 Z2542 49),(R Z6804 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,(R Z7566 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z294 u78 78),Z4781,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1393 u95 95),(R (R Z5786 u36 36) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2732 113),(R Z7017 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3690⟩,⟨⟨(R u15 Z517 15),(R Z4937 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u102 Z1960 102),(R Z6176 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2927 49),(R Z7180 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2198,Z6596,Z2198,Z2198⟩,⟨(R u127 Z3165 127),Z7359,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4170 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4646 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R (R Z5470 u36 36) u100 100),Z1171,Z1171⟩,⟨(R Z2593 u82 82),Z6881,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3506,Z7632,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z346 79),Z4811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1482 94),Z5874,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2777 u38 38),(R Z7052 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3760⟩,⟨⟨Z580,(R Z4988 u76 76),Z580,Z580⟩,⟨(R Z2027 u104 104),Z6256,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2972 26),(R (R Z7205 u82 82) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z4002⟩,⟨⟨Z964,(R Z5190 u78 78),Z964,Z964⟩,⟨Z2249,Z6688,Z2249,Z2249⟩,⟨(R u63 Z3247 63),Z7421,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5289,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2477 u46 46),Z6747,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3326,(R (R Z7524 u88 88) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z199 1),(R Z4735 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1207 u32 32),(R Z5648 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2645,(R Z6918 u88 88),Z2645,Z2645⟩,Z3591⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4891,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6024,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),(R Z7094 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3826⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z5046 u76 76) u126 126),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u106 Z2119 106),(R Z6372 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3061 127),(R Z7256 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4468 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R (R Z5378 u36 36) u100 100) u112 112),Z1070,Z1070⟩,⟨(R u113 Z2529 113),Z6777,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R (R Z7547 u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z258,(R Z4756 u78 78),Z258,Z258⟩,⟨Z1341,(R (R Z5765 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2694 u100 100),(R Z6956 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3649⟩,⟨⟨(R u65 Z450 65),(R (R Z4919 u76 76) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1871,(R Z6116 u88 88),Z1871,Z1871⟩,⟨Z2884,(R Z7155 u104 104),Z2884,Z2884⟩,Z3866⟩,⟨⟨(R u15 Z760 15),(R Z5075 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2176 106),Z6536,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u92 Z3112 92),(R Z7307 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1097 u30 30),(R (R Z5433 u36 36) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u49 Z2546 49),Z6815,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7595,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z309 15),Z4786,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5833 u112 112),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u113 Z2743 113),Z7029,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩,⟨⟨(R u15 Z529 15),(R Z4950 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z6196 u82 82),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2940 113),(R Z7186 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3903 u78 78)⟩,⟨⟨Z922,(R (R (R Z5151 u36 36) u78 78) u100 100),Z922,Z922⟩,⟨Z2212,Z6620,Z2212,Z2212⟩,⟨(R Z3199 u30 30),(R Z7381 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4690 u126 126),Z158,Z158⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5503 u112 112),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u49 Z2597 49),(R Z6887 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3527,(R Z7748 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z356,Z4835,Z356,Z356⟩,⟨(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126),Z5902,(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126),(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126)⟩,⟨(R u102 Z2789 102),Z7060,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3764⟩,⟨⟨(R Z589 u28 28),(R Z4999 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2039,Z6272,Z2039,Z2039⟩,⟨(R Z2986 u42 42),(R (R Z7209 u82 82) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4030 u109 109)⟩,⟨⟨Z969,Z5200,Z969,Z969⟩,⟨(R (R Z2266 u36 36) u42 42),Z6713,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3258 127),Z7451,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4332 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R Z5308 u112 112),Z1037,Z1037⟩,⟨(R u49 Z2510 49),(R Z6751 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z7529 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1280,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1280,Z1280⟩,⟨(R Z2668 u36 36),(R Z6932 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩,⟨⟨(R u1 Z415 1),(R Z4898 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7102,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5050 u76 76) u109 109) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2164 106),(R Z6392 u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3071,(R (R Z7273 u82 82) u104 104),Z3071,Z3071⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4496 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,Z5394,Z1075,Z1075⟩,⟨(R u113 Z2533 113),(R Z6793 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z7554 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z271 u38 38),(R Z4766 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1363 u28 28),(R (R Z5776 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2698 u100 100),Z6969,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3665⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1896 u38 38),Z6140,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2907 u88 88) u128 128),Z7166,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3875⟩,⟨⟨(R u15 Z767 15),(R Z5086 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6552,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3124,(R (R Z7313 u88 88) u104 104),Z3124,Z3124⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4581 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1122 94),Z5441,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u49 Z2550 49),Z6845,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z328 79),Z4793,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1468 u30 30),(R (R Z5859 u112 112) u126 126),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2753,(R Z7038 u82 82),Z2753,Z2753⟩,Z3726⟩,⟨⟨(R u79 Z551 79),(R Z4958 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1980,(R Z6212 u82 82),Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R Z7192 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3959 u112 112)⟩,⟨⟨Z940,(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),Z940,Z940⟩,⟨Z2235,(R Z6648 u104 104),Z2235,Z2235⟩,⟨(R u63 Z3233 63),(R Z7402 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4712 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1185,(R Z5507 u126 126),Z1185,Z1185⟩,⟨(R u49 Z2609 49),Z6900,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3545,(R Z7753 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z365,(R Z4845 u112 112),Z365,Z365⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2798 102),(R Z7068 u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3774⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6292,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3018,(R (R Z7214 u82 82) u88 88),Z3018,Z3018⟩,Z4044⟩,⟨⟨Z974,(R (R Z5212 u36 36) u100 100),Z974,Z974⟩,⟨Z2313,Z6721,Z2313,Z2313⟩,⟨(R u63 Z3266 63),(R Z7472 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4250 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4275 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R (R Z5248 u36 36) u100 100),Z983,Z983⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7493 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z188 u76 76),Z4722,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1194,(R (R Z5611 u36 36) u100 100),Z1194,Z1194⟩,⟨(R u113 Z2623 113),(R Z6907 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3564,Z7794,Z3564,Z3564⟩⟩,⟨⟨Z377,(R (R (R Z4863 u36 36) u100 100) u109 109),Z377,Z377⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5976 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2821 63),(R Z7085 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3799⟩,⟨⟨Z643,(R Z5030 u76 76),Z643,Z643⟩,⟨Z2102,(R Z6324 u104 104),Z2102,Z2102⟩,⟨Z3042,(R Z7224 u82 82),Z3042,Z3042⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4448,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R (R Z5317 u36 36) u100 100),Z1048,Z1048⟩,⟨(R u49 Z2519 49),(R Z6762 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3373,(R Z7537 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z227 65),(R Z4748 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5703 u112 112),Z1287,Z1287⟩,⟨(R Z2673 u36 36),Z6943,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3637⟩,⟨⟨(R u65 Z434 65),(R Z4903 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1789 u36 36),Z6080,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2872,Z7132,Z2872,Z2872⟩,Z3854⟩,⟨⟨(R u79 Z747 79),(R (R Z5055 u76 76) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6416,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3094 u28 28),(R Z7285 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4512 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5409 u109 109),Z1082,Z1082⟩,⟨(R u113 Z2538 113),(R Z6800 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7560 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4774 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 Z1371 92),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2719 49),Z7006,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R Z481 u42 42),(R Z4934 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u102 Z1957 102),Z6164,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5100 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2191,Z6580,Z2191,Z2191⟩,⟨(R u63 Z3136 63),(R Z7319 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R Z5453 u126 126),Z1154,Z1154⟩,⟨(R u113 Z2572 113),(R Z6866 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z7626,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4803 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1479 94),(R (R Z5870 u112 112) u126 126),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2771,(R Z7048 u82 82),Z2771,Z2771⟩,Z3756⟩,⟨⟨Z569,(R (R Z4965 u76 76) u126 126),Z569,Z569⟩,⟨Z2015,Z6236,Z2015,Z2015⟩,⟨Z2961,(R Z7200 u82 82),Z2961,Z2961⟩,Z3982⟩,⟨⟨Z950,(R (R Z5187 u78 78) u112 112),Z950,Z950⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨(R u63 Z3241 63),(R Z7409 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1005 92),(R (R Z5274 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6738,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7499 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4730 u126 126),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1203 u32 32),(R (R (R Z5616 u36 36) u100 100) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u113 Z2634 113),(R Z6914 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7832 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4867 u36 36) u100 100) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6008,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R Z7090 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3816⟩,⟨⟨(R Z692 u30 30),(R (R Z5035 u76 76) u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2108 u42 42),(R Z6352 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7252 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨Z1057,(R Z5351 u126 126),Z1057,Z1057⟩,⟨(R u113 Z2526 113),(R Z6772 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7543 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z244,(R Z4752 u78 78),Z244,Z244⟩,⟨(R u26 Z1308 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2686,(R Z6949 u88 88),Z2686,Z2686⟩,Z3644⟩,⟨⟨(R u65 Z446 65),(R (R Z4915 u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1814 u100 100),(R Z6104 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2880,Z7144,Z2880,Z2880⟩,Z3860⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6440,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u92 Z3101 92),(R Z7292 u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R (R Z4118 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4568 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,Z5415,Z1089,Z1089⟩,⟨(R u49 Z2543 49),(R Z6805 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7590 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z300,Z4782,Z300,Z300⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u113 Z2733 113),(R Z7019 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3691⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z6177 u82 82) u88 88),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u49 Z2929 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3885⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5128 u36 36) u78 78) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,⟨(R (R Z3175 u109 109) u126 126),Z7360,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4648 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R (R Z5471 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2594,Z6882,Z2594,Z2594⟩,⟨Z3517,(R Z7734 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z349,(R Z4812 u126 126),Z349,Z349⟩,⟨(R u94 Z1483 94),Z5882,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2778 u38 38),Z7053,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3761⟩,⟨⟨Z583,(R (R (R Z4992 u36 36) u76 76) u100 100),Z583,Z583⟩,⟨(R Z2028 u104 104),Z6260,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2978 26),(R (R Z7206 u82 82) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z965,(R (R Z5191 u78 78) u126 126),Z965,Z965⟩,⟨Z2252,Z6704,Z2252,Z2252⟩,⟨(R u127 Z3253 127),Z7422,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5300,Z1023,Z1023⟩,⟨(R Z2478 u46 46),(R Z6748 u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3327,(R Z7525 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z200 1),(R Z4736 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z5649 u112 112) u126 126),Z1235,Z1235⟩,⟨Z2647,Z6929,Z2647,Z2647⟩,Z3593⟩,⟨⟨Z406,Z4892,Z406,Z406⟩,⟨(R (R Z1737 u38 38) u42 42),Z6028,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2847 127),Z7097,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3827⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R (R Z5047 u76 76) u109 109) u112 112),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z2125,(R (R Z6376 u88 88) u104 104),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4474 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1071,(R (R Z5379 u36 36) u100 100),Z1071,Z1071⟩,⟨(R u113 Z2530 113),(R Z6779 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z7549 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z261,(R (R (R Z4758 u36 36) u78 78) u100 100),Z261,Z261⟩,⟨Z1356,(R (R Z5766 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2695,(R Z6957 u88 88),Z2695,Z2695⟩,Z3651⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1885,Z6120,Z1885,Z1885⟩,⟨Z2885,(R Z7156 u104 104),Z2885,Z2885⟩,Z3868⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5078 u36 36) u78 78) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2177 106),Z6540,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u92 Z3113 92),(R Z7310 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4577 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1110 94),(R Z5438 u109 109),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u49 Z2547 49),Z6817,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7596,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z315 15),Z4787,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R (R Z5834 u112 112) u126 126),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u113 Z2744 113),Z7034,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3704⟩,⟨⟨(R u15 Z531 15),(R Z4953 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6200 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7187 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3907⟩,⟨⟨Z926,(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),Z926,Z926⟩,⟨Z2217,Z6628,Z2217,Z2217⟩,⟨(R (R Z3200 u30 30) u46 46),Z7389,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z4694 u109 109) u112 112),Z162,Z162⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5504 u112 112),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u49 Z2598 49),Z6888,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7749 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z357,Z4836,Z357,Z357⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5930,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2791 102),Z7065,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3765⟩,⟨⟨(R Z590 u28 28),(R Z5000 u76 76),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2040,Z6276,Z2040,Z2040⟩,⟨(R u106 Z2994 106),(R (R Z7210 u82 82) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4034 u112 112)⟩,⟨⟨Z970,Z5205,Z970,Z970⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6714 u82 82),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3260 127),Z7458,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z5309 u112 112) u126 126),Z1038,Z1038⟩,⟨(R u49 Z2514 49),(R Z6754 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z7530 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z213 1),(R Z4743 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R (R Z5669 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2669,Z6936,Z2669,Z2669⟩,Z3620⟩,⟨⟨(R u1 Z421 1),(R Z4899 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1783,(R Z6048 u88 88),Z1783,Z1783⟩,⟨Z2855,Z7104,Z2855,Z2855⟩,Z3831⟩,⟨⟨(R u15 Z734 15),(R (R Z5051 u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z2165 106),(R Z6393 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3083,(R (R Z7275 u82 82) u104 104),Z3083,Z3083⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4498 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5396 u126 126),Z1076,Z1076⟩,⟨(R u113 Z2534 113),(R Z6796 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R Z7555 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4767 u78 78) u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1364 u28 28),(R (R Z5777 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2699 u100 100),Z6970,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3668⟩,⟨⟨(R u26 Z465 26),(R Z4929 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u102 Z1901 102),(R Z6144 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7170,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z3876⟩,⟨⟨Z811,(R Z5089 u78 78),Z811,Z811⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6560,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3125 63),(R Z7314 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4582 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5442 u126 126),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u49 Z2551 49),Z6846,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7613 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z331 79),(R Z4795 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1469 u30 30),Z5860,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2755,(R (R Z7039 u82 82) u88 88),Z2755,Z2755⟩,Z3729⟩,⟨⟨(R u79 Z555 79),(R (R Z4961 u76 76) u109 109),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1983,(R Z6216 u82 82),Z1983,Z1983⟩,⟨(R u113 Z2953 113),(R Z7193 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3971 u126 126)⟩,⟨⟨Z941,(R Z5166 u78 78),Z941,Z941⟩,⟨Z2236,(R Z6652 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3234 63),(R Z7403 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4190⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4714 u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1186,(R Z5508 u126 126),Z1186,Z1186⟩,⟨(R u49 Z2610 49),(R Z6901 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,Z7762,Z3546,Z3546⟩⟩,⟨⟨Z366,Z4847,Z366,Z366⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u126 126),Z7069,(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3791⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2083,(R Z6296 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z7217 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4046 u126 126)⟩,⟨⟨Z976,(R Z5218 u112 112),Z976,Z976⟩,⟨(R Z2317 u46 46),Z6726,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3267 63),Z7481,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4252 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27450 ok27450)
