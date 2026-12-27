import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s34973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1044916484390125588) (lf 57349)) (node (lf 221207) (lf 927833893154439208) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 1080981565829988376) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 8265105231896812109908) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740061028098951421956) (lf 3408183) (lf 1098969576328593446) (lf 9740061028098951421956)) (node (lf 7046766601) (lf 14227767363) (lf 7046766601) (lf 7046766601)) (node (lf 102157552558725185994768402) (lf 783720904437121064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 114355585286192) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3539297) (lf 972891874627551280) (lf 9346855575561)) (node (lf 133602945163411) (lf 6420169578360718196752) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 14228488276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 8707493781512778776584) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 7674728343549600366652) (lf 12282159251)) (node (lf 1126002723126591642) (lf 9298167898639304491024) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471083827036192) (lf 8265069186607118663734) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139105067245805) (lf 7674512144379207122956) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597575) (lf 3490065) (lf 909808493555810324) (lf 1597575)) (node (lf 1318945) (lf 117660831809622) (lf 1318945) (lf 1318945)) (node (lf 14027366541) (lf 9150341751067296202780) (lf 14027366541) (lf 14027366541)) (node (lf 1925227) (lf 666607518017028104) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3342661) (lf 7674728333653995716650) (lf 5033517067)) (node (lf 1342130966160039946) (lf 981897981551394894) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327403610195) (lf 9297942731852075089960) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107217) (lf 936852082962071612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697043081) (lf 3309933) (lf 936846584397103154) (lf 114908697043081)) (node (lf 466965) (lf 8855193839290336739344) (lf 466965) (lf 466965)) (node (lf 12691792317210438565912) (lf 1080981569856733270) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 66528306077753) (lf 765686707202113544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054144109948558278664) (lf 13087637528) (lf 7969903274725300846660) (lf 84628054144109948558278664)) (node (lf 516151) (lf 963862685005709336) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 138550948364346) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 1098955282677366796) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 7453367392674450538516) (lf 9463472261)) (node (lf 160535408869380) (lf 981891932828155950) (lf 160535408869380) (lf 160535408869380)) (node (lf 100949364644900102929432590) (lf 7822203199355556839452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 846753702135431180) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094170578948) (lf 3539279) (lf 1098976173398310960) (lf 1206980094170578948)) (node (lf 130303739125901) (lf 1008923977362178134) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416787) (lf 123156577386536) (lf 16443416787) (lf 16443416787)) (node (lf 7986896947) (lf 1098987168514752575) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 3219847) (lf 9002956961756329164850) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 8264925050528321617936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002650) (lf 9297978763947629002798) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956185305) (lf 7674647250169005228040) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698127515) (lf 138551552344088) (lf 9002920943954426413126) (lf 14698127515)) (node (lf 1728707) (lf 138550008840216) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 119860592590926) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 8560172032700990390284) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8707836061681529323540) (lf 11208302727)) (node (lf 1384489) (lf 13087752250) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 117658213859356) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 936830092729516052) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 1098981670956531760) (lf 6346382602072256233604)) (node (lf 130853629149326) (lf 1135039058432458864) (lf 130853629149326) (lf 130853629149326)) (node (lf 1761367) (lf 11678351406) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1062964968028889170) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704491029) (lf 11544059971) (lf 972886377069330488) (lf 5704491029)) (node (lf 8120639513) (lf 8855274904083629555728) (lf 8120639513) (lf 8120639513)) (node (lf 2072733) (lf 8265105211006091182126) (lf 2072733) (lf 2072733)) (node (lf 16980599019) (lf 9002893888271801679880) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 981891931620196380) (lf 9003056061838852423768) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 927843783054671896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 123159932829786) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 747678905762365460) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 6936777493816350752788) (lf 90119)) (node (lf 516119) (lf 1080956280485314600) (lf 516119) (lf 516119)) (node (lf 14027415749) (lf 1117015860944044056) (lf 14027415749) (lf 14027415749)) (node (lf 132506789404841) (lf 9150593983432754987092) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79174032212100) (lf 3359035) (lf 8560262118987189125158) (lf 79174032212100)) (node (lf 57728185999369) (lf 15033720928) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 927836092513239080) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 882803389875388466) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082815497) (lf 3309923) (lf 972892974139195440) (lf 18143082815497)) (node (lf 1089971177395601554) (lf 7822122127965194256400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 16107536496) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 6936642379230459625480) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 8560226102284798001212) (lf 14429905047)) (node (lf 68723570860061) (lf 756690501989793816) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 8855419040162426601526) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 7674611223571009454092) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1044916484390191124) (lf 1335443)) (node (lf 2214797329) (lf 123158389948512) (lf 2214797329) (lf 2214797329)) (node (lf 1941701) (lf 837764099160358940) (lf 1941701) (lf 1941701)) (node (lf 7315742763) (lf 74773166489608) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3293511) (lf 8560199070791429079082) (lf 11476770955)) (node (lf 129204361732267) (lf 1080977173353726030) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 8264961092519480180776) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419347153) (lf 936856480001851455) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233932) (lf 3441009) (lf 7231970451485188653106) (lf 936836693155233932)) (node (lf 958525) (lf 819749699845537808) (lf 958525) (lf 958525)) (node (lf 136904298930391) (lf 1117012565899018330) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943320) (lf 74770549178376) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 1335320) (lf 7969930296323065118788) (lf 84628054252200188107194376)) (node (lf 2097340) (lf 1134999473395925016) (lf 2097340) (lf 2097340)) (node (lf 1990891) (lf 9150539925943575281722) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 9002812825677532119052) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8707745989688981749780) (lf 13221601413)) (node (lf 10847144912192706764806) (lf 13087719478) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717255) (lf 9150368772665060474908) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441600868458) (lf 936825694683004940) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940491) (lf 3293521) (lf 111055640920112) (lf 9731940491)) (node (lf 129753983303820) (lf 1008926176385433690) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470319253) (lf 7896161319033439420456) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 972888576562495562) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3441021) (lf 9003056040948131495986) (lf 14161207443)) (node (lf 135801968418983) (lf 6863008529720864587792) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101288661) (lf 8264979110216524578862) (lf 15101288661) (lf 15101288661)) (node (lf 1121531563521933528) (lf 882780298319167496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111115) (lf 107213927710748) (lf 8707800062571324244042) (lf 14698111115)) (node (lf 1459221259480481796) (lf 954858784151683096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 827461) (lf 138552290541646) (lf 827461) (lf 827461)) (node (lf 1958111) (lf 7674755338759085572108) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 7453250308979743342630) (lf 11208417415)) (node (lf 7046766631) (lf 963877535123947578) (lf 7046766631) (lf 7046766631)) (node (lf 15101206735) (lf 136349911810076) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1098959680724262932) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3277145) (lf 945863679390810160) (lf 5301985295)) (node (lf 62125695688721) (lf 756683904919994384) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426780905495) (lf 1135002775152721966) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 1062977062656868447) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954848892909928580) (lf 89619861536784) (lf 945870276460675128) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 116557896908816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 9150593962542034059310) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 7969930263337716285448) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 1116982328255512604) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 1116994970222805016) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 131956428636256) (lf 15638257863) (lf 15638257863)) (node (lf 2105585) (lf 765693304271880212) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 7748434233061047418900) (lf 1106053)) (node (lf 1319067) (lf 107214598930486) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 1135043453861691416) (lf 1663173) (lf 1663173)) (node (lf 136904835899561) (lf 9150593984532266614870) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92368641532036) (lf 3522875) (lf 972870983906361386) (lf 92368641532036)) (node (lf 127554691580040) (lf 16107724912) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 1116987276863143976) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084186161) (lf 107758515421240) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44533509398541) (lf 3178857) (lf 1062968266563715120) (lf 44533509398541)) (node (lf 466995) (lf 9150287701274697891856) (lf 466995) (lf 466995)) (node (lf 66526963769431) (lf 1080977171810222158) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 7969660047360073564168) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 1080953530431176720) (lf 9002956967253887303740) (lf 48929945346057)) (node (lf 16980091067) (lf 1008892084880637976) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 9298239977124063477814) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 882782497342357516) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 73733) (lf 3375389) (lf 7305757411287486660628) (lf 73733)) (node (lf 1319069) (lf 136352529481848) (lf 1319069) (lf 1319069)) (node (lf 1062963874826322060) (lf 981879287236476956) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726091) (lf 945830694914506760) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3244363) (lf 8560226092389193351210) (lf 13624500363)) (node (lf 102816082649227) (lf 963886881576763476) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 102265856147496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 1044942872669577284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111379) (lf 3277173) (lf 7674728338052042227762) (lf 1812111379)) (node (lf 1499191) (lf 954857688666898448) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 1117024660526923888) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 113643749955258445145505848) (lf 936823494652854280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 117658683621400) (lf 7969939303522319876164) (lf 3959660571)) (node (lf 1597507) (lf 1409048) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 8855419042361449857082) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 936825693676175372) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 7674755343157132083220) (lf 1543577607)) (node (lf 100616656707719) (lf 981891933365026870) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 8855256896282189807644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177963) (lf 1062926485121916940) (lf 16175177963) (lf 16175177963))) (node (node (lf 95117487743109) (lf 3227987) (lf 129749620293680) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 1135026965952036954) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771141) (lf 8265105207707556298792) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315731) (lf 1098989367538212938) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 972880879511109688) (lf 7748434236364146507923)) (node (lf 135252212498582) (lf 8264961079325340647440) (lf 135252212498582) (lf 135252212498582)) (node (lf 14698586269) (lf 117659421818926) (lf 14698586269) (lf 14698586269)) (node (lf 8389615731) (lf 1044909887320424456) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 878304192388087836) (lf 8560262142076933308496) (lf 33537050976269)) (node (lf 14295801989) (lf 1116988373152940056) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 131955623329876) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 8707800028486463782924) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271623) (lf 3244337) (lf 972868784883105830) (lf 13745036271623)) (node (lf 31338833174537) (lf 1080966176089964602) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595473) (lf 8855392004271011168284) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449731119) (lf 1044926379995160614) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3539291) (lf 1098986069003108400) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 9663873040) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415315) (lf 981884785868357686) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513108) (lf 630578717843881992) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558702747780) (lf 756694357259911184) (lf 1098992666072973368) (lf 116558702747780)) (node (lf 103916399648923) (lf 138548129792016) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 9298276001523035996206) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 94569275613224) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979639883) (lf 14630469656) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 138554572243056) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 801722100888240148) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 9002812830075578630164) (lf 1597573)) (node (lf 1269911) (lf 1597612) (lf 1269911) (lf 1269911)) (node (lf 1663117) (lf 92369446043676) (lf 1663117) (lf 1663117)) (node (lf 1080992019110461608) (lf 9150666047623862812768) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885787659) (lf 3195205) (lf 909820588183715882) (lf 2885787659)) (node (lf 1400875) (lf 16912449603) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 95668786282536) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991998988336) (lf 127550328922168) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072136) (lf 3342697) (lf 1099008059235991600) (lf 82209907429036952849072136)) (node (lf 7852154901) (lf 6862945479326081286160) (lf 7852154901) (lf 7852154901)) (node (lf 53332287332377) (lf 1080980470345105492) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 7674593206973476683784) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 89620666875928) (lf 7674737355146901635140) (lf 48932092846101)) (node (lf 16980091053) (lf 783718697226534936) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 119859250413626) (lf 1925349) (lf 1925349)) (node (lf 16980549869) (lf 945832893065068556) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8560136008302017871892) (lf 4630618117)) (node (lf 1843361) (lf 11678277678) (lf 1843361) (lf 1843361)) (node (lf 61028331806791) (lf 1135001674567352348) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 1098953083654234120) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3359055) (lf 936846584397054000) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 1117009268907638868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530437) (lf 9297996775047603634216) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 936857580520210502) (lf 1990771) (lf 1990771))) (node (node (lf 5570256915) (lf 3424633) (lf 9002902918560800620594) (lf 5570256915)) (node (lf 65424767508503) (lf 1080958478233501712) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 7822239238048180518958) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 1098953083654111240) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957988797898440714) (lf 123158389325848) (lf 9002983993249698086980) (lf 85232590957988797898440714)) (node (lf 680003) (lf 119858310889496) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 9150666026733141884986) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 9002857861673805905932) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 9002947938064399990804) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 1080971125167358006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 8855274910680699322396) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 81370236256276) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 3424597) (lf 945859281344233520) (lf 11611021453)) (node (lf 96218744414351) (lf 1135030262339436640) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 9150666016837537234984) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 1062963868517261392) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 3506559) (lf 972885277557686328) (lf 46731190542357)) (node (lf 8120639543) (lf 102264245534736) (lf 8120639543) (lf 8120639543)) (node (lf 2072801) (lf 138550143057966) (lf 2072801) (lf 2072801)) (node (lf 8255332443) (lf 9002857859474782650376) (lf 8255332443) (lf 8255332443))) (node (node (lf 10478020867438799962124) (lf 927848736091652124) (lf 9003056057440805912656) (lf 10478020867438799962124)) (node (lf 12027736550504854511682) (lf 1008906378532012056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 123159664394326) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 8707836057283482812428) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 79790579942186610048679940) (lf 3391797) (lf 9002812839971183280166) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 1135014320964337722) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 9298167905236374257692) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 936842187357421610) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3440993) (lf 936859778536783920) (lf 13892706439)) (node (lf 7718002739) (lf 1116971880478343184) (lf 7718002739) (lf 7718002739)) (node (lf 135804116164807) (lf 12483657786) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 7305541231908302716936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691192343) (lf 837759150552727568) (lf 1062968266563715128) (lf 3691192343)) (node (lf 102816351084699) (lf 9150548910053085855760) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662480) (lf 123157516910646) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 114852675792889672658419772) (lf 666609713886167052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 878304193193394216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 16912449560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 8265105228598277226574) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 909808493555744788) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1062930883168043028) (lf 90117)) (node (lf 221199) (lf 927848736896958504) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 1117010363385823256) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 9298122900026426048596) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92918464454791) (lf 3424567) (lf 7674728331454972461094) (lf 92918464454791)) (node (lf 31339370061833) (lf 14228676692) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 819749701456150568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 129749620351024) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854093) (lf 3162467) (lf 1044949469739221040) (lf 26939175854093)) (node (lf 133603213598867) (lf 6715317483540607893520) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 14362706006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 666607514862911496) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 954870333050617872) (lf 7969876248729490063420) (lf 14429642899)) (node (lf 1548349) (lf 9150666003643397701648) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 7896161326730020814902) (lf 15101272273) (lf 15101272273)) (node (lf 16980599029) (lf 7748299120674179547148) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1204363) (lf 3522833) (lf 936830091722686484) (lf 1204363)) (node (lf 2214830105) (lf 119858311487578) (lf 2214830105) (lf 2214830105)) (node (lf 1941713) (lf 9297915703657241051164) (lf 1941713) (lf 1941713)) (node (lf 7449976939) (lf 74771018940424) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 3162439) (lf 7453376411968333201450) (lf 80396297311661228071944203)) (node (lf 1342130966965346314) (lf 1008919577168183374) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 48933972369429) (lf 6863008542915004121128) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 972880879981101116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114909770817673) (lf 3342701) (lf 972875381952938034) (lf 114909770817673)) (node (lf 958521) (lf 9150341744470226436112) (lf 958521) (lf 958521)) (node (lf 103972048137830297584173080) (lf 1117010366875762774) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 66528305946681) (lf 7453250292487068925960) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210772) (lf 107214597963800) (lf 8707773037675025088580) (lf 84628054252200188107210772)) (node (lf 516143) (lf 1008898681950502936) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 8265069188806141919290) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 801717703244398604) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 1368103) (lf 1008913530592428078) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 8043564128240474112028) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 882782499154460684) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930116) (lf 3178833) (lf 103358120001584) (lf 1206980094371930116)) (node (lf 130304812884109) (lf 1080981571400237142) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 131952670539816) (lf 14295916693) (lf 14295916693)) (node (lf 7718199347) (lf 1098987168514957382) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3375485) (lf 8560262125584258891826) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8855220860888101011472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 102266258800686) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445854497302812360920) (lf 7969795155348894924808) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627475) (lf 756694358065217564) (lf 8560226107782356140102) (lf 12550627475)) (node (lf 1613893) (lf 819750793317302296) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 123159127523406) (lf 893029) (lf 893029)) (node (lf 2056439) (lf 8707745985290935238668) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 9002983966861419020308) (lf 13355786375)) (node (lf 3288670247) (lf 927843788759089210) (lf 3288670247) (lf 3288670247)) (node (lf 1513271053890756686) (lf 119857237147676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906676909) (lf 945837291984273428) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3490135) (lf 891820483057057840) (lf 1171471)) (node (lf 130853629116558) (lf 1135043456478969976) (lf 130853629116558) (lf 130853629116558)) (node (lf 48934106587207) (lf 1008901985586118702) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131093) (lf 1098993765584617535) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108525670547) (lf 102265520676922) (lf 1098987168514752568) (lf 117108525670547)) (node (lf 66524279021593) (lf 9150422809263519252496) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266031145116) (lf 9150548926545760272430) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16980599003) (lf 9002902895471056437256) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 1008895937198424092) (lf 9003074076237361938520) (lf 10537361557)) (node (lf 127008023109831) (lf 981886979388424216) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118569510) (lf 131956025983066) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249018081) (lf 6936723450620822208532) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 7231925398996240449556) (lf 155655)) (node (lf 778263) (lf 1116999921246863400) (lf 778263) (lf 778263)) (node (lf 1712331) (lf 1135030259721961496) (lf 1712331) (lf 1712331)) (node (lf 136904835915945) (lf 9298167936022699835476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 756683911430455428) (lf 3391803) (lf 93462246850602) (lf 756683911430455428)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 954857690277511208) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856913457) (lf 936846585403932722) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175837705) (lf 3342691) (lf 1062964968028782640) (lf 26939175837705)) (node (lf 1089973376418857106) (lf 8043483056850111528976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 16644407416) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 981891930814890000) (lf 8707800054874742849596) (lf 963870385950048390)) (node (lf 8389107741) (lf 94568469200920) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 8855446061760190873654) (lf 876645) (lf 876645)) (node (lf 16980598973) (lf 8560054939110678544396) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1062930883168108564) (lf 1597587)) (node (lf 6509830169) (lf 131952939393136) (lf 6509830169) (lf 6509830169)) (node (lf 1613965) (lf 11544002588) (lf 1613965) (lf 1613965)) (node (lf 7181262891) (lf 882780300131205128) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3342663) (lf 8707773023381373927466) (lf 13624254603)) (node (lf 102815948431499) (lf 1117005970372755534) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610181) (lf 8855256902879259574312) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314385) (lf 936856481008582724) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936836693155233928) (lf 3457393) (lf 7674692309255023198258) (lf 936836693155233928)) (node (lf 7852236821) (lf 837764098355052560) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930389) (lf 1080987067414872160) (lf 136904298930389) (lf 136904298930389)) (node (lf 113643749955258445950943288) (lf 846751500763267080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 1597464) (lf 8560226106682844512324) (lf 1269787)) (node (lf 17181409440) (lf 95669054717976) (lf 17181409440) (lf 17181409440)) (node (lf 1925315) (lf 8265105217603160948794) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 846753699786588172) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 100617059377319) (lf 927848737836482614) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 9297942725255005323292) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441399517284) (lf 945832893937762316) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95118293049483) (lf 3342673) (lf 114354578456624) (lf 95118293049483)) (node (lf 129754989961356) (lf 1080983768276009050) (lf 129754989961356) (lf 129754989961356)) (node (lf 14564368581) (lf 8265096200508301541416) (lf 14564368581) (lf 14564368581)) (node (lf 16443662515) (lf 1044946171204460618) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3506557) (lf 9003074055346641010738) (lf 12013756563)) (node (lf 100617260679318) (lf 100065222246416) (lf 100617260679318) (lf 100617260679318)) (node (lf 1843419) (lf 9150422825756193669166) (lf 1843419) (lf 1843419)) (node (lf 1153058410315186392) (lf 909801896486043656) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698373275) (lf 819744752848519196) (lf 9002956974950468698186) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 981880382318559256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 117661971955796) (lf 15906709733) (lf 15906709733)) (node (lf 1153058960071049438) (lf 8560199054298754662412) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 91263223595046) (lf 13355901063)) (node (lf 31339370061863) (lf 981891933633462330) (lf 31339370061863) (lf 31339370061863)) (node (lf 16174948559) (lf 138548935098396) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 882796792805621798) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3359067) (lf 972885277557686320) (lf 9731956875)) (node (lf 62125695639569) (lf 94567663861776) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 12215222326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320661) (lf 1099005860212703327) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558702747794) (lf 107212047581200) (lf 972891874627551288) (lf 116558702747794)) (node (lf 94905178124558541550665754) (lf 123154966773776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9298167915131978907694) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 8560226073697495678984) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 1116999920441557020) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575395639430) (lf 13825064984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 136354475212896) (lf 15638257831) (lf 15638257831)) (node (lf 2105569) (lf 6936741465019331723284) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 7969795161945964691476) (lf 1138821)) (node (lf 1319063) (lf 102266125443130) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 774711505353768988) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803241) (lf 9298167937122211463254) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3350935) (lf 801734195918815274) (lf 1138699)) (node (lf 127554691580040) (lf 16644333688) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092909203) (lf 1135001675372658728) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722499121) (lf 108858027065400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398537) (lf 3211625) (lf 1098997064119550000) (lf 44533509398537)) (node (lf 499763) (lf 9297861653864642740240) (lf 499763) (lf 499763)) (node (lf 53332287348761) (lf 1117005968829251662) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 9002677715489687502856) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846103) (lf 1116982327450206224) (lf 8707836083671761879100) (lf 48932092846103)) (node (lf 103916399599773) (lf 1080949679992307736) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 113262180548666) (lf 942187) (lf 942187)) (node (lf 17249050861) (lf 891789696731316236) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 7453331363877431509012) (lf 4630585349)) (node (lf 15100813469) (lf 138550009159804) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 1008900885000749084) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 972852292678778888) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 97860293378096) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 981901280086278228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623764) (lf 8264979106917989695528) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153054011731837136) (lf 1062957271447494724) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570207763) (lf 3252619) (lf 7969876243231931924530) (lf 5570207763)) (node (lf 31339772796967) (lf 963864887921655824) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 1135039059036438640) (lf 136354006221012) (lf 136354006221012)) (node (lf 113643749955257345633878072) (lf 972852292208689160) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 117660831105048) (lf 9002956971651933814852) (lf 6107144219)) (node (lf 565315) (lf 113261241024536) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9150566947541339553850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974943) (lf 972854491232010252) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 7969903248337021779988) (lf 2617319431)) (node (lf 127005875314855) (lf 1008906383028650038) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 9297978754052024352796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 1098955282677751820) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731940485) (lf 3277139) (lf 134148203675696) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 8855446054063609479208) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 945870277333106768) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 3408255) (lf 1098981670956531768) (lf 1220629)) (node (lf 1107986125593821334) (lf 8855256889685120040976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2072795) (lf 123156980039726) (lf 2072795) (lf 2072795)) (node (lf 8389615723) (lf 1062924286098341896) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 10940022812) (lf 8707836094666878156880) (lf 85835946946058649289785356)) (node (lf 1026937276495052932) (lf 1135002771930857496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 136353669906516) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 9002947933666353479692) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541129293831) (lf 3309873) (lf 1044926379994775590) (lf 22541129293831)) (node (lf 57728185999399) (lf 1116994973108994106) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079633) (lf 8265105201110486532124) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 1062940778773078054) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3318163) (lf 909835981346619440) (lf 11745222795)) (node (lf 1369155862660448272) (lf 963849490866044944) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 1080963977670688822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 630578718380752904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 94568939913232) (lf 972892974139195448) (lf 1237015)) (node (lf 138001394393267) (lf 8265096187314162008080) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 102266795671606) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 107213927809064) (lf 10537312397) (lf 10537312397)) (node (lf 50033081278475) (lf 15033171992) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 138555109113976) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 81367618945044) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 846758097833099284) (lf 1138823)) (node (lf 1269903) (lf 113261241720910) (lf 1269903) (lf 1269903)) (node (lf 15906463885) (lf 7822176177757792567324) (lf 15906463885) (lf 15906463885)) (node (lf 1117020816129425576) (lf 9298240000213807661152) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033271307) (lf 3227973) (lf 936842186350592042) (lf 5033271307)) (node (lf 32438747488267) (lf 16913031292) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 7600842277067709333544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991730552880) (lf 129749620613176) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724190736521) (lf 3178861) (lf 846774590507515954) (lf 79724190736521)) (node (lf 499769) (lf 92368640737296) (lf 499769) (lf 499769)) (node (lf 66526426865689) (lf 1117009267364134996) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 31338296188937) (lf 107212852920344) (lf 7969885260326791331908) (lf 31338296188937)) (node (lf 16980091037) (lf 837761893560287256) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 123157785346106) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 972854491231944716) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 172037) (lf 3522845) (lf 8707709960891962720276) (lf 172037)) (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 6715398554930970476572) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 1098953083654496264) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3408207) (lf 972875381952888880) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 1135023667417153620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704738771155) (lf 113260972589096) (lf 134704738771155) (lf 134704738771155)) (node (lf 8255348851) (lf 945864779774967878) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 3449251) (lf 9002920932959310135346) (lf 5570453523)) (node (lf 65424633258023) (lf 1116987275252531216) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 8043600166933097791534) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 801715504221143048) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 131954482479128) (lf 8707908145663846449220) (lf 10537361555)) (node (lf 1614019) (lf 123156845821976) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9298239979323086733370) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 7674728317161321299980) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 7969939277134040809492) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 1116999922186387510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 9297996768450533867548) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 882786897200971796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 3359063) (lf 972880879511109680) (lf 95118293049477)) (node (lf 131403384971431) (lf 1135030264486920288) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 9298239969427482083368) (lf 16443416725) (lf 16443416725)) (node (lf 68727329415253) (lf 1098992666073096272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677893637) (lf 3539327) (lf 1062957271447273528) (lf 1677893637)) (node (lf 66524279136281) (lf 7822257235954015617040) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843357) (lf 8265069182209072152622) (lf 1843357) (lf 1843357)) (node (lf 8255332411) (lf 7674728314962298044424) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478020865789331144716) (lf 954870333855924252) (lf 9003074071839315427408) (lf 10478020865789331144716)) (node (lf 12027664488512300269574) (lf 1080963973643681816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 131955757547606) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 9002983962463372509196) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061023700435124228) (lf 3424565) (lf 936839987327336486) (lf 9740061023700435124228)) (node (lf 7046832169) (lf 13825761358) (lf 7046832169) (lf 7046832169)) (node (lf 50033618231379) (lf 9150666010240467468316) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 107756703440944) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3473761) (lf 972888576092618800) (lf 13892968591)) (node (lf 63225878437907) (lf 1134986279256260624) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 1080966176693944378) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748884) (lf 7453115184498247565320) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838675991) (lf 10939924496) (lf 1098997064119550008) (lf 5838675991)) (node (lf 1126003273486450858) (lf 9298140877041540218896) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12986944728738332016672) (lf 131953610063926) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14020102025499227619388) (lf 666609714423037964) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270363) (lf 11275624488) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 1008919572671741976) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642343) (lf 8265123242996786741326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 936830091722620948) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1098959680723877908) (lf 155653)) (node (lf 778267) (lf 963877533915988008) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 1135024762163740696) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004648) (lf 8265123246295321624660) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92918464454789) (lf 3506487) (lf 8560172046994641551398) (lf 92918464454789)) (node (lf 57728186064937) (lf 14362894422) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 837764099965665320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 129749620613168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 3195235) (lf 1062963868517138480) (lf 44531361898509)) (node (lf 837769598262853778) (lf 6862891436130552741904) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 14631141466) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 6567707497755597504520) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 963859940119330832) (lf 9002893916859104002108) (lf 12282159239)) (node (lf 4094124061) (lf 9298239956233342550032) (lf 4094124061) (lf 4094124061)) (node (lf 15101206689) (lf 8265105215404137693238) (lf 15101206689) (lf 15101206689)) (node (lf 139105067245757) (lf 9002677717688710758412) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3490067) (lf 945837291111645204) (lf 1335435)) (node (lf 2214830097) (lf 119859855065178) (lf 2214830097) (lf 2214830097)) (node (lf 1712269) (lf 783720903631814684) (lf 1712269) (lf 1712269)) (node (lf 8255283307) (lf 74773166424072) (lf 8255283307) (lf 8255283307))) (node (node (lf 9597722763) (lf 3211591) (lf 7674737340853250474026) (lf 9597722763)) (node (lf 102816082665643) (lf 1008919579315667022) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 100066832859176) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 891820484734795844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 720655664502898824) (lf 3285391) (lf 1062947375842525234) (lf 720655664502898824)) (node (lf 7852204053) (lf 9297915697060171284496) (lf 7852204053) (lf 7852204053)) (node (lf 123709622509781) (lf 1008926174841929818) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926621024313) (lf 7674611221371986198536) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84628054252196339615170568) (lf 102265520603160) (lf 9002920942854914785348) (lf 84628054252196339615170568)) (node (lf 17248526497) (lf 1080956277062172696) (lf 17248526497) (lf 17248526497)) (node (lf 1892547) (lf 8265096210403906191418) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 7231925394598193938444) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 7748515297854340235284) (lf 13221568645)) (node (lf 30239724216359) (lf 1080971124630487086) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 8264925057125391384604) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 891789698409218060) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720907) (lf 3211601) (lf 107756703383600) (lf 86321394720907)) (node (lf 103365704237196) (lf 1135024764781297750) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704470319301) (lf 136350717116456) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 936859779543466058) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3391869) (lf 8707836078174203740210) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 9150368766067990708240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569931) (lf 7822257252446690033710) (lf 14698569931) (lf 14698569931)) (node (lf 1153058410315284712) (lf 9002812823478508863496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 878294296783290396) (lf 9002956972751445442630) (lf 14698111123)) (node (lf 1459221260487139394) (lf 837765192095219736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852564549) (lf 131955220676686) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 9002893890470824935436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9003056024455457079316) (lf 11208351879)) (node (lf 3825541159) (lf 927848738104918074) (lf 3825541159) (lf 3825541159)) (node (lf 1513262256791076880) (lf 123155772080156) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484269) (lf 1044916484390510612) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154255887) (lf 3178841) (lf 909834881834975280) (lf 3154255887)) (node (lf 26941189333009) (lf 1135043458626453624) (lf 26941189333009) (lf 26941189333009)) (node (lf 48934106587159) (lf 1080959579624177710) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 1044953867785855064) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670533) (lf 123156241842243) (lf 972888576092618808) (lf 117108525670533)) (node (lf 1531963) (lf 9297996761853464100880) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9150566940944269787182) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 7674755336560062316552) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 1008913529384468508) (lf 9003074085033454960744) (lf 103914386186381)) (node (lf 1035945575865442498) (lf 1008908577555300376) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 136354072559706) (lf 16040927463) (lf 16040927463)) (node (lf 2105593) (lf 7969741118750436147220) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155659) (lf 3440907) (lf 7305712375291212873748) (lf 155659)) (node (lf 778255) (lf 1134999476013858856) (lf 778255) (lf 778255)) (node (lf 15906513099) (lf 1117024657037197336) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803301) (lf 8265123247394833252438) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368171745412) (lf 3440955) (lf 909820588183650346) (lf 92368171745412)) (node (lf 11342758024) (lf 16107462768) (lf 11342758024) (lf 11342758024)) (node (lf 133604958691475) (lf 1008900885806055464) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129722695761) (lf 1098976173398417458) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 3424615) (lf 1098993765584617520) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 8264843985735028801552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 16912842876) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 7674512142180183867400) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 1008895936393117712) (lf 9002947960054632546364) (lf 48929945346069)) (node (lf 12685107373) (lf 783712100156669976) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 9298167919530025418806) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 76969572433932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 1098959680723943444) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 131954482970736) (lf 6509830161) (lf 6509830161)) (node (lf 15906414733) (lf 927836091707932700) (lf 15906414733) (lf 15906414733)) (node (lf 16040960235) (lf 909801897895477256) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3162443) (lf 9002920928561263624234) (lf 11476787339)) (node (lf 129205167038635) (lf 1135020366734786638) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 9150404808059149271080) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014928) (lf 945863680263340100) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936836693155217544) (lf 3482023) (lf 9002857882564526833714) (lf 936836693155217544)) (node (lf 958485) (lf 11543904272) (lf 958485) (lf 958485)) (node (lf 1117015867454570708) (lf 1117015864433901664) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 113643749955258445950812216) (lf 882780298319101960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378259) (lf 113262784528408) (lf 8707800059272789360708) (lf 1946378259)) (node (lf 17181409440) (lf 100067101294616) (lf 17181409440) (lf 17181409440)) (node (lf 1925283) (lf 9150548933142830039098) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 882782497342423052) (lf 1007727) (lf 1007727)))) (node (node (node (lf 882786900221427845) (lf 3309861) (lf 7969885233938512265236) (lf 882786900221427845)) (node (lf 96218610196615) (lf 954870335600754742) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 100066027552796) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868452) (lf 972854491702034444) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246859) (lf 3162451) (lf 118753161838640) (lf 10537246859)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 16443449557) (lf 9150539916047970631720) (lf 16443449557) (lf 16443449557)) (node (lf 16577880275) (lf 1062960569982378058) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3539325) (lf 882808885621522488) (lf 14161240211)) (node (lf 135252212596902) (lf 7822239221555506102288) (lf 135252212596902) (lf 135252212596902)) (node (lf 1794261) (lf 9297996778346138517550) (lf 1794261) (lf 1794261)) (node (lf 1153058410180968664) (lf 936823494652919816) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8043618171440365453450) (lf 878301993364799516) (lf 9002983996548232970314) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 1008901980485435416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 119860995244116) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 7969930265536739541004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 882796790993518630) (lf 13356032135)) (node (lf 26940786663433) (lf 1008908582051905594) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448465) (lf 8043708243428550230044) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 936839988334166054) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3391835) (lf 1044942872669356080) (lf 9731956871)) (node (lf 1369121227842846736) (lf 819734300642705424) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511432038939215052822) (lf 927841590339813430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 1099008059235991647) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558232961156) (lf 734172510832263184) (lf 1044949469739221048) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 131951059927056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 9150666020136072118318) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 8707800026287440527368) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 1134996726765027356) (lf 10805813397) (lf 10805813397)) (node (lf 8486466157489704943750) (lf 14227767320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 138553498501216) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8560090972305744085012) (lf 1204357)) (node (lf 1319055) (lf 107214867365946) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 6715371533333206204444) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 9150666042126304673878) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1006739467) (lf 3547567) (lf 7453286339975785627690) (lf 1006739467)) (node (lf 127554691580040) (lf 16644595832) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056162730178) (lf 6715398561528040243240) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129454063665) (lf 114355585286200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509529617) (lf 3228009) (lf 1062977062656868400) (lf 44533509529617)) (node (lf 417813) (lf 774711504548462608) (lf 417813) (lf 417813)) (node (lf 66526426882073) (lf 1135020367338766414) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 747672308155727880) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 1116999919636250640) (lf 9002983988851651575868) (lf 31337759285257)) (node (lf 139100906021037) (lf 1116978477548142616) (lf 139100906021037) (lf 139100906021037)) (node (lf 13060808272824844976194) (lf 116560715481146) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 141304224653501) (lf 909804095509233676) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 7674692292762348781588) (lf 1409392645)) (node (lf 1319057) (lf 138551552737404) (lf 1319057) (lf 1319057)) (node (lf 44535523139655) (lf 1080958479038808092) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1044909887320743944) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3293515) (lf 882803388063301680) (lf 1155085)) (node (lf 8633913991695816810658) (lf 1008922877850550356) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308436063486509076) (lf 8855274917277769089064) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153054011731804368) (lf 1098986069003329604) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570224147) (lf 3309943) (lf 8707746006181656166450) (lf 5570224147)) (node (lf 31339772796951) (lf 981879286431170576) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354476007638) (lf 1135043457082949752) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554793) (lf 1044909887320358920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959644179) (lf 119859854393368) (lf 8560262135479863541828) (lf 3959644179)) (node (lf 581699) (lf 116559775957016) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8855446063959214129210) (lf 1876069) (lf 1876069)) (node (lf 909407) (lf 1044912086343680012) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 9002920916466635718676) (lf 4764803079)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 102265050841116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726061) (lf 747678908379611156) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 3293523) (lf 882808885621522480) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 1117015863829921888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771093) (lf 9150593959243499175976) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 972891875097378896) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946329107) (lf 3441023) (lf 891820483057057848) (lf 1946329107)) (node (lf 3825655849) (lf 9150404794865009737744) (lf 3825655849) (lf 3825655849)) (node (lf 1794205) (lf 131953073193006) (lf 1794205) (lf 1794205)) (node (lf 8389615707) (lf 1098953083654176776) (lf 8389615707) (lf 8389615707))) (node (node (lf 10477894764999764770828) (lf 13087506460) (lf 9002983999846767853648) (lf 10477894764999764770828)) (node (lf 1630279) (lf 837769590141796376) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 138552693194836) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 9002956940865608237068) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13745036271621) (lf 3326257) (lf 1062940778772693030) (lf 13745036271621)) (node (lf 57727112241161) (lf 1116999922454822970) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206673) (lf 9298140883638609985564) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 1098969576328912934) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3375457) (lf 972886377069330480) (lf 13892706443)) (node (lf 1466419) (lf 1008885487810838544) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1116992774689718326) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863572) (lf 6936606350433440595976) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1677910035) (lf 819744752043212816) (lf 1098993765584617528) (lf 1677910035)) (node (lf 103916399583387) (lf 9298113855443775946768) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 7822257256844736544822) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 8707836055084459556872) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861589) (lf 819747502097350696) (lf 12684861589) (lf 12684861589)) (node (lf 12175328519692063694914) (lf 16107044888) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 8043735292514105196622) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 846758097833033748) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 882786895388934164) (lf 1204359)) (node (lf 1237135) (lf 113262785298510) (lf 1237135) (lf 1237135)) (node (lf 1712325) (lf 7895963154052764991516) (lf 1712325) (lf 1712325)) (node (lf 1117024664621465768) (lf 9298276029010826690656) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 2885902347) (lf 3260741) (lf 972870983906426922) (lf 2885902347)) (node (lf 58827831894059) (lf 954876383787122766) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 8264925063722461151272) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 134148203995192) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059465) (lf 3195245) (lf 882803388063350834) (lf 114908697059465)) (node (lf 4094107669) (lf 7822176171160722800656) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769369) (lf 1135023665873649748) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440295481) (lf 8560036922513145774088) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48932092846089) (lf 92369915805720) (lf 9002902928456405270596) (lf 48932092846089)) (node (lf 1135011022429847708) (lf 11274616856) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876163) (lf 131953878499386) (lf 1876163) (lf 1876163)) (node (lf 16980549821) (lf 1044912086343614476) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 9002857866071852417044) (lf 4630683653)) (node (lf 1400995) (lf 927848737299611694) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 6862972507520915324956) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 666609717040283660) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206973497100812292) (lf 3457359) (lf 1044932977064558640) (lf 1206973497100812292)) (node (lf 103915460059277) (lf 981902379597906006) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 116559507521576) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679251) (lf 1044943972181205062) (lf 7852679251) (lf 7852679251))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 7969930286427460468786) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 1135001673762045968) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 8264961095818015064110) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283609) (lf 6936777487219280986120) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361547) (lf 136352529055768) (lf 9003056050843736145988) (lf 10537361547)) (node (lf 1630403) (lf 131952938975256) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 116562057658446) (lf 860261) (lf 860261)) (node (lf 2105591) (lf 7748515293456293724172) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 9002956945263654748180) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 1135007172595253302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 113260167282716) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 891794096455729172) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988677) (lf 3408215) (lf 1044938474622779440) (lf 11610988677)) (node (lf 96218677297294) (lf 1117024659922944112) (lf 96218677297294) (lf 96218677297294)) (node (lf 134704470204565) (lf 9298275998224501112872) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 972892974609006674) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704458261) (lf 89620667195420) (lf 1098986069003108408) (lf 5704458261)) (node (lf 3825541145) (lf 8043618164838932889616) (lf 3825541145) (lf 3825541145)) (node (lf 2072789) (lf 8265096203806836424750) (lf 2072789) (lf 2072789)) (node (lf 8255135803) (lf 7748515291257270468616) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478020867438799912972) (lf 963859940924637212) (lf 9002984000946279481426) (lf 10478020867438799912972)) (node (lf 12027736546106338197510) (lf 1116992771199516696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798663) (lf 136353804124246) (lf 7986798663) (lf 7986798663)) (node (lf 17249050865) (lf 8707908114877520871436) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740061028098481635332) (lf 3506485) (lf 972868784883171366) (lf 9740061028098481635332)) (node (lf 3825541129) (lf 13826023502) (lf 3825541129) (lf 3825541129)) (node (lf 63227757748243) (lf 9298239962830412316700) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943791) (lf 107758515421232) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 1062960569982206000) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 6198808649475800924176) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 1116994973712973882) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 13087408144) (lf 1062977062656868408) (lf 3691175955)) (node (lf 1126003273486450842) (lf 8855446040869469945872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976450662432) (lf 136351656640566) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227553852) (lf 6936642381429482881036) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270359) (lf 11274838056) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1135023662652096536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 9298140911126400680014) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 945837291111579668) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 801722101290909716) (lf 548869)) (node (lf 188431) (lf 1008898686447255592) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1080987063388209176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 8855446078252865290324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 756683911430455428) (lf 3522871) (lf 8560226090190170095654) (lf 756683911430455428)) (node (lf 57727649128457) (lf 14631329882) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 11544100904) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 134148203995184) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854089) (lf 3228003) (lf 1098992666072973360) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 85771570872336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 15033794656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 666607515399782408) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 7969903270327254335548) (lf 14429642887)) (node (lf 8389107771) (lf 9298275985030361579536) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397715736690848) (lf 8265123229802647207990) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980599021) (lf 7453250294686092181516) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597579) (lf 3375385) (lf 972858889278521364) (lf 1597579)) (node (lf 6509830173) (lf 123156846370912) (lf 6509830173) (lf 6509830173)) (node (lf 15906513037) (lf 819749700650844188) (lf 15906513037) (lf 15906513037)) (node (lf 7315742795) (lf 801715506838388744) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3227975) (lf 7674755355251759988778) (lf 10403029131)) (node (lf 96218878664843) (lf 1080977171206242382) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 7822239234749645635624) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 909834883244310596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 1098976173398360114) (lf 7674566190327676371080)) (node (lf 499733) (lf 783720902826508304) (lf 499733) (lf 499733)) (node (lf 136903762043093) (lf 1080983768879988826) (lf 136903762043093) (lf 136903762043093)) (node (lf 66527500640313) (lf 801715503818473480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210760) (lf 107214866432024) (lf 7748569367438147846212) (lf 84628054252200188107210760)) (node (lf 1540256) (lf 1116985074618007576) (lf 1540256) (lf 1540256)) (node (lf 1892515) (lf 8855392020763685584954) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 7674647252368028483596) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 878304194132918326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405666967751) (lf 8855220867485170778140) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639371844329750628) (lf 909804096918732812) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 95117487743115) (lf 3244369) (lf 108856349229104) (lf 95117487743115)) (node (lf 129754989961386) (lf 1135024766928781398) (lf 129754989961386) (lf 129754989961386)) (node (lf 117112149942421) (lf 138549740404776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3416479) (lf 9002983983354093436978) (lf 12013723795)) (node (lf 100617327796375) (lf 9297942718657935556624) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 8043618181331607306286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284696) (lf 846751500763332616) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 94568940011548) (lf 8560226109981379395658) (lf 12550627467)) (node (lf 1459212463387459588) (lf 11677319192) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 958565) (lf 136353267253326) (lf 958565) (lf 958565)) (node (lf 2023663) (lf 7674737324360576057356) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 9003074038853966594068) (lf 13355835527)) (node (lf 2751782921) (lf 954870335869190202) (lf 2751782921) (lf 2751782921)) (node (lf 1513271052884099088) (lf 131951865233436) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9298240007368016167084) (lf 1062930883168428052) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301739535) (lf 3211609) (lf 936856480001851440) (lf 5301739535)) (node (lf 62125695688745) (lf 702640708586242064) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003799) (lf 1116988376643207214) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187077582389332) (lf 1062968266563772504) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 138549404860483) (lf 1098989367538040888) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 113259361976336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 8855446057362144362542) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 9002920909869565952008) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684861595) (lf 1080953531236483100) (lf 12684861595) (lf 12684861595)) (node (lf 963883583311200390) (lf 1080966172666970136) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 138553095848026) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 9002758786880050085908) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178765) (lf 7674647256766074994708) (lf 9518817189505810874372)) (node (lf 86441664369572614215221262) (lf 1135014319756378152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027415693) (lf 1135039055815114776) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388457) (lf 8855446079352376918102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368641532038) (lf 3506491) (lf 936842186350526506) (lf 92368641532038)) (node (lf 15570641062) (lf 16107044931) (lf 15570641062) (lf 15570641062)) (node (lf 133605361377491) (lf 1080958479844114472) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695729) (lf 1098976173398679602) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26940249612301) (lf 3506535) (lf 1044953867785797680) (lf 26940249612301)) (node (lf 4094107699) (lf 8855139796094808195088) (lf 4094107699) (lf 4094107699)) (node (lf 48934106603545) (lf 1008919577772163150) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 7748299118475156291592) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 1008913528579162128) (lf 7969939299124273365052) (lf 31337759301641)) (node (lf 12685107357) (lf 10469212184) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 9150666024534118629430) (lf 876647) (lf 876647)) (node (lf 17249050869) (lf 846753699786522636) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 872488965) (lf 3244315) (lf 7231970434992514236436) (lf 872488965)) (node (lf 10805813393) (lf 136350985904248) (lf 10805813393) (lf 10805813393)) (node (lf 1941645) (lf 954857689472204828) (lf 1941645) (lf 1941645)) (node (lf 16846266603) (lf 936823495659749384) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3195211) (lf 7969930282029413957674) (lf 11476885643)) (node (lf 129204227498123) (lf 1135020368882270286) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610133) (lf 9297978760649094119464) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 972885278027612228) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 3506545) (lf 7305793456577180106802) (lf 1204243)) (node (lf 11363716799950966112276) (lf 927836090902626320) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123159866687700) (lf 1135030262943416416) (lf 123159866687700) (lf 123159866687700)) (node (lf 113643491687329514818043960) (lf 909801896485978120) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378251) (lf 116561319460888) (lf 9002947964452679057476) (lf 1946378251)) (node (lf 2097312) (lf 102266124582936) (lf 2097312) (lf 2097312)) (node (lf 1990851) (lf 8265123232001670463546) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 891789696731381772) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3326245) (lf 9002902902068126203924) (lf 1105927)) (node (lf 127005338443943) (lf 963877534855512118) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297862) (lf 8264961085922410414108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 1044912086343999500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 3195219) (lf 127550328602672) (lf 11610988683)) (node (lf 26941189349415) (lf 1117012567442522202) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564368533) (lf 9298113868637915480104) (lf 14564368533) (lf 14564368533)) (node (lf 16577880243) (lf 1098989367538040895) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3359103) (lf 936852081955274808) (lf 14161436819)) (node (lf 135252212596886) (lf 8043600150440423374864) (lf 135252212596886) (lf 135252212596886)) (node (lf 16980336853) (lf 116559910174766) (lf 16980336853) (lf 16980336853)) (node (lf 2056315) (lf 972852292208754696) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 837759151358033948) (lf 9002956978249003581520) (lf 1286173)) (node (lf 15369674949) (lf 1080959575597105176) (lf 15369674949) (lf 15369674949)) (node (lf 15638241477) (lf 123159530176596) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 8560226075896518934540) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3211569) (lf 936839987327270950) (lf 1122313)) (node (lf 57727649128487) (lf 1008913531397734458) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353743) (lf 9298086840443081441308) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960495) (lf 972868785353195558) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745239183) (lf 3490139) (lf 1062957271447273520) (lf 11745239183)) (node (lf 1369155862660497448) (lf 837748699420622864) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 119311441748167) (lf 963870387358842934) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205973) (lf 5460866824533992112136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 878287698908119056) (lf 1062963868517138488) (lf 954848892909928580)) (node (lf 103916399648939) (lf 136349106503696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 9298239972726016966702) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 9002947931467330224136) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663051) (lf 14362001432) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 136355548954736) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 8707664924895688933396) (lf 1335429)) (node (lf 1826977) (lf 1409187) (lf 1826977) (lf 1826977)) (node (lf 1941707) (lf 6862945485923151052828) (lf 1941707) (lf 1941707)) (node (lf 9150666052579048063144) (lf 9150593986731289870426) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3178821) (lf 882798990016839722) (lf 1812045835)) (node (lf 15570641032) (lf 16912769148) (lf 15570641032) (lf 15570641032)) (node (lf 8929188018558074372242) (lf 6862972514117985091624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 122610042732600) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 1099005860212703280) (lf 82209907429036952849072140)) (node (lf 958515) (lf 6715371526736136437776) (lf 958515) (lf 958515)) (node (lf 66526963769429) (lf 1008922876307046484) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 747672308692598792) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 1134996725959720976) (lf 8707908141265799938108) (lf 48929945329673)) (node (lf 12684992669) (lf 94569274605592) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 117660227125306) (lf 1892581) (lf 1892581)) (node (lf 17249050813) (lf 936825693676109836) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 106501) (lf 3473693) (lf 7969840197942238478356) (lf 106501)) (node (lf 15100813457) (lf 878301994572759086) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806795) (lf 1116987276057837596) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 1062924286098661384) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3342667) (lf 909824986230177840) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 1080980471888609364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564368595) (lf 9150422822457658785832) (lf 14564368595) (lf 14564368595)) (node (lf 1153054011597586640) (lf 909835982755938374) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3422773267) (lf 3375481) (lf 9002893911361545863218) (lf 3422773267)) (node (lf 65424767508531) (lf 1008900884195442704) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354476007636) (lf 6863008546213539004462) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775554777) (lf 1062924286098276360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 123156241842200) (lf 8707836088069808390212) (lf 6107389979)) (node (lf 614467) (lf 117659287601176) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 9298167921729048674362) (lf 7315726437) (lf 7315726437)) (node (lf 909375) (lf 1098955282677432332) (lf 909375) (lf 909375)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 7969930269934786052116) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 1080963977066709046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 8264979100320919928860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 81370236190740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537279629) (lf 3391829) (lf 936852081955274800) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 1117015865977405536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416773) (lf 9298167911833444024360) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 1044949469739343952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946361877) (lf 3473791) (lf 936856480001851448) (lf 1946361877)) (node (lf 3825655833) (lf 9297978747454954586128) (lf 3825655833) (lf 3825655833)) (node (lf 1843413) (lf 136351119769646) (lf 1843413) (lf 1843413)) (node (lf 8389615675) (lf 7969840191345168711688) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799962132) (lf 927831143905607708) (lf 8707908152260916215888) (lf 10478020867438799962132)) (node (lf 56630687948871) (lf 12214255640) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611204) (lf 119861129461846) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034785) (lf 8560262104693537964044) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666230281) (lf 3375413) (lf 801731996895559718) (lf 22541666230281)) (node (lf 3825606697) (lf 1135009371618508858) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898670224) (lf 8855446047466539712540) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194319) (lf 882798991828877354) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3408225) (lf 1062958370958917680) (lf 11745222791)) (node (lf 3959873587) (lf 1080943082922508304) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1135007173199233078) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117027414004498644) (lf 7231754255613330292744) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677910023) (lf 878301992559493136) (lf 1044953867785797688) (lf 1677910023)) (node (lf 138001394393259) (lf 8265105194513416765456) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 113261912113206) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 8707908112678497615880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12684861581) (lf 837761900606865448) (lf 12684861581) (lf 12684861581)) (node (lf 12175256455500754599946) (lf 16643981336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266164902) (lf 8265096221399022469198) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 882786895388868628) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 891794094777892884) (lf 1335431)) (node (lf 999887088542466190) (lf 116561320181844) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906513093) (lf 8264898035527627112476) (lf 15906513093) (lf 15906513093)) (node (lf 1117024664621449384) (lf 9298276037806919712880) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5033385995) (lf 3293509) (lf 7453367404769078444074) (lf 5033385995)) (node (lf 1342130966965370923) (lf 963883583041880142) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 48933972369477) (lf 9150368779262130241576) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 882808887433527356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417976457) (lf 3244397) (lf 891810587452309554) (lf 88520417976457)) (node (lf 7852236857) (lf 8264898028930557345808) (lf 7852236857) (lf 7852236857)) (node (lf 12691900407449987498068) (lf 1008923975818674262) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077785) (lf 765686706665242632) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84626873552489231146975240) (lf 11544059928) (lf 7674755369545411149892) (lf 84626873552489231146975240)) (node (lf 516155) (lf 954855485616750616) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 136351925076026) (lf 1876131) (lf 1876131)) (node (lf 16980484285) (lf 1062926485121531916) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 565253) (lf 3408159) (lf 7305793440084505690132) (lf 565253)) (node (lf 1466531) (lf 954870335063883822) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 95667980976156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 76972189679628) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094371930122) (lf 3490127) (lf 1062947375842476080) (lf 1206980094371930122)) (node (lf 130304812884139) (lf 1008923975214694486) (lf 130304812884139) (lf 130304812884139)) (node (lf 14295916741) (lf 117659019165736) (lf 14295916741) (lf 14295916741)) (node (lf 7986896979) (lf 1062958370959122502) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 3187075) (lf 9002947954557074407474) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 95667175669776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072629275) (lf 9150404811357684154414) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238745) (lf 7231925392399170682888) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550643867) (lf 138549404860440) (lf 9003074065242245660740) (lf 12550643867)) (node (lf 1663171) (lf 136350985551896) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 117661569302606) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 7969876222341210996748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 8560262109091584475156) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1135014320695902262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 116558702215196) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 909808494965243924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 3424599) (lf 1062952873400696880) (lf 11611119757)) (node (lf 130853629149350) (lf 1117024662070427760) (lf 130853629149350) (lf 130853629149350)) (node (lf 9002984002601856041108) (lf 837765199745728558) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 1044950569250971730) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946329093) (lf 92369916026920) (lf 936857579513495608) (lf 1946329093)) (node (lf 8120639529) (lf 8264979093723850162192) (lf 8120639529) (lf 8120639529)) (node (lf 1745053) (lf 9150539919346505515054) (lf 1745053) (lf 1745053)) (node (lf 16980599027) (lf 7969876220142187741192) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 963877533110681628) (lf 8707908156658962727000) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 12482723864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 138552827412566) (lf 7986798631) (lf 7986798631)) (node (lf 2105597) (lf 9003074034455920082956) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740061028098951421958) (lf 3359031) (lf 1044926379994841126) (lf 9740061028098951421958)) (node (lf 7046897705) (lf 14228414548) (lf 7046897705) (lf 7046897705)) (node (lf 102158438020456222141603906) (lf 9298275991627431346204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 111057050353712) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3514795) (lf 945870276460675120) (lf 1187857)) (node (lf 133603213631667) (lf 774704907478597648) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 13825835086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7969624018563054534664) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 1099008059235991608) (lf 5838921751)) (node (lf 1126003273486385306) (lf 9150593946049359642640) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450596896) (lf 138550679928886) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020102025498824900668) (lf 7231790286609372577804) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 778273) (lf 13087604776) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 1008923970718318616) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 9298167932724164952142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 972858889278455828) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p34973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe11d91fea5231f941d7412d846a04b2947c1b30a854a3633682e70d35114e2ba80fb08a523f647f88fca51708d4095528987321e82943c047246a00b293cc75d036e0daa938c76d24db19cc3e5526b8ae21dbc3e5525f84720eba90ac6d5029e0c228b9c0ef046a049274bc59524da192a48fc5e100b60f7a42dc267100b09043fec07b0fef21243f9c94110091fbe33c86b28e9b166c2cf85b50e9a45dc2e585cd22f245ec3fe87f30652454490a831724be448c44b889b06161fbc3fb836506de216c48f909d0c520a7c32382e721991ff642687fd113e45cc74b9150a2e721343fe889f10961fdc48f874d22ee173c8ac83b3007e17348bd85cb22f216d43ba83cd0c9645cc31391649d2f1d348bb85cf22b217342e5917924d63ecc1d9803f22f616d492883cd204e127402381f11d2e05ba92fc74d22ee173c8ac85cd0b9645e49358fb3076600fc8bd85b5065a0ca418b902722a2448c0a1804703e205bc24e83cc8fe71d348bb85cf22b200fc2da82408e9b1fcc7a78281006216d43a6824110961fdc409925f22ca49e404d80bd021a492a3a6c7f31e9e0a04938917b22b21d341968329062e409c8a89123028649647d99285808e49ce0f881668e9b1fcc7a791590062497c8b283b70b6a49ca3a4c74d0f7a1d2292fd25f07664a1292fd25f250b10448ac527da4ba212a92fd27d113e1ff442683c30fe63d3c93885f90bae0a0420d92591f6545ce25884a5204e45cc0a2925ea4fb16d41e4526f85020902932c02f021a02f2930c8a3112d497e2ce859b093a129493247f3a4be1fcc8bc525384f609023f9c5b524e245ec3f985d322b2494c44f87fd109a49f4937525387660f1424e9252a4bf19043f992710bf2175c92f9260a5071654936c91b127e240a92fc62724bd49862fc864124e2175c3f9917b22ca02ac7d9803724c2216c3f7884724da0c5c89152618fe64594058909d0c5217e432092710bae024c151836524c14a063478646a4f310ac7d947f3a4e245ec3f99278a4ff1a3493dc6270c8d49e62cf859d065a0c5c81391230086050c0165215865a0c5c813814322453a5e1d99251079a409c252814522e51fce3f9927b22a2167c2cc8e97006e3ecc90a909d057a49e415c52158fe6018483e826924fa45e403191610bb2013c86682cf242a48aa93ec5d3007e456293dd271065245ea428c0e103be07a410f47f38fe6214293cc05f00ba00444898375043d49de1e4864b24eb226c92ec933123d244e0f7811f01c12146030907d0b6a09a412047f3809e018c8b088470fde2144030907d0bb209a412387f3213a0b3c86647f380c645842ec806120fa211c3f78851009e09a412382cd0b3e166415b87f30cc645e23f9c06120fa09a42da88490fe6244c03191610bb2497430152718b6a17548ac83b3007e49c4939c84d0ffa227c1e452718baa456401f85b524df090413d90cca4db173c8bb85b50b3e16742cd85971d2e0cb4120902704c20a0413483290096050c7a7907d06160c248a88061068e096c1b8802d01e6087c0f58166a4d7190401b917b0b6a167c2cd83b30786175c935832d2246409c1948143061645441b2836f213a026431482a310b61fbc44b891b079a1b94325526b8b9a49a618b917aa4cf1c640c4834ea4cb45cc2a28498915b22b449f8896a4c73d3c08590cca4c3166c01280230baa45ec18b830b2245497e2e991790b9e45dc2da859701260edc20e916b0d1a497c323921707f1497e013801b086610d41f49160a4bb1a3c866525b8036004c04452598072495e2e48240a4ab0484044525387664944813802300260f2401c8fb303e605a2928c5c5007a12c41e6524f8e320624281524d844e083c2be883d12a223d2925c41d22d54926456893f101d491e39a873b0f9549160bd86ff034e1cc4921c82d11fe24f2920c46b247f19dc359523d842a084c17187c706a148ee33c82e282e30e840bc8701068a1cc443f8951126d05ae0b8801502d5024605480e0811f0244008808ea47315bc2c3464d8e721d043e546498c9a162c32446b7a46a059a358c6b10f7e1ada91bc6270c9548d60a0813f043d114e3418452a43f15d43418456a3e708fc8f94007800e000c90f48598aea114a400c80110b122a647988a8a46725444935231927e22b2451c7ef114548be49f885aa45b2294457522b800648a631482a0a44f1dd4325522581c2234e01181668ff31fe44695223800e00042ec83dca4431fcc48948a58fe6229290fc62707f14876458893311a1486e1fc88b510c148663259217915a24fc48d5215a42a091a429c94110a522d63fe88b4a42b214c4a0885ca427134c9075211927e2142907c3bb07a54836499885ea417051425e816e8dcf1b9c2908730a41323ec903c92d103d48160c181870059480e0c281810059480635985cb0d6947fe036825ca3fb15c423583ff08a547ee1c791f984620eb28fbc88912a2250a8fac14306111bee041808500591bd637d859b0de9300e28c85170a16300a8bec6950d2645f28f9c1430d960c228f7c23b0b460bfc12f51eba3de47ac1918311225947be18d91eea3db0c6c8f651f18f7606fc1be51eba3d647be1948313224d47b619490d2a3d7446c18b9152a32f465c349868d21b9465e86f8695232d47a60328069043d479e023816e9ddf00c401d80371ddd) (ReplayFast.packedGroup 6 0xed41ef434587420d1216ac3a305a90b461d182d087f30edc1fc434187420d0219fc3a1067d0da61cf836885af0e8c16b43c987660f221e2c3b30789120e1dc848287b70ed41ed43dd876a0f721f0c3b507c111fe1dc847e890b0ee42424481877212022a1c5690a8510fe2b6843e904b22544124891912a2242443c895110d21b644a886c90472254411420f91fe083a09ec8ff027920e647f8838917f23fc45f489391fe23ba410c8ff104120b647f882c801f224c0074875912621d2427c893109d205e44988169017224c40547fb91e61fea464c8f311912056479881491ab23cc46a4925925a24aa45ec92d117921a649688688bc724ec2f148d99276236243dc93b10f5237e49d88de921f251c4a248ed928e23b246bc94711ad222e4a3888a90f3251c43c484592a221123ffc9510ffd23ae4a888ea91b7254446d48b992a222e2444c951111121fe4a8887e921b249449848e9924a23a20dcc9330371231e49988c6916324cc4584871926621c2409c9331025239e4a088e6918b2504462486f928221ba420c93f10811fb649f87ec919b24fc46647b992ae1ee2485c95b0f7124264a987b8920b25643dc490392aa1ee2422c94f0f711c1e49a87068bc724342f14843921e178a2cac9050b2921064818594907b242c2ca482f92121652107c843041d2096422820e901b210410747ff907a083a0dcc82f037104f6412813c81472034051400f8ffe003a3fdc7fb001d1fd63fa800e8fe31fc400747ed8fda003a419c2270ace15fc47b8947106606c40eb89450eae1dec47a895111120c641b54367873e0d9a1b5c39f06d50db61cf836c8a8315a42a044eb8ad613aa276c56b09d911062b6844087ef0edc1fb43fb876e0fea1fac3b707e915f62b3857c8af3159c2bc457b8ace15ea1e9c3bb07a54be611c92d2a5e308ec97852f7847a4be2961c3c125ed4ad611692b4a57318ac96152a9846a4ae293cc6d5255149461d99250a4270e7c93c491f876a247a8fec5cf2425115e2ba8456856708f415942b7847a0ada15ac23d0569101e1df8406a3eb08fc8fa44518aea1142227c575089d11562ba8454892b0f0424a425d8476097212cc23b04b1097e11d825e857308f415c4305847e0c12184c23f0611126e1e0849a84af08ec12b43eb877a0faa283c5730a0d14162b985048a0715cc281430d847e0c32183c23f060d0c2e11f830a857708f415d43e9877a0fa21f2c3bd07c90f9e1de83e689330f0424c44ff8ae613fa280c5730a0115c633b91fc8a8f15c42a343ed877a0fb2971c23d25c50e6e118839aa49f15cc9275215847e485299ac5cd0de54cce33c86b4a663035c95c532f83464cb647c882b927620aa995c25704ba17bc1705329828a05ba41fc83f041d4c9e01e83caa64b168c37948e391fe238a441c93b11054c8e33c86aea64301dc794531f837e07e298ec64f0cae16ca1f6c06d0bea0fb298dc0f701e600b21e5c3b307954c662d2802104b5411698c84a1095e12ac8225319a63212a42529046a633416c25891b0892f0f0424b53178362075a98ac7d70ad64c3423d88eb11da25444a388f511ba1c0c0fe84eaa6271f5c28b93012623089c987c90103ae20ee44a883aa61b06dc3ae847b0a810dee3b2837a8b03159c2c043d3808a0f4a985c5eb0c354c2628d85170a1a2ffa983c6750ce616ca982c5670fae1c0c394930391f224e649d8938a603159c113857ca5ff17ac30b52fda09646e425191b2892f1b5424b519187820eec26f510da07a46442539184941743c480284a72219125e0a78496932b282c4de807713294bee5fb807716dd4be61df863d0b65218e4498862a5ef051424c52f58032008404352f3803a021a978c06104b94bbe2f985ef0f954bb61e08145092d49b63ee926ca5d70f0424b52e98bb20154302807d25cf245c404c8f310114b961de85e907d146768ce91a5086a46ba919c23b0bd60962432d23310c91b0607282d48677177c360833b0b2a0924400890aa5c718f405882b8a5c31f3c370877aa5bf08bc06a8128a5bb08c41d352db85be4b66340867d0b650f1e1d983c6a5af026415152d58a2a144c6f552d38fd60eba968c5bb07954b3e9678f29021a3e32967c11102263bca966cff31e52065c86652cb8f861eec3a552c98fa21dea963c6c70d960e0290dc3b70c56486c96152c580720f32961c0a105450f362e083cc913f23cc44f52c18ba21e6c37952bf8f3a47fe26686f4920f16842d1877090bf16642cd877090ab17d48ff481f82c2075a381c5170af905f6230822d0fb2159c33683a301ca0d9447a88fb12a224b441e8865129e207c49592bb05aa045c08c86990d360a642ed8053013200bc31485b70546218442f88f312661fec4838855001e1654124817d0e06083c3dc81ab0e9e0dfa95ec7eb04720eb295dc66d07460ba407282d2a57303bc094439b87364ade3ef83aca56b159c3ec84610afd4ace11a83aca5630ecc2e083c8a44f16fc91352af9eb61a4c79652ada52e1f6c3e545878fd6161a150c0a10541161e2b782390b0d4aae2e385c3237d4aa60a7849a86870e841a152a78fe62262952c03307910c06016920306020d3a951c48b092237d2950c95110c94a7e2b3857f03aa4a7647b929b928e20ca94cc51d02e14a5e3b0875f0b654a5611a929381de04aa12dc23b04b5)) (q (ReplayFast.packedGroup 6 0xd02a50c7570ef9527e811832d22e15006016931b2801527617082e30552093c2d9549b842a2162a4cc2190a8d4ede07493b6a92f1ef43e386aea92b1d543e9822727460e2ca0f542f845a039ca178580a8431f4ca1054938fc61d1aa48c0eb01da00b2a47c1b1291b1d5c1b5548b872e0eb29e7c22d08ba4f3aa44c70502fe0d12a43c235252152160bd86ff09d5520e44589089eef445413c8f76a9034cac3bf547fa8fe0a0413c90cea8ff3ca413d8f50a50f02a411e9286a8b7516c6f7547d88b6319aa3dc22703664d6e9ad857ca8db0d6ca36547986b605e43808344a5ab2fcc96a8dd8a8cf519c5fb53fb8eaa4feaa3bc1890a0d4e561159394a8eb1d5499b54738456069aa38d4711bba14745f754718a22144c5fb546f8dfe1cb2a36c17928c505360a68149043d51ae022808ca8d314646e954678a2e2fb2a32c01300360232a31c7d7045614749ca5461837e087aa2fc1bf06fd51763f49240a8b7116c6e354598d0603ec22a536596de51646f741bd837a03d49b2545988c237aaa2bc0a928a94f9e9f383c8a8ab18cc15b54539bd651465b7845d1b8d4f0636586f68c3f21149e0461d8c3a165c30f544f81ce089422e93a3289b482408b544b81ee095417152fd845a159c08c8819240e1ffc47d818d0b01203602080e0833f121c28141078ace144c0bd92fd0b01040e0d8839f044a041c0e9810302162034415819e820f20d4418882b0ffe041c0cf54498ba21bcaa23c053049150663419418a88b18ec15c544383ae08040cf544182ae088c0eb543f8eaa1df2a1ec2e90d3150ee1748c48a87320b44425409a812075aa1bc3171e7150d60218088a86706041a55431a54a0222a17c43f285b22f447d542b85ee484aa11c22b28453ee68708fb902163d62a0ec17f283950a60a18304a84f0624282542585d63242a11c519284315f4a0fd32b0ef550762b5839f0e0a0bdc443c343110e242a99bc7d3266d506e98d82e2a83303ec1715417840e0462a0ac45325c64d1aa09c04328230224a07c01d02cd4d4e9a981d2a81b209446053f7875e1ef43df93f6a81725340ec54099072223aa03c82b101902460238090a80b25343bd5403808e0382a00c2a705c14ff61b693fd0a854ffe1cf88890ffe0dac0b982f5069d4ff6449888ea7f706cc2a04595a44216529fcc0b505914fd612582df05ba1f1c9fa53f784960b8c9fac21d06a14fce2fa806d07d54fc60da836aa73f0e349cf53ef854a4d1e07d9346a7db205c45053eb8546014c3fd8860a70705549c153e988460b2a9f3c60527cb488444c53e380de090c2fc8294855b1db4156837ea7c3010c952802ca7bf4cac2be53dd843604aa9edc5f107d54cb6113851902b24cb498053d9a53607629ebc4dd241d4f560a1816ca79b0aac9e653d38cc20b2a9e8c8ed11ed4f3e0738116a74319dc9cb539fa7420a941d68211042a4e7a46dc8db11ea16029e6c2fd00594f2e3f492b2a73706c49cd41bb837606f401653c984860a529cdc38927354f1e06c82caa56f08d495b53c584860d429e1c8ed11754f064938698a77f1604996d32d03514ef632593bb902e248a9dcc7110f954ede338843e8d9f1b3c3e553b58fd20eb29d9c67105a54ec630293afa44221229d6c7bf05c54eae47e8580a75300e406053a780c602229d2c76d06fd4e8e3e9857ea7430a943dd87bf06fe086c9be528d91f6249490388f525420bac072866d251a1b0413a811882fb0ba40be539fa6fa4e763e2837ea7371d5c1b653998baa483a9cbc7e90d694d469a88698a72b160499681a6a727488448e539185ba0b8c33e82b8a71f213c450538da41216029c5d2a11031034604280d102594e269018350a70f03a422053858ede151a9c1c1ad03ad4e0632d85b2a6ff198435853598cd64d62181c76903860c0c1c0537d854a0b829bdd29b107d4de62038430929b20ec4a65377836e1d741b6483783b220dc08b537585760b229b9c06104b54cde99b857ea6e317ac12d536f82f6069a9b6c5e9089d4dae335843ea6d31d542a15367a4fa192a9b2c40301654d8e497869aa6c305640eb47a78f8e141234ec0d902511a5e34e87a70d2d4d7e113857ea6bb03bc170535ba53a07629acc0e7087d4d5e0738862a6ab173430d5353a53620a29a8d34b0b014d3e0d9875508f615029a6c57f269723f449753498cf20b829a3c68305c14d1633882d4a687198491f53418b9e17a430d4837a40e20da99fc7f911394cf63aa8540a677243c48453398afa4cde3be932b921e23da98ad2b510c7482408c483d90c620f2986c84511e94c16267816aa5fb1ffc47a52d184620eba952c05d00be087a94fc20f12094a663aa88f2a51f039c08c52778cc24902936c7d30af9497e2528ff6a49b19e416f52459122240290dc14f0daa0c2a4adcf370b823cb24acc011003a05ba4abc0b5025925563bd85bf0ef92146023885092a7159c9264951876649da4a7c23b2655251e37f9314928b145c9824941844e4a7a42dc03110b524fe28a92449277411497e47038fae1c0a0b8c35b02e124d61ad9298926715a4986493180664b42496c76124d924ae050921a8d830e8c36043cd87660f32489c3b325490a8631582a091ff1fa435948f38ad24a3a477c7e724bd2256020891285a70e8c16943fd876e0ff22bfc5670afd0f661da83d887bf) (q (ReplayFast.packedGroup 6 0x48da93fc5b724fd53de1d194f6a8d31474a3447038ace1c0a49ac7d7126956ce2e495b2a98f1304a6355fd851657f2b08c7e9075d09460c2825093671c644d9526f806249baa23c275288d3bde01f8ef6a91f0e24a4752ed897a4bb2b07c22727454b161d992c492630ecc49854578582515aa58c4c929615836108821b0251582e17289f0ac1316ec48956078d1e323ab02c27728fd48a604c9228ac0717141e55601a46a05baaffc04302d9509e38c9426abfb173439f930aabf717942f387caa91708c4a4555658a2e5592afcc701068557de05480a505c150b62bf942d088157d60228088abe701ac1f354a5803a060ca5255f18c6a101aaf7c62d0b9616caaf6c5ed07d157ae033821e84a309441a855e984fa51faaf3cdd50a322fe277fceff021a044c7cd4eff9dfe044479955e59ed2042c7e655e3abc60c54196913eabc7416418b900ea01b403418b8315209d4036806832d22714056af19149065a4052af1c317062a4192a3bc6cf061515d62ba80f1043d26cea3b8189097614124d8c9b1136616caa42c71b25a93d5e28894849c23159c2b58e109e873d0c1898f569807300c6048c030a1e3842af0c2f7065d577e1cc92b6abbb19ec2d955db8f8a2162a26c2e901ca1184a2692b4abb3039c22f866b0881575e0d883850fae089c2be88f911ea23dc49c888925361ccc909831903ad1a7623680f1046a1a72aeac66b2aed574e0d995ceaba3089c0eb55cf844e0762a42c7d728dd236e3eb822b11b65212ae6c1f101520af4a0155cb80c20222ae4c2eb0231571e6e585131b9d571636586f2a8f71f5ca3d55c380020f2aae0c5d5008a135c90755bf91522132adec14302dd56ee008920eab7307c4a0155b781520adaadac06128d5549e2de827b2a4d56ce01f83c8ab6307d40b555af804605ba42dc05310b556b645088172a0956ae197887b111956a60a18166a4a700dc2de9252a7634ec4120558d886a5632ad3c5db00a609d4123526f8b7a49baad2c5bd0481568e31982b8aa831b2c26d9540ab430ee42528930ab3f4fb41e4559d904e069aa06d40d087d4e3622e80e7045a4e3408c559b8ba6483aaccc6330ccd565e365959582860c2aac9c6cb2aa5564639489391205563e6ec845b1bb5563602d85e107b9562e3fa88b12a9d562645683ccab0f175426894b6ab0b12e41e95583816218f420355818d960c2aa2dd45b1bd555fe00d80e0aafb1574abdc56102d555e602584d302d94ece07493b291cf14844738898aaef1f6423092b52aeb4d2c34d54838eba520ca15557380c20232ab8c2cf048d49e61e09278aadf018c1f3556d8b7609eca55556b8fa61dfaab4d3030af9559e11d828eaacb159c36f870326061cb2a3ed47d18b9558e3f0874aa7cb4f9430155618e4e09cc30254fb850e53ea5bbcb7716f1557e02d8246910f1c04443555d91160daa782c317065a3c12a79c09b0c4e53caaadc5a304b954ce2db95332ab34ebc12046498ee61922aabc09b017904e61dc8139012f025c3f641c18382151aaaac5370e1a14baaa9c36f0615553e04d954eaaa3176402a83dcaa9f189c1fc52d78c524b5aa23c5db288d55362ec860490a7214c120554b8e3251da90cc09b0c4e48641fc4ef7806e00c477b554984c60902429c8531091551e2a292c2aa8b00fc1e35543a9ee2412aa0c7990ba21be2a9fc6290c95531e2e894c6a4ab010492a553d828a130c0b7553b8b521bc2a9cc6290c8d54de314864b07124ae2a9ad27d0c8d54ce2ec868d0c0554c62ec95278d2a180a916d527108d488e21a8007245a488aa97c5d90c0554b606093bb246d54ae0309434a72716dc2ec868d0c064e4c3235529901e549e91883f8aa4b218440a94daaa471734268920eaa43132c907551f8b520aeaa8ec73f0c29546e16582c50c660aeaa67d4cf04815466315883d257105c628d817091c322f44704601a4421802a8bc17b28de545692181a290cb0ba4a1e88650d81544e2e887990de112562a28494aa23015403e550f8b521bcaa86c011003a05b2a85c307060a168ca84c01d04bd541e05482baaa0b026405e5503a442180aa80c5a104bd53fe426889f122553f631e80b1057553ee3478602a9f318ac1fc53aba75622125bbc5150a3a2dda5bccb7915f2144c5bf47f78fee0902a7bc56d01d2083aa7ac5f500da097aa79c847109a212c918881524ba0fe405e845f0c8d53c60ce807ca9cb026ca7254ef8bb20f62a76c06307d553ae050862b07f553a604d80c0a9cf160c297525580c64952a72c84d102a0302a71c6c90de153862c18536a3fb012c8fe54dfa9aa02f2940c5b7250153763658306a9b7026406054d989b6535e0f9816aa9ab204c42553d780964f5aa69c5cf241d53462e686f6a99f213444f83c8a99b010ca5d54cb83e6479aa64c7990de9531e36487990df1531605482b2a987176402a83dea5db13bc97654c189de17a41f554bf808652f626494bb828a05b2a5cc5d509a20f4a9ebc5d527ad52de025920ea96b17541e954b38b9e0f4aa58c6c9258552be0308256a87b19b4a1e54858a2a5212a56c39f0eae21125b3d4ad16ce370c22f8b6a96cf118422d8b66a95b2db46e2845d1bd152ae01f94a9878a4e3c12054a58b460fa4a5254a7847a08ec16f54a58926141aa51c7e10c261aba367c6d30d9d0d0638082f706b2) (ReplayFast.packedGroup 6 0x98422285cd1e021a4c0b8828b2cd21efc1d7821525f20ea492d85990b6a165c342962908ee0b3416e939106de3db4b0a88472422457c1918311227d3db67e983231f6105c6b3496c70b6a098422285cf1dee09044258871109a227c780966902e11a4626795b082e31a4434985cf0b9a1efc13085990b2e1a1416682ed02e2042c9578f6f079a494424e84ab1e1a3da498295b123f105c630885cf0bf216d47dd828d0486092c0b84f01888a17343df85991e020a2c97c83af042a3db4b5282dd2c993db6b3496c923b60c8c8b74f01ad9616d422285cd0b9e3bdc1308241109a227c78096d51ed93c067808fdf1f8657bc7ec8f8b1fa259a4b274f8b82262cb2222c2610b3216d414b925b1fba1a3c7c580372c2a211c426922f242248c440a8fcb2d8e10cc34184452a9e0adc8e190a89f971a3c349925b0b323f2c34182b72162470e04c922905d202f27e5c5990b2e1a14b1482cd238648a485882db2abe421a7c5c68f0d26496c13085990b6a3f3cb6384330d06111415b8fcb1f160284b6c8627245a5b3a7eed6c31fba2cb4b2681110d065b1c8eb56c3adae494c426889f006e0a5cb2686832d865b66022808900c20a3ab61d6c70b6a0f24b6156d78d2a3f44b65d6cb2c9905c61e58bb11a1605c467556d582222cb27b6cf6d16595b3e1209615007e3f02b66d5ff2d8b0074044543183f650c4b628d08a8631efca18925b23f22032b62c4252c9a5b14347869304c216d4b6694cf2d9d5b4e1d7823107395b3e2e782cd04c216d495780310482211c91796cf21425b4616d828cad9f0a8420c919ead9b0b3413082911ed60b6c01890b10482211c91782a1238e1054a6791aaad971a0cb63d2f908ed5b16212964d04c216d434196c50b9e5b1cb64ccff08be2cb2b63d4cf23595b1613085b508565b0ca67c03f299d5b0e8d68695237548ae31486471236248c917884f245609028afd07b22be557e2f0955e9a3f347cb3a568582965a12b60c86f1092090236dc6db10815afe11b847502515af622d8c8cad7700dca1f9504a9ab00dc05f943fa9aa0902782c1b3281650fa672cf051e260c547a241fbad6e07763df965083b7076c0fd81dc8eff1b843e88835107224e44a592e10efe1eac67256b980760902b5bd6671a115ad6260924e8e571b84b0793030e5506a6399893d105a06960d481fd03495ace0b09312a8870894b0796ad11f223dc085882b2536510ab58c20103ad5abe17a832ead5b583c94e81dc99cb1a3c3954c819902323c59c82e519c95aae3e98832ad530fa407b82dcad4f00041e44e159c3230342898e14ad4b496c23b8683056d59b62f0805b2cda091ab51c5370a6a12dc28356a183861beab4fc34f04bd5a76b4e836106b22bb2b4ecb5506ae2be2b4dd69b06c20d645ed569b9b1e0d5c606569980d20972137d6991ea209bc78b5699850e09b483f56558b32165c954965502515a5e29a85570a6559ce0539672a863496c020967324b61f24020889528615a5602f8506a8eb08aca3a569388321142b1ac0ef023e0104ab99634a51703c4236928aad23072c1c0568f80da096ab46cbf52d1737bc28e8de8ad1321e444041b980a658da0adc6e302ba146c83141318aae374204fc6e10f9e039c2b682290e5a24f449b882d117e083ca5688450346069c21f8131013e1d540ab815b00e206e43fa568780d613dc1f5568586e20c2aa33d46928cd5a0e115851d0e0205e43eb968296eb2bec28d8b74ad07160447c83199056220c49c95f903460c643965681900601eab3fc68f23593826a428e08acfb474434791d2acf71f3c370872cacf3147469556778fae08ac28e8580aaff0044abf4d1f8a3a145468f5675977e34b42898d2296630bac598567383ca0382640cc8105ce0bac5935225808e4892b38cbab05ce2e5a94ac5990b2e4a52b36c8571152247ab1ac08d0f92006c952966d2c69320658a82e9190159be24e816aa6df14549b7566d86ea4e42b35caeb05d22eaab34c6832c99599e64382eb1659599623a8536acc7228c1ef564dac9a2cb2b30c1572cbf4cbc2c0565d82ba068aa12d4251675596e0d1820103a5596668c855d1a655906b209657843a049294ad295025659560788684aca74b9c03d5651846a0ebab27c58308ed59361748ce0ac970ba46734f6d9fa2042c7b656499a3a1b8468d522583e24892b23c02301c159160c4824b06a130be0ae8c2eac872054aab56418b32165cb1681250aea03bc342563f899a14dab1ec10b1659030e3808730817f030c00180beac6f00ccb1b563b80c64b92b1cc45d1a2158de03d92a7a54e244ab1ac0ef05b958ce3df83a8ac630b6c342562f8dca1b8c69a562d8422086c092562b8d2a3422b14c06307d14f969f283c8888f111caf656278d1e3422b12c5db0c05588e2c18562ac4308bc092561f85d2180ab0ec01b056d586e1738d08a7cf16ec9f35519876e5462a8bc5152a2d5006a539400a93b4b64a4e53bf84564efa083c22b020d0c062d7830092a317044a85619806e54cab0bc039079155963e79564a9f716dca7d54ff8b8253faa55c5c9295550be22e942e90cb19b443254238fa6508a4a3c511128d20ce1c38832ac17582c4b955ef8956580a984c5e52bdd300e9848c02a89b08b4a2648db8a22236ab0ac03704814c9e2dd9326ac2700e41e552378b82)))) (q (q (ReplayFast.packedGroup 6 0x4c3c47b8391253634d40ed810b2cd112ce7ee84b31776345c619815906c205ac84444b38f7e0ea41c183af04221f5c7ee93f70f8a19a46178bbd15d62ed45c5867702c21b8c9809313176623e40d9942f11b22ee41f796e9096530be0b58fdd185e0d84844c537204d3f768448bbf1fba34b2844d0892e0a345ab8dc6750c350d9e3e7971a86830bdc47c88f5110622241a082cf06cd5c6e1139706ae330fa4aa5571783620e1440f5715845e03c406b846d025150e60ab82f7034650e4afc571382ae5ac2ab2c22b2ac950c628e822b02f21f54b4181570d2a50c40d153f78f7e59449fb57118dc21d5ca10570f808e059ab86c23b047e0d32b85c6372b6d5c26981872eae0f0e2cb8356b1844615f447c88f710564a6cb5881a2ae0f1b84b75d6eb0af959d64a1877aa69f15ac9a7875511da2422b36c5e50c2d5026a47838903625022b30c55b02d55936af6954aac8b179430a55dd8cfe57729fbc4792c994f8e3e786df0e5911e623c86791a1142c6830868f20bd340e11c929099e3342c5d8851b1a0111e697c847899df155c6804ced82ba1b8cb6b48df82f208ac1ab96608e67140c27f818707d11c161e083bd09fd14f611f83c10daa16ca23cc6832cda4f8c23c8d070fb22ec429e853f8a26340a29ec733247a33ac1ab9487165a4a443df83a9070608c4a418c2a88f3341c9f186830e6659b491e87bf0cd2159c3ec853d1a462efc689967519ea05ec11583a10e0a160447c88f511be211427584790a7e594459d453f8ace1f1433480e7285e1ffc1f7853f0356151c694453d8f7e59443ec93e30d061cccb36923d0a7a159c3e2866917662eb45758bb7074205fc380822d01ce14442c0942f11f223d41f788df108a1ffc275853f035611e446dc547177114f63ec93e30d061cccb36923d0f7e347c115858111f224e41d483af042208c485883830456160447b929b0f8a19a46768cef1652309c46d942f08f20fbc2a38cf10a7a055c0eb523da7ee092c91e53e38d061cccb36867d0d0205c43e3964527c6521c9488221042608c4b848d070fb25c1ab84d62907d2093414657078ace141428385090782160450b8cff176233ac5968c2b11ea16cc1d0817901ce123c3ff81b31a094f8e685868327c659b6683845b19fd4f8e683966d0f8e1cccb2287bf0d062ec4b28851d0faa08ac2c088f911ea24e445c970721630d6c061d0b128da4f8c061570796525764676566d9a0e1384166873304c259b43ea87c72c8a2ec48588ceaae0b42247ee8bb4ae07267c4d085b2ae0328bc51885b29453289c51485b2adff010404656fd84f645dab7dc4890a6d06a60ae81a88e67077439941a98dc606a2b7ccc2f176a05845c556b7a40a14123d2c27b0f49422628d851717751e9613190888e6719e4b5b472f8e661e9439756f78f3a1bd2a12d4251a615bd636f877aaddb1b843eb96ecade721fcafc56f18dc61b8466756ef92864b82b76c5792dd723e447b8939121e1cb43d592e0add311e42a353918a0a4e4427f56e7815a0ada63fc157186e5a0c6134c5398fe5a0c6294c1b82ba306ab72c77b2dc725340eb56e184860a3a9efd3df29411de637087788687220c1a156dd8a6a5b7429b56df8972141a0b8c1dd02e1421e13d9086adbb121caa5508784c6421ab6dc22b2aca1b7c3d59422adaf545439656d586de0ad20b8c171165926ce4d985d6a62315a498856cf9a7a0bdc6a456c982ae599a997c51d245b1f5c2c0417182e25b24307922d08b21964358436990fe0da2987ccfd03624c3c2bd522d976248b4b6448878ada1d5c17b8179110d0da6444833f059e0da2996d32f0af548b63df922d25a230aa916c1710c1e196435884731a0e5b54686855d1a0248b4b678d0aa45b08a41b087d7245a042c99656d582ae08a43df87c707165ab4a21810b06c259a468585090e955b3e376964ea45b055c1b0851d0fae48b4b2f56cb83120d4ab61cc872d862cb2b64cc87165a05c433c96c385ca3382b34c1570716583c47c88f710564a6c0d082012ba1599e1c596acaad74f7cab5565599222cec1728ce6a9031f5c3709480ac6b05fc2755481ac1e0e2ca40417182e22ec2638c15702ba31c2617c157185d520e115858111ee4a6c0ab965f277e080408581d2a6230e84a415295a62215fa597c461165d364e125828e965f116c59747798ef21eac39641719a124a54b3381710f7e4a5411a83ad2cd2364cb1a9654ad7f055c0d156a580c61142b2ac4232ca959a664382e719c14a560b885cb0ba24a54685964f8f7e1f1c3a2529583ba4a540b885cb25f201bcb27964d0d062d9c683946d19d5593e147824b2c99590659b82e919c551e60bc87d528da51cc34a9431905a24f4061529582e2457e2e582969b2708d4b208427252935de6bb8c5d1b2606c48af54079bde146c6e853ab845e15d29c8c18309314d4e21796bea55f05e49ca522d840225027b5c27b1ed5476e0bc95f88fe31fcc3f84f6b84f23daa8e1c7d72161457e0bc815722bd42c611590b0a2df1f642c0515f84464d4c0d150b1a8f214749d54fdfa46a062a7eec5190a3a346a7e9d40703453f2e29b84870a6905c60ee81709f17138429a4f6f8bc20f82429c8532abd1ff6018926f00aa1ff27b6c51d0fae3c060d392430e5907ee0898b6c82e307eca1881711a1111160c4835082e3) (ReplayFast.packedGroup 6 0x45aa676ceff2bc924d67ba81132e5d153e2a7829691a71a5449a454f8a9e234c0b887c50f921efcafd97212e460b2c164838d29fa53fc00d80ad2ea1153eb9a88d325aa14d40ee91d32e6e477c5b68d551bde376c6f48c6704520e8c07286ff02f61f5c6968de306c20d9c6768df10a9e37428e9c8d325aa14d40ee82612d26477c8e98b6d02263dd2b49c8d30f7e5c841d7828d042a4fccb495761aec62e0a469c8d32e6e0a5a469c8d32e6b5c8c14b48d391a60a5aa38c2c9003653fa469c42503ba11dc0b8853525aa5d8433d826105923dd4bb2819528e20e34b9a88d329fd5d96b2292d50a6a1d32bb1cb0f170a4c3c5a95761884a4fa40b85515899e07e26c3c60f0cb61ac2627cc4f1b1a54546c34341a40a0d025dbcbb717e55d7e5c58df0aebb055c3ab8c2e86d31d5c1b48936aeb70bdcb945759855602cab50c1c72d415d5e05794feaeab14745445753847e052c37d575187d611428c5c5a70b5a1a12895c313227d385689583172319383e0bc833e980338547078c01180d383e28e85151c1d30062888c00a313462c3479188ae9f4844a23574d8d960c22ba5c0f108a15d260d8935aae8f1f1415e837d29fd5d168bc868f22ed5d0e2ec94faa28742c418a9142ae830154402c031100951c6823947120c13dd67ba94711ebd5cfe03496eaacfb122c28151dfacfa1a5434991de9b97146c28a8dcaa28b2fb45f7850d17ed450e8a1868f228953fe31b82baa3a73da48d491d123a653fc937573d832a415ab9dd42725a95ce62e69644ae6f173cb22573580264dd2b99c5ed07c9595e1099656ae6301b4af6572fa3a646a4a38c5c3299d4b56a3892d4ae5b094418056b78e0a5adab95c3410a692bfe1098afe86831f1c283834107824c1ab94c157281138265fb96e917f1300e60194671c115c9e11e82c89aa314446a8572581b204b2b56c2272d595c8e2e59644ae431f143e487bf2bf659142cc86849b6706cc0d88db2ae3f1704b1b56eb8f8a1f243df96eaae3b029c052821eae27052c1b88304ae0b019c1f456fb88ea04b2b79c637056d5bb6057821eadd74bbc12f5667844e599ab74c367171d4f7610893dcad87374c3728df2a8d351a46f556558a3a4b1ab0ec3611a6554561118157185152161ad8878a8f70d841b3544382b21f4c28c96b091b7084c46d53f7a3ee528299dc2312c214c4e28c932ca61f055c11187cf0dc2309a69dcd41185234ea963c6750cee1f1c284851b290a1ccc5458dcf1512422624493068f470d843d14fd38cee19a43e788869a671b843eb96ea9a5b06cc4a94d278a3a2e2a691c1790e0208ac370968302263db268fc51d06cd346e28d836119d9345e37f817b2a2a1cc268ac161171d21e63e78878910f366c6f68d791b860e7c4434d138a3633b243cc2230a36056436f8c26904f05e44138d13160a2c24afc86e302ba220443c95e09a27209c17b8b0498731d5499d4827844605e4380815719da068c5ad882705ee5bca5dbc45b17d50d061a0850681870d6c061431982f21c0418c44798f8e094493381892bda14f428341db8a322ec20b8c17108f2076c5db8c390c2619d433b86732c9e344c3758cfc9a271efc1d487c70e964a4411882130422593c681852f19fa1f1c37486c9073a141c963961d07d133f650c8a170b6530e60ee8c3898ff1e6c37c4c3988f25b0a61bc5e50c3130d611d828c9867123c36b4c31885e1ac2617c1792bc20bdc1b48876985b168c2d48684985306cc3aa81d7129b25349704c2782f21c04b6b41dba5f2076a5dcc2130a0528861e083bd2a9628825dbd3f71a112ed61a7834d030a096a5c5c7d32e252bfe10e812a945f05ec7e941db8f7e59440ed48db843a04a23d1c51d0fae5c4a1a0d6fb0a09030e115932f2606030a0edd3f708f205c43df87c703b659546738d31145e28c459d8bbf1a5a039433986770cea4c1c1168d1308ba0ebc1d4821304620e0c61b87a319ea2efc1ab83408f47344c1d18251069e0bd429e82ff19fa06c4b8c8d2302f6041ca7b87a311b3223c1b54341977e33d40bc8d2d27ee34c433b8d1308ba159c1168c7f186e12cc67e834107060e44a218d3486831efc1d6821104260d02259c38502050d065df8d2d18fe33d40bc87c50f8e0df490a932d0a12140c68f41db9a0e0d040ed40c38a3a1f5c06143418f7e0ea41c183af0426084411087d727ee05c43e286690f8e12cc5de8aeb133e268433986770cea4c1c5d9845d11b250bc2c0834107de23d41ac8889175a0d3c17a853d05fe151c5d79213177123662848511176e15ee244850286834fdc5de86771766117423c8bab01ca19d433987bf075e08c45c583a90706084c10882210fae159c0b887c50cd21f1ca17858111b20fbc47a8bc107222ebc0d88341175a0d3c9ff853d0eba236a259c7bf07520e0c1d782310fae14741b084b32e262bfa259d3f70f7e0ebc110821104620ea41c1857b0cea19dc33983610a3a084c3eb81710f8a19a43e388d9176a12cc1c88c2d18521174a17932f2d060fbc47a8c2711120d3c17a853d2426151c6184bb59872345422e948291b30e0c1b38c2d08ba5bb22bdc3610a3a1f5c59c8c3529065c1c0888d3328f6154c69344b3a906117467f41db8f7e4b447ee93f70f7e0ebc1d48221070612cc6988b3b177e346c6968c370cee0564689845d0af6)) (q (ReplayFast.packedGroup 6 0xd843ea851d08c2520a23cce1902ae11e46dc94091c3d11e617487d908c2352c4198d7086d32de41b48c0d15de2becb888c0686d3153c1b48479170a2bdc5be454f96222c4cb0e8b0c88f30da43ea836102ae5ac45c0940916bd0da65b19729170d0d0e0ee81710cd211e41c1838d07320da41a1877f28d20e843808359103e2e4c5f38c0f05ee1d5c3e7854e903f0ba45c68bc517a60bdc3ab948f11125bba3bfc22912061dfc6288d9102ae2bdc6148d8b0a9636223bfc22905d230ec69b8d4102ae0d840d88d3b15ee34f42a48d390efe207a57bc3611a4d240e33483a106b61c0457b8b0318fa31643e782f70eae476c44088831116240c102836a96070d6c1148157104e36ec43c8d231852369c6da85491b61209e0ab817906b6209a57bc1790e020d6c11486690faa0ba457b8c4b187a344c6918c41188a15249888c4295ef0ba41ad822915ee21e4a1881570dc230a4581877f03ae06c46a285491a8d2c0e1ad8d492d9e5784b4491da95ef05e41ad8d4d02ae209e17b81b10966476c3d7955d11010d0e60683432dd2363a1a1c22906860ba463d8db92eb6387a1a1c17906ae352c6248d7105ee055ca4784b3111a1ecc1a143698cd25a745aa836915ee2bb45738aef15f61f541d0870105ee1d5c2a7d48f111a222c4418909041657e21b4cb552d3a0da45a98b0316ae088c2a7815716a230a45a7854902d61bd44138b4d0a12056a1b4cb552d3a0da45878b4316c257945c243698cd22d54380969d0faa0da428e851b16822d945ad8b09160a15249888b0a96b7088c0ab877f1852075c0d88b5b0a922d725b2c70116ea2d942a4931116f52d065c08b5f161a57945a0436982f22d54380969d23a62c045898b052cf60bdc1b451d3a61e088c0bc943916c92d566068b5516222d8c5bf8b86a3a34fdc9cd509b83ba2bc223cd09b08f1446e1748d52a13705c418097230595356e07380e51ab54226b5b92d49c130e2c6144d77871636da6aec213075934b628a946e985f0c9c82c4c1185d235725bfc2232eb524d68b6871f22e121ee8b58875a3aa1c848e84341a0360c5488d4301860207741a0472f88c22fd22a7c22b0a3a1f5cb83943116ad11e614b828f00c25baa1a0c297051e0104ae54301a5f20c045f981dd0f7e05c4a4592f9075221d439783011bd61a8c3078399057a4b1c2a783612e6a0d0484e8d2d059e0a2c83e43018e5e183c3df83af042605c41d482c325f2077443d8b7f182230bc1ac8bd70d46183c0b882610f8e5c3412884792e5614d449a83bb060130be3df92f9075e084c397860f16fe30440b883a90732522c7044c118f8e142496a89ab2112140a5bfc87b0e5e19dc351860f10ea05c43df83a9071a0e0c97c948b016a0774b2a854f06c20d046bb845d22d521ee39786770f7e05c41d48399071a4be4a4581dd182221ec1ab8d7d0a9f1cbc97c87bf02e2522c0ee87c704a211e4b95854e90f71cbc33b81dd28a24be43df817107520e641c6948b18221a8c30783af04420af484d8c69016a055cb6490231ae2474c167907a8e5f21d43df83af042608840b883a907320e341c192f9291602d40ee87c70e5e301c70c836116fe359c6da8c771c3606c40ab86e10eae074c61788351b1621ecb57834e96ff0d841748c451a9235ac0ab81b10efe074a397c8750f7e0ebc110817107520e641c68383291602d45bf894d06c21cba4a6c7d72e922e4c5f38c0f03621d5c4a695ceae930ba42308b8d178a20cc5e9472f8bf21474397975f18cd1cbe28e87d705d211848b7948311f21cbc62556e985d234fa5bfd69310eb4be40ee8b6b03ba02d43df817129164be41d48399075e0884bb0867716fe0e341c187c72eba5d2443a825108f25cac2a796e915f521d60ee80b50f7e05c4a4583a907060e341cc83af04424be4bb0867716fe5d74ba482610d0e0bcc43a892305860af41a0909d22f2170ca9c4b7f95f22dfc5888b8728a25b22bb0c7bf075e08840b883a907320e0c97c81dd2ec15d263eb836115ce5d245774b798a12493c5bc576196de5d841b091deaec35d845b5576382865c3abb0d75d1a662dc2baec51d15e11cbe49c86e10e5d5d460a180df2e1d0c06983970d019e0374180573f829e1262b98c5c9299d3dbe02d8f6eae57010404444798bca183c339867708f10d0629a85e50c1e19dcb95828d24b60104b1480890042007c1a0572b8cee08ecb98973f2e555cf622e8dc896931f4ca164827aec21f544138b03169a2d5c5a482230efe5c5ab2dc22302ae596ab9acc451a7a4c3c6b5572f86ce37c270ccd6905d23862b49cdef05d2355a944c7c50f7e4a22b19c1dd16dd5796370975ca9ff1a7cb914b7996ee2de4603851115e530465ca8c0917d23044a2896aaa113519c4d49088a8d32f6c1748bc2981b30345e882e915f11fde3fb807c980f2f3460382e915e9126e2a6849b09bd477e5788bf505d22f1a49ac93515e13c46a3394690a36373a6b1c5131ac5358628e85151ac1153e2a7829699db0e1c62a454f8a9e4b5429a81dd02e21a8cb1983831e220e6467691de9e2358cc1c1854f0c1e1a8c96a853503ba05c4146839923a63bfc8ef81131e9e0c8478851df96de2c1c5b58b7106c22e2a8e9c23b0f8e011c0b380230056007498383012dd53dd61d78f6984260d4277fcf692e7a45aa696cf4f0226) (q (ReplayFast.packedGroup 6 0x183430392969b03182430792969ae3184c6aec7e10d69356e2f486189a9b09e469b4d498c4e4a026a3c5e52a3935162e09616981f18dc6074b7b83e62dea2bdc7110af535061ad91da9a7b19c49c34d3b8e22529269cc0332bdd34de2e19614888b1c642224d338bea5a3a693c56d2819348e031969496272c4c8b74d1f84ca41ca5afc69f16bd344e283853499a309a48354c8f8fae15f2644c0392b5a0f225b1c9090e461c9c88b462bab6618ac050843516c531f600a801d011931ee5be84ab095a401263bc121059531d65618acd08f62ada624d087189131be05783790296073262dc017003e023262cc0632bd9314e2f2868498a324ec82284ad093e4172627d10f04d241c25fdc06117b12d965fd8c8e95df12a47de4a0b96ca2bbc5054c49a20609a48374c4381de04922f7c5ef04b130f68669177050e3d3a41ec62b107a0a8261dc7d9269a1a62613c50f19a1303e2f79630981b3ca4867827520d5302e6418c8d172e51b46484c09844e05649894c0785023cda5fdd6bd19112fa6115932c976f2edc5fa4be7814253e25f2c27d1e292f8e9c795b2972b2f8c5ca827f04ca3c725cacb951ea12f8e13e828104ce41fa5f0c5bd0b8617248dd4bd98bde096a5cac2691e2d2e465c88f0b1e1e12947894b91972212c42538f7097233d842548f5c970f1a3479b4b81a22612c47ff4b7da1e243ac2578ff696f7011ca9e4b7984fe3cd25bac89724620fea5b2ca0b095212c48744b63915a0fe25b0cdd11b7a116c6e74b5f8bca2d762e5861896b73d3c133907c96af37642878bf296ab2d5c13e8b5496af41ec1338f4c96ab099478c4b53998a330428e8b9c96a30b6cb794b4f8daa5cfa5a6c5c92d752d063148099277a02f2589c7d92ae92c4629b96df0a692c3e1ad8c26961745146e58dd30a1e3772584c1b32ba12c162de96ba9607519c7888bf295f75cc48754af78a0a4b52577d25f1ff925369a586969213433488787212225240e3ec9350824f10bc09348bf87fe1142443c4cf0a6d21f6683851d176121e629b848b0a6921de0a784de8efb1d5c0d896e30ef920ceb0792452735207e28490888f931744ae247ab9eaa042c7db47a38f9218dc15d9757015a087a1a1d5f904020daa180c6df0a2e50820d1c17103461efca4541a386860c040b881a30ea7197c3a8c3990595068e0d188ef06851cae04482908b2b0bdc107888f291d0cbe7d8810b1e99068e1a1867703ba05c43df85950346302457a8b9117f62f346ad82250ada0e8c1978441871a0ea2197cc0b17220e2c33487c717ca06c43ab832f17b24ffcb77432f8eae1f3c38082f71212222ca4741a38b2a37ac1b08c6502e20d0c19784591b0e1cac088859503460c0433b8deb0f9e08a433481570dc2545c220838d1bb2221c7db95c524cd11069e98170865f16541978c64813f0d8428a86ff02f6027a197c5951bd60d841a185950e56068c33b8d5b1bd61f3c11487bf02e219a43e3875102ae1b841c595170ea60ea41d7838d04260d3c17a921b065e21f443b88bf11121104a4783d52a9636aa3a9c3430b2a1cac0d18deb02e21d4c1c68fd28ea70d0c2ca872b03460c0433b8d5b1bd61f3c0b882290ea2055c370951707161efc3e287c7075a0844109875306fa1e8c6278d850f56121c2a394fd05891eae0b586f520791e8e1148157071630a43e786e12a2e4c3c43c88270a1236946d5819f1b5d1d4e33487c705ea4854197887d10ee22fc43f844123b60f542838d848ea31f3c11487bf02ae1b84a8b8df90ea236041d49267071a0bd4a048da28ea308a40ab838b185237ec3e786e12a2e37e43df87c7261e21e441385091bee368c0cf838d1ab9068e0b886771c3a31e46ff83610ada1d440ab836104521f143df87c71b1a05e42598db7071a0eb4108821306fa0bd490a95f9110a20b40d185090a2a140c70947519bfe15b463c87bf02ae1f1c12883a9075e0e341098db7069e12cc90d817b2c9a384a395c59503ba2daa2cac3430cee0c040b887a321362fe440f859508ba2faa2cac6770d0e2e3c3e9822d0f7e09843e286690f8e583c47a88b90dc2520441994950c82240c073942d087e0fbc2ca835907520ebc1c6821104262f8c5ea834f2436151a2cac3b50716583c47b890f25c21d4c3a887ab29021f4c39585d90b6e1654a97490397c20e34165481f8fa605c41a1867706020774a288b9510662fa41c693d28f47207c3d1851d04561efc1b083a9070634ca3d1c81f0a3a1f5c3d1822b0f7e05c41a186770f8a19a43e3973d265e240c47a8c6f111250bc1b083ef18a60ea41d78383071a08441098c5b069e0bd490d92130a8e31d2481c81f0a3a1f5c3d187bf06c2520c1c183a8903f1e8c1a1867703ba37cca288c6902ae0e2c3e9822b02e21efc3e396c91066583c08588f72cd24a6c1d483af0a12144c28c81d7071a084c6d68da9033e36ca3d1c1dd2c662dc4583854f86c2347a23cd21b2a950da602d824886871efc0b8948b03ba05c43df87c706860ea41d792f907060e341cc822104260d3c17a921b06d211e46068c070fae2534ba4811117262f9c4198c0e88f311e42a787a305d231f462c8c770dc21d5c28e94208f473114625877f86c21474699454fa87631ea23cc4790a9e055c3d18db52812386a2a7c2e906c2055c2a78d6b1a921b84ad5948e8a9f) (ReplayFast.packedGroup 6 0x159c6f048999b9a379c36f8de4911b005c014816890cf004cad748438bce1c442d9420d8d1a0832405c045274d1ed602584c7241d000e2b6856900051b762318ec8827b04f474245d38092483a231c039010e22b41e4420d8ada159ca1c8463118a22ba027c04f041a173c2e987b508b21ac434686dc8f6b174c2e784591d0a1ac434a86dd8ad2159c6f4854b1bc508360278e9d0b9e0f3c10684658ad2159c2aa855b1bc10836196816b1cc9013e0278465041a105c753420d8b9608347584465809e15b42b38eb308ca1b74461946708c51b7691894390bc710647534465809e3a747218465065a396a232c59b28da00dc2b6856708ca232c40b9505065239dc18b8e9f1d12050caa943f78dca486214fc1f12ec5083673e813d8ada15a42b3869508c6230c4649231122e0fd42c79526814715a42b58dd68007229c45188b1112e0fdc00183c8809f013c2fc85d7014606d434a842f1c7d028e2da803f07924d4444b81112462021c20b8e7e810f15b42b4940c809f3a742cd804f010e172c75d88972462028c71b9439007e45147168e310a8a4b0c1968e2081472264462856d0ace231c2328463021a044c2da80a300e6533a051c32d112e16d4019889d11d22434450880b0bc63914191807d04ce0c5c433820d0f6a0b54446856b114615b41ed8329246250e42da933f245e0ecc3d7820504160dac36e813d001e028c314829e8dbb1ed43d9893d10861b722f1c5b50bc6391603b94ce8bc724e42b588a30ada0f6c019880b0f6a1ecc191807d04ce178c36e46e783e6500a36ed231287216d499f83b30b363afc36e88410c861b9c24e8edd29ae392c9768e448dcf1ecc3d4856b0ace1b9a36ec5930dba254275dc5b5122638dc01f92b0918f4d440898e84810f38d42da8033267e3b7c2cd856b0ace231c9618e6509620f2c043889d096e23a4a178ee4918f15b42b485451d96244c44b923128720fdc774809b085e393a027c04f1d39021e2b48dcc809f021c2cd85b50ada15ac463804f00c651441e28897114648c446683db2872520c75d8eb7294a4962961c4c3258551464638063009e021c2cd856d0ad61294ad98897114648c492c83db28723b74a288eba918f231ca1a92589dbb12742558edd2a8e3b22a52c4c32a8d496604381b50d263afe1968e56810f231c2da803f267e56cc44b88a12462213c45194a50b963b8475f8087065a399a043c59f0b3a15b42b48043028a00b404983f71d9a02ac728925904c2021a75fc56d0ad6013c03183db1d7d5296ad98897114615b42b5832d1cca5294027806307b63af2a52c5b5007e4cfc76f95b3112e48c42cf859d0b3615b42b4804309860514961802d0a8a024c1fb8ecaa67f129499f48c781fe16d42b68567007e231c1e4533f87964cfca41c5690ad61af423f546d822239f2a34c0ab0059519e3498e7ca28b15a42b584a50d7a45141e65451865a397425e94cca28b4cfc23f4e9d9d3a45141908e68a87702940558858a87315b42b4862707e950be0cb8520a85b01ec40588caa83f15b42b594eea7234e44729540d81360fda9ffd33f277b15a42b58133090145168a28eb5277a3bac9fbc5cf27a7012c26c920ea77b451475a93bd1da24f4c461856d0ace118c34a8e86a7a715b42b4923107ea0fdc313809b1dda10b472953bda28a104475a5391a4a63a1a9c7c8a329854e1e2b685671b854e0602a83daa6a315b42b395b3118f231c23251459d0e17242b685672b6606d444c88c508ca0baca6741b58ada159c8a2409da45e027415181b50fd94d363ef83a8a697189c1fd53458b925522997c02f00f54c763ec857ea6271ba437695dca6231c3c3e543458dfa1f1c1a2824305c54b4e3299380989f01b462752c78c1a181c2d952978e1a1d128f4d1e904bd49a619683172015313e2fa83e88f4b1e94627525f9a1a1b8468552498e2a1412922c377288948562d085990c35484e2398586a3ef1b3c1834abb983201dc5c74ab995722aec3718ae495731b943708ab8a3b7006c079825d24751b4603b8ce48d9b1b4436687caa3a71c443e586d10a0d0bbe929827b109621c41775145ab66231c2315123a5ca17a4b82806d247543a6b6082eea13717ac12e50898f9e1d5c9cd91f70ef5231e463889aa10f11cc35a507f8d8e1b143e5507b8eaa1dda839c7e10fdd41be3e986e50eae507c2bc4ffd81d24d12122c671048a1b027e9c5cb0c293ef638587090b653ec633686c09ee31f8498e87090dd21d127a8c66b08be1a6278cc23725a53c56aab92492a9d3c463ec8f108e531f542308f1111f223ec49c89250e521ec434d4f11845a11842c04f0fa4d2448a27dc4fb00d60faa040c70d0a0901fe040800100fd387602494d29a3f165c2cd87332722126400e83e899a3334413f8d1e9c330f94b998df98be21f2a6eed5fb0c29372e6d3861c9b771faca454db3ade236ca6dcd6c30dc61b846ea4db7a7e60b8c34197329b6b529c016931b00c20b8a6d9cccd0dca33726d8c26304ee41fa6d7c017003e022a6d6c5a30ded36ae2e8953b0ccd36a66c7844e9b4f0a342f5861498f7168c30a4b818bd218525becc7b17022df250bca17143200b26d2c5a32e09368e2cb85a10ccd3646045805d00c61152668ccd1219d363e1f5806710b136363e287bb0d5d362e8cb90d69b131f143dd86b29b0f))))) (q (q (q (ReplayFast.packedGroup 6 0x9c4a7855478982551aacfc443189d55d63068fbcaad7168c2cd8614aabb0974919806505c1554e0219572aa93110c1f455478d92151424c5009862e0ca41969008a25b551c18a83272259551e81e8313203154f612582e2aa7706c41c481d888f311e493354f9802601049ba47fd85021ff2915c5c304c60b3c349922aa4530b3c91454ef8a8a52c2a6bc39907594ee62b993b8a933168c2cd861aa8db4e6c0d88833111e116441c8129016a573aa34c6cf0619519e3f3866108e61aca383c7fb0e0d075611881d4a8a348d40b653d1851653fc17148d7874205e441244b58afa12d446b88f68a8715fc9e88542a85f19dc23586b4a81b0e3495e540b8fd20ea2a02c39926994fb63f49650a70f17bc91986b4a70b165c2d186f8929b11844a692b4a6c30e1c1a153558fca47e29a8c2b3015a5bb299fc26504ce3ca25f2cbe520d54c4e387874aa5870ba4336926b8fb23c442309574a4d316842d4830b176949665a7954aa3cb182c30885b29fbf3f7c10f40bba7da02ea8a0c5a70b3e1852701d269226e0c548254c058b8216ec2e291e497fb567c05f450d97fa143428d8c0497fb380c28a8bfca02316842cc86149dd3509c69984449dbf1f9c33c87ca9dbb184cab141f98e1e0d3a0ddc1bb03f13b2e98386ae9d3f110cb1d4e9d821602f273bc5c32a6a34da722cd37006e38deb21884c9c27008c00981669c231cfc9aa4e0d8fd21872702c4e3123d37ee21a84e31b7d361614595b498e71f4cab54bff97fe4064252901097ff12c4253914086870d6417b87570f9e1b841a1967490ff1fa4357434390fe22241a148dd844e508245fc213075d226638684fe8f6723b446e44878dde1bac2d9444da60e1ad2051c5e907c9013e027856d0ad237042a580a28393154c6fd41c583920712224c04128d1101639f853683ab0e5c9da41b5a8161dea051d387009f013c22c84050ba21734358848707fe1ecc202844d08b2028c2b38de9009e17442ea84870db21ebc10281ff0f521e3c22481b51bda15542188ee70eee3acc63280b5129612b441c81d4880b028c2438405009e1e3c2a686f88f67028c027873d0f1e47fa2b2c235074d121e2b485671bc211363f580a2880b028c3f588af009e1b2405187bf0f7611641ff8404889731940ab8bf2880b113c2258858827b39dc22a40a3880a04f40518567089315346e74405915e04f62ab80a30ad2152c6e640a38146156409e40a3809e1274051871b0de904f6051871b093a013c37a85690ace15ac09e85531c19082e0e5876f06f9028e051813d0ad6159c5ff856b0146159c09e804f1c22082c63985690aaa3832105c56b0ace05640e7849d0db21ebc10281ff0f5205ac10584051c25082e2b58567157e2b042b48e0d0aca1d8c98993111b0a0d5c72c40a38a96028a0e0c5e929d9028e051813d8ad2116409e82150382082c45792390a523792105c1c10ad2159c6f0813d042a116491c85090e36070410541b5809e17342ea868d036a3ac20e0c1c107fe154c2a58565009e41fc24e844916061bc429b85d50ba2173475781b51dcd11260e08553009e1ebc10281ff0f52159c386926b0a961b642aa87b2838304f410e804f0db21ebc10281ff0f52159c3e3844d0a0a07042948bf30aaa154c6328ded080b0e2c24341c18f8e04f410e844d0a0e14142a58fca827b101422c8ebb080a1f1409e8899117e13bc2248e0b0382013c36c87af040a07fc3d485670aa61ece6f68bf318ca1ecc6cd48bf88b222fa464c59f0b621bc244cc54b08091ece1c48487a80a4d82105c5690415101609e85090ad223242028de504172fc41b0820a841b1734378420b8ad2379402786d90f6607fc10587a90419101624e813d119214da106d6d702b2156c631413d827a15a42b38de108b2161a09ec4591d7608341ff813c841b013c22c84870d921f1c382867b0cfe10142d9413d809e17542e6813d036a3a9c1068eb0836b2264a1c8ecb0d1a06d244cd231112e56ca09ec04f0b9a1744766813d1dd1121e3e38e9f0a06112476e44058ace152c544404f9c0a152c02741c5838a00b2027c56d0ace370c7028899009e3a742b2856708b238dc1e08e45090e123c5448dcf2bba101427c83e31c621f2c2a98ded0dbe1f946f54405abba113c22a8405043a49242d94ebf8f7e19dc3a396449c8b15ac2b38dd89c6f15ac2b38ebf1c0a3a747228e370dca380276ec219043a576c2a34ebf9c0a226422c8e9f1d7e1f1c3e284492932140a75fc4591c0a3afc10e8eba9d7f116444c8e9f1c0a140c3e1844b1d770ffc42c444b8436112c2a34e9f8a0213fc10e87c708a937d62ab8df49c0b22bc2ab88af0ab23a742b48dcd0ad21b946f34899913215a42b38e051bc13a1622784510f8e39de10e85069c0b226470285670aa637b2722c56b0ace154c7094e059c0a1b9474e4e178bd2141a705c1cb270938167228e171c0a22642b38e0b0a4e39da705c5531c1539de70b88990a9a14da70bc899115d381644c8e9d0ad2159c7228e771c0a149c3708e169cef153444c85671b9d39162b585671132376271bc56b0ace15a42a68e0c9133152c0518e9d0a4a14a42ac85690a962262718c7670ed616ca6ebc67710b124366d18fd2919703c422a48c98ad2159c2948de0918f171499f48c5909e34da461d6450c2a17a422a48af8ad2) (ReplayFast.packedGroup 6 0x25f411483bd078210ecaa5923d0736277c4e2836102f6145403b81a7105623e464792f913c910ee1cd89cc83af25f4bb785af0b3a075c2ca871b0de628d421d923d142110ee97a8a110da21b841de83bf1c723d9c7b183b1143a288421d8435013d16562ca8995a47a2734bbb8a5a8b2b075c4be92f50b2a1b4603b89f28b2b27cc1ae85af00562724518935503ea0e3c783830b06870c5479d41d78b5e00ac9cf830b12fa075cbb2923d077a0f04aa582290686274453c8a6913f229d46dd86e102f61bfc03b835d1eda29ba1a1c5af0b3a00ac9cf830b03ae5d94379923d25ea0d0c4f58ae5132a0e5c1c38f59062e3cf21a1c5af0b3a00ac9cf830b12fa075cbb286f3003248f497a83bd0782552c1a189ef0b2a2b1c5078231072e07cc0f1816d0a2a01dca8a8f4286870d841c387570f9e1b84970894912720d0c69689de86870e5c7dc81f32259075eb5789cc82ff25f4bb785af005600641de83c1039e0894b818a19273e05fc1a1830b02ce16543688a4b148e15b4073838702ae0e7c0d8875703ae20c441c87ff129605cc0bd92e1149e296c38685068da316bc015830b044a5dbc2ce83bd0782552c91e976525ea1bcc3688077132a280c4fc8a0506c214542b680e7073e06c40ab8a2e8da300640e7802b02ce16bc1858ce48b2b16bc2ce8a5f247a5d9497a8a0f0de61b42259c0b52a750d0e0bf8a19273e25f4bb7802b0b5e0cc418681cf06862abc2598a78868708941a18a650ada039c1c583570b2a06cc535854b0a9a29bca218a668b2b05e41d0937b28810d0e112975a82ff25f4bb7817f01ce26b20bfca19273e25f40bf89a3247a4bd44d381b113820e243ab8225039e16bc015859d00320c2c0b39765137a1bcc3e786e119ca06d408595ae82ff5dbc1a1939f02fe06c44d343438ada26b20bfd39f074208944e089a7071216542d7859d0b5616941de83c102e605fc4d885070e1a0d0c4de5789805600840138019142d5e1e4da8e0b134d5e0e1df83c114c2382c5435703a80a5e0c2ac897d2ede1f7c2d7859d0b5616941df83c1075e0ea410883830f16151c50e8a2d144a28a4b81845f0fb206ccbc2c15718b15e0e01385ab2c22502c10a839105724d22bc0c3bd078205e40bd977f94aa552c560577d87324af256fc9772a96261a569cad315ae1f6456f4ad38faa1f5c569577ba6c2268abbcc5272ee15dde1189290aeeb291c4d38a75261e29e2b41c35b2d055dce4e6954b13bd47461c491d0a78708549a444b38ada0bdc4f7802b003227040b3817902ae0d5c2598ff0a6d7084494848f3a6d64f0c47957718e1a1c12b72c1610dca5b92294c70d0a521c12a50c38929415dbe34183bd077e03ec22b576d8cee113a9c5d3cf27164ecabb3c3bd077e03940739766aed70ef41e0817902f65da290fc0fb243d47c68f891f8aed32934aa58ab0aecf2a7490f8a3eaecb1c3c1a7821325215d8e2cb85a30c0e3b2abb0c85528315d7e2358c4eaebb45c418d918caeb3521c04757498d2620ca0f3c0150026079c0e6573f846a15d23c9d4192bda0b8a3c3c7930f0e1f2ab88c5d12d9d53e62368c4e87ab53e4627808f00c65bfc1ea846d255153e61ea8063283257b417180ef011d0f561ea808ea63f0b9c59f50858d9a1262669c393263d327664e8cd288e3330c1748c9887ab5cfc34e973f2e92018c046804528ca5bfc23894871a660f541f485a127da53e43208db12e22577cbac951b07060e5c84257598aee2d4c11a838d075a1f345ce822b0b0223d445c8c991a7a32eaa7cc2cb071a53e2b9fd73f190d5d5e11a8128ae934be4660973f9a6611c46d8573d8f7a5942b9ad6ab18cd5ca60e39758ae473064b558cb0982f305c611936118295c46661970788b632ea94ad1a923aa12c482b4c59844e4a52238d4870c3a17a4b1d8c590c3611c43f49200a66f089c99b5085998632646638cb1210a3062b79c63b06ee0aeab78c06328d55bbe3f0965098b319dc62c4c9d963e0ba464e56ed8c5a18bc3e556e98a3a05e41ad9472a10b1d5c11391d1266e0b3c34a973121092e665cc82e915d131ce372851918e55b8e2e896df8d921be2809d063062e404ab6bc6630caa16cab67d2d90b6618cc1704b9398e205845c956cb8f761b5ab61c5450ac547463e991d0ac732ce4b1c8d2aaa1f1664a8756c1829e493ab5ec2150f7e0b82b3ec70d2cf91bb63e387bf0e951ba637486ed0b655abe1cb92dcaa0721242c79502ad2b0e34acb567fad2a1a54b3f5695a3561a4c8dd568f88c25aaa989c7e5262559e6b3c8bbcad13100442c4d3f86ae34fa8cbc7bf26b946268cb9188993f327c1748b22a3c7478c83084ab20cd478e25684b123c54ebea9393af24a559d63868502acd31f84226565589b656c2b26c2bf28a956ae2d495aaac8700f41e45633a0fa0b3c84e56318b76176c9f24db184f636c2b0ec7bd177157e633c81a297fb16ec0888bfcabdf1ef43e386b4abcb197c16343ed9a6621549a3926707d9578690d9266abb7441c88084ab21cd48b607782e291c34984ad944eb845a48b221fc6ff0a2a05ec22f866b01ce10fc47084eaaba305c435755cf990e2cb403b8bb0ab971c64b6555afa1820c5480255ad8a8a2d3aa92d52525ad56ae15492daaac3176cab054f1833a544223ec05329e10ee602a83b911461fb423e94c2a9e3)) (q (ReplayFast.packedGroup 6 0x27ae4d088dd145227ac53a822b0abe1f3c2878e692ad259ea53aca290abe155c4f249eb8abe27aa514c5af0b3a1bcc00c802b039e059c4d088dd0a1e0e2c5c58157205a4be43708ad691bb143c1df83c111ba26f497c96af15ae27ac3e9822b0716055c2be88f725362c2454f8a7491bb143c370836125f226e4b57899b071623743ab8a158eaa3b724e4c5af0b3a16ac2d283bd07821bfc38089b12a96268a4d0ca150b5e167428785ab0b4a157c4d09701139251ec1118157145230a42a48a24942b009c2d5815b056e0e0c1c5838713922854a2f87bb23f53d6611688629eaf03bca9e4f43877a0f0437f87012efd3cf61218ffc957b15ac2b48abc87af0ef41df83d695a7039c0728ad29dbb0efc1e09786953f0e2498b4a4b877a0f04525954b153d2b7e1de83c115bd26563eb850f077a0f043968f570e022652734c3bd07821bfc38097729c7319c4aa14e03957a552c5284d2d8a1e2374a10822b133533463ef94d698a3113c4d64bff877a0efc22c845b2e9629f2572d7312189290e1d1815b14852b3e16582c9071a0aea287c50f159e2a2a569caa52ede290a567cacf15a5143e56985571356143c5414ad3950a1424bb88ad313562a2c28e8a9495a7155c54185092ee226ac28d8a94959f144c4d54ac395864f2c4c34aa98cda2aa2555c70f0e8d29d653a8e0b159d29be0ab89d494c305b44f94a5b84ee09948384a2f8e1e0d3250fc15b147d12162b585690909285e2d7859d093a1be44f9489b8fca4aca3f6c7ed113615842d7859d142e157c37c4a178abe00ac00c816d13e60e5c50f489b8b5e00ac2ce8019113605bc50b86f9145d285e3f6889b0f3a0064015816f0b5e27cc50f89db135e0e540ab830b202528468ac83112265226e1dd889b1422136c823832122b128461e083bb00560064508489b91365cc2508c16709bd226e13083b10042006404647ed87761fb48c195b3113649745088a1714b6136c81b832122a1296e1e0918f077e461c1dd91830b5e00ac2ce801902de1be481b8773094e48dc50f86652325285e2d7859d0abe158437c4a11805600648ca832d142240dc2af816c942300ac00c832d02ce40da3f6c7ed005600640b383270636409a0bec17d08c24a323f6c329064e16bc015859d0032157c2b086f902da418a37bc0310b8654d412043b187620f041dd8a170b5e00ac2ce80190fda15742b08a830dee05bc49d47ed87622a5450b85af0b3a0eec54d86f30dc246e21d8c3bb142e45641dd8a170056006452d918307623efc93983bb142e0c8482343b18776285c7af8031077a466c02a83c123620efc8d08a110b5e00ac1d880190216026c05e880f0fda04ec0999133208e0c2c1c795a8942f00ac01080270032298450b4a6ba7da2a42530ca1114d60e341cb839914c2275454d8a6f12fa299cb984a6f81b204b422c84752d562a2a535c15b14762844535897d27962a44173973094d728440ad8a3b05d2502c5484a698fa64d6a533c2e514cb056c51d4a5b870628c63f283a8945f27cc5414a2d8e1e3b72510d38f112d284679983bd14220f04866828d06423ffc510954b150a28b41919112945b0f0488485af00560c4485d830b06ca5e0c23d84db1505288601085a502b6097a50ec79d0df128464ff827d2199281693083ca94074a9c03e49f98f861eec3a343698bc20da24f9c3bb078241148dc89a7a0c6129c8ee499594be552c563483d9b623342414c3a1074628da382c50918a1143623583bd077e5db21ebc46d2e9505fe1de83bf0cee11bc227415b93e605fc4ca823502b60e9a1d6c38928d9056e11a9291152a16bc2ce86f3070600640158167075a4e7c1de83c10e0a0f5c4ed899b13a2056c21ed54b25f214c21ebcab90b5e1674379939f077a0f041eb8a7914ce269c3e781610a360d8411195172eea552c53443d78b5e00ac9cf830b07ae10f4bbd89c0887b06c4111815720320bdc5268a5f0eae1f3cb7243d783620e7c2d7802b273e0c2cbb782cd077a0efc1e0954b201a0f5c1b0822302ae41547348829155e2b1c286843d145d20a60ab822306c206c43ab87cf2dca545c55843d78776380c1de900d0b5e16742d583b10b4a0efc1e089c1135a2fb44d8816117fe0f5c844905d20aa1b0c2e4883c8e0b0e0c2d7859d0de600640158167075a4e7c8c885090e0a266c4e089a70eae1b8446e855713711c162d7859d0de600640158167232214241c183ad273e00841b0870522e601bc046923d13a2055cbba81a5036220a494d944093a327444f7936113991c1606c83ad846a27e4948923d03ba4d741d680ef2ede0e9c1ba802b046a0084b0892f9075e2b4c51687bd0f82087c0c587050a1228144ea8a0306b22922502ca5b155627ac56b89bd08b6237a4fcc0ef03ba0b8c11a80192ae627e48b94a0394922a5454d930f135527e6212812a875b08d401385ab073a0ae48cb83ac93e705fc4efc7df2ca1271629795550a0d26560bf80ef132a0e5c06a93e925bd265611780270b5607749ae82b9071e0e9a0d3c1dd26b905fe0bf81a713aa5abc11885af066200ac184839b252228d45189361142a1b461c791f08b2b4024896443b842a58420ebc22900ee57220d3c17f034e266cb5789a0834f25f40eb81a7132a4bd400c802b0736059c4e2807706ba3c1c193832d1e8e1e747aa41a783ae) (q (ReplayFast.packedGroup 6 0x16bc2ce86f902de009c2d583bb077e0adc21c8a0f290e184c0708667148a14ba21cc49d07760ef41df83c10dca412c82a905d209e3fbc2b185830c5626e21ebc3570b5e00ac18481fd093a167437c801902d2297c4e686e502b20c4480c430181c65d9a0fec391269905fe0198a0282df05fc0b795df143105fe0fe817f0a1e008400c8537127907f62ac816f953605bc54583d7152a1b7c21c85af0b3a05fc378830107ae00ac1dd80190782160c8d791cf094e05b482c416f8a1e2a5418083d7087a07f447c89390eee05bc2d7802b077e0f0427683090a1a291c7058a51292a1b444e6450d8e020d649f144ed8aee0ef41e0954b07ae16bc2ce817f0de2143c01580190a62298221ec77706022a5428781fd11f224e44ca8361138110e628787ec886f0e8c50f43d782fe2a0a180c17f150611642d7859d02fe1bc40b78a95087213b418083d7086e143421a843c8a1b129c0bf802b00320ef40b4904e886f2a5454d87cf077a0f5c2d7859d02fe1bc41e091c5087210d4771830108b205bc1df87032f0629f44ea8a85089e1bfc334934e87af15e454a430182fe2ae42ad843908b216bc2ce817f0de22a5428783bd077e0f041eb91dd238a10d429884e11d0a0c021ebc5550ab613b421c85af0b3a05fc3788a95094e10dc3d9847b07ad10de2ad845907760ef41df84351d82413c0f981f50862190421b8ac908ba116c4c593cb159910de21b853b08f62a6c02783bd07821f3c83d8943108a1c047a1845d08b62b7c9e58ac32a962962276c4ed0aaa05fc55c85af0b3a05fc37883bb078246cc27683bf08b20ef48ce87b308f62a542ad83d787ae1434180caaf14962a9418089ac87af05fc53e8459077a0efc1e083d71d0a261c3bd8ac08f6711640bf83bd077e0f04550855b07ae14347428ac913161dee2308c7489db16bc2ce817f0de22a541dd83c109da15e48d944ed877616bc2ce817f0de213b41df8459077a46740b78a95087b10f4381c3bd077e0f042708e8514962abc4ec9485135913b621c84590b5e16740bf86f102de2a540158019077a0efc1e086df095229e47058ad108f62b1c7428aaf02d226d221cc5af0b3a05fc37883bb077e10e455c91a4887313b42aa84ed0ab616bc2ce817f0de20efc3bb84ed0782472c253905503e60ef48e08ecf0a1e473422c83bb086219040278459152a05fc1de83bf078214c4aa58e850ef61f3c3818f43159210e45524703952a1f3c3d989a314a208ac83d932b0e051ece54a87cf009e05bc3808301135a3b7421cc439187241ea180c70106011dee2878adb1382297c3eb822b161d1dde0bf8ab889db2a5427685798dbe2a6a276c5af0b3a05fc378802b00320efc1e091cb094e05a482a443d950a11ecbc141fd8fae15e20b7c1fd0ab62a540bf88dd13b616bc2ce899b0de20d94287802b00320ef41e0816f13e610f44e841fd92a61d5c46e8a9502fe07f44f289db0dbe0e1c696430186b655920fec17f150615540fe89af152a254c3e78757073e143c1de83c10dbe13b42b3815b06021bf438089bb0a0e28dc0db8173139208aca11857d070623d43ff80e50aca25f2180c15b0aaa1ddc1808a410ce219b4550850d15991dde2b386df0f9e1d5c1cf850f07760ef41df83c1120a2114ac888fd128615e43bd877708b20e0c320868d1d0a47e421887e901ae037cb1c430182b61b7c3e787570a1e0ef41df83c10cd20c043d98e8508ae116410e85790a0e23dc3de890f0ef60e0c8fc47b3937a2aa451e4301836e08c43ab850d06020e0c9da43018fd21b7c3e7850f06021dec116894b11fa224c2bc9369086e59444c044ed92a62a544d7936114a907f64d78a950a1e07f42768ac11e862b2452a8a150f6624ca276c953152a26bc0fe894726c2293a0fecabd152a254c3e78757073e05fc28789eb156a2acc55881b7147e2a740fe89050ce2287a0fec8fd11c6224c2be857926d207f421a84ec947f143cbb783d70a1a28fc4c18ab71e2219b498649af877a0f04aa5817f0a1e14b43f64947957a254c54a8387128e1bfc36f87cf0eae0c043bd822d1286262c0ad94ad07ae29043388aa092a7266c54d48dd93362a6c0bf88dd12a626ba522c5830861254e46e89eb152a1f3c3ab81b1073e05fc111976b02b628fc4a48a9d12a60f5c072898292a7143c1de83bf0782254c55a84690a963a142278abd0cd24a7a4a4c56d1c7123761dd8389152a1b7c2d7859d02fe266c37883c10056073c00c8169221a1f3c3ab877b129620e44a4893903620d94287839d288223744e4872c8fe31fc403e499b8ab2266a4f5ca9502fe0ef41e089ea94531f1c283499b951605fc541856113aa2a5428782271452266a521c227260228a647b929b2e2d285623d963493d71bfc3809768937b19ac3388a4493770ef41e086ff0e02380a4dac435136926e682c84a5208526d61dd83bd209e129481f49b18456597a4d0c97d08ba118453e850d1521266e3eb9300931f2794521898f03662b4c3ff493d81120ec20bfc55d02fd1496111822912dd05fe54d8a650746143c4d087ed0b5e16742d585a511ba27ac4de89c90f9e59ec49b893d137214944d8856b02fe2114a568a1482ff19b433889bb02fe26b249ec50f139259ec49e88fd126e1f3c1d183bd077e159c1b3899b0aa226d43aa88450af219a4338845918a1) (ReplayFast.packedGroup 6 0x87c3e581730dfa083c4a4888f0f9e276456e931114ad2ace11286a101ca045c40d929b2a751fd63fa88b129d528ae1b6838d14552ac636f8aa914552abe1908f7895530e641b646df8ab2156c2cf85b10dbe1be4379852b24252a9614889f08dbf08fc36f84732bc52a862e88c7e953b173437c4a9b8b96199a54ac06b2bd52a46058863d056d2a2e07c802c950f34cc2298c4e877b018c1de45438366089c2a14a8588c208b498a4a8384f616f401880550226594ca984a7d821600c471b8d4c94f3169c2cf861a91ab23544904a75ac9e1aba537c479189e1112535c755108a23d49364a698b6624b430a416d80960514263816c94cf17ac11d85cd0e76491c83f8a658c7616ca2f6c5ed1bf1123624686cb02a1006600c966894c30064b674a5f80325c42374c0190dd1297600c96d694b30064bb14a558032506a528c0192ae9293e00c95aa949b00648f244878032121a224c0190891292e00c8e30908700644214a4980323b2a0e2c019038906ee00c81ba889b00642264a47803236d2522c0191b01290600c8d86947f00647b84a3d80323ef251dc019271128e600c92c6946f00649694a3580324f32512c0192d41287e00c95dc943300649844a178032500250ac0192921283e00c949c9407006494349ff80324b624f9c01927c127be00c930693d7006496d49e580324ab24f0c0192405276e00c92048df7006437d402d803200b22d9c0190b6527661c3942a93ab1464b2e49d1ac1a02ca4e6c019248e18ec24349c985b60b240b849c18726059a39bc737086126f63e286b4917f089c45f49bb844e29a20d4c51b035120d61ad88348b3b09842ce43c780720f1a4dcc263267d15ce2b9907e936b00fc9a2424585ca09124d7c5cd1a8d26b603795e8905302a441447ed8b621fb23bbc4890eed26ae01f9256934f149cb3e49a38fd21fba4d0c56f1dbd266eb0586a08a6302a42984995809e39824c7c04f1d01262e0278eaa930f013c7174983809e3b5a4c0c04f1cd925f60278e8a92ef013c74a496f809e39e24b5c04f1c91254e0278ed8928f013c762493d809e3b4a49dc04f1db524ce0278eb891c7013c76a48dd80320b34350931a8ef31f3c3bc477d87121df2413c385104d22fe3e993de91270d84a18431986b20c620d4c361035120d628e947890535d1cb8547ed8e265cb23d9c359261d1dee1c58b8a8eef168cb8c474384465b2239bc555080d1cae07888588b3b007c11d80170b391b7e014801702cd0db69a686de853b0dac14e836c8e0b013c7504703847e08ec51746df8b6208fc2cf91eb14621bca368cac52b96297219dc97b0da227ea14ec29d06751b4603b89a88d53266428e89e88d4328e4334c23b047a529c16e862b8f7e16be10a83ae8b5716c42cf85ad0b4e33f22d2c157072b01dc0d2437b847e08f41ca837a8af30e6411e95e483970d341a587bd117d056e0e5815a8aa3006407881890e320d3c2ba9753014e04a2294c017003e0222287c527010111ee39b873d0f9510e635086a920fd10de2ed85bd04d218121ebc7c70f7e1d0a1e0c70b0bed0efe822893b0e0a269a1dec045011505be00c87690eda4b1a0adc23f047a1dbc1c0402b83121c64b519426804f06540cc8f328043006437586ef2939006628787ed0042006421b80270a1e2a142a58a8b02b614bc4d5855102f629bc5f440198042143c3f6802702de00ac00c83c1077a14ac5428a87150605b44d5815d08f640921deca8b0042143c21b802702de2a140ad89ab02f608ac99681572eee27520adcbff13410086010850f086e009c0b783bd077e0f04aa585292ef23a145248a8314fa2a2c4d581790fb2116c0ad40218a1e1fb42c180211515056e0ae89b08043008403784370fb2116428783d712fa056c788822d147623d4946866d05d24b0c07292a113fe17e49e482d480435e241eb8459086e009c0b780210032056c3f2948b087215e451d808905d23ca22cec08b172915e621b87d90a1e25ac4bb88df12dd14ee11795148a1b184c14744379522056c28680210b4a097c0b784370c260064a43872a886f008400c808d0a1a27fc29d85790042169412e859d086d15e62bc897c8a77006401080ff011627fc29d802714ce3ca229dca6b0a7515e6b77816e8a7725f44ff8077135514c615e9244887305bc3f283a9071a10e2286c16f0fca056c28693190a4b22fc180450d8a1a05bc3098a908a1b0a5c0b780210032521c04444ed88ae11da013c0271355110623a9724887b4cfc5f244378c322e52013c437004e10e60b785af00560c2cbb2443786ae29221ddc22f2661009e0b787e5004e0ea2180c70f06a1009e0b787e523f6009c0fe83c1077e382c1c1830113b6521c29289e113de1d54287855713ca0c8ca10430187820efc70583bd02b607f40b787e523f6009c1c683bb2a962af41c183d7144a0c0451a43b18ffe20c40e9430182ae088c28781b3288220d4418929b105623dc93683012f02155cbb5430182de143c0d0898f00de0ec4295843713060c043ff43d7a90e05ba1ddc38307760d5c111882902de29345288a372ef215a40d98a4f288205ec41894870ffe03944bb43bb86ae2732013c49d03fa05bc3f2815b07820efc70585af0b3a0ef437c83d72a961c3c3a2815d06ba009c0b780e18fca1102013c50f0056127400c8169142e)))) (q (q (ReplayFast.packedGroup 6 0x1364ad846a9914638122a0c5d10a8119c624f94aa8c3f157cad445df86de0e72288caf515e6144457c45dd84f252aa2d8c011281d16ae26795fe842f1f0410b83ae8b3b09e437b45798086059a2b7c5eb0c311506319879b057e199a294c5131bbd14560bd89b08a1b1c2c38487c7146e528a273c51726010fce32886590b650cee19d8bc90a3a357a19dc5170a322f4213ac5e50b9e5ccc1f4857b2b7508e6147808e804b08e46d7833b047200941b6823f0052005c672827502ce0e5c4cd43f19f6e0ee618b8fa286cb0cb48034353901e536a19ec70d0e8d0a760d99440852342e418b910684eb08fc0af4057a1a60c5c85940258d4209d4012805705d20b9411c8a0880af1a844c882e7047225c2012c97b04ea015c1b686a1045a0b94012823913361c0c1cb838d0af227d44ce89c313ee5d6c5064025804a19dc1b685b10b3e08ec96086f30f221abc53c85290519015e01280570d4226341728239140d015e237805684eb08e44fd801f0476005c045843c8473007c11d801701120a320adc22d022d027e3ec869a80af0db42d887e7247e155c55040258d420b3400f802501fa015c4bd815b013d057ea1b8f2682b7007c2d383e90ade16c411f859f004a16b400b8a7b0472155c2ac854b28a229fc37c8a97080e40343728435047e415418a913a813f29ec22e8a8880af1a8404f805702b6057c148822d01ca0ba43ec85670cda230445c886d1046249c95d82d50232045ca1e869b00a600bc31485b704ea192c48d8921245e4844404881525ae511c03e94db0362235a148c09f02b6057c14e8057045a1a84174866d26b257641488c3b0d420cf41f883f3076e039417492b5150a5134aea88f5005e01542db85d911d6192c74b891b0eb202741dc8540867b0fcc11680e505d21f6433692bb271621ac95088fd1042249c9af8119287a1a6c01785b72a590a460af809f02b60a749ac80570d420ba43ec866d052221ac49792bb287a1a6c2db953f242e53aa14ec36d155a0e6450d4291845a1f6419e415f82b60db44cb839912e5056e02b829102b625b44b9815f2d5625e2148c057045a027c350829105d219b461d429185221904350944d016a03941748a8500de19b4abb85f9045a1f64b07928d04765c9c55242918d420ba433687d906a60d949b186a105d20394336822d06ca21ac16a92bb0c8619143ec8567047617e427388c11046046408b806f04ea014c14e829112bd139e35082e901ca19b41b2886b05aa4aec32186450fb2159c9ac95d9076e016c273829d2899139e350837b85d20394542429d911e0db41c186a1074600bc13a952529b61d5c4078905013a0a721b2c22d11fa4e8a1a9c36d13ae0e5c50d433d91fa15fa02bc057067a0db44f18397144d0cf602b89d306da0e5c11c809f003e005c04486870b3e169c19e86190b3a27c219ec59f0476169c148829ba52218520adc36d072e25ca02bc09f00ae056c4bf898d12f215b414d89970fa21a843368239067a24dc1a9897526c24a444c94353847e08ecae58703130a25a44c985150dfe0d84b3d433d847e08ec44494ad291e0bdc4ba95cb0e06261437f899285372aa44b9415b8b560db41cc809f00ae29ec0ad92f915b1056e2b682250d420ba433683a3047e08ec3e8815b03621d5c97c8ab3016a5c9c32088651ea2187c49786fd29ee05cc19e835314a5091680283171fe1056e0e785b10052167c00b8a6d1a06059c4d286f314e6055c370900480af015c2d5837b152d015e04f87d106ca1a84336836d0706057c4b982e901ca089450d896102b615b40d98755106e23cc05b80572bb2267ca2087d10d4219b41b68383074620c441c92a111d621144a592bb267a17744aa86bf2a31015e0d986a101ca0db41c183a31176230445e929b11da243c43688250f724e0c0ec933d25c20b5402b85df067a02e435f84e70e0d027e36f8a8d0fd6027c14d824515121a84072836d070608b43548579071a298c53b86712c1e2d2447a88f7254222e494d93b7270614344fb82e5289e3ff405b80b90da114361b6838304761434539877f13491b464b186a10476016c3fd885710c24ae49d982e513ee0da42868a732d062692354c36d071a273a122c6df144e1fac04f89c7048a056e509815b144509161b683830366284c1c8824514650a6e04f87eb0dbe0db41c1896d131a25e40ad898903660e444cb82458fa652541968c5882bf0e341b6409f8fd62a3436f85ab013e25b44a4898c813f027c2d587eb151a0db41c186a1074603943688567045a15e43309727016a045c40c881b240e4a8445c929b11f609140d8960f2ba61ffc0e98aad12ce057c0aa93b71a7a4ecc02c829b0fe909162bc822d0d42275c4ae89ed048a1f4c4e585810e061aa2368c6df1511027e2d587eb151a1b7c35083a3047e08ec4bd82e512ba1b445518965140e19c4286857915aa26dc56c9361013e294cae58abe92bb1a841d1823f0476275c4ae89c30ce215e428689ed13d226649b0809f1396572c4ee46d18d4225ec17280e50b562a341d1823f047606c42bc96ab141a143457189bf0fae209c08386d0929315e4b5589968fd74cec54646df804a1a84166801f01fa156c36f918b154e2ac4570899113ce08942b686a101ca15bc1d185b1005200942d682390fd628ac53887570362152c56581cd0ee2) (q (ReplayFast.packedGroup 6 0x25726dac5d12a1e199a0e1c1c3043e051c1c045ad8b5a167c3334daf82ae38226c8d26727e5361e20188589873366c61c8d7894eb1f8453a49bd8f7626f26c2d5e1249d266e3f2899a9883055c6204b93aa120c223c5c78b1725360621d93489abf193c3ee86570f121c4c3e54d478f860dcc1a74d3d80ca0972587cb0f205534b62f9825c9a27108c2c34cfd8cf20b3435087e1147a1f2a665c1132dd132fe284973a98ff1da42d94c7b8cf230a2628cded18a237ca63ad3b90e2a16ca639cbf906ae35fa628cbf92d0635fa61dc22b18e525ee24e955512f60efa61cd3611bd530de5fc8c3397be4d845eb4c2990fe108c9cb4c27960e2dc4578854f16dd2ffe3f3908697df1ba4b274be98eda16ca03fc10b00fd2f965258c329793129c2588fd497433dfc7c284a51f052e4e3cb87ca97175b0c2184b798d9a05425bbc5ed07d11c4e38b87130b6514465bb85108f0b1e143e54b578c721f2a44ac895124e5caa5a4c4f30dad2c3e18a91249613478c8db4af98faa1f5c6f443bb88460eea28dc51b02ba0692579c2cd0d420ae44ed837586ea087a469c8d323852b8e6388b9317d92b863c487950f951dc6369877095bf499c29a44fd80d613f207ec0ad01f92b7637d8a1501652b6e0ce8bf495b321e46894ad7947a1d1256ac3a7075208549d64ad382265c7a568c5db0d2a2af2566d64f29452b2e367834912fe16ca564c7c30f761d12562c0a9158a500a563c6a928320a2c35483d501152b16054885103d201a449b418b8316087a561d153065a406a558c14313f510e632b87dd08721e045584a0394064632560c78d12c52afe27b83e6957b16ec9f24ab9a8160ea43f28614956f496c4064ab591e6097a559c0632e552ac647985b2955b558c3a485d114792aa60a1802c836b06cc3aa81b4954f0174b524aa58baa1314b6f4aa38b520c1a52bca5716592a8630483f2952f023c54ad48727da18724f1c05f13c60222546c7e50e8d28363de87c70d651aa650683210d512a263658a4d0f912a1618083510bce1852195d0db0656444a52bca5719fd29e619695ae941b28346c286a929660cb426b908104c6434a52bc45d1a0d2836506832d0d51283620894b3141a135c20e9170941b1aa4a5984d7085210ac8bf8fb722ce00ec2e194f31a6d27ce2e1927b24fa0902354c42b008a52ccb1d8a0d04c20a2c4f98a57085213647f0901f1ef640ac8168d372a46131442390270d52409252bc9f32966295c20e84d92045295e4f994b314ae136453bc4112041295e4f98a57141a0984a5985c714fe1364536c42b1ef527cea5984d913e5200606486fa8feb20043fa8bea93e71074a5984cb13e5162e53f858b14f1298e4938088944f170c2e3906693e729b453b8a6314ae2834145963b2966011453984d70852155c2088a2713e529fe0888a7b806e50fc5324a798222026ca948a6494ef12fca594a738c2629c62ab8b6694c7298c536d4b309ae29a6191905894cf276c2804a63a966135c5314a65806e555a531ca0d14ae0a2ca59963b085212fc21584cb0822236c28089f30646413c82e8dfb20a927ce830869313e5295ea5984d709b23fcc529c323200928ce064802c9457189c73b4a2781124b5402f850094470c8c8834a1b890e2182506ca0d011d27ce8268fe520c2414c831905b0bc227ca506c42b14191b4633986d094274334131907c941b51ac02e841d2ead28268ea83172279281e65f8cc10a262e72501c32d206927ee367830893ef2c6c22e8cba93eb2dc46e4845d1bd927ce31383b70b7e1af4941927a93e305bc3e549ed9ffe0c5485d49e9864e0ca480249e7a0260cb418a914693cb27941908311201d279681183152241278e06c88da939f1d1c38483088117173c4ee8045139e1024236845701f2022a4eec677186d276613c973093af00bc74e44fd89fa4f6a4e9c7e10c264c8a4e7c8cb1b2127366618b1b1982232cb8342b1a5ee18cc21841c78562071c9ce82e09397172c6ad49c786de486a4e1c06900ca087a4dfc1df043d26de26d94ca8d6f010c35b49a59af20d6c5f9499fa4ce53d24cec0af043d266e38787449333047c08d8837043d265ebb2895d0d9e2992362c6f113261b1436386a30d561f2a4c9cc7b0de1085e10b8a949323085c53345ed842e17b24c6c21714d110e610b84389313085c4e6447b842e11ea4c2c21723ed25fe10b96ec92f7085c8424787842e1e1a4bcc2171fbd25d610b94508c9b085c3264973842e4d424b8c21728d125b610b91d292d3085ca3b4967842e37724b2c2172e391b3610b86cc92c7085c83f4961842e38624afc21723d1257610b931092ab085cb00494b842e57ea367c2170d9d252610b9460926f085c501414d842e0532496c21713e5249e10b92a490a3085c4284905842e24b2479c21725dd23b610b89e49183085c92348bd842e49c235bc2170d6d22ee10b92348f97085c3e5421f842e087a436c27d2c0a2de2432c7cf2de9142e28588651996144c66448658a32309a285cb9f1742142c5d14861947a1d1a41bc21703be1ada233c43500aa50b42334823842e2a541f4481b8d261672407c58f07f11fd61ad83688fd7018414593708f8349f493d477f806e537a3acc5a30b361862383c5e110811c0e42492212a5d1bde0d98c588dbf2d5c285851917dd1b4632886b28d7f) (ReplayFast.packedGroup 6 0x330c65d8cc108b62806b9891a88e2f36c45a9449ba21a126c97f85cb0861126e030808f025e0f5446d8c7d011a34b402192a926e62feca5785a30e2e492421887872892126c6dc92eb23c246e48318fdb23aa39240ab8bfc825f023c54396f101160114ba58c49232644047cd90f521f61e94838803701360ed421a805b2b1a28044558a15025e003a624d5b5150f443430e808f150e4004bab80f11891400687587a52e613126b06910d046a5d5c0758c5b18fa2c0c5a9855f125a3124a2d8bb7193e5a2c0ab85ff200121de0a18876950f023c46d80ff221a0184543974b011a010c696910121d63e6c87d8fff176e026c0ab815d017534b657b8cbf1a5946763f2948a8f4711442279459042a08743d151978fca14928cad0130615464eb78808b107a2d4a8c8d0132b01463e7fd832d220d46361ae8bec94f31e646da47a78e1e25fa122ca7904891c563d38714a2a700fc8a9518b810214fa8c3d76128b10c36a8f830ca3074d1c971921e856316842cc82b0a2ff16842cc8618a0bf46d482f84b123c1459e22c89cca2a700dc01d8f7e8caf06fc32b4d6f80c6111a50aca152ead33763e387c50dae287a5c5d0471715336685096bb1f7533562de94d4993f51f463246678b36199a5c1cce12c36321a5b1cb83193d24265b18909219e1c7c8694c9584ee5bf25c2c2e919292d1e5c282e705d62d1a5c2cb8505ca35ba65bcc2119aa33744198cb697072e0c17382eb16892e0e6b682e51705327e64f8cd8a2a327fc17151479f2200d47fb513da896285a644d0c51f1a433c84585bb191144ce236872aa25b00549795125acf234c2886d3ed011d44268ac90cd21135bf4b985087a0020c5485e508582e24e5a4f8c7e113e114562898514804319a401049d181d627424eac22b13a929863348a6094bf19a452f41bb86da06ea28dc3610a352a868408aa097fb00e45fe4a55a94e2952527c599149d283e3348a0e93d719a44f547cf8faa1f3a0e3c22724d9022e04586a881e703cc0e344e78fae139a1f9d08107e5269e0c189a6a1034fb401249a98be61f2a40fc9a9103d41fe1c596e49d7f1f1c75f506f870e41ba51ac23f146941ee25d94e2a0c33fcc19690d2a0bb0c9c194902ca0b73fdc18a90b48c7f4fb4012863ea0a73ffc1969112856316a41584a1394264022826d0f1065a3fda534ca69293d411e218854d080d41166528cc5198e30643d98b9c9b5f088c6d7503f83625102742c34f2e1a27821a5ce8504760d2a81bc2c920260aea813c2771e65409613c8f4ca0270b241b782ca9d2b1f8411f869f1d29403e34f86a50bd63b4a806d4ab22ad3c6e13d916c936714d429b8f1b13651dde29a87770a6d28eeb868a3a95271b3428149a995265d544d44fcba956456257bc50915ed34eeaab93bb24f530363f08744839b519463e808d0a6a249c6918fcb039909be1378c0c99af32a466b8cd526c232ca51fca3f18d130e61828d3b060d2b5e5128656959b30e46f6448d8dea1234a244a5993b6140a31fc9ef0c7d28fe62a8c6b26c23132482cdf318d25aac6cf4657815e0aea21cc613120a559c32b8439051d195eab387dd0cad24163ee86b5147e1ac232bd49714b22b3448286e888731f7432b864f08722b5a51fc6752c9e28fc3cd836ca0135cc48ac5007818633aa7fec123023a087a63acc750f953f963f08a589fbf01849ee89c294f3054c53c48bf871222fa645d6db1826157c6454fd59762342c67596831a0d3c5e5d88ceb255e341a4dcc6790bdd10f621e89b904f209dc78b4fbd9ee243327dcc5350a6e12f4aa54f8386e625a252dca5b14253dc613c8f4e83b734040ed8d069edb258ca6847638ec61f2a70cc7c31c3114fe5d8853f1a0d3d9e36589ee9e3714d438c8b1090fb21f4685426584fa099478d4f6391e609627a8c2190166278205dc03901760f1a7a1cc19173a331c3bd8cc09dc71f4c99c496dabde1d2a00cc7e12bde00642e887448317249c0c5486d90da51fa38ac96d249216ca2fbc7150bed39a60c18e689dbf19e45fd4edd947a27c276dc04712a93b6645d814d09bd2af601f85db15793b5e3a294b90e952af61348abc8de3165c2d186f08373172413381b89dab4b941f280110a4e483a769c5b30e261b3c5da4abf842e2afc10f4ecf95924a5c4b04ecba5aa32fc62795ca856b476c15a4ec5a1c20cb47fa4ec1ad06313275cd24904bd3aae2dd85b721dd3a861a78e850f7a1f1c9004c41823e310274ec7190a6929a61908a68961b08a45864e958d9e28e2745c733043a2162742c713069d2de63678b78984f309c5b54e818a964de2247c48f2be13816218854b2b0534fe70283611a7d38167028bd08c7f18fc2d94e799c720a32736c94b0c3139a624585009c372f346b08d688e631f5439847cf8fae1f3c70d4c41823622ec37d4be997d231045f64be982ba05845c6476987021da45f44e618b9a258c3794e4989be0efc5f64e398bd6257a71bc9630d9a137a3cac42302591e262e586151b461e543c489669c631f1c3df87468edb1da43b68a4c9c5f5b049334c7f8bd2492245ec7cb117a31fa70cc63f1085380e3b4838092e71f0c701437586ea25ca44ac0411129382e8ab8721235d38264bf86669c0b0d645e14e038c7e1c4a44ad67324b622526fdc0c913b51dbe3b796909bf31f743574ddd9a8e))) (q (ReplayFast.packedGroup 6 0x9a886d2f906850f9662783e4824f108c0934c5b98b64482642c391190927de4fb8cc0a12317a422b5027847a262239bd1ed0e6e0c8c870498993122a327ded09b0879009e86680271ffd30be7de90271f7a0a0c6174d5b81f24dc2519cf3104fa432a069c0d314650cbe967832f219512be6ad901d095e45725adc94b0b6509961328b5aa11f1c4c1a843e5888a0f94af985f106a1422e38683eaa10f421c5ce4c77987a09fc63b5087994a0d6c66250538bd6557280ac4df0a9a49e2696c2e1268e087403297051a593f6e5ce8cc10a3232f27b9d3d308610d36389834c9dd306740cc8f029b67173c2b74db1976a48ca6adc4ab095a40b2656c6370c762302644d6990a0931f6194914e98ef09f47b94a478e16291a62dc31722e130be13e8f3295633d5418b832d1e762ac47834bd7a6e200749344a8d8e761cd4476896315390d0e5eb8c8706862ec41ae8f4f290e573a1a1c1db0a7e269c3868bb106ba2a349f687e12b9e1d1c37584c109b6493c783830906852a363868a8d0dde13042f988991ab62e52601d2fb00ee14745b54b838d8e1e0c54e435586aa2e0a5ebc87d17ba2f5c64345f3a49e215427f85010be65a625fec35d17612f8677482571a6609640c3924897af1d3461e930b16b522364468bd6920719b44814bdd99120d741af8bbe97af316c6624b8b8b9e356a5c1cb9d06ae3292523c70907e50d561ae835517ad27364e6835d06aa2eb24e6cb9706ae320a4ccc0ef2dcd22361ae835f17ed1cde8f690c28ccf0d741af8bdc8977287c22743ad8b52199a1b8cbb702ae327a139c737171507961948c2e839b05e46c1408d811a5bfc02f808f008226640479487011e0eb40e6808f27da02340208c7d28ca05c45238b82839b023c9f6861d011a047cb7f892700be018c08d812101fe0104ab994650aca4be41d781e50f7a1efc40f82730a6a14dc0e6850706e212ec1224273a19a4404838910f04e627320e2c1c50a8d07be1b681f1111907960f781e5043d2ea60a68a66974f052ca1949738f8e25ca2bcc59726490eb606c808c825f0c2c6168968811b0234097841d025e023c23a808f075a15e4379d4870a6d15e6bac83ad011e2e9c2bc83ad011e277c2b28c7d16061bcc1c6830513cd15e61d6808f0af22e9e4ef86f48af30eb42bc83d5284e300c886861d011e277c64a8ba6875b5d641d64b4196822e8a5d2c42318ed0de6a8d837905892d065d28b88875b023c097847516821424097910d0c3a023c2bc83d50a6a15944ef8be10de65abc1d694af1b6241121d6c08f0aca277c379838d2d5e04bc8868123023a15e422c806f075a069a379cc7d025e443430e845900de302c41e92f10b2e168c379830917512f8693381892a961b545f04b41825e023c23a812f221a18742bc8bfd25aa3254047849d1682277c2b28459190e5abc1c6842305920a6465b8c5b86c22e725fec57907aa509c097910d0c3a023c091811d08b201bc5fe856513be5abc1c6842305920eb614c8c51159a28fc1d68d731b3e367441a8bde97fb21f464a8c0a97532ea480a4be1ad0a3ff25d4cc871a1617fc6844ba79b6645ec1909062974b2e6cb558ba8968345dcab6915893db16f49d8492d8d1e46da2bcc92d011b31f42bc812f011e048c021808d03c6249a496c08f290e04bc20e8ba5025e023cb32892d174a04bc886861d011e03fc63e8ba70dea1dcca648be108ea2c0c7cd8fff222227b41938b412b02436c1b79090974f2e94097808f08ea2c0c8294ba5a002133463e9001174a5d34886861d174d2e9680084cd025e023c23a846d17fa32fc5d24bfda0025ad4ab7414b8296051c10f4ba793da4184843872717fa2e9c5eec35517b92ff61ae835719592e967ff83212199142e8c6850a94a752ac86a412f98b6023c54a808f2eae03ac9549147174a294c0978fdb17fa521c13b8c8999220d845cb4ba5a28e023cbab80eb255203fc52990e7025e3e5c01c8ba5102e2284ad94ba59f2e3f6ca828a91211d2d9613b973094a7316c54b8a531912023cbab80eb19a64aa497c812f221a451c7ed827716c92e665cc8ba49913023cbab80eb025e4aa4529910d228e45f47ed8d0894a73224845808f290e159434892bf14a5422e09790c51f1a433c01c85bb0792228440b808f01fe4aa42b28e49211544265f6815718bd422e8458f8c99132a5c64483d50b0e443404780ff11b6521cb288cd30f7a1efc5db8af7139a0d748844c899912334c0474c89a21a023ca43861d011e04bc95485651c92521c07f8587221a2edca2d8361191145b624386e90ac5451e20b812ea117541484550619fe60c54859500194a641827edc2c90c7a2b3a3b1c7df0ec53926548838d29f92d5e61689628c6b18d45ab4cd381e25d5a65dd5c717d9316e208812e834b055c0d2492da28e00f401c8f78825f04bc49683d5011e236c97c94872ca21ef4b51492d825e32ec97c808f18b6519463e960d046a521c496963f14a70c84529462b88a218ac2274cbb98b6023c63e8a15008a10c462d808f18fa583411a9465125a521c4ef8ff320c20c543e490b2989308bc6694bfda2ae45b45fdc27b2e6110de21b8a878b7a55623d2d6f101151c5e1908ffa893755bca76867f0e5504be2c39759011e58340978045046a249c046412fa21a023c09783d509365d2c30e87170f4a) (q (ReplayFast.packedGroup 6 0xba46004ca193d653d25a3cb471942336c1748b249a3f2c5c58c9361164927ae9a38d1e87cf36dc07b80fb07cd0c0e4f5830311b9347e68f8c4f0b2e5aa26b1c5892cc6200a6b0cc7f01023f4a6a8ce1b1ac235445e84d619c3635846b14f47ae6241323d1d4fd0f45259e2e585790c291e363c0878d12cd308686b8329220d305e60b8c209e3b331cb918cc0951b314451f8acd151a153c4824ec18abe2c0a6e9c55f1ba535de7608c6891bb237416e4bb5976a0e146bb4ef5998e33146609481183132ae68f8d32970b2e146554e1f8fae1cb270acdb91a5925264a482ba9b4b1a545b640db85821e52065c0cb01b600b26c0d3f3249e53d207cc451089e03e45ec4d2dae6243c268fd347189e27ac6d282dc99eb3dac88182811e6133b66dc9112994f329c6768c6a994f0e2c1c28da0993737cc1c58c68990737c46f6845b1b9131e658d8cc308c23302545c7cf0fa61f6470f40f581ea2a2a62bc06508a930c6a5591a88bef287c1f185f6982719b43358c9a97432e842814ba397463852059c0b313b52f266dc8bc898072fb465e807716d12fbe3de8ba089db10342764bc9ae6246e25dfd731226d2ed663c838718ad2e8e194912a97431f0c3e38c74940707945014b77976a191a58acbbf06ae0d8467a45479496151a577cba117922bbc7e24abf8036568a55ecc6508ba3172558d157094a45a24e6c425186126768618f4702163eaa10bc217043e208c07a802c8a4b04440898ef4815b02b44ce43c1802a591a1a1d6e706e909be0a1896884d7498c7d9426582e21aca0a3d2f904de198413287e1078209bca45940b071a0e648cb8147052a0d0c9f680251fca525c35886af0e8a116433984870a4a09ac55849898a5e2ddc283426f828e0f0413283430fc20a548cb83af04622734137426b850609ac1428f1c84df502c1c1829527da09bc6418c8d172e2c5460981790ace055c3bd8103190a324a1e0c265028e262451787e10e1e1d143658301043a1d2c1098219088a4fb40128abd0f4e174400c89ef0b660f042358abe957b1f8438787450d961d2c9f6802514921bbc2974ab19682247c1ab8ca7194641bc6574989828e0a541aa8687219e431455e906a8a4b09943f083af0462051c43686af0a4a0a541a18f42923f32a41ab8ba291db1c2c8454525a7da0094339867517dd051e13287e10a4a0994309835504ca1f84a058d1f0c260d0c9f681470d4e1a7c47682c3065e300a476d5cf1561051e13287e1075e08c468f860d0c0e184c1a193ed004a051c39c89890d4623b448f498984ca1f841d782310c260d0c35989892512247a68fc6070c261f849f680250e7e051c886869f12c628da5dfcbad06b22efa666cf5f02163efa652cf79021a3fea61ecbb106c2342a132c28d111a099461e829504de19846434c3d84ca198413286a7187a0cbc644d3ed165930f621782649807197c32093ed2816522c1c6843d163e2bf459288bf1631123e9f68025091e27ba4c4d3ed0d6648fc0b88a57219509961a1940b0fd20ebc1188265052a09bc4c4826504de0a54643498987323d0a132d40b04ca0e643f483af04620d0c146891f887a3d0a132c265123e14d4222845927da0a3421e8c02923f0a344c442658fd20ebc118940b06864fb43598a0d247e099433985e51eea14dc29a84e1123e0e3461c828d087a38444fb8c5a923f05c48628f2920d6434401992b1112e228c48f90c725ca006cabf90469817411c25b813c9807573c6054bb5a4ea0f2257ac21d1ea12b9e1128af495a708b41138ae68ccf199c8434343851a2b4c284866106852b4e284828d028d2a365c78c51149f5aac5ef4147a5f22a340a394972ac6293a549c7e92645293e446910d187a293a546c1470d6211cc0a394972ac621b45a94147a5f2051a528d4ab218926260a387e708e6490450685570a9626243a68d1f161526260a3910d2e36519a2f9cc7f0b66210c54945739eaa0cb478342cf8b9e4c2a136d11d062e4572132c265219a3d3c83e80530ae5051e9f68025221a17cc7f282cf04da17cc3f0814713f238c4528414784da17cc30693ed004a051c4f786cb145e0d520a3c5f30e6a18349f680251fca1f844c48a8d13e2493450d8ad3145e0c040a3926895a70d541364a5192ba0d52136c5f327da00947f2910d04da0b3e56986a3059e2942569c60d27da00947f287e120e628343599233176a3d9c3a34a518fc24fb401289f90e8e2574528914f04b10b3e35193ed004a1f8439a899112c627c48298a391b022f5a136d10d059e3d3c83e90cd04da293ea0296af1e8515ce8ac917915a645aa167c5f30fc210f4503870d0e8e111430693ed004a3f948868c030d4615cc4f88a39060e293c6528c9919620bdc859907713120b3c8494c03a7da00947f287e10d663f6c3398a1a8be722342f94be186c233322f9d49927da4434822930b0bd617343a68b0316a64b545f085f30cf234b424582a50616499c42a8c890f7a2834558845925aa499ca0292fb180630cc6285045887a2d4c3a68f4f22f241f430d80310b8609042f4884722c248441b48331221a5014b579044a2fb0374026514f8552414a8a3c01b206d3226a138c8899772da46e7845d1b791b7e36f8cba8147173ca5b406787d6028c03396889b1f363c051510f9e9a065c8114ee9883a161a013d2cd1dd2) (ReplayFast.packedGroup 6 0xade15f95988353171c2e4915c83472b0c8f595a90abe4f52075c0eb069a0324046808527da45040118a1481d70d340d493ed2282404497c808d0106021401680eb0a6e14d44ed87cd034603c408d904683474be49f69141011a0214041802d069a06a4075853513b6068cb1d973d15b1068e04693ed069a4504145941911865d5c2e68c4108321cac0d1900083534fb435485cf01e2230a075c1a901d64fb40468085010655ac1458261080e124415b80ef0f26214a15bd3ed20220adcb9e8a3a856f03fc15b8b1520e112469f690111fa653fc54d85e70f0d101e0d493ed228202340428083005a046c08f8c4127da55ac20389df2669101e0a589e6835303ac97c887c81d74fb48a0808d010a020c01692f901d6142496a8b031cd21a74b1d40eb869a03649f690110352101c15280eb0352101c152964d0ac9101e06c838d058906a61a680d9011a02144f193ed2282020c016956b20224be413085f900de124420382bb0592172c7e994ff0cca17a446587cd0fda1aa429a81a923a60c1c50447cda7da3f4c3e7887918fd101e1a693ed20220234145941901de1aa420393d1086112460468085069a278c06c93ed2282020c016901105161f3424887cf05920aec077922d0f2628a23e7d1412022172c7e988431c2d1f3606c834d27da404497c808d04c217e403780ff0a6a07043e682bb059253fc33288cb0d5206a48d48fcd169a42ba0d4d3ed176e516c3e781a906c23f2a3e6c0d925520d36205808d0242108c3e682c9278e048c08e93ed228255ac80892f90516264c96a853515ae008c057818b069a07d4709434da32a0d342e689e695af4fb480891d5159d264e046812108461f34164846d2c76048c08e93ed2282404497c828b010602144c9802d13b62ea456c87c7245a2b5c7fe4993811a11b4354842302421f3416493c725f24fb415397211aee14dc58193ed04c25cf43c58993179135de046828b088a048408e87cd2e5211b421182c90532116497c855d0abe15346bb8c51159a453c41994951b311f3697c808d051643d429a84450a12048c22c806f075e1f3458a8f16a1eb023414590f523ab077491650f58aca4be49f6914120220234145887d21ea1d348ea81230242023404283af0f7a2c541a8840b15e943d69f6846d2e42159430a85e70f164fb497c887d0aca11b421186a902424044046826101fe43d47e59071093a5b544c98f0ea1eb0234145856527da404487a91d5adaa072c58a50f5811a02141458121162a4fb48a09011081634ba838d17922b23ecc84e85c12d75214e13082cd245a3f940b885b521d641c487a803f10a5474eaef9334932717344c94e058d5238128e7c08f221947369f68b1aa39717a4aa44ac58c262c2a16cc2d915891fde01887f6a38b1cfc3624c57a9ea315c12f51c19a122cb42308d069e4f42f41408f26996b086c65a4f9d9de20a047ce51bf8f7a5b2a6dfd58f1b7d46f62ab816aa37718ec15b4371a7da0dc28dcc4cb086125ee3e3897aa36b4fb46758d0b1a0e2ec44698d08a3671a3c17851899a1a33ac9b08cf89aef4fb464f8b8f1aee3192124c5db04911e863df87c50f4103aebab80eb159d362e8c48d8a8bdb17b41f54731a6061cc28d8c09b2695464e60c8c690bfe319a8c6d25924cd39e673c8296a2e317249555169801e22dc1fc4dad8e7e1872602c5971b5924b65f785068b7330142dc91bd0b7e46ea2dcc5b70b7246fa24dc92d2369112609094ed0936169c224514da29a33028a8cdef18ce5cbc6f4514f8dc22412551d013154640da8a6cdeb0bfe37a265ac21d02a203d2573c22315cd325e65a8c9705d22c62895c8bd04dd16063e98580a1e317242de90eca1c3008c2458a58a177092ca0c4d199676592c6984cdfa2260c5c85d4c2583c2059a16fd3491a7a0b7a45fcce9184a337c45f8ce296632cc468c50b3862242d2519ca33204b09dc8124f1ba16609dc78d50b3a20609fc86546f18de2538c2a349a997de140a2f7c2590bde241c4d44f8182163e02849c25314b903f616c80fca1173c241409038a10f1f6428a504d86224532565c60d159521d68438874a07b487c8264fe58cd245420dec0cd03792a2e2bb8a8a9893136cb7b40d581aa312276ec5a71fc92aa611f8aa892f71ef44bd417d8fb205f2579caf3056d2b760428adc932f1f944cb4a6b8ad229aa70cc7c71c313b562f48ed495971f8476e401980321ac2544c23f1511297611f8aca8d8b17343624837842220da3f6c655211e1fb41298a5c82cb05945e0500d958656a48f54d2f95ea423a687c3a92d7a0e9a67bc3a9074e1efca4d4b2fac722cbc59b845f1a1d0e561b183948167086410e80b282cb34d467b96831a5d058e0b28163005934fe69f969b05d25a72786caf5069d31f60cc819d1e192b4e1158ad2956340345589170958740f482e8ac2926b31f4191975c90f721ec843893498fb31f4bae50878e461c9c8ec503d86420c6c191903ca0ef094c1a8506b8daa053c835506f85b64dc207cc4531a6603e2835c0f5143e2162826c44f08a20194b755045807600dc7c04fdba49e4b52126c24d142d3f1662784531b013eae50b825e9eeb437438f90e09ed705145334f6783d607844934f51802a5b1270dc0f508a938560638c409b6f162c82a4d8784c2385266dc02d01ea361a288cd510a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b244f74e8d81de04aa612cef304f23e320a0c14118493a2e149910c9cd33d5418b8f3a8bbf177c56149c182862704a144c1b82ae306a521c51914852aae3f28aaa8be719842f94e1ba7e62826a2c8c568be71a9c2c384171b6a1a9c352869f0b964fb40128aa10ca21b345048bef0be613fa504c69f0d4a36d455089630d9e105c30486130d4e4fb46c7976d10fa295c5044e1597de13fa6dac66127da473a55fd09b157e414a2f9c5e91b1e3a2c2f9485b8c120a5a409ca290bd610f2063c5d509a2174a04ac0951fda0c8484c4095a132025484f804b10260c449ea9094812b031c04a812d018e3e1c2e496171142213c075885a812b0254791886990d2023204ac0952146172407f8055211a2a1e13c880490d30984b98485ba152494c8464095812a53e483440c7818e3c8c4ec908c818f0254834823b27da03ac08d81212152423404690a70d2a58acab68bf525be031c6338c4102b23fb204ac86910b6427c04a908c922b1734a8e486990d23c8c133803100a603fc03d87f310922a1c48a909e950f00c402980ff04ce01ec3f98849136a423248ac4211f0e34dc20f90aa90d33c8c133803100a603fc03d87f31092423409689b50482427c2e1842d2155216e846886901d642a42ed885b214e03ac9d790a890d303ac85493ed083e048484690ab0592589a42dc42b1f0d204e26e832321591ee630e930b028d180e02584d327a910fe3cd8db485af5534a979551298610fca88407f902600fc01b91371f5201fc216914a80ff204c3dc91490b7a01fc83c85db04d20b5c89f868d0c06245492e80371f5200fc89b87b922920b5c89f927f1e2d204e03f90790f7245242ed826905ae44fc86087c1950e549a3dcc07f20f21f047a2805304ce0b5c89f87b9226e172440996368f734fdc3dc4813822643023e0c7b905ae03ac0219141226e173c8fe86a91d7e4e9c01280431ea2386a3dcd0190642449a392c11310090b5e16b90c08c47170c3e089b484c7176c4da88492442211c90885c904c6569cb0f885a85af0b5c211914a8c03010c90542d78816107489b82d72292109403f9079136a212c92e85c9227649ec4268815108e48c490882631f52204c53e954f05d23d14219955f2c7644e216bc07f20f2098c8919137083e1084204914b1f5244ec3478a2a812b098cb98407fa18201fc8a480950d1e1a548a58423227d025603f91490b7a430413d82d7226e26ac426889f012a03fc300952b1d89180603f9149218209ec16b91371356213444f96091e890bc616089ea85af0b5c8a5841f012a430489f81111cd10b5e04a90c100fe452413d82f105ae44e4300913f022254cc7d492231e2d1806178807f2292430413d86011f5239dc31384092275180621082f085af43041788623227e180489d862700fe452413d8e7705ad188e300913b218201fc8a4827b24fe246c8ec89228c0302548608409227e044420a8fa885e3430403f914904f616f4a679136812b430403f914904f616f48a78f4523a6452c3478095226e26ac425884924ba488493d913b2a5e44e417883d4812b01fc8a490c123a6452c8a78f4504863a3c746808d224e385404a82d788423ea204ac68f04f616f401b92532d76180473b884d10961c9438e86230c4a205443887b9017a46cc434809505ad385603f91492182474c8a5868f229e3d1413d823b227e1ac48ee913b05e244e4b0c90f52c562db47d48e1520310bc68a78f4500fe452486091d322961a3c030827b0b7a08ec2fa83eb24ce53d465082cd01620bc4437884924a65ae47d491eb20320af462095b8a3bb474c8a590c100fe452413d927f0c4e4e4c48d892322724766918884f23ab313cad28433000d474e860807f229209ec2de91d3226e107c216913f1f52104c53f913aa3a701fc8a48bfb2181453e037914f00fe0a5a8a7c07f229243043fe913924de212c438827b1a660b34176407fa182453c7d4915d00fe3d128e5c06d2395204e4098fa8a2bb0a2c0464d6389c601544028d6300f5453e8a0842b226d4506860912396ca449a381c5bd05021c0c93750f58b7a1c0cb5c4bbf902a499203fc27900fe2efa409ca65227501fe89190f52296042c13c807f100e204c53284132275448e87a914b021609e48918429226d448e2e494ab29aa12740ac81cf02d6406287ac10b04f200c42e18d4d215f213440a80bd00122012838caeb06ae2ca27e6c4210d612dde2e08b769e2f105489d4ec5ac864062045c3bd011539a62168fa89c2f16c402e8011106e07a449346019a6e39dc424858f0c01030604c920d1026497496b80c1071254fa6fcd3ed01b234224f4c9e91d89366689689fa9aef1d5c1c49336969b173439f84cd169a083263fc09b246e4eec9d44bc9888a34cc23c4ba994522b923d0c7a11bf12d6eb3b851d2e112d363c7878312c62d6a3fbc05304ce1fda56bc08f028d29065208d8c95830a3c0464a9b806e5394b0a4a47806e00c47784a2984c2264e046886c90f3536c9dd953e90a7010cb664843a6760e723c0c2972219193e3ee85cd0f02193c34f8ac116b51fb6a0c912288df11bc91f4209840e080410492fc8f9f023488646ad8e8a291c356439387264dd2095c08d02551f361c68f1c8f2702340964787897a52ea34ec4c32975124631482a2880f38c4b36434d86ba51ca075d48701d5) (ReplayFast.packedGroup 6 0x1164075808d2ace17c42878623989e2b02287c50f0a3517c66fd88da8737200450a414f8736053c046808301b2116446d837101d62b0462785f107a6165c954825e8be3143c1e7851b0f7a1f0c3888ab501df03bc507451b962214121cdc08d01d6559c1b880d908b2236c046839b01d65cf42838501989e0a3a245c5030a0217c41f4439ba90e116406c808d029e0214041837101d64aa406c84590736122c50a439b84c2036422c88db0a6e2c0c75c839b1f6643348ac907d22ee00e4568414f87ca036422c88db06e21c64046834f047e0214aa5814f14290dc61b8839ba7da2edc1b0948728b50dc6a4392d527da516c5db806f1b7e2be41b8839b0abe2d846dc851b248651ba1b8d3ed011a521ca2d8dbf0dfe2edc0bd8af925aa14d40428083046a01bc64f837104463c0449f86d90c461a54b158cd122a1188e7ff8cdf0b5f384c554459597e61cbc57844038b7a17248d543318cfe113c2f485f5158109a633f844f0bd217d4395845306620a3c13443318cfe216410e8215089e1cac22983310b2e16842d385f50bd20f545ca908f26fe2c5c1d783a7280a1f941c68b4716c64d8464b43318cfe1cac22785f50bd208e414a427196da35541728cc284d34214640408ba83217d4a2c405b80b6401413c827b0805016e311841d04d2016c789905904e210a4833808b154109c682c826900b63c4c19884151f0a0434017841320ce40b41388a27215e34da198c2690b9e1fd482c8331209e16542f4861900b6415414682690b9e0cc48278ed5086640b413893f30a4e401470e858b1f090cc6816827104d2016c789805516f24154407833084e309a402d8f130b9e165413082710b5d2de6134805b1e2610547c2810d0826419c02a87f28feb4164816826900b63c4c2e785950c3a1854b2282610bd217ac8278fe700aa2de483387f5082a3e1408687f3a65e1fcc4248d368feb413c82c9055089e563421a88ab0fea371a5bcc26900b63c4c2ca85cf0c2a17a482780550c3a098421684131f0a203c82a45af8ade3f9a134c269066310ac7c242698b5e3c4c02290650662098413495731fcd0cc620e90590662415483285bd14fe4012198c41320ce41941989065083a416456dc68d0b7a34dca818e76901f026c017810d101e5a0223ed56125ce11f2144c2890e4e067497445af8b5e4012550d0630b2a2b6c81645af8b5e3e145bc811315412de683285af1f0a10b4833868f1bf216545b64aa1884241622d7d065016a042c2d79067083e01bc2ca9059118b04b46d245af8d1e16dc085802f016a01bc2ca8d3b20aa10240968b6c8b2b16bc78990050b2a27648254595a00a165483388c51f0a16bc7898a7d082241524dac055150d23162d78f13200a09e42ca8a2700620904425925d20ce1a1c462927b20a923164628415209523162d78f1313b240122cad0050b2a16bc7898283205916562ca8f85085a188eb98904a8b2b19842d78f1327da16522d7c5af118a188c7c2904b083a401402d90650b7a41643588a7f08264152462c05b0c46412c45ec42d1f99188eb9885af80b60cc483244039e26016c83243698c9a4432198c27b20090c36130808c81171a4c802405b80b6412c8028b652059016e02d905901d61aa4045843304c20a2c80294191fce40b41989067144e48ac1868fef2c2a2b0c1888f8500fe0af41b794c4866310b42098db71f090c36425925d200a19042e18693245649ec3238fef20aa18842018a91082a40dc2d5405b81d6016c8258421083e1aa404584091f0a419c219826120aa553c46288b680b716bc0758a9704c20a2c8028fe7205a26d442392111ea2496c311904f00b61784aaf83692ae20b3419883331fde01fc186836f146234fa311ca97200a0a2c7f389b5108e48c407580631d3e58ecb95905508663e14aa7842320cd16be07585af0516023a2d7c0eb0d561a8c80286a720ce1da482585af209e3f9c04785e100b61a1c13086090c1e40b44d58623108e415490883692ae20ccc7f7807f0d9e4bda3b4c46b0d5116be3539067200a1a1c1ea8e9f051641543118fe68b570c4403f4595ac7a40120f2c42f03c9079e7a885aa83cb17cc0f284cf02d617cc30981e50ab6221a0f2c1e527da009435285cb0c121a7c55085f30c265a5c38888bd12c61b3c2d7859517ca079a2d7c1e50d4a2a8434f93ed0852013436780130cba198430986090b9600942d793d128aa1da442185958d4a2a8434f859483cb2a8420b869f0d4e1a949f6802503ca216410d821d16f203d20f2d2f903c9165636789630b2907969f685f30d4e184c330865d0c8214dc2a6855f14ae133461581e51a1a3e1c69294811a513e1e3aa93371a0d3b8e3aa8ee29eab1cfc730473d8ba201b42fa83eb09ea0fa411d873d12fe16cc36386cb27721a0c4cf480fa462228c02a8435101e0f727a2c21d069e34f2496c9db1259216e9a4894f10b6097a28ac7d30a293c8eb2290910c293c5e1d3961d07513ae6a7a8eb89c0f46246854c119822381a5c2c73f0de920de10d8836962f2e1458b4edb8fc21d1a0b4d66f2955046e023816902363d420dbd5010575047e0db93fc8237047c08d8eda8eb7134c0b542fb8eb60bec9f8478dae560184560464f8ba2193c3c649bf89a23872119cf512e5614dc8f3805f00ba08cc4df4ec5896e5382747d7390b9a)) (q (ReplayFast.packedGroup 6 0x321c52ac3970ac928ee113960f253a54ea515cc2d0d99281ea558311136f0c8480544d189a24e624adc32300b525466708b2d05d23422454c28b225a0c2c4b48edf0eb120be63e8efe90333104046474588ee19a62ab96608a1b19a4286861313a61f8433c874512c628dc127828e8c8b1fa40d141a5834a042c1c2965a8c871d2c3088a1a89d3092c9fa82a7147509361268a5487bf29a4a6e89e4878f189c5bb42fd9ee2402217cc679252216949e1419f8a4e1c340cf40bb802a0bf4742405980b23cdc05d83de80b301643308d0080b3016420b8f2e80b30164798842f025a2da45508ef108523cb41e3889724622f9c6808f1f057e3cac18d8f288177016479882f91ba213a405d8dce85f301649f689b71e620be43f09241017632ea274c46116d2036468043df80b204b45b486411e6202ec6e7895b197611846e8923f0fc20be637a8db91e7102ee2ad8c5f00b22fb495e85870d22055c781405992a202ec21181cf1e6e016420e84250816158c7968ef11e5e14e41e3809b0c4e2dd202cc4231e6e02ec4a88dd508b22a047128e2308ea11cc2348b691ba236f4112928f0fa2190c322866b01ce20644108d01111222e449795d90d36176495e838d1b2a06c4a4794ad0ffe0be42748059105e22a41ef495192a21094778495188463cdc3b9841d08163cb479780390c4e25424dbcf310ab2256c9f693dd15fe5cfc5b0495b9b9e2da465d84611ba219743ee923e878b05ac78140bb8846317c2ad8f3718be11646e7841d084a102c2b08f2d12b63bc47978dd5078a026c44b80bb246208b4aa793572745259e1ff845684e3098413882eb263d22662e5873b0e6a182c4bf86e91c111e663cc84cd0be6105c2e684c109ae108c2178557157600944b3873b0e6a1bac4bf85b3143229342f485eb1132113c5b3808f136d259e2f98966936f2d545038a00877b050c4db42c595a240bc21582c520722b448178ad920763df41de8f090d521e942198ff5059609841458ac71a6e3f8c423922f246248a4aa78b20877b2b6481d83bd1a9a3fd21dec84d102a2b6481d8b63206a499400485c3021a201413c8ff4858b28ac81a85f9058a422c56c903b0d1a0ef2515cad920762c8c2fc82c521162b6481d8a2b2066189c5888e771ef928ae5688409205d0ef6568902f15b240ec208842b206628ac7be42c595a240bc1628ad920762d8c81a868d082210ac8198f7d0c4e49fc73b891b04c248c41de8ae72a9d2d8e568841d205d2c8e3478ff496232b44210902e858b2c4406c82c516232c448178ff5164640e407589d91e112c8e7fa8b1117f640ba590cfeb152240ca588d3ed1a123fd4588903515b240ec347903901d610847848f7d081229f48194b11a7da2b6481d8ff50d263422573c43520612b66214902f15a33fd45b2901a957703ac09648c588b22312556c0311ac50c0e15283028cbf197c3d04aa188be3742535ca192c9d22662938898946b170c2de9114944f0ba4072815a94432fb40b08b88943b0edc04d958a942b1c0470f49a9a7da2b5a4ccc6c925d9265e2f58db09313252c3a5494981d6022249fd5f910fd219e7cf810d2209203e08581131fa120068e68b20839b05ec0e647f595762c1a383d3ed0cc22cb21dac3b50e0d116e22d96768a7f21f4386853e85ab19b416a47959e52431486390cf14425822000c5d92a9a27b448880012cc51d763658a1c8e5f17cc556411f8eba047a389c5c124f51c4600a90e08dff173c76a446f8fce11ba34ec22715cd03f603280fc81174fb4045467faaaa2622139ce8104e5195e11d900e82fb08b40be462397ae48ca2f8d70d1e19019e2f480668b4b08f44cb459f8fa629aa2a0c5f31ac114ee1ae85a48a1f08fc835448f8cee123a283c5e91b1d131e2e6902689675cc47d6449391ea4a8448083a3104a0b540b993c4858b4fb416282ca88830f94a1342c581160b1211bd60f1aee20cc47b864105324a6c25982c883471ad40f286b2829f08ac28c926c824f173c3b486a908123c8a06dcd1f1645035602584c7265103463ea87d11be5022e319808b046e034406a8999024d0356068844101150346068808d010a0afc28781a281a3022c319899926a5022e04584230c66266421797568117036c211808d01060214075866305820afc06a850f0c6608f446d808b0e260d3c51a921b249e2b046c9893527e653f4ba5814e81170b0446d80eb0cc60afc06a850f0c662b0404680d100c224d40a780f101165baca7a88ca811708f40458a0f05b6285c70d84931351035621180d5085e4aa227ac4f507cd0eee883832321950d0e267886681ab035421186332dce515cbab40d58a1e035415f930515850aee331908e8377369c14b40eda3de16cc129830881ab0eeca2b80ed01aa1e52076c6330cae515c29d82bf01da5b9cb1040ed8abe03562ad80d50c6614bc07681ba81ab18cc009804328aa035415d40ed845e006c0768187129106ee2979457045e141c27983430d3a06ea1a1c633057e0d0a283c52f2aaa108c07594572e2a236c31185068a3703ac560450f8a8215921cdc62d0d090dc6a43845906e2023404280eb2ace17c4b28839b0f7a188c0118ad92d6d0f4e1b8850f07a6165cb14859f0cfe5cf428d467f86e21c3407587e51dad167e28783d30b3e01141b884590be1143eb9e804506e2) (q (ReplayFast.packedGroup 6 0x2f8c4a941558b9a1aac460894b0c3500d601a856d0ad20554234854b1b81055623285690ace37842a6856702aa103472d8c6502c2373a0aac41d006b10341e48035131501ce2b4856718ca152c6314035932a00d40e4856d09ae1044214894712a60edc04d8087116e205c42794b5130e34dca748f1502aa01cc007440d839210349eb898a881b0f24206856d0ad2159c6e0854b1b8510360e484db081a4f5c2218ea709e200dc3d7856d040a07fc3d485c32872486453188b7102e41fca7444f188463aca206c1c9081a4f5c752440d881a262c2e2898309e2507a2e2c1c909ba52cc4c38c2d09e3229c4588087118d1036278840d0d8622ac42785c5192e3aca361c1ed185a39ac8ae8e2a8b8b13c474885c3188639f2206c4f11d62507c45388b1010e3a9c2e2840d1d651716758941f1156213c2db961504fe3a42278d3d703910fd6a0f8c2d1c690f260e483c91c7a0fd49eb8e4287eb0fd427883c91c7a072424e849f1c9652c4296c55502d5121623f84810b1a00141e5413b8d8604ec24244f192d6393471f8be51ca207241e48e3d09aa13c48e28e4f0d1e1c4c2058e4687eb00fc1fa44f192d615a42b385830aa637821e4c3c9093a17121e4c96b0792107472143c98b8a25ac0e484a7007a12b47258e4d0d92160c1e48e4f0b9a471439f87830f1e1e74296894b06da13c44c643c992d616ec211840b1ca20f2472348e192764c9a2e2c5c51c8600f41fac96b0816391c21183f51ca1171620e896a8393171420e81c88dbb50e47534601881e3b22019c033007a38821fad589287107262e281c918a60fd4212840b1ca2390c7238627287248c444b891b24a238f4aa281c907ea12ac72681c918a639441fa92270d2239022e2c1c907ea25ac2e28601127a1b744c584b116f6265236ec1c9085625aa300c4a50c0117160e4896b0b8a1806215898a8b8b0fd462989530b7e07244b5803f0796225c918943907ef10644a341c983920fd462989530b8a24f436e88e3096e18044c583f7128e56b418b897c87ef16fc2b683f7115915162a28dcc8dbb180405a85091976251c2e2893d065a265418b84c311c1180620889470ada553c45b88170b8a24f401b832d29d218044ca45c58b8a262c36e88c78822251a36ec56d2a9e22cc3fc83f72905171601c914483930fd42e285bf03921b7401c9145115a231c2058ec6918f072436e83f50b8a16fc45688c70816397c2618a638ada159c6e784691b79231e19683f48dbb107446381c907ea17142df856d0ad6159c1f7954f11661fe44749483083a3ab45318eaf0dba4862531c56d0ad6159c25b85831bee3804235846d09de2dcc90f8c111cf91b76370851e8c03073c06a41c9839217141fa8601083a1b74463c40b1d4d1b762b683f78b7e0fda300c5bf0956102c36e41c987ea17142df841d19be07242b6840b24323a9a0e4ccdf07ea17142df856d0072451425886010816072446346018ada102c90c8ec683db15b42b58f6e8393337c2c181c9093a539c27784f317ae180402181ed03c64eac5314bd78b8a102c1fa85bf0ada347c90c8e2d17ae3ada68fc56d243239fa0e4c56d0ad2159c0e48dfe99bf1b941fa48c7a432397a2e2cc530b8a107475945c598a600e42e28ee718a60fd4255856b0ace580c44e88e90a3e1c8c74d45c580720fd42e28c530ad2159c23188c71d9a3b842c185451bc1334649d92b0992f229c458840d010e3a9a629c42918a6325c1fa85c508c610bc5f24cbb92d6262c47185c5095622b264bc4170846251a291c19911d2148a63ec8a1109e494c4c748ad810e22b4b094c538846262a621c2772c292f96211896a97c7021c20b894692774984a0f48e1ab5a25f21fac3f51dda24ec20f8eb5084e10347298ed10b92118a389d439242e1c4a1fac3f517c63ad45f28ec311c230b25f2cbe51ca62f8c75a83f50b8624ecb98846304ce0a047688e7523963baa616c56d0ad64e025f2c93b185a211c918943917c930b61fa80310b863a1c5fdc27904812f8e5f18e53084224ea5f1c3f5127610247688a7d1d0d0fd671d83f51dd62f8c75a973104c22a5a5f1c41d12750fd649d83f5083a3ad21facbe3272224ec1fa84211d690fd649d83f517cb103c76843f58ada15a431383f5116e213c18689aa87930f24456943897af00fc2b6856b04f2015412095bf07b5025604c809b0129001e2e186930226044477d8ef90c4e10d4323891b124648c4427800704812e2602a872496f32b945bbc4b316ca042cb98915b22aa2dd62e189b496cb5cc47a44b6381d6310c71c4b61844a06d25aac7590e123b6a591ca4d25952c8633b81a2962357e40d14aff81b21e4a573cdb900b52b661c2903e95a31f747b6464f8f360db43274ac78b864d9c12043b1851a44321b2c36500ff016c18a807e86cb0c5c1b2436b83620daa0c7c18f032a0ec2106c157058906fe14b820d047a1bd439f8cad0e76184c52689630d965b44adb950718a620a415e820b042206fc56384690ac52b1e91c8562841b2b1c886873f04192b1e15e8a310de92a8616d8990841b52641064a81a29a330c5408b1b18f208b45638cb115424c72563d14d15022c6c1168c79198e2b1c5a98580958f331447b890f0eae330c370838725912a8664389fd273e0e340be8c9895033314663914d173a2a042a791929503) (ReplayFast.packedGroup 6 0x40a102c003107d07fe001820e83df000c3ff41ed800620920e4c00312150556001884482931e443c2413b89c21e52094cac11d15046e5548e84818f017ca1a40c59482257202ccc0300b101ce284918b10f9013e096812901e20dc201ec0d72e2a0dc4096403595d61474115803511f2323a01ac7d70a3a08ac18c403382e24e5c2f98264801b09640a3400b893e4362002c5cd12c616ca001c1c9006a00f40018033137e01ca001c00b001a238c01a8005039200f42e680030bd2002c00688e3009e031430c8261006a103c7649439116e213c4d540c5807a072439d800b001a238c34393ed0c261a8c012815512c628e431c87131d91013e001803d0016003447185e90392173401a86150d0e1c4c300400d801a00f400181c90b9a17a439f86151c220794343803512a61c4c1fb40038006013a01ec003007a013e0068932807b00344c180c50016238c063898b12ee013c0e484cd007a24f42778999092e279201ec03d132a0c4411940c7827600d2062c003006a0314714897724aa3a4a062c1ed018e05242dd80c5007e09fc08d88b7109e090208dc00b006a238c2078ec928720012062c003001a24cc03180c506422652062c035011a072426a943503de046c0628c408293000c01a8ebd1306495471a40c7800600d40e48033018e52e44c592551d49031e01980350392031c71540879b22328201ec4a727fe24c2019c00b006a238c2108eae8017002c019803d029100ce0058033095a065c133403d810e002c01984ad007a08144c1403d806a495401e4087806a010407593a7007b000c0058033095a099c0cc8e92806700cc00583211d2100ce2158034801700d4019803d0066072404393d7131600d402381c9297a56a47568e8908c6002a043c1f3006900ce019808716f600d2019c003006a0c3c72e81ff15660c3c71080331cc608fc0ce8e5883ff0c3c731849f000639744ca8035039215ac2b393ed024200cc72b81ff0a3e1c6c1de956d1cc90ef62e68b80861f00d4a6c81c884cf15ac2b388e72a8908fe2b58567093e14840ffc5690ad6239447488cd113a07fc23f4205aada263a002c4271dcd000e01a8425040a001401a898b12a6000c1fb4205885e00d20e8c03104ce0902001c56d0ad61704a1c800324620f6c44b96a6801700d4213840f0dba3aca002c0050392175401a85d30842131449e4005806a002c00281d10842238a0e8c035000a04ee02484d10391001600280739316003621280348017001401a800b094601cc006813b084a08ca005c00b001b233c4528005006a10aca0f86c31d61002e0028035039215b42b4856b277a120423f800d0016164c2c883e1114e22c41fe807327ae178a039c035007b396c2108994800b15b42b4856b007a127c0e8848108fe001403941d18ada15ac46787f9114a22741ec83db0b12570a01ec035007a1094471403d807a129c24e82050276233c45281d0846700d40e483bd12f9081601a8087008e10940f995bd12f9021e043803483db00d42128986810f10944ca403d807a225c45188cd185a07b4a0f93bd010d00f62b4856b007a12120ffc58d079500f646788a5185a07b401e941f010f021c0e8d41f03da00d40e481d103fe1cfcafe80eb1caa135411941ff806a39944c18e71024254aa0e8cc2d1c420fd40e484d50b9a1cfc9e08e290622389a01ec8cf114a07b461688e1010e00f40a4c3211c5100f647088cf114a07b40e4803d130257f44c1403d807a238446788a502920c8474c414983da45740a483cd1ce505262138034810f38cc737915d1dc901ce005858d140a0f6a01ac30f00e6152c01a8073029215b42b484691be900d601a8073029215b42b484690ab631b201ac073029207243d7856d0ad208140ff87a9006a1e74234907f1bf900d60a480730b0608fc01a83c903a2397c04392310846225c6a28e6683a300d41e481d1095a3a8a039c5690ace378423280730a9a159c6e785530f5e08140ff87a90ace41fc6f6423f881a08fc296440d881a22ba24ad6af02d5118e90e813a881b0524234847508e61d12187c40b029108fe26d81c8829300d420689530b8205244ca83c9007207249588463112e251c466823f12fa04ec24a423f879200d420689530b82118c4a3830f039205244ca84db047e47cc36584f10e1e260c39d86350e762a745c1894b0dd113c62068953079200d401c8c7d25610c3e01a81c90292265426d830f12fa1b2ca6889832e6209ec4c7430f839205244ca8c49061d1256a77893c861f0c3c382440d8292103438281c9132a55044be830f861e25da206c1c92caa26520a4c03509e2254c2e081c9081a24f41e485690982052447184ad115a15144a3414989e2254c0a489830a4624cc0e4840d127a130401a86c9078613bc24a84308a470f2401a803919a105260e4840d127a13041e4803509e2254c2e086c9007217340a484ad11c61cfca7187730f061e3c3ce894b06da1c142d981d110f231fc4b7863d128d05260e485cd081a24f426083c9006a13c44a985c10d9215b42b488ad128e551c24a802902924a8c2008a1f17de16cc5a685e90a0913c60e4840d127a1b2401a83c90ad6159c27889830982105ca8989470e361cfc04388e312ee22cc256852289e300d42dd83c9082e118c4a3440d879200d425393bd11a21fe4458889d258a)))) (q (q (ReplayFast.packedGroup 6 0xcb45818b0b03d211bc3f38a0d24721fbc0d186d10e66084429e8828865b184c0f280070c12183c09e855725aa10945068419065a1ccc281821d1bad0cb696a93ed004a12242d987e90da1033e21280ce83d311cc58140cf8c26079400386090c1e04f49f68025141a033c5818b0b08de1f9c39981a31d1e27bc36a8244819f079430980070c12183c09e8d8927da00942ab92d5083218fc2d484890af6033c70a413d827a001c0f291110d0e09842158f9b1cee189c20890fa827b001c7ff81e5222243ac2e480070d0e0984b5c94ab109612745be925d0c920ff206ec79d2b89033e10c8213043a07a4411405f92c64002003c00700be184c0f282610d0e0eec24e84cf096e1334067813d0b0645c4212840b1dde0904423884d1096233440a925d01ba122c19690ef1f86468c0858a64865b49ec19691a48917412493d904083070984a55413d8776133424e800703ca098401f9171295103767858f5d09163d82067c61307ee079450683bb099a12dc267860f0c26060c06780dd0cee11bc09e853481bb4fb42ab854d0832463cac182c914ad033e2ab84cd099e12dc8dc87e9231e5db49f680250da2295c06780dd125a14d20c1c1e50306001c02f8467989e051a1ddc4970c26001c2ac83fd0b0615643f38b111b0d001e003846b0775001e24791fd00be183c13086870856132c20e8411241e00449728467000e124c190832e800f128c31384a7000e39dc77844a79cee3bf2251cefb1eca0444797446780be3bbc130868708ce27cc02f861309e23cba233c05f1dde184c130868709e2119c7c990f30b8634ea233c05508ce1fcc7ca44678c4e119c73b8f96891f47f402f860f0c2607941308687085612b425384a3095212e490785370a663bbc00987e708e60f6427781a31e6e441487b848f08ce43f2251c4cb083a14dc25183d91e6d129e253900289e30f6429b44ad8c26079426585370ab20f641fe9118895307949f684ad2216132c2548b68895b184c253c3d9099614da251c80f10cd125e3098536892732940898f80891704cc35e8f8b090512163679194877707940c1c7e9247d017e0f28183141a184c9f683bb2e56017c03192f92d450eee0f2861303060eec9f6925b0592283430784850a6e14d42458493096e10c43df81e507760b240c18a0d080a0a2c307860925ee18f48df90370fda302a249d5851a4657d2245c1e5247e1acc3548673208d12160f2846f1c0911fe021943508cb3d9c0b343bba7da060c30981e507ee0eec477945d14ad0eee0c1840507750fde3f48b108307184c232861305160fdc35186ab080a4fb47a8844526762c540c143f78d561da4202828b0c260794130842508e614dc24e84cf019a0fdc528446588e614d21fbc4732bf24fb47a88535088a0abc4438364855f404c4b84183a82627ec1b240cd8642256a015c425189e0a2c0f282610d0e00ac0c1847308c60334145804d0d56184cafc860f03ca18249f6802510fa2c0c96a82c9093a38dc2d982af08ca1304533418388e600ac6278613051607941308687197e118a059cbb11a1633ac8e18d0680570334145804d189e1aac30995f90c124fb4012858307ee14dc29a802b081615742af847f0f865a8c03480b303063eac234447f8c26160c29b855f03ca102c2ae849d189e14d401595f90d560fdc066860f27da00943e58c751c321194234cb150bbe0d92232c26105520abc551840d940e0d921fbc4cd07ee3d521ecc7e708e62c4210bc5b104bd06de26783c123cd033605186130157133c052d2f90a6d028e051933b02d5028e05280a30516079426c826115ca2ddca2e8c4e814b028c309860f0516079461e82c9281623bc05292d527e6098434384d908c50296052933b2c220e3410982151c2616c42bd8a0f036d029692789c724cd028e06685b1014a4fcc06686130c1e0a2c0f282610d0e02ac051855725aa085c20a8462842f4fb4a01821703be10ec42d4217808e4fb40129403023625cc0efc2bd281502ae01180cd2e1d0296023860f0516079430493ed004a0294109821503be085c05480ab10b63864a13924f24ce0f9428786770d5644aa10bc04727da00940168145091629641ec81e988d6375a0efc04703ca4fb4012801b00da5adc2128a0c814b011c1458609106e011c9f680251386077c05280a912ca062442d41df9386276c554802d043e499c0a2895f01f6122a066c609019a037c10b40cd83d2077c4e193ed004a03340b180a2842f077c0f4804727da009420684651c5e062410b446599420b64a7a440d83d2077c4e193ed004a509c206867912bd028e051828b03ca09843438ac527e6118e2138afb2e623d7c8db919b0b3a170c02a86270e4a46842078a00884f2becb988f5f236e33345ba919a881b011ca13825f2bee3dac0164405899a1cfc2028c051c211016202855907fb184c37a43f78fba1cfc7b643f595a21bd2033c73f135e4044ab58b4c803f007c00885cf0bd22e2c9a0920f0fc238c44fc833d14362584235806687c302a440643db85d6118411687d700ee14741b18b1328c64efc3db820704024bf21eccbef0802122a1e4cabd160d0ef62e68e6c863323cc12d430fa4123c42133d3ed004a27ba132c2cd0d4227fa0c7c28f052e018455a40038006063a11fc003092508ce001929e841f000c46b41038006) (q (ReplayFast.packedGroup 6 0xbac59b85ff0faa05c4115851d006a2ca41738b3d0ac21f7c61581571a2e2ccc38c87cb0ec61d9459a95d716550b9e09592f900d60bac59b8687284a0d7c2ff86e123822d6a095d2f900d6277c095967105f20b9c6718ce719d217fc1b1854f0dc230ac5ad803d88b200f217cc9df19264be46468c9100d604acb38808d221a142411a83a707062f743bd8c8a825702348868509046a0e9c1c189df25f201ac3438e8d22e62f7422c861d016a28a46488c8d172e324cb3b86e10256581c5ad412b91ee243c94d88f9127220acb2d877918561584649406b990e01ac684940b0fd247ec046801b02e20e44095843d221a28a484d90531eaa16c4234412ba5f202343f4801b02e20ebc88682131a8e3a743e5406b80d630ac99d8d0880d72ec4095832d05f201ac1b487e9039e0ddc172846b24825054320865d117d0dde00d836916762cac59b836306ed01ae035832c86ef1f5c0ab83852d6101ae17c808d039e006c21e940b221a313c29a839d011a10f400d81710cba11e443f881320a6485403543698a12484c00d887c865b2ef40958b39044a33ec0d8801b284a32040e7836300ee0da4a0a8d1101ce0cb46959125165e0d0a196ccfb073e05c495e85870a120cb40f7959c86d3509422c82f91a5644941a1c7d702ae4efa17cc1cf257a15641ce412ba7da023417c8d2b2df64fb417c8d2b016a11d495e838327da2ef41118cfb03620e7c11a81cf02e204ac0718205065b05e40bd8cf31a421c643c5839c85f34fb467d8bbd003634c41b1851d0fae1dec521965882df108c991401b84c2264c0b78261011a1f9417c802509960ebc10a832d00361834303846b2482197436885711da62b2c2f7843c80370cb43f283af042a132c0b78261011a006c22a8d330879006e0b784cb04c20be41968c81011a006c21e41e98bd2252c4b38906803745fc2f58d332466096c5ae81e92eca006c2079036865b132c0b78261068611ac1964343a83217ac9a387e5075e085410983a9230e3aecbb285a512ba351c42f84970a621d44a0a432d82de50642f584cb268e131c3f283a925a20be4130808d1b660cb4ae7910d06d249141bb801b230653041f383431722149c598432d84c205bca0c85eb0ade132c9a384c70fca0ebc109808d273e5014281864d10be0ffc90f832d0925140e9cf816f283217ac2659347098e1f949688261011a2aac84d89850a05132e0b786830cee0be413844b78e6a18d400242f982de0984046928a82df12dc3f2826109963b740b7883d2ba21abc358932304b2096c3398425228e5d920b7c7e5075212dc26592d105f205bc1c68261011a10f491993712eca00742d89581092709e4066857282df4fb40128261011a05c41b48a4102de0e7217cc7e5075e08541d484cb0c1a12dc76e8261011a0be433c934923b6124c76e860d05f209843f283af042a48ec84d801d0cf24d2426389a3084a4b4404684850a0716c41b2828319c913c60ae8d1489df2dfc6f844cb84c202343f2965125f212b427744b7899612dc130808d0fca594497c84ef96ce4092265c66127da12dc130808d25f2295c81244b784c202343f284ad0d4e5812256d6512d8d12a608685c32c2a20144268009177d0ff633083fc894f4464390911489470a3ca958296892f17ac2e58a5c892749141b4448f800e4fb42e78ad689171e0c3c787ca88df088c1b096be840b4f6410243fd800e1ac21fbc76d25950fd6216915887bb0f7421a841322c901360b5804c87d3022c9ae43b78c4e0edc1208ac70db6211a1e8c68707a2098438d861d13590f4613086870e3618742ff83d0877717fc1dd43d185d60eee0468f34865b18743ac88552b2a07e215acc0f059109d62a3916c812b03fc04a80bc84e7306c51041e988ae487c6ad41e584b2188c7694199800e2a5a09ec70f1ec5033e0038296818f57b497286ae81471f0c38685ec80d70ad415c402ba7da00944f7867725ca01ac13a4007800e00ac05193ed051a4ceca09405fa4b6031ca1a805d10a100ae02f861307ee033c309805f07b257e43078609000e07949f680250d0e1aac235841d1c6e00ac2d98621028e3d44b14849d04c21094a55813d1cee3dfc1908fac827b46dc824887d197e0abc18a9134819f184c02f83d92bf2183c304800703ca4fb40128261019e1aac0cc8a450f9610740cc8b0307ea04f20d1d4ab236d04f623593ed084a154c09e897b003a3d441f4842683331aac58193ed004a1a1c3628425033210748b883bf0d9a16cc3108b090c8e248c42789ab1a6e3efa0ccc41d027b52ac0669158819f184c1fb805e816346a494a94aa80bf184c09e80cf00be2c0c58581e9000e1f9c91c82130ab2183c30481e527da009423786d1034616cc5d087152bda09d400d827280bf184c09e80070aae4b5424e80cf0c1e18240f293ed004a1a1c130805f141a066452890d1065a21f41e886210c4e0b242d990c9091202c452c419983ca184c09e849d04c252ac1dd90ef200606645fb872309ae44621ddc26103ca033c24e94ab0c2604f4003860f0c120c842ab92d527da00943438ff71ef20f4473b887d0c42189c16485b31ff202c44ed857a80bf033c307860903ca4fb4012868704c21aac351805f0b66188419683bb1cee2aba1ddc32120050cb67c68e7721a1033e09e860f0c12001c0f28613019e) (ReplayFast.packedGroup 6 0x44e0e890cd022610848b58415085a45948bc8627103506a6227843a8227044c0d485c9085245620d4c06f022609ac8668fb3005e2fec426881514ca105c8b241139f66044c8bb806f22f207440d48261083a12a48b541d1a19a01bc17e4113822645e41ee916b0d1a17e40e883f101b2433435881fa87e3044c1ee916b0bf201bc7d9810d219a1ac446243dd8bf201bc63b829a849b567c8b241d1822617e4866974502e221fc6844113a19a0744126916b0226098e644962a83a309348b581d120fa17e4037874d04c63ecc1608297219a2a0c655916084c709348b5810d016a17e403790cd26fe2312126c641049a17e40378c77201107462ed90cd04c645e42db94fb1232213c0e8426380de433402985bd150e098c1fa826a8537107480441a9a4963d3c0d48b8b22c2015401890cd185e044c5c4807b0b12170c401917911460f720d4c1a91f6610848b593ed0e9a174c0248557185e27da0d4c5f322f23d3c14d81a922c90a6e204916b27da3d3c0868c2f1635093620f9178835329f48664181800e04fe07e93708197173409580fd0c3103162f5846280d303140348213068e17ac10e814b0612166c003829a80d30604062828b0196101c02b83b91cd20d9409f82610bd601a412695792d0e06a4ba09162849b015c1b282611e1e09348b189b50b6a06a455687b522e9093609f826109f6313c6c091750d0619c4126804b04d901a620380c5051639a406583f1005e015c1dc83650bd6171c18b8bfb109a227c4da911f2d0e3c3c69c826d0b9e1ed4025806909fa13a46c04069880e0314065828b00ae0d94034821d0426086411d89791cf2134c3e387c5139253fc5358b491c61134e1b2813f04c20934025973104d9101e062828b0196015c1dc8213043a049459643b99cd21eac08583b8819706041b2813f019506062e680c5000e084c2f5829a81970d9494291ea818b101c2f5806904ba0d1c0c0821d042608ec04684d3018a0b9c8308315006a3cec13c8523019609ca291c08d1e7604947d1810b163a057457440c58bd60234034825d03024dc40b594cb0ac21bd439f80c5154244345ae82c889a717ac203806904ba0d1c8f595b106c9101e2f5806904ba0d1c0c09371093a14f402b8365006a148c13684d30b9e012c07e8407227914f60349371043a1734985852d8b9a14b2291c5230bd6554c034825d068e14f402b85dd1cd114f60349371043a17ac26a85cd01fa185c296caa10dd6099613282e08a4717acaa9806904ba0d1c0b58561092a00d48868b8500ad07860f081eb043d14862d0859908c5147e638816b058907a62f281e88a1f2ef45758bab25862eea283c64d0a07252c23144cb8a56524a25cd4f51542328224bc77f1a6d124e7c187ca88d30c8c2d544638c36001c30a42cf804a01147a882ce869351643d140499c3a105402484210b9e27741a4872b10b2141c9a0802508c5113e234844e891f38c425c8cdc88d321642838463934e03d221dc5cf2e6e4db430a44358eda19321f6d3f305190d264ee844e85bf012421086a9154e2522167c5cf0f4a1aa400380f5118503f63f48007011a03f20b7c5cd27ae1ee207ec00702de17cc3f780c50cf21a1c07e924d07da414c167926708e64b54617846281fb17cc3f793ed05be03ec07e8303883a051a16fc5f3000e1fbc062923b261617ac16f816f248211cc181874d1d96097476085b08607031444642df8876001c2f987ef02de0b7c0cc910d018a19e49be9611000e0c0c6c2866706c90c0e2c292d513cd0b7e0038a9705be03142e680070f710b7e2f9841d0fdd05be00386790d9e05bc16f910d13f6005400e909b091e0c0c18342df800e19e49f68d9882df001c54b8007018a19e49f68025242a05bc1718147043a173c847416f800e44342f980c50cf24c2c1678347069217343e5816f054a351c163416f84de36144b4921b077e21dc5858c2f0e9a2f845cf40c58cf24fb401287e102de001c2f986070c1a41cc21280c514360b7c387895d13e218ec9a4924d1e8a22a4164910c818b05bc30685f30fc219e49f6802505be1c3c062895d1db61b1c37c42df82de183430380070cf24fb416f84c713f233f415491ce881f1944397416f8cf235743f0816e87ff0ebc9488e0c85f3170c54d42e785f2408c173841d20390cb66568a4c85f30b9c80e8a6d05ce407422c82f9065a3fca17cc2f91e0e0b9c80e87a50d523fcc13084330b1629da17cc2f920523fcc03782e7203a09e41ff85c70b86016c81584132042162c2198435203e17a4627812b051a17cc5c543ff9fe609e4173901d14fe408420984a920550be6173901d08b217e417c8ff285cf0b9c4348f0685cf0f0c1738ff286d30a0456d432d85f23c1c186902920461a5419683690d620ffc20a83771ef50ffe81585b720461a54810862724fe4e4c48d8923123a407c918884f244258948ea8fe086ef04445b64369a052408c34a842d1ef604443838b6c865b40a407f832d205610b40458f7b160a3fa2196d3ed204658ac06c8f7b0d2a00dc3e0858f1ced0be681490230d2a01bc08982f90d6258acb928b6c85f340a48118113050e1a5421684131ef6408404d89d7102221bc17942e793b24072095c915000e3842035c16b00b500d601a801b190d00d6643812b00d60bac575806b0d0e04aca12835f25f2))) (q (ReplayFast.packedGroup 6 0x307428a8c2284df3ef4b0241d1808e010c0258b65021612ca0b2d6af014700d40b88043052e0a3400385eb0146058c7e980a3006a010c146824b052e001c0b2856512a105960b880a302c64be44438043006a0a5c0b880a302c64be443e8165074a0984025804700220744b2b962d0aea4b9421341d18146010c01a8297051a001c125895082cb05c40518163006a010c146824b052e001c2fc92f900960ebcb2882131a3205943e587190a22143c1b0853503a105963e18d4704de0d3a0b1c7e514625d944ae837304dd028e0218035052e0a342f5800702e2012c02380170026004412f81630c221f945189291042a0b849228991085a1f2c43080a30c7a115c25682b082c70ae43ef8011008600d414682970bd6097c21d800725f2011c0b192dd1856114458a899d259e0e2c0b24163808e010c0088035051a0a5c2f5825f08760ae43ef84fb002e004c1ce816308c913ee01a828d04860a5c00392f9071e30ac2288b15259e02ca15cc011008600d414682970bd6097c21d800725f205c40238013075e0ea4968821518560b8427d82b906de11447308b1507710ae600982b889f700d414b83910573148415c446588ca05aa257c4af022513a6003808e807f11a462d4037807e00dc7dd44018802115a269c43105fa158a117c16b045e25d20c5c11d0246146c0a58c6f1ffa0d1c0c544bb8fc21ab21e3c8cb06e1077e25d83c71de610bc7a981df1e423d242e086872a72248444f95b28977001c01a8f28878f0f1c33093f8878f502c15f83c70fd2392420587ee878f3d4c7a480390d0e0f1c7a544a18f964b2c2638746893f1bac50f88c083334b5429a8198893328ac24c41398272349a035d6f900d50f6699d83d888cb0e3c70343d99856342c68680351762153c1ec8d0688a32cec5758b39166e224c594444f8c7a2bca21dc03525f2521c0b8922d04863d5c8da442d886a51143264125917624dc37d8124883f15e41a043d788b2036402743d3ac5e59221dbd56b266906a61db84d7076e13641eb841f03520edc2ab83d287af0edc2ab81a90d5210a41eb841f883a280a1ebc4590d622d9a195d6d9011d06a620e842b076e0f3c208804508520edc1b695211ee62a9c16284d7059606a46c586b1065644cc044432b82e20f5c1958f751a6106a602281a90119101e1b88b66880b17644f643fb8976114436486cb19690ede02294b32b3610742158d8b0d620b2c68443b5880a36b21a0c5cd08c50a46162832106810a061db80d585020a4406a84d901aa012c9ea4281a7ae035620f8f1b21ce52ac1da910101aa439caed849f21fe0fec1da80d52bb64404873849f298e43fa06ac3b52202035487f84a1080d035606a8f31093a533206ac41f22060ed4880828127ae441c25090ff082243e420f91030b7a2dec06a8f97039e2a6a20fd0cb06460c4418d91072172435c2e684db0eb9101e9eb91068353001c75f81a887f753bc87c91050c4e52c429c95b3112e48c41fd809b16f63e5a1fac297000e1cfc1f8c5cd1b950ed61da8ffb07e2107c025878707e90fc61da8ffb23fa432c1fa84bd07e2288a1fac3f5080e441c26a83b6880f1b641fa84cf231d0fd61fa918f080e3cc4018842d220633d4ad2842d22060fd488390ff080e3cc4426889f08765684873443b87ea180c148442da1fe0fd488391fd21ce12942038a332956439a1fad0cb076a3fec1fa873f0b9a4f0418890b887eb0fd49eb90e687e3107c39f83f0880f0edc21d8043080e03ac216861f052110ee203804301d610b49ea8290885b134420fc3f521cd101e02180892a1a135400e804308ca30821facf1b2e610fc6abd86f487bb17a423143b78e2e432a1dac32121950dde77f882f221d0cb65ca8b52863f172c23142fd8f3e4d32135c16b05ce09a6278910884c70c5c85f424d863e0c7402d41fb8aca28c456a8d3e8227044c20e81d1833207ec0e841138332074408981fb84c240220e8c0352199044e08981fb03a245ac86686b10222098a089c24d02263d3c1358269082a0a6e55395f484d7044c7a7824d22d606645b395f50ab655fc1344263885a3eca126c0ff03f707448bb916b0332098c866419982263d3c866819901fe03ac06c9177192a3ecc2de96bb24a64274425808b10e25d1417941998332108c0cc866103f64564216826883f709348664199a19a07ec8ac8199049b0744844419983f6456401f9179219a044c7a7874d033226ac425925d05360bf4145917704d6352412642fd853607ec8ac874d02263d3c86681991356211c9189179051e0bf48b08e9f2c764594219954f084a3eca17ec29b051e41f40fd91590e9a044c7a790cd033226ac425925d108e48447e5849d007e45e42e180250bc2557cb19840b22ca189c91b83b7076a1dcc8bd86b9065a1b1214dc113011a3d3a0ccc261192a296c0cc856e83f710748bc90cd02263d3c8b581d10d6245dc64a8269082a4594313939303f509ae8bb917922c254cc14d916a84d343347d98269085245e48b581131e9e1d3402281d1241e155c1e9917705fa248493f826a85fb10cc45a954f04d710448b24269a2d607448bb869506ee3eca0fdc80b22c107460898f4f01d600940e8915929661e943548045000e433420881a904d210ec33d84871c6107460898f4f0e9a07443f5828b01fa15ba0e8c3c31425) (q (ReplayFast.packedGroup 6 0xd94191807e872728f43a541498d824fac169412b8e7e04ac2bc85e70bca05221bccffd09e6539a1aacf791f4212c47c8435184f6301a197c0cf22190c66b2784ba857700d40b88d7107b10ab622c83c6853b0e2c14e42a98bfe0f6a019c7e90065013e22c804e84db1184513424d8e16262210cc24d20b9036e2d380da83a300c45fd40bb804602ea022c045129100a6014871083972d5c2d941818cae48ca0b7c8c90de10596234826c81f3018c22440db8b2e17da065c407082e2a9a051c5b1002616ba025c0f91079011e096960d15b9005e23b8b670501004e00b804300960a3402380d5002a004c8098305232a092c05140178086012c14b828d0bd6033c02380d505920b2c00b801301b61f1c3df86372da21a141c9816b019618442438643097a337206dc04300960a5c146804701aa0b2402680cb1322015a065c04300960a5c14685eb009a0d0402b404b8086012c436843d0bd6004402380d5059241bc9b880150196036c24291950f7652643268b5481b70134021804b10da10f42f5801126e2032c02b404b809a012c06d888d15c903866c88a2e81b7004400a80470096013406a80db01c22b940b1835481c30b243df87c52c9e46445728355145e0b6c18c40db808e0354164804d0086012c00a801101b61efc3e2906f028e1d641de816481b7011c06a82c9009a010c02580150022038409f861d0eb2465402b84c70bd2036c5bc413f827e051a070c04701aa0134021801501c205bca4c8165a32a015a070c04d002a060206ac04d0086012c00a80d501c22d7c076816503031cfc3a087390e6e124c02b41658cd20384021804d01aa17cc4e585cb0ade10f46618b5f0bf233040c081652d5e30620c0c46122cd05963208697125e23f4b078665198d038606a80430b96033c6e58017051a17ac0708655092a1f9450d40e181aa010c2e580cf1b961cfc130804d00962b941918d2c81ab010c43682970cc2108c0268043008e035409692f918f1015e234805681b75cc485940a38b5240da026c0a30086011c06d96af280a4be40b29605009a04b40c080e10f9a0b2a0c0cc79274227da070c64100860594b0292f901465014b5780db03a2038477a404d80860594b0292f901465014b5780db009a011c22c8181039608648098f1c843301340c081cb008611640b2960501465014b5780db008e005c00981d1273e0e341bc83a7055a084c15d418188b2010c0b2960525f2028ca0296af01b6013400881810c82086422381631de908660c0845900860594b0292f901465014b5780db002207449cf838d17b21594a0583a7042a13b20e8d2f91e39060602380a301b6010c0b2960508b20b2c1c692f9280a5abc78e4165a5f2036c02680a30086012c023801500220ffc109816502c61874a4c80ed028e465456f818082cb1f1c3df87c516be0d444e4831881db172c3dc40db8146036c32a80a3008e00440098015002e0134021828d052e036c8af85eb000e3f4c10c8165149a03b40e89581260a2aaa137cdf116e20ba46ac41d1809a010c14680db052e17ac00397651fa503b61258017002a004407681d11c05086612582bf0c66546c3b680ed06fa074610c81f881b7010c14b8165009a0a3412580a3008e004c06d8521159d036e05180470592010c14b828d0bd6013430880db0c6e169206dc043052e013438780a3008e0b2c146824b00260b24b7985eb002e40dc526816b090e036a026c04d014636ec8de40db89861b5a026c0db0086011c008828d052e17ac12f9173009a116402180db052e09bc14685eb063e55f4008825f0146011c16482a505960e0c003816504c2054c51f8acd1516241462c81b116b235cc1ac81d0809b004402180db052e0a342f5825f0146011c137831f05920a9400381652afa01345668c27259e1184b4d404d808e010c06d829704de0a342f5831f0096004412f80072ad647d41a0852102ca09840268453294a11a4558404d8026411c026426f81b6010c14b8011051a17ac12f80a3273e010c06d8297000e004414685eb04be011c1548459025a2d9c13793468553005418280db00860a5c0038011051a17ac12f82cd04c2028c025804705520a64164934713d60ac423b83e9065e10b408583111f4d10b67ad89ab108e48bc15084171ec90fa623b83e91e820c447a643e987d23eec7e385c92e810fa6b5d85c922ae0ee618891308553010c06d8297000e004414685eb04be0984051804b008e0aa4164934713d60ac423b90a11f123c9485285c902165d02158c1dd07d10aa606d8043052e004414685eb04be09be02182970c22005c05182a9147a0a34b6881650bd61f940b584cf0941036e05180430096011c00a801102a65abc97c826f280a10b416582c907060e3414c830508a2115c06d87e5290e0ebc1098c79168211942598afd05620ee429384c92ce912ce14c84b302f213f427d8b1f020632ca27eccb902062c9227dc2991066599c58c810b16c912ce6548caf1066328a232cb41123e0d5c6578ca31066305206dd40525f25abc333846508b24b3c09680da88cb199c66b8b41196e305c28e96830ef632ba22bc495014511460a3909b04ae272443f442d8022028cb57804b008609bc2168667280a4be45a98f42885b501497c96af1462521c948838d057e08544a78147057331e478e42b1983e) (ReplayFast.packedGroup 6 0xe4468e41078a5e3ffa04fc26105ce11843ec8bed0e360e8c33682e901ca0ac4435892f0d824aec1498699013e18a42db85db056e041c0d781b105461814910885c856f0d5c6c142b181ca0ba423088fd10423c440ce811885270ac4174866d0fca1b041218301145e084c1d582930eb90ac62978aaa85271844297931284eb4be46e78a3116d24be45f6977701da09d41c68d0084eb05ac62f83831ba21c343f282751b0a11e4933850907ca0bd478888f5111236540d8836b0e9e1eb43e586831a9e0ba4072823e84eb2fb412783831ba211843ec8bed03625e12127cd7502ae0d5c173424d8c662a44b738dd68473093ca0c420d89e22b9a06dc5a304a6036a0e5c423050105be6708d0717622cb468680e50456218c2c0412987160832076c69d15a62c3206ac5cf07b9032e3b0875f149a2b22058cb0319d9011e41e8cc48067011c21480328113341c6868bb128ea3412025ccd3083644ca023c429008e457c044804b0fd206ea035c3d300d502263f2804b875e0854b28915f186a344c058804b011218b432886330f4e13b4650828c8163457c0588661037502c61d4832f0f121e02044c3af042a59448af8c351a26012c2d085a90c6218b432a865114c221644a880168097032c0028152806710bc2118047025a00940198587082e443433086550cc6012c3f280cb02a61e645c1894b16b9012e076808906ee2d9c0258c7881132fdc5788b9d07a22fd2023c04705fa05bc2118587082e0224a4387e5011a00941d78213042a103c13080251b460eb4058885916ce58a40398c30816328643764089808e0bf401984230b0e105c21780d51b460eb453c8089200200d41308129074a02c40278a68825309842c39651016103562f986512102502c32c933b0fd226f41ce844d0f9e0ebc999818f04260bfc75040b1a38221f40584089863e161c2b283a719ee09d410a801714be2542023c423085e105c01982fd008e009433186550cc205bc0468089298e001406587c90af2035478b8e15057e021c11c40d5811a09842c394ed25aa18ac5b38c3081971f941c94089884610bc20b803305fa011c7a886610b0e02240088a691586101c1c6862b066201fc1f5921b249e0c12044c423085e105c01982fd008e009432a866302a6496c7a8808d0cc2161c04489e300c6018455380cb211e005c06a83a903f61ef4b5b819881ab098415f828f016223742a08510808f161c3c994870116594455d960d11b6274411a857504c20214ab380470f7a2b04027848d189e207c05840338846161c21781cb0abe136c01980d5025208d4ad4804f007d04a621184170396130c0198661085e15742a6855f09b61954331812901aa5042094c12d004a054c6e5812882a71f944304129825a054c2c38749025209345b3887b193637cc6f28deb18d237bc3e886f6849b04b401280d50b0e33dc3158453057e3f1414b8271052634bc3338f4282531d24140890926c900ce0e584db0aba130c2118417085e00cca4387e51c6227e419e87490e8e2aac8e7824d1b521c248fa8a73007d00ce01985f3121900ce2c3812927da1fa401986b50502242433b94528253368c2d682b101165944096960d11b64aa411a8793008e1ef4493812910ee5a7a158c587239e09d43158fc515820a5a13acb6710f6342a0b7c49d02de072e0b581f525b907063dd83a882df12742118587082e07043cf816f0caa198c1cb838d0ac6072c94894870fca08440128861298e4e142a341cb8f3e127437a83bf243601fa0b7c1c10f3e12742118587082e072c32890810e5e196499d87e90066158c1d78b7d042205ba0e5c1c1093a108c2c381cb290e1f949688c2b03b6470482b81591761072e3cf849d084636ac5be8d09093a1e247ee92950d2a417a0e0c1c1093a108c2c382fd1462502c2b28dab1b4612bc18f8d0b238221d20e0c49d0846161c20b842f0cc2199433185652d5e28c41d384d319ee2c0c1088b6702de4a52002c5cd000e0db41db860b0e6a1cec39f897f08a2072c0128a4d000a1b2413a84230516001c15b860b075e084c10a967505ba07041cd84170c5509d613080070b9a0db41db873f0e6a1cec70484510396182c4bf802514360a3454482b7010e293436484ff08464be413a80250852105c0fa917d07f61b7c5b38a0084eb00941d78211082e09d20e5c0070b9a0db41db87350e7638244bf860b01d65c941588c3508da072a0e0c1c107d91146003836d14620eda1b6c0070c9e19943cd836d113111261cc865e86c71b943ab838728450d0e33e8e310d02121a172cb871e690aa65b88ded17f20b946f884611e220aa447a8cc725421144222923d048635641378fb085cb2fe46f68c6b05ca331c224845124ce0d840ab80a305cd0b963f487d700ee0b946ac834308b219844d1434386c60d0a172c2e5271a49dc6e440d1a5f21c6c6f693ed1be203442b28d0d2d5e0e3463583bd1b41111e6f6851d088d114638d8c508893116422e86450cee3722223c361022510de02693d4885b52e41fa44158ece1dac591400ba1b6002c86a423383621d5c11943ff9ea211fa1f4d69b1802044a16fc41505bd0d6e23a887c84ff09fc018926f0fee10dc423835b2e9d07860f085b0865b17a418f429385260cb21edd3ed2d190f1e29a8112877b08ac2be929d15b10d96a0b946280ff))))) (q (q (q (ReplayFast.packedGroup 6 0xa0401a8039235a0a5c0f38032819b0a040019084815b02840018281006a0a5c8ab808304c202b438d91ab233217644f6831b062200dc8c0829f226102b60268061047605c42fa93f32c52336c0a1899f087650d2050c0bd22ad000e1408035019a4284041915705163d6c061884d102a00c400181cf25ba536c0fb8fba80070a0401a80071a12000c056808325f2590405091ad0b86455c1458f5b0186212c92e80cd214254fc423922f1856089cb0788f7253630acb358f5b040606540ce8a9f23524b5c0db8fba8007020c1408035014246b42e1915705163d6c061884b24ba0334850953f109a20544239231245e00c475480ff1576035ca828c2b0832467c5f382a12a6e4ae407481b114764be45dd819b0005028606690a1050200d4041915705163d6c061884d102a105c217919f1f7602844eb40cd850200d400380cd015a0a0454884312b6e02a40418035233e0a2c7ad91ad14fa0344a43852081a302b414080350106455c0038d0905161b9c97c82032c822eaca268aea819b172c17e95988187074419185c3017f46bc00291ac815b0a040b880ad042a0b840418035049610ec1458f5b22ae02fc10182d91f76042c83840bf850205c410a82e10876020c01a828b1eb6455c575810b1f760b6405ec321208502b60418281006a092c8ab92911629020e140817101060b8c10a821d01ee0a048ab83212086013405683b881070a0401a8083015e001c4a840af81d60a32041c281051e00d201cc641050246ac3589626803f2e2c00f88ed1db500b6211802d02420b24a43835b290e11b423a89df00725abc22c8123074e0e3405780bd031603ac04189090a6a29bc54640bda7da2fd41b09150815f24146f5408382460e9c01c838d13be11b423a808317e62b3453783610331020e09183a700720e34b5789df08b2020c5fc8bdf01375aac5c7408382460e9c01c838d2d5e277c2368475005a048422c806f01a220d40418a3f01175aac6b9408394de14d401982c880730234075956708da11d401680850242048c22c806f27da00e421d8d091762342c6708d0719fe277c1d3965101a220d4b3b83830f7a1eec67588f5111222e49db83ef010617c457a8cf905ea3ff40d5948c810700b40468121023a048c51281c315b900e601681a7011a11b423a818b08b203ac9f68d0b121214d40418d5517ea37146f49677018623d401c8d7a810711d4683846d005a069c23a818b01d6023468589090a6a11645d88ce119fe116c06188f519d600e69508f3d088900b620e808b011a098409080ff081603bc016803921ca026c15b4039805a0334075847501164fb468480390936521c43e403988ea1bcc0758123023a048404680850316033421d80ef011616e411e826101fe133ca439697074e0dd44ed8093025d00b607780cd01d60234042818b011616e423a823d01fe00e4057843b005a020c1e588a1102e02f404982b3144a3ff44ed94870a69020e0d1802d819a02bc077803901d6048c08e808d010a020c0c5840b011616e423a826101fe02fc0168093017a205442689aa805b08f40168125029a0efa05fc43b007208f407f83cb1142205c05e80bf0126073c01691bb029a3b640e289df0ac502be0578183011902be08e808d010a062c24e814b015e08bc50540af847a023408e8123029a0de405786fa8297127408e808d010a062c1178b7c81df048407781db02963e420edc0ef093a033423a808b024203ac9f681db03c63f64b138fd683c703bc0d1c49d08ea1bca0a5c49d031602340428121023a048c1aa8fa112aa078c25584a51f360de47cc40ef819a022c0468261024203ac9f68d0929560b72066c08b01de052c5d28a55019904be8a9943f017903362058121023a5ca40118093031603ac2dc846d011a098409193ed01fe1adc8a980cd0aba154c3cb8499025e068c05e8aef0819033608e81230d6e024c0c580eb0b720234130812101fe4a44066849d041903368a981a3017a033415394ab1efd03360668fb6854f52ac1928fac8347454ca1f414b8246047411e808d010a020c016814b024a062c03f40ef811a062c04580eb0bae08f40418085023a048c15380ef005a052c0a691bf2ca1062e4ef94870af211b423a86f5099a130426d8423083a023413080eb27da59443de873325aa044c57d818b1a120c84858418b93be521c37a84cd0846048423a84c10af211b4b2887bd0e664b540468261083a12740d180eb15f6136c8a9854d0abe021407f82c903160c04742809322860bcc4398815113e02f41e68fbe86034fb48a183e885bb3e447e0868f1f850ade87784971f210ac61908311202d02b60a18aa9015a2372151d001053e015a149c0dd269a571213ac7bd1ed1093e30587350e76019c11e8cad0c8504ae6098b1280cf0ed4003812b004a019a095c12b0e7e4adc8ff42039eb6065482141d78cda1f5434d41d38ade10f20d7c06503c1041e3879232813f5ddc04f8c5e81db01dc1a6409fa5f25ddc5f680ed16d209d46e7816b02ae3744173809f0a16027c23087d917da3c4447c88fb1056481c0d781d7199205ec0d081d30216041a0e9c15b0e8600d466781cd873228c20d7c203040e06840808940813f0b9c2308bed013e353c518923d039a0adc2898f1111f223dc415929b0342041c1c1810b2d5a074c0d8824f273e) (ReplayFast.packedGroup 6 0xe605f817112a234245d89419047242ec9a38ceb01ee470468380390fb25ddc3f28c2b11be142429f84a081ef02fc5d88951217633ac0bc8b2d045234246818d0b0faa1c0468d8cee817f024c85d93ef017e03dc681919d280a2dac5f9844b1af2366c6328bb502f20d5c08140f7817e024c9f790bb01fe03dc06b40ff8ac236ec56640f7a5f22dac6bc8d9b1bd603be4138c6481af2fcc5fb977d186d02fe04993ef217615dc05f8af10b2a2f7c11680e9233a50145c7823717f102fe04993470532506412193ef217602fc06b8b4b16b205e41ab88d305ee2dbc19f919d280a22045838b7111164e6a06bc09321764fbca0c8243017e15dc23080d701d35014b578a8c81af024c85d93ef2832090c05f934704721a0c07d919d280a4ad447c882b1106035c6bf8c4d2d1e35ca06bc7e502f20d5c4ea8e0f068a522404f82f70942149c6cb40bf96da35ec6ce817906ae0bdc19f8885105a02fc6f79777280a13bc63340bf9996470a049c093280a09ba049c093012b4be405e40938fa6477c11585770ee65abc04a81570a9e02fc518838d01262dfcb5594090efa0bd434997651af502feb498c26817b37a488d8b6a812b2c1c63382e9187d024e6ce8b5905d2350a01dc0d9005a04b401680d7000610a4075802d01ae000c01d80ff01263f448eb85bd14f602fa049c0eb005a035c001803b01fe10440498fcf1c8a471a049c02d01ae000c2088079208a00ecad2884b24ba024c05e8fc8812700b406b803b00f2000c82295a510964974438884d102a16dc20893ed01fe29ec66a8095092e41440e7823d01260a04046960d11b61a3c8d992810df60b34310903702a212fc57140d790d20364016812c81a34b541e3402d8aca00b406b80e901a20e34b5789df08ea116414b8f1c81a3035c01680d1052a59443de8235084a595cb168575290e107423a8c4f15ee2ec40778d0b06c2044c7c5879481df11d4a4396510f7a00b42129657046a58b42ba80d701a20a546278af70486277c1c1845901de46d461e80892dba044a077cbb113be521c23a845927da589c61e925f1a0e2d6c68540d193be08d401684252cae58b42ba917301d2521c23a845927da00d48868509173a33041158a8101a103a651480d7a90e4fb430e8423083a11d40168261051a035c581853708da313c212842681af03a401680d70b9a0a34b2887bd046a10742368c4f1d8a109426196572c5a14145b19015069d03a601680d7051a11b4627855f0b9a59443de8261046a107423a84252cae58b45b18af72d460d3c57d84df009a56a206bc02d27da06ea068c12b198503361a88f76818705c414040bf8822472203cc04b00f2000a05ecd49050102ce2ab94d280f313649eb8281086e2e8a004c0790012275a056c5cf018902862e7846280c7385c06c972a80971afc001401f803e035201dc261011a28ca001c00322ae0c8c190831b062246bc82191812d2a44c201bc00326fe00dc00182810076012cb3f915713d60afc066404b807646ac0258fbb059a0bbc140404b806e012c5598003007646ac140803705e259fc0318261235a16dc1668f5b006243a2031c03705020f5466182871eb500ee8ab803b006e012c14b8063286a02f201dd1ab006e0a041ea8d331eb6420c8ab840304fd00de0018281007600dc05091ab26fe59fc13d8cc2814300ec046915700760a047ad8283014246a40ce8b9c814302fc8ab4037807600dc00180a10b9602b43298181135102b605085cb000600ec01b804b050218742b794052d5e4be400d9197168e00cc64e8b99162e1f4c28488df183102868ab8003007600dc025828123564dfc1428471163500ee00183fd22ae02b41308037000602cc066838d158200eca8583b8807700dc23c80c30e36266cbb280a12b2e00ec82140c3a5f2012c14085110a6a46a2059c0ad006e0a043f580b307520e9c13a81fa8167012c19083ff208502b613080ad235a170c7ad80310482213440482972332455ca7880bf235102b614b80050166455a01bc0ad006e4664025800322ae030c3c680411ea20a2c46e82bd019b0c6c8c040c3a2ae09841408f5b052e00c4061884d101253c48d49157017e0a5a056c08d1eb600c4140915704ee00dc8cc80ad235a170c0e8884d1092202491094f12e8646a48d580bf80ce02ce19191ae815b000c16182c11a1d00de01b828122ae09dc7dd804b015a3d6c0858b1a815b023401bc0b30502455c13b80371f760b348cc804b015a46ac20180a11b260a5cad28e0b0e4e211c42588492352233443892212a5e59fc34581e70ba2410c176810f22ae1c9c8d4871d1c16012c0018ea92d5e501497c907b234e04cc29a89a50a6e1384154859f093a1202056c28104ee0b3405640b3a3320a0401b915704ee1c6c050828122ae09dc01b8fbb059a000cb57939f280a4be405980ad815a0904423884b242221c4aaf82ed2106042c1458f5a81670a0413b8f1c815b170c2e380be8143466420291aa81074f749498e788097000c57f8003046a03fc1408261290e159478c838d009603ac20180832cfe0b0c15f8cd88107455c9f683db2d3646a429a855114dd012eb9280028073090c01a8951049602ca001c28101a210ec06680ad0142020c0018035007246b414b806102e24be44ef887d1b4646a412f804b07ca3ee2068c0a10006)) (q (ReplayFast.packedGroup 6 0x3634a4b845900c21f84ab189d32946273453a8edd0872142433984870a5e063c074801902dd01869f6808f000e0a3c030832b007e525c6c680b104c2036c0128a932c2224fc3f4887f042649040c78d6f15ee2bec3bb89b3149103a60c7919124cd036e23980da81bf525c3a540dba7da13a405840d7807e1fba064c267007e1aca05fd419002d02f62358dc6816300fc358408b88be2faa01fc0330cc24be405e809f08b2022c20b976d01621974b0882132d460c6401f96e3138902f6058809f08b257ba058c659000e1a7c3528507011a10a43e180070d3e194432c93ed004a051c3dc8e9513e25d9455f409f8846024a04ac5a304a647d2049c01b0501022e04580070125022e046808b0852119a049c5010117022c046867708d61912045c0cf0cee024c04585cb0d4a141c196862f1d2a038442a80948127024c69980958852051a049c08b09ea0f9ca0c84f707c621541a7846b26fe505417f83f2811719849f691cf012a0f94049846b0115024e9f98092811702541f285f30cc242ec126808b27da009406d924f24ce38bc36a809f0b6618c46eb821b274a0c2a04fc5f32bde09449f685d122be50d456140958126313ca7a80fb08d6105c6eb408b8be602549bf87cf012a024c9f9808b082e3f1204acdb52ebe024e2f9828e811717cc2fa8c4f0cee13e4570846b2ac6022c3f383f309121b2400d80b081172c846274089803a269c1f5407b85220c6c19382e6807f116401f852b011201ec04593ed0aba27d2045c55d1905022601f852b0112157c64f4089807e14ac9f6855f079101ee01f84cd0a560224343807a811314ac284808901161ac403d408b8c820c645db8b671bd2088c77183831135022618c854d1bc501eea438b66807f006c3768d5d0aae521c00b4037807e006c87690e30bb200dc38d90f1145218144888917114620240448f2d052e0154aa880311986117c03d4089803601cc1908ff715820184a1a8073011a559c00d90ed0e3643c487185d91452181448c884f06423fdc04496151f210226064881880e7006c862403f80364fb43f086b52bde009433a8673181a121c99d816b04d23fda01cc17502ee1fea00dc01b0aca006c9f689df290e4be40108d09176234346858d07007230ac1c78cf9007a02fa01cc01b17624be468394871a16277c2a78d0c80434be411a83d70075006e01f8039004200d404787e903aa502c97c9405071a01cc044801b087a22340688bc92465022678e8459268627da039d37f1452116478e403f8072008401a92f9273e023c3f481d528165844a02821526920af415f8a930fde116420e8f1d0036223461381df0216309201cc039004200d401f8b1b05d232640398cc525f231e4660803505d232649cf8cb10112158466380bf173902266608cb1183206c41c296b31e3a157465e4073a73e467497c9405057100fe01c82eb004200d4138939f16b24be4a0296af16d62dc4583803f05325d248e8403fad5e2c1ca028b7125f22dac9cf8b59268e2d9cb5540399a1200846618271273e367401c9347280a37c497c96af1bd22d9cb9a40399a1200846618271273e367400d8def007237c42b0977d18ce2be46f48bf52d160ef201ccd090042330c138939f1b3a0e1c6848021198609c49cf8d9d0eae0a6400d8def16da01cc447888911fa00e44a18111007e319cb558865026237a2039d39b26ee319c2aa8de280732db46848021198609c49cf8d9d003637bc47e8839007200fc63382252a7500fe6dd8de92cee2fd201ccd090042330c138939f1b3a2db408a953b18ce0e5c04680df0a490086010803928160e0c68184390fd2001c01f82bb1762341cae88d0d08b2190461d80890a9a340201fc021007200643f4850d0cc2001c6c6818e80334a441098d030872502c3f48007004a28b4bb2870f133641dc12886cb003200fc1c68a3724363634524846b0dde19fa01fc1711bba210a01cc0210fd2001c01295f9127e5844a0582130072357c1ec86530cb60d2c849908e8073008497c940b0fd22c4422c8039071a3f5201cd2f901d23f52010c073007200840458093007e4af41c68391071e342c6758c2b1a1a1ecc6d78cf10a923412049d2f9011601cc01c802116d635e46838deb1b3603fc077408b80e600e40108d032eee2dac6bc803f18ca05e41ab808b1b3501ce010923d012900fe05e939f1a0d00e601091df17622fcc91e939f1a06035a010c021007e024c91e939f00722fdc619940517f100e601f8093273e48f401080390aee2d9c039809f1afa35ec5a5851d06c259dc47c88f710564a6c05f8d7f0ac2069462640bfacee23dc48788f912720d8428e83870dc21de43478b5a813f00e42bb8b67004200fc049923d273e01cc0bc83572d062dbc0458c690ac231441b18dd28117055c1c2810280e7367cb418d72807f008401c857716ce25445d88d0b247a401a010ca312eee01cca02838d00422fd45788bdf171e5a3c5fc402180e6024c91e8a31071a5014bbb80390aee2d9c23b8021189a319c62e8c5518d60d5c33587d905ee1d5ca0e912118723182010c073012648f4518838d280a00e42bb8b6708ee00840458d7e8043055c94882152eee05e41ab8c0905ce027c0518021007d01ce948821504265ddc01c857716ce05c44a88d09176230ac91e82e30fb233ac627807311bd) (q (ReplayFast.packedGroup 6 0x4c01f8175013d004e0198013006e50148ff4037807e00dc00d808d0cc603c40a781ca81e300fc0e9886c806f108c019801301e2019c39e842d04c25cc401b4013807e006c00b90010026015c39b8143057e059c07a89c1028207ac0de8119043d071e34196ea8347006c00b41958256005a0b6cd6b188a0e2c067401180221342093c305060e0074aad405d82c6078484d4045807e3b7426382c8800f1e9414586a92832001c2e794b301de011416f8127024a0174305810f0b521c2437584cb02da104c2048455034640dc0ba80c282db1aa420e81c6821f043c0958400824f05b402e81270329046e1d180e503d9008e0098a170046046a0eecbf9198e01dc07f40ab81561d040038a9723fa051c2f584cf0d6619e4a86825a80b35cc48774021804201620edc021065507660108594817f008405f4025804a0d0a0e8c021156d05be010816e82a700940a941c780420a6a065c0250195071601083fe8387009420a41bb8042295a0dbc021036d06d601081e6802f008400b41ab804a127a0d3c02507ed0696010850e834700942474199804a10d20cac021059d064e01083e0831f009425b405f8042017a0c6c0212b99062e0108894830700842514181804a07920bbc02110a505d601091c082e70084400416d804257d20acc0210f1905460108f5081eb009407a414f804231e20a6c0210781052e01089f6812300840484145804229ca09ec025143504d60108a70826700944f841318042573a097c025090d04b60128a4a8257009450f41258042496a091c021244904860108b66823f0084406411d8042500a08cc02513c1045e0108476822b008459e411180422cea087c0250b65041e0108b00820b008459340ff80422dc2074c0211635034e0108af08177008459640af80422cfa041c021166900f60108b4480770084576402d80422d0a012c0250043159407f802125f203a401d802d046a277cb28812d186a00f414b80af01063f7c3de80d301760e7207fca9501fd040e151873681ff28a40108c8681f3019c1d840df807e037a07bc2b1161d03c6033828e808f24243a4804681df00ec405400b8016294a075c085001d03660838996819f006c79540b78fc200fcab192cb264604f2013c0270fba1e741d44027807e02dc22487dd2ba24be401f8a750f4202c400c841d0aba56c429b802716fa2fb205bd34d0732001c046910d006a1a44800405996fa016204dc4590053024c239809b005202145fe8c86813700a404281d5281650141c68f1d016e026c1ae8bf881370d7404d8bf2816f0d745ef408f9be6111c5fc4029a67600a4042801b01d2023c05b80cf280a502cbb28f2901460e343fa82e702ae293c5fc40cf810a03a4ae7808501d2023c05ec01b1e5102de042808f003633045b5932117e500a6042801b01d202f46608b6b18ca37ac112808f17e601dc05b881d10564dbc6ec8719019e112c1ca8f030a122c0c009802902cd033e68380bd810a02f463480e9160e08b400d87f501d62e3a05ec01b0126033c06c80bd17ee03bc47d920708d62fac9e780b50ea62fe41b386e1160652542a68bf081df2fdc3eb935e817b033c06c808501d2023c113801b01de331403b81571e06004c0b38145017a2074415853b0a123f6a05ec01b01264a3c05e40ef81b2089c042801b007e59dc28e88f911f620ac90380eb00ee3d0c2378207022e02d43a840ebacee23ec903836481b303a4a028c26819f021400d80e9165a21f45d88d0b2b9e1f5ca318209277d02de00d928f012611ac6e140a5861201fa042c019019d003e97c8de9001e37c4a028d08801f2fd40078dd1010a319c0ac822b029e23dc94d8a9f1b3a319c5fa800f0716147c1c68d08810b02148ce8d08810b37bc5fa8361001e2fd4a0380a50225003e2a68de3001e06cc2af8c66801f155c007855d010a02dc01d802d025a15941c181f701b102dea4383da810b0214007cd090aae15746f88b6d01d6157c633809316ce15346f181b31bd208b43e9849d016e355400783a301ca03bc94c93fb01e206d410289bb1e0a16fc35e813509ca49ec46a848281e3319c2ae838b1be103be11688f110760e2c0ec40b7a73e114c9a38d9d07de0a641c4811e801f15746f88b6d01d6157c6338093020a155c6f4854d1bc606cc1168d550746003c0f7883117ea153414e8de2801f155c6f4855f18ce15746f88b6d045a03ac049845d016e02e40828d55001e071c284817317ea05ecb458193031a376cb3a84c305cd003e1d1854d1bc6157c63381b30aae37a42ae8df10fa62a3c00d88f511ee4a8447581ef121e4a649fd8135001e05dc5fa400f943a003ca5088b712560fe433782d281d7155c6f48b6d045a15346f1855d1be21d543e98a8f0036116423b93a30abe10cc47a88fb1202319c95088eb240e06cc2a196ab27f634246ce892b273e35541d180e505a207b408b811905a6014c09a80b7017219bc8b440d99bd2319c4dd8df0810b00b401d8956809f05b4885403b810a0364042804f0075021697c808d01d202140ee82ac810b03a41b880f1005a021411a804f0aa24fcc5d380f8810b0214074837101e203ac0168235009e1594b2887bf0e5650ec56093f3089e3282027c23525f2013a074c02d0125036e00d90dc80c300fc53a4019a7da023c0038f5101b6009401f806f0162) (ReplayFast.packedGroup 6 0x4d2036c00d150901960068c0e80c30034090405d801a186202cc00d179d01560068bda80a700346b6402d801a00b2027c00d1acd01160068c46807f1dd406d402783b6009c8678323222d009e006886d052e330c01384290d1a000201ac2cb25ba00d44f48c2b071605ac2ae8d0c806b40340268218805f003430e4029801a045a011c00d03b1005e00680168043008401180290d220b1a011c02303e606da014c023031a006c03387368047008400d8010804319a40094019a95612740bb401180220ca400c86911f1d006600883170db200042e180190042180c79390bd02be1d6c1b481cf05022a6c20490b680430064008832317510066006801106461b6402b8143017a00641308759232a04c200cd1fd15c90046000801100323ce4010827d21a500866968f3923fa445c1b4802680334f5c006806710da0a5c661800100320a0425482e48033019c43680192e623cb200cc00d00ce21b414b8cc3148e5cc40008d3710924884425925d109a2024423923109aa019c2e190ed0d120064872862705f246c432581cf0a721dccb11401980ce43b48628e7b08b248441f7801921c6567c22183e520da47cc0298249066642d200cc8a300aa530ca8895510ffa05ec0cd80e702720b5a008ca470002170c7788fa100ce3e74120884d113e561c4898f9080030004010801909aa44640088f370652071486f4019803244640088f37004200040338183011900660088f370042010c9ea82628003004479b9111003243bc00080ef21ed0006888801921de0084027911109c6004479b801921de001c88a802322321c7c51a830d0001008e8888019005e43ba00cc0192232004479b8021011a52fc13086712215004601090d100464444014803520ea00441888603217d00a6868802900de033401084a727ae016201ac023222201bc014829721a200c406691150042331401a90f70bb20c8c9f391192b0e43ba01ac06f00520a5c01088551a66313c9a382db02c5008e0378029052e434451a8031019a4454010850908fa1c9c144878120ea331487b806d10aa34cc376870f0045004687780351f3e00a403780cd222a00440dc4035805201bc066842b00b100be9eb802080534344014827d00b100a69fb8020804f10741404021a0060c84868401986464342008c5db02020424086802f00a63a0c75590ef07664f9c489963102fe1f5444b9211288e091c0bc943d125224bc44181ff1a8204dc04b400d801a004404d400d802202140468019001a199c42a80bd0042009c0428687145241840b9810b0191009e97c800d010a199c06880190022502c0138c7b04ad009e0c381ae80430034042808d0cce02f400c940b004200fc093836f059204c2008c0850032502c00694990bd60d04008825d2d3234f400e81e1014900460088019004e0954042800d015a526404692f9004200fc16482a50052565403a813e8053003400c85eb06820122013c085001a00642f583412816006c9b89233030a009a00cc0290162006418140298032051c20e8019028e003405086750395007e01a9000802300a497c87e9037a06ea006c08500320044886800d003e051c015d1fd016d007e00c800d0022007c042910d00ce28c400d923301b24dc41a3802780ca0784800401f810a443439c8a31004e1f8433c81332da500460068a31010a006c3f09611071a084c10a8011003e19e4060809d00ba2614122401fac220854518838d0042021401f923326e251c404e40118fc206f4518838d03aa006401392f9010a10f40a58f1c801b006400880270fc24be40428c7b003e5844a0581ab031e037c0308213071a19cc097852f138a2f24552800c803f0214643801910d9004600c87e1003e50bc7678045028e00fc06f8011018d007e0228147003e19dc06a802a808b1f840de8c4e803f00840a3801f008a03e200fc7e1010a007c0de80d4819300843438faf0e063ed2010c085011a0082055c2bd2b6d026e04d80b08043008421289cd015602de033804980364002010c021084a1f844b68021084a01240a387e10c1a181c70e86d1027901263f0808501ae02dc306923301b21c3c3a386cb0191008600d8021028e01242f583410205012605884590042051c042801b005226e4333885517fe04ec06840218042021421083cf012602c40c084630a0601243f388130295008607e8425003605240428147032a06044d087e703be156c01080851a66152c8c6853282934cec29b8021828e02c42f58085027e25641a0802081fb387445e40c180ce03f2031c06300bd01ce06080728177342467f845f0175030605e809f800e076a04ecc290bd61fa4387895d2eca18342d286d304ca059a03ad2672eca14d2038c66d01ca0e8c116916f0066240c961809f11ea2404038807525424aec3608629013200e404e80c106a500e610781ef288e00e442b40c181ca06c40d6814880fb18a404c802f00fa1fc44018807245e210406082fb0921079e935916f0f621cc20f2c79d0fb60ea20f1c17d0afd077e06b93868057173c01541d3807e10fa055c03f0155035637f80d4839700fc47f41bd807e49020d5c03f0d5d065601f8a0c831f00fc76e4181807e36220b3c5eb0301056e2ef807e828317340d540f58e76063a078c2670329027e230830f02b500de97c8012806711847ac8f108027)))) (q (q (ReplayFast.packedGroup 6 0x6c0468a310aee0004799833b1aa2130c78b4015802a006c1cb8017011a155c5f483c4802f32640468bcd06ba02f200ad2bd002a467404681cd02d9005695e804f0036326401c8d68801f1184057400d822600441734007800e00ac7744007800e028420e8092800f00ac00685cf000e003c063828d0095003e015800d0b9e001c06a828d1dd2501439d92911462006c02e8017042a0e340f4400da7ee02dc9fb8049001a4fcc62785cf013a02b425c80e1249e1b2c262812b169e070c460400d883a003403383c30076173c056809d001a4fdc033807f1586003c215842905924be4050400f80ce17ac1b78349005e0194326400d802a00342e780ad0bd62ae4bb284d70eb9003600a800f00a2009400680c280a31f1405685cf038e0504add40258b9e027400280ad0bd64fdc0588e1d0dd605140128b9313c9003e2e7809d002a001405685eb27ee001c46084c701ea003c0d3903d00a20b2470e814507bd014605681e527ee001c2e785eb019a00341bb80d3175a2ecc5e08baf25225ddc55c866b01ce1f441108c2b0706014200ac01500aa5164006809280ab001c9fb80ad002a2aac71885eb18ae00341bb8bb0802b02b455580ad1c624fdc03f85eb00aa282400a4055878600ea00ac0ad00c210a403a80b30fc6387400a82ae801f17ac08980bd05ce01a40cb80810036003c0698e1b01160a02025c08502a500ee01d8934807f00cc007803f0bfe029201fc94d007e1ca2010c3111e7d004600d8001836a012c2c18021006e21b4008842b0001012e0098021036a012c14b828110da026a025c1b5084a0042010c1b5004100ee0258a68805f032c31d812d0ee100a6518802e803f00a4643803b071e074400f806710d9007e014801e80771f3c014c05b071e0e440a6802925f21f94b87803b034e4dac02a838100d62aac98982ff12ba17340b880f080d75d344e740558326056c0df824f0f0100ee014936b00b6062c1c7839100520534b87803b07ea01540cc8171054501563f2899b1592593c4fd8380807714c40c980a902b60a345a8847a8053016c091805b071e0e4401d8029084a155c0508a688053016c01480dd0b9a0a5c0c5805a8053016c0e980f700520334349842513c900a6035906100b60e44a87923d01561dbc36c807107220e3c1c180b5019a30ac01487d100aa0d845b08d2880e3016c1c8923d00520d8469a406b962a418202dd2dd00b6047404880a703820dfa02dcac3075228c43dd805b01e6047c06a829680b707f41d3821106fe543cadb4055810604546d7811080771bd40354029816a2eac01480d3289a0332014d2f91775008e28b85770e3600a4011849d02c2073c0b5853720ad00a601487d702c2145c24e871b0dc6073c0b5805b0dea089c25a83b309ce23dc94d88f9127201c4b8b8459007601f405c85ff00aa02ec91e8b96817742ec9cf8b9a81735014066405588b21f5c0698227280a2ebc5d5839103c500ee113803b17aa01541c88bad03c64e7c5e1407d8dc6145c0b0849d0e36073c0b5805b0dea089c2bb89450dfa122c3419405019100a62bb802880e30d6450a40518eae06c41cf805106720cdc0ff88d880a31d5c1cf81c900a2224419a948e80a308941194039805e0eea019c03325f237b2019c03317f203fc00784611532006c01c8d5900a206740384051817203fc01c8d5901ca003c336805100662fe4230822d0aee006c06c807d0e1a08040bc81911afe08fc8b740b980a22fe40ab8c6b233a343203ec0510fca2fe400787d901fe11842bb80d913620b9c38685092bce1d1c94884c9177100e6028803303ba2fe407f800f08c215dc91e92912eee31cc1098c6b04d600e40ab8de7033e0362019cbf9001e1f6407f8461045a006c03e850922de00cc47c820701ca20ac9ca8d5918e603b491e8cc680fb2fe400787d901fe1184116801b00fa45bc01988f9040e20ac9ca81a1017205746ea40b981fe03946ac80e300a21f9405c870f18e502e63a3874b0dd61bbc2968fe480fb01443f28bf90a52579c386807d18e60cf43a58441031236145188d47028101f65fc851900fa026604680bc811f4d1c00b407d8036098403983c314a101462bb807d011e014203ecdf31afe0d646bf8df3001e03fc2308577003601f46ac80bf0486470c5fc407d9be615dc03e808f8a12023a03ec00f0cda1c041d087d901fe11841168a99003613ac0f3890311f223d42fd85fd1272055439686250d763a5a028c0ff001e11846f984eb11ea4a84116801b00a2079c2fc85ff198e48f46ac80e52dc20b52028cdf306be03fc00784611be613ac47d892511ea4a8400d8cc700a2039416a80bb03ad014691e8d58807303fc00784610fb24d7c47a8889039e15dc54c801b1a1a00e46ac80170d0603ec9a3937d053236846539376807311843ec935f11f6249490388f511124a8448081b3045a0e8c33680e502360b5495d826d06f64a34a1e957700a2176c04c80b90b6e00e403e40d99bbe37b4843800e817717e4b704001852e00dc000828101a21a34b9890ec801b003405d40d7801a068a06ac00d07e1003e006800e817f003405f40d1801a330a066c00d1a11032600681a4818f00346e540c1801a12b2058c00d056902960068a80814300340ba409d801a15ba04dc00d029d025e0068758810b00348bf4075801a) (q (ReplayFast.packedGroup 5 0x5ac007849d0006002c1468095052e098400880a32b520134528832325f20d0443e9112801f000c0b580030022136c5554003801e1b2c3ce800b0006007414b828d0b9a17ac99a8a9d25f200649489581042a022408780d6803b002c000886d1026005e2e6805c8007002c00b800f006e000c88680012322404c164843d10da204c00e94dd20de17342d2930a80074be400786cb0f3a00dc0058261052e4cd454e87e52eee127412782c901420e74a55800306e605040604019871a007a00bc00f00ce002c14b801390da0002007c00f20020036005827904ee02f2005c0130046005c005830d27ae006400640238016004c03d40178016004c8f5400b8036005c011804327aa137424e8011297e004c1868a510636002a011c0232b82005a011c01b10d2004c7fb832721a9005e00b80370026008c0d480630069008e00b804327aa008cba8805e8047127401b8013061a01bc01a94ab230a0c8c03940179586004e04f8013038a006c186973120b50056830831106423fc2009c15100265d343ce8125061a000400a804102b2046420f915d0c2201b200ac30d00020544009974d2b264fd4ac083730f3a00dc0379191002a1bd424e94ab187a01ca00ad2f901420c34000806f0fca465c4ae828b0dda05c4284816e80270714186800f80363d1a006c06f00e60c6c188912880034be4643800f001a026c0688cc101d200cc60c89fd2c1e5aac0008cb0801f03a400d8c87072e003c8ce8029001a33145a9803f1981003e6dd8c86801b00349a68399190900360068399190d00362b0855d02d609cc1628385183100069cf838d02fa0034000940d19c10036000800d071a3382006ca3100260034007401399c600045e6838d1462003c1b08013058e0aacb57934d074e0ea462280151ad608443dd90c302520df402685b11551003e0118d68800300046ac940519c1000697c8001001e5abc671400f84624a4400b4001987e350c97c80011aa6003cb554001805a013c06696af008a0004b554023801a355a000c00119321184075400d802e008c5e9851d004a005c01196af1896055c1b0800c804b008c00b8ce880475014011851d06c2158461581570019008ea028baa802f005c0828017007a034cb57854f020d005e00b96af19c1005e61f8017256a5a3c47b929b0046339c6a5838d17a20a740948d650146082a011c4610a9e1b84a4a8023179615346a74017802e014a000c261000100566b5838b188900060008bc7193201dc057400199c2326400a800107320e341cb809906ba01640698bd3171a5a3c5e240178a9e0162000cce1002a006c04680cf1e52000418e8f028003) (ReplayFast.packedGroup 3 0x1c001800b00d203145bc81f90971002640a8809223a3e940ce810b0011006600190b506224312009c0031421003e005829704c2001cb98800f000626dc88e401180065cc40b2400f86220c541734003801e000c003800b0025003e001800700160a5a001c00f00064b72007c003001e006c00e8736801f000c00582971462003c5618737009a4032007c5cd0525000e00181f50022000c007942906de05acad4804d0aae023a008c003001e5c4c8fa91f30022002c00f8e7903d6006200fc5a304b2006c04b80468033000c00791f50b46002c10b828c801f003c00180110016443405181f50005003e00181f50006))) (q (ReplayFast.packedGroup 2 0x9840088005001e00240c681f102d2002400380030016006c00980210179006e001915b062244d2009c0070032019c009801b0622425c314881b084a01e200dc0310b8609044268809000e000c88e94f1010e44ba004c067000e006c188973100163bdc001801300323cfc89a8fa51a6e0024426401b8b9a) (q (ReplayFast.packedGroup 1 0x1e00397310031001e004800727ae009a004c00300290016130800b052e001c002973100120c4c8264009800644a418d911c800b002c14b8007051a) (ReplayFast.packedGroup 0 0x5000600340004003800a000c005800710da10f402b85eb002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34973 : (runProg 6 (evenMask 217) (s34973,get4 s34973 0) p34973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h88 h90 h92 h96 h100 h102 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7092 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4222,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),(R Z5044 u76 76),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,Z5839,Z2669,Z2669⟩⟩,⟨⟨(R Z167 u36 36),Z3574,(R Z7342 u92 92),(R Z167 u36 36)⟩,⟨(R u18 Z986 18),(R (R Z4563 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2105,(R Z5193 u22 22),Z2105,Z2105⟩,⟨(R u127 Z2850 127),(R Z6375 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3764,(R Z7547 u88 88),Z354⟩,⟨Z1277,Z4753,Z1277,Z1277⟩,⟨Z2237,(R (R (R Z5375 u22 22) u36 36) u100 100),Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4020,Z7690,(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),Z4900,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2479,Z5628,Z2479,Z2479⟩,⟨Z3208,Z6894,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R Z7110 u92 92),(R u65 Z27 65)⟩,⟨Z758,(R Z4292 u22 22),Z758,Z758⟩,⟨(R u102 Z1963 102),Z5071,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2700,Z5959,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3641,Z7446,(R u1 Z213 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4632,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2139,Z5221,Z2139,Z2139⟩,⟨Z2888,Z6507,Z2888,Z2888⟩⟩,⟨⟨Z392,Z3816,(R Z7571 u92 92),Z392⟩,⟨(R u26 (R u18 Z1302 18) 26),Z4781,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2264 u36 36),(R Z5405 u22 22),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3086,(R Z6781 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z587,(R (R Z4060 u22 22) u76 76),Z7743,Z587⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4931 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3225,(R Z6958 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7129,(R u65 Z62 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4352,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2002,Z5095,Z2002,Z2002⟩,⟨Z2753,Z6059,Z2753,Z2753⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3688,(R Z7500 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1112,Z4680,Z1112,Z1112⟩,⟨(R u110 Z2168 110),(R (R Z5273 u36 36) u100 100),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u49 Z2927 49),Z6597,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z7622,(R u65 Z437 65)⟩,⟨Z1363,Z4809,Z1363,Z1363⟩,⟨(R Z2318 u46 46),Z5442,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3114,Z6811,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z648 79),(R Z4120 u76 76),Z7775,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4951 u22 22) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),Z6998,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7165,(R u65 Z117 65)⟩,⟨Z970,(R (R Z4476 u36 36) u100 100),Z970,Z970⟩,⟨Z2050,(R (R Z5151 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2795 102),Z6143,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z294,Z3721,(R Z7521 u88 88),Z294⟩,⟨(R (R Z1179 u88 88) u95 95),Z4726,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2189,(R (R (R Z5317 u22 22) u36 36) u100 100),Z2189,Z2189⟩,⟨(R u26 Z2978 26),Z6667,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z478 26),(R Z3911 u22 22),(R Z7655 u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),Z4846,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5495,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3152 127),Z6847,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4172,Z7847,Z703⟩,⟨Z1791,(R Z4994 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z7056 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7096,(R u1 Z8 1)⟩,⟨(R u15 Z736 15),Z4242,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1951 102),(R Z5052 u76 76),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2680,Z5848,Z2680,Z2680⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3589,Z7389,(R (R Z189 u76 76) u100 100)⟩,⟨Z990,(R (R Z4574 u36 36) u100 100),Z990,Z990⟩,⟨Z2112,(R Z5200 u22 22),Z2112,Z2112⟩,⟨Z2860,Z6411,Z2860,Z2860⟩⟩,⟨⟨Z364,Z3773,(R Z7552 u88 88),Z364⟩,⟨(R Z1285 u90 90),Z4761,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3045 127),Z6737,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4030,Z7715,(R u79 Z557 79)⟩,⟨Z1510,(R Z4904 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z5644,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,Z6939,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7115 u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4300 u22 22),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z5076 u22 22),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u49 Z2707 49),(R Z5983 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7465,(R u65 Z226 65)⟩,⟨Z1053,Z4640,Z1053,Z1053⟩,⟨Z2146,Z5243,Z2146,Z2146⟩,⟨Z2899,Z6541,Z2899,Z2899⟩⟩,⟨⟨(R Z403 u88 88),Z3828,Z7578,(R Z403 u88 88)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z4786 u22 22),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2274,(R Z5410 u22 22),Z2274,Z2274⟩,⟨Z3092,(R (R Z6794 u88 88) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z591,(R (R (R Z4082 u36 36) u76 76) u100 100),Z7749,Z591⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R Z4936 u76 76),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z5691,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),Z6970,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7135,(R u65 Z68 65)⟩,⟨(R Z941 u17 17),(R (R Z4432 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2015,Z5100,Z2015,Z2015⟩,⟨(R (R Z2777 u22 22) u38 38),Z6075,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3694,(R (R Z7504 u88 88) u92 92),(R u102 Z277 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4696,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2172,Z5292,Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6611,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7631,(R u65 Z447 65)⟩,⟨Z1382,Z4826,Z1382,Z1382⟩,⟨(R u110 Z2375 110),Z5450,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R Z3121 u92 92),(R Z6819 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4128 u22 22),Z7801,(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4959 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z5767 u36 36) u100 100),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3260 127),Z7009,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7299,(R u65 Z128 65)⟩,⟨(R u18 Z974 18),Z4492,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z2058 102),(R (R Z5155 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2806,Z6167,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3729,(R Z7525 u88 88),(R u15 Z320 15)⟩,⟨Z1192,(R Z4734 u76 76),Z1192,Z1192⟩,⟨Z2209,(R Z5326 u22 22),Z2209,Z2209⟩,⟨Z2992,Z6703,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u76 76),(R Z3974 u76 76),(R Z7667 u92 92),(R Z507 u76 76)⟩,⟨Z1469,(R (R Z4861 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5504,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6864,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4182,Z708,Z708⟩,⟨(R Z1814 u100 100),(R Z5000 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7070 u92 92),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7101,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4264 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5056 u76 76),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2688,Z5858,Z2688,Z2688⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3596,(R Z7406 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4580 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,(R Z5206 u22 22),Z2122,Z2122⟩,⟨Z2874,(R Z6455 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z369,Z3793,(R Z7559 u88 88),Z369⟩,⟨(R u26 (R u18 Z1290 18) 26),Z4766,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2248,(R Z5394 u22 22),Z2248,Z2248⟩,⟨(R u127 Z3056 127),Z6743,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z574,Z4038,Z7722,Z574⟩,⟨(R u96 Z1530 96),(R Z4917 u76 76),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2515 49),Z5651,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,(R Z6949 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3451,Z7119,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4308 u22 22),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1973 102),(R Z5083 u22 22),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2732 113),Z6007,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,Z7471,(R u65 Z239 65)⟩,⟨Z1063,Z4652,Z1063,Z1063⟩,⟨Z2156,(R (R Z5248 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2908 u88 88),Z6559,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,Z7590,(R u1 Z411 1)⟩,⟨Z1341,(R Z4792 u22 22),Z1341,Z1341⟩,⟨(R Z2291 u76 76),(R Z5415 u22 22),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3096,(R Z6799 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),(R Z4098 u76 76),Z7754,(R u15 Z621 15)⟩,⟨Z1659,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z5699,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),(R Z6975 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z7145,(R u1 Z90 1)⟩,⟨Z951,Z4452,Z951,Z951⟩,⟨Z2025,Z5124,Z2025,Z2025⟩,⟨(R u102 Z2782 102),Z6095,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z285,Z3701,(R (R Z7510 u88 88) u92 92),Z285⟩,⟨Z1150,Z4708,Z1150,Z1150⟩,⟨Z2176,Z5299,Z2176,Z2176⟩,⟨(R u113 Z2955 113),Z6627,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z3881,(R Z7638 u92 92),Z455⟩,⟨(R (R Z1392 u92 92) u95 95),Z4834,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u110 Z2381 110),(R (R Z5467 u36 36) u100 100),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3125 63),(R Z6826 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,Z4144,Z7824,Z688⟩,⟨(R u102 Z1756 102),(R Z4964 u76 76),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2572 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z7020,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z146,Z3547,(R Z7315 u88 88),Z146⟩,⟨Z978,Z4502,Z978,Z978⟩,⟨Z2066,Z5175,Z2066,Z2066⟩,⟨(R u63 Z2826 63),Z6283,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,(R Z7530 u88 88),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2218,(R Z5347 u22 22),Z2218,Z2218⟩,⟨Z3012,(R Z6717 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3982,(R Z7672 u92 92),(R (R Z511 u76 76) u90 90)⟩,⟨Z1479,(R (R Z4867 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5508,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨Z714,(R Z4190 u22 22),Z714,Z714⟩,⟨Z1885,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2634 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3319,(R Z7082 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z7106,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5063 u36 36) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2696 u100 100),Z5869,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7426 u92 92),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z4587 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2134,(R (R Z5212 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2883,(R Z6483 u92 92),Z2883,Z2883⟩⟩,⟨⟨Z378,Z3800,(R Z7566 u88 88),Z378⟩,⟨(R u26 Z1298 26),Z4772,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2255,(R Z5400 u22 22),Z2255,Z2255⟩,⟨(R u127 Z3063 127),Z6772,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,(R Z4050 u76 76),Z7734,Z581⟩,⟨(R u96 Z1541 96),(R Z4922 u76 76),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2526 113),(R (R Z5667 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3220 110),(R Z6953 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7125,(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4330 u36 36) u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1983,(R Z5087 u22 22),Z1983,Z1983⟩,⟨(R u113 Z2743 113),Z6025,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3680,(R Z7494 u88 88),Z258⟩,⟨Z1074,Z4668,Z1074,Z1074⟩,⟨Z2164,Z5257,Z2164,Z2164⟩,⟨Z2912,Z6575,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z424 1),Z3860,Z7604,(R u1 Z424 1)⟩,⟨Z1351,(R Z4796 u22 22),Z1351,Z1351⟩,⟨Z2295,Z5436,Z2295,Z2295⟩,⟨Z3105,(R Z6805 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z643,(R Z4108 u76 76),Z7762,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4947 u22 22) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z5705,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),Z6991,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z7157,(R u1 Z103 1)⟩,⟨Z965,Z4460,Z965,Z965⟩,⟨Z2030,Z5135,Z2030,Z2030⟩,⟨(R u102 Z2791 102),(R Z6123 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3710,(R Z7516 u88 88),(R u102 Z289 102)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨(R u110 Z2180 110),Z5310,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2965,Z6647,Z2965,Z2965⟩⟩,⟨⟨Z472,Z3885,(R Z7647 u92 92),Z472⟩,⟨(R u26 Z1398 26),(R (R Z4839 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z5472 u36 36) u100 100),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3136 63),Z6838,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4160,Z7831,(R Z695 u46 46)⟩,⟨(R Z1786 u36 36),(R Z4987 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),Z7029,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z162,Z3564,Z7331,Z162⟩,⟨(R u18 Z982 18),Z4512,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2083,Z5189,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6323,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3760,(R Z7539 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1242 26),(R Z4749 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2229,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2229,Z2229⟩,⟨(R Z3016 u90 90),Z6722,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4002,(R Z7680 u92 92),(R u15 Z518 15)⟩,⟨Z1490,Z4892,Z1490,Z1490⟩,⟨(R Z2475 u46 46),(R (R Z5613 u36 36) u100 100),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3199,(R Z6887 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z718,Z4208,Z718,Z718⟩,⟨(R Z1894 u38 38),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2647,Z5824,Z2647,Z2647⟩,⟨Z3324,(R Z7087 u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7093 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4224,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R Z5045 u76 76),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2670 u36 36),Z5842,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z173,Z3575,Z7355,Z173⟩,⟨Z987,(R (R Z4564 u36 36) u100 100),Z987,Z987⟩,⟨Z2107,(R Z5195 u22 22),Z2107,Z2107⟩,⟨(R u127 Z2852 127),(R Z6393 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z356,Z3765,(R Z7549 u88 88),Z356⟩,⟨Z1280,Z4755,Z1280,Z1280⟩,⟨Z2238,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2238,Z2238⟩,⟨(R u63 Z3031 63),(R Z6734 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4024,Z7692,(R u79 Z551 79)⟩,⟨Z1500,Z4901,Z1500,Z1500⟩,⟨(R u110 Z2491 110),Z5632,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3209 110),Z6895,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,(R Z7111 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4294 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5072,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u49 Z2701 49),(R Z5973 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z218,Z3642,Z7453,Z218⟩,⟨(R (R Z1048 u17 17) u22 22),Z4634,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2140,Z5235,Z2140,Z2140⟩,⟨Z2891,Z6515,Z2891,Z2891⟩⟩,⟨⟨Z397,Z3817,(R Z7573 u92 92),Z397⟩,⟨(R u26 (R u18 Z1303 18) 26),Z4782,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2265,(R Z5406 u22 22),Z2265,Z2265⟩,⟨Z3087,Z6785,Z3087,Z3087⟩⟩,⟨⟨Z588,(R Z4072 u76 76),Z7746,Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4933 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z5683,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),(R Z6959 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7130,(R u65 Z63 65)⟩,⟨Z917,Z4356,Z917,Z917⟩,⟨Z2004,Z5097,Z2004,Z2004⟩,⟨Z2755,Z6063,Z2755,Z2755⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3689,(R (R Z7501 u88 88) u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1122,Z4684,Z1122,Z1122⟩,⟨(R u110 Z2169 110),(R (R Z5274 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u49 Z2932 49),Z6599,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7624,(R u65 Z440 65)⟩,⟨Z1364,Z4810,Z1364,Z1364⟩,⟨(R Z2319 u46 46),(R (R Z5444 u36 36) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3118,Z6813,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z656 79),Z4122,Z7779,(R u79 Z656 79)⟩,⟨Z1712,(R Z4953 u76 76),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3253 127),Z6999,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7166,(R u65 Z118 65)⟩,⟨(R u18 Z971 18),Z4482,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5152 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z6147,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3722,(R Z7522 u88 88),Z300⟩,⟨(R (R Z1180 u88 88) u95 95),Z4730,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2191,(R Z5323 u22 22),Z2191,Z2191⟩,⟨(R u26 Z2981 26),Z6669,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z492,Z3927,(R Z7659 u92 92),Z492⟩,⟨Z1414,Z4847,Z1414,Z1414⟩,⟨(R u110 Z2397 110),Z5497,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3153 127),Z6855,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4174,Z7848,(R u110 Z704 110)⟩,⟨Z1808,(R Z4997 u76 76),Z1808,Z1808⟩,⟨Z2619,(R (R Z5780 u36 36) u100 100),Z2619,Z2619⟩,⟨(R u127 Z3296 127),Z7057,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7097,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4248,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5053 u76 76),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2682,Z5849,Z2682,Z2682⟩⟩,⟨⟨(R Z190 u100 100),Z3591,(R (R Z7399 u88 88) u92 92),(R Z190 u100 100)⟩,⟨Z1006,(R (R Z4576 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2113,(R Z5201 u22 22),Z2113,Z2113⟩,⟨Z2866,Z6423,Z2866,Z2866⟩⟩,⟨⟨Z365,Z3774,(R Z7555 u88 88),Z365⟩,⟨(R Z1286 u90 90),Z4763,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,(R (R (R Z5380 u22 22) u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4032,Z7716,(R Z562 u76 76)⟩,⟨(R u26 Z1519 26),(R (R Z4905 u22 22) u76 76),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),Z5647,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3213 110),Z6943,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R Z7116 u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4302 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u49 Z2719 49),Z5991,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7466,(R u65 Z227 65)⟩,⟨Z1057,Z4644,Z1057,Z1057⟩,⟨Z2150,Z5244,Z2150,Z2150⟩,⟨Z2902,Z6543,Z2902,Z2902⟩⟩,⟨⟨(R Z404 u88 88),Z3829,Z7581,(R Z404 u88 88)⟩,⟨(R u26 Z1307 26),(R Z4787 u22 22),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2280,(R Z5412 u22 22),Z2280,Z2280⟩,⟨Z3093,(R Z6795 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z618,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7751,Z618⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z4937 u22 22) u76 76),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2535 113),Z5694,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z6971 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z7136,(R u65 Z70 65)⟩,⟨Z948,Z4440,Z948,Z948⟩,⟨Z2016,Z5101,Z2016,Z2016⟩,⟨(R (R Z2778 u22 22) u38 38),Z6079,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z281,Z3696,(R (R Z7505 u88 88) u92 92),Z281⟩,⟨(R (R Z1128 u82 82) u88 88),Z4698,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u110 Z2173 110),Z5294,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u113 Z2947 113),Z6619,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7632,(R u65 Z449 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z4828 u36 36) u100 100),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5452,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R Z3122 u92 92),(R Z6821 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4138,Z7807,(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),(R Z4961 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2568 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7013,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R (R Z7308 u88 88) u92 92),(R u65 Z129 65)⟩,⟨Z975,Z4496,Z975,Z975⟩,⟨(R u102 Z2059 102),(R (R Z5156 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2814 63),Z6255,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R Z7526 u88 88),(R u79 Z328 79)⟩,⟨Z1201,(R (R Z4735 u22 22) u76 76),Z1201,Z1201⟩,⟨Z2212,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2212,Z2212⟩,⟨Z2994,Z6707,Z2994,Z2994⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z3976 u76 76),(R Z7668 u92 92),(R (R Z508 u76 76) u90 90)⟩,⟨Z1470,(R (R Z4864 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5505,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6866,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4184,Z709,Z709⟩,⟨(R Z1815 u100 100),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z5784 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7071,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7102,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4266 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),(R Z5057 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2691,Z5859,Z2691,Z2691⟩⟩,⟨⟨Z194,Z3613,(R Z7411 u92 92),Z194⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4582 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2125,(R Z5207 u22 22),Z2125,Z2125⟩,⟨Z2875,(R Z6459 u92 92),Z2875,Z2875⟩⟩,⟨⟨Z372,Z3794,(R Z7560 u88 88),Z372⟩,⟨(R u26 (R u18 Z1293 18) 26),Z4767,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2249,(R Z5395 u22 22),Z2249,Z2249⟩,⟨(R u127 Z3057 127),Z6747,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z575,Z4042,Z7725,Z575⟩,⟨Z1534,(R Z4918 u76 76),Z1534,Z1534⟩,⟨(R u49 Z2518 49),(R (R Z5664 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u110 Z3217 110),(R Z6950 u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z7120,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4310 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z5084 u22 22),Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6011,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3666,(R (R Z7489 u88 88) u92 92),Z244⟩,⟨Z1070,Z4656,Z1070,Z1070⟩,⟨(R Z2159 u46 46),Z5254,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2909 u88 88),Z6563,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z7592,(R u1 Z415 1)⟩,⟨Z1343,(R Z4793 u22 22),Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5416 u22 22),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3097,(R Z6801 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),(R Z4100 u76 76),Z7758,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4944 u22 22) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z5700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3242 63),(R Z6977 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7147,(R u1 Z91 1)⟩,⟨Z952,Z4454,Z952,Z952⟩,⟨Z2027,Z5126,Z2027,Z2027⟩,⟨Z2783,Z6099,Z2783,Z2783⟩⟩,⟨⟨(R u102 Z286 102),Z3703,(R (R Z7511 u88 88) u92 92),(R u102 Z286 102)⟩,⟨Z1153,Z4712,Z1153,Z1153⟩,⟨Z2177,Z5307,Z2177,Z2177⟩,⟨(R u113 Z2956 113),Z6631,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3882,(R Z7642 u92 92),Z459⟩,⟨(R Z1393 u95 95),Z4835,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z5469 u36 36) u100 100),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3126 63),(R Z6827 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,(R (R Z4150 u36 36) u100 100),Z7825,Z692⟩,⟨(R Z1762 u100 100),(R Z4965 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2573 113),(R (R Z5772 u36 36) u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),Z7021,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z147,Z3550,(R Z7317 u88 88),Z147⟩,⟨Z979,Z4506,Z979,Z979⟩,⟨(R u102 Z2070 102),Z5179,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2834 127),Z6287,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R Z7531 u88 88),(R u79 Z340 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4745 u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2219,(R Z5349 u22 22),Z2219,Z2219⟩,⟨(R Z3013 u90 90),(R Z6719 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z512,(R Z3986 u22 22),(R Z7673 u92 92),Z512⟩,⟨Z1480,Z4885,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5588 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6875,Z3177,Z3177⟩⟩,⟨⟨(R u110 Z715 110),(R Z4192 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1886,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2635 113),(R (R Z5788 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,(R (R Z7083 u88 88) u92 92),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R Z7107 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4282 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z5066,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2697 u100 100),Z5870,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R Z7427 u92 92),(R u1 Z201 1)⟩,⟨Z1037,(R (R Z4588 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2135,Z5214,Z2135,Z2135⟩,⟨Z2884,(R Z6487 u92 92),Z2884,Z2884⟩⟩,⟨⟨Z380,Z3810,(R Z7567 u92 92),Z380⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z4774 u36 36) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2258,(R Z5401 u22 22),Z2258,Z2258⟩,⟨Z3071,Z6774,Z3071,Z3071⟩⟩,⟨⟨Z582,(R Z4052 u76 76),Z7736,Z582⟩,⟨(R u96 Z1542 96),(R Z4925 u76 76),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2527 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3221,(R Z6954 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3458,Z7126,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4332 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z5089,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6027,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3682,(R Z7496 u88 88),(R Z269 u38 38)⟩,⟨Z1075,Z4672,Z1075,Z1075⟩,⟨Z2165,(R (R Z5269 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u49 Z2917 49),Z6579,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,Z7611,(R u1 Z426 1)⟩,⟨Z1356,(R Z4797 u22 22),Z1356,Z1356⟩,⟨Z2312,Z5438,Z2312,Z2312⟩,⟨Z3108,(R Z6806 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u76 76),Z7766,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4948 u22 22) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z5706,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z6994,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,Z7158,(R u1 Z104 1)⟩,⟨Z966,Z4464,Z966,Z966⟩,⟨Z2038,Z5137,Z2038,Z2038⟩,⟨Z2792,Z6131,Z2792,Z2792⟩⟩,⟨⟨Z290,Z3716,(R Z7517 u88 88),Z290⟩,⟨Z1168,Z4720,Z1168,Z1168⟩,⟨(R u110 Z2181 110),Z5311,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2971,Z6651,Z2971,Z2971⟩⟩,⟨⟨(R u26 Z473 26),Z3886,(R Z7650 u92 92),(R u26 Z473 26)⟩,⟨Z1404,Z4842,Z1404,Z1404⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5484,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u63 Z3137 63),Z6841,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4164,Z7832,(R Z696 u46 46)⟩,⟨(R Z1787 u36 36),(R Z4988 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),Z7030,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3566,(R Z7336 u92 92),(R Z164 u36 36)⟩,⟨(R u18 Z983 18),(R (R Z4558 u36 36) u100 100),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2084,Z5190,Z2084,Z2084⟩,⟨(R u127 Z2846 127),(R Z6361 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3761,(R Z7541 u88 88),(R u79 Z346 79)⟩,⟨Z1254,(R Z4750 u76 76),Z1254,Z1254⟩,⟨Z2230,(R Z5360 u22 22),Z2230,Z2230⟩,⟨(R Z3017 u90 90),Z6723,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4010 u36 36) u100 100),(R Z7681 u92 92),(R u15 Z519 15)⟩,⟨(R Z1495 u95 95),Z4897,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2476 u46 46),(R (R Z5614 u36 36) u100 100),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R Z3200 u46 46),(R Z6889 u92 92),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4214 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),(R Z5032 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2652,Z5828,Z2652,Z2652⟩,⟨Z3325,(R Z7088 u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7094 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4232,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R Z5046 u76 76),Z1911,Z1911⟩,⟨(R Z2671 u36 36),Z5843,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z179,Z3578,Z7359,Z179⟩,⟨Z988,(R (R Z4568 u36 36) u100 100),Z988,Z988⟩,⟨Z2109,(R Z5196 u22 22),Z2109,Z2109⟩,⟨Z2855,(R Z6395 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z357,Z3767,(R Z7550 u88 88),Z357⟩,⟨(R Z1282 u90 90),Z4756,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2240,Z2240⟩,⟨(R u63 Z3037 63),Z6735,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4026,Z7696,(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),Z4902,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u110 Z2495 110),Z5639,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3210,Z6900,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3408,(R Z7112 u92 92),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4296 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z5073 u22 22),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u49 Z2705 49),(R Z5975 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7454,(R u65 Z221 65)⟩,⟨Z1051,Z4636,Z1051,Z1051⟩,⟨Z2144,(R (R Z5237 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2896,Z6535,Z2896,Z2896⟩⟩,⟨⟨(R Z400 u88 88),Z3823,(R Z7576 u92 92),(R Z400 u88 88)⟩,⟨(R u26 Z1304 26),Z4783,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2269,(R Z5408 u22 22),Z2269,Z2269⟩,⟨Z3089,Z6786,Z3089,Z3089⟩⟩,⟨⟨Z589,(R Z4074 u76 76),Z7747,Z589⟩,⟨(R u96 Z1648 96),(R Z4934 u76 76),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2532 113),Z5689,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),Z6961,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,Z7131,(R u65 Z65 65)⟩,⟨Z922,Z4360,Z922,Z922⟩,⟨Z2006,Z5098,Z2006,Z2006⟩,⟨Z2764,Z6067,Z2764,Z2764⟩⟩,⟨⟨Z275,Z3690,(R (R Z7502 u88 88) u92 92),Z275⟩,⟨(R (R Z1123 u82 82) u88 88),Z4690,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2170,(R (R Z5275 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z6603,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7625,(R u65 Z441 65)⟩,⟨Z1366,Z4811,Z1366,Z1366⟩,⟨(R u110 Z2326 110),Z5447,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3119 u92 92),Z6817,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4124,Z7786,(R u79 Z657 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4954 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),Z7000,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7171,(R u65 Z126 65)⟩,⟨(R u18 Z972 18),Z4484,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5153 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),Z6159,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R Z7523 u88 88),(R u15 Z308 15)⟩,⟨Z1188,Z4732,Z1188,Z1188⟩,⟨Z2193,(R Z5324 u22 22),Z2193,Z2193⟩,⟨(R u26 Z2984 26),Z6679,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z503,Z3959,(R Z7662 u92 92),Z503⟩,⟨Z1447,Z4848,Z1447,Z1447⟩,⟨Z2401,Z5501,Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z6856,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4176,Z7852,Z705⟩,⟨(R Z1812 u100 100),(R Z4998 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7063,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3365,Z7098,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),Z4250,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1953 102),(R Z5054 u76 76),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2684,Z5853,Z2684,Z2684⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3593,(R Z7403 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4578 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2119,(R Z5204 u22 22),Z2119,Z2119⟩,⟨Z2871,Z6445,Z2871,Z2871⟩⟩,⟨⟨Z366,Z3787,(R Z7556 u88 88),Z366⟩,⟨Z1287,Z4764,Z1287,Z1287⟩,⟨Z2245,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2245,Z2245⟩,⟨(R u127 Z3050 127),Z6741,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z569,Z4034,Z7717,Z569⟩,⟨(R u96 Z1528 96),(R Z4906 u76 76),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2511 49),Z5649,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,(R (R Z6947 u88 88) u92 92),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7117 u92 92),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R Z4304 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1969 102),(R Z5080 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2727 113),Z5999,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z7467,(R u65 Z232 65)⟩,⟨Z1058,Z4646,Z1058,Z1058⟩,⟨Z2151,Z5245,Z2151,Z2151⟩,⟨Z2906,Z6547,Z2906,Z2906⟩⟩,⟨⟨(R Z405 u88 88),Z3830,Z7587,(R Z405 u88 88)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2289 u100 100),(R Z5413 u22 22),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3094,(R Z6796 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z619 15),(R Z4092 u76 76),Z7752,(R u15 Z619 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z4939 u22 22) u76 76),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2536 113),Z5696,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R Z6972 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3495,Z7140,(R Z87 u82 82)⟩,⟨Z949,Z4444,Z949,Z949⟩,⟨Z2022,(R (R Z5117 u36 36) u100 100),Z2022,Z2022⟩,⟨(R (R Z2779 u22 22) u38 38),Z6083,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3697,(R (R Z7507 u88 88) u92 92),(R u102 Z282 102)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R u110 Z2174 110),Z5296,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u113 Z2952 113),Z6623,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7633 u92 92),(R u65 Z450 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z4831,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5453,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R Z3123 u92 92),(R Z6822 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z669,Z4140,Z7811,Z669⟩,⟨(R Z1737 u38 38),(R Z4962 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2569 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z7017,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R Z7310 u88 88),(R u65 Z130 65)⟩,⟨Z976,Z4498,Z976,Z976⟩,⟨(R u102 Z2060 102),Z5167,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2815 63),Z6267,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R Z7528 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4738 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2214,(R Z5344 u22 22),Z2214,Z2214⟩,⟨Z3002,Z6711,Z3002,Z3002⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3978,(R Z7670 u92 92),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R (R Z4865 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5506,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6867,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4186,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1817,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7104,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4268 u22 22),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),Z5060,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2694 u100 100),Z5860,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7415,(R u1 Z195 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4584 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2130,Z5209,Z2130,Z2130⟩,⟨Z2878,(R Z6467 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z373,Z3795,(R Z7564 u88 88),Z373⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z4768 u22 22),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2252,(R Z5396 u22 22),Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R Z6765 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,Z4044,Z7726,Z579⟩,⟨Z1535,(R Z4919 u76 76),Z1535,Z1535⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5665 u36 36) u100 100),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3218,(R Z6951 u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,Z7121,(R u1 Z40 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4312 u22 22),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1978,(R Z5085 u22 22),Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6019,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3668,(R Z7491 u88 88),Z247⟩,⟨Z1071,Z4660,Z1071,Z1071⟩,⟨(R Z2162 u46 46),Z5255,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2910 u88 88),Z6567,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z3856,Z7595,(R u1 Z421 1)⟩,⟨Z1344,(R Z4794 u22 22),Z1344,Z1344⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5417 u22 22),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3099,(R Z6803 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z630 15),(R Z4104 u76 76),Z7760,(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4945 u22 22) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z5702,Z2541,Z2541⟩,⟨(R u63 Z3244 63),(R Z6979 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,Z7151,(R u1 Z92 1)⟩,⟨Z960,Z4456,Z960,Z960⟩,⟨Z2028,(R (R Z5128 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2789 102),Z6107,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z287,Z3704,(R Z7512 u88 88),Z287⟩,⟨Z1154,Z4714,Z1154,Z1154⟩,⟨Z2178,Z5308,Z2178,Z2178⟩,⟨(R u113 Z2958 113),Z6635,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3883,(R Z7643 u92 92),(R u26 Z465 26)⟩,⟨(R u26 Z1396 26),Z4836,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z5470 u36 36) u100 100),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3127 63),(R Z6828 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4152 u36 36) u100 100),Z7826,(R Z693 u46 46)⟩,⟨Z1765,(R Z4979 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),Z7026,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z152,Z3551,(R Z7318 u88 88),Z152⟩,⟨Z980,Z4508,Z980,Z980⟩,⟨(R u102 Z2071 102),Z5186,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2837 127),Z6291,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3758,(R Z7534 u88 88),(R u79 Z341 79)⟩,⟨Z1235,(R Z4747 u76 76),Z1235,Z1235⟩,⟨Z2223,(R Z5350 u22 22),Z2223,Z2223⟩,⟨(R Z3014 u90 90),Z6720,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z513 15),Z3998,(R Z7677 u92 92),(R u15 Z513 15)⟩,⟨Z1481,Z4888,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5591,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,Z6876,Z3195,Z3195⟩⟩,⟨⟨(R u110 Z716 110),Z4202,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1892 u38 38),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),Z5818,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3321,(R Z7084 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R Z7108 u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4284 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5067,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2698 u100 100),Z5871,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R Z7429 u92 92),(R u1 Z211 1)⟩,⟨Z1038,Z4624,Z1038,Z1038⟩,⟨Z2136,Z5218,Z2136,Z2136⟩,⟨Z2885,(R Z6491 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z386,Z3811,(R Z7568 u92 92),Z386⟩,⟨(R u26 Z1300 26),Z4777,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2261,(R Z5402 u22 22),Z2261,Z2261⟩,⟨Z3080,Z6776,Z3080,Z3080⟩⟩,⟨⟨Z585,(R Z4054 u76 76),Z7740,Z585⟩,⟨(R Z1551 u90 90),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u110 Z3222 110),(R Z6956 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7127,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4340,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z5090,Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6031,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3684,(R Z7498 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1110,Z4676,Z1110,Z1110⟩,⟨Z2166,(R (R Z5270 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u49 Z2920 49),Z6591,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z429,Z3863,Z7613,Z429⟩,⟨Z1361,(R Z4798 u22 22),Z1361,Z1361⟩,⟨Z2313,Z5439,Z2313,Z2313⟩,⟨Z3109,Z6807,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z646 79),(R Z4116 u76 76),Z7767,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4949 u22 22) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z5761 u36 36) u100 100),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3249 127),Z6995,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z7162,(R u65 Z115 65)⟩,⟨Z967,Z4466,Z967,Z967⟩,⟨Z2039,(R (R Z5149 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2793 102),Z6135,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3718,(R Z7519 u88 88),(R u102 Z292 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4722,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2182,Z5312,Z2182,Z2182⟩,⟨(R u26 Z2972 26),Z6655,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z475 26),Z3903,(R Z7651 u92 92),(R u26 Z475 26)⟩,⟨(R u26 Z1408 26),Z4844,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5490,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u63 Z3140 63),Z6842,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4166,Z7836,(R Z697 u46 46)⟩,⟨(R Z1788 u36 36),(R Z4989 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2608 49),(R (R Z5777 u36 36) u100 100),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3292 127),Z7034,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3569,(R Z7338 u92 92),(R Z165 u36 36)⟩,⟨(R u18 Z984 18),(R (R Z4560 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2099,Z5191,Z2099,Z2099⟩,⟨(R u127 Z2847 127),(R Z6363 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3762,(R Z7544 u88 88),Z349⟩,⟨Z1273,Z4751,Z1273,Z1273⟩,⟨Z2235,(R Z5361 u22 22),Z2235,Z2235⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4012 u36 36) u100 100),(R Z7685 u92 92),(R u15 Z524 15)⟩,⟨(R Z1496 u95 95),Z4898,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2477 u46 46),(R (R Z5615 u36 36) u100 100),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R Z3201 u46 46),Z6890,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4215 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5041 u76 76),Z1897,Z1897⟩,⟨Z2658,Z5831,Z2658,Z2658⟩,⟨Z3326,(R Z7089 u88 88),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R Z7095 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z735 15),Z4238,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5051 u76 76),Z1923,Z1923⟩,⟨Z2678,Z5847,Z2678,Z2678⟩⟩,⟨⟨(R Z188 u76 76),Z3579,Z7380,(R Z188 u76 76)⟩,⟨Z989,(R (R Z4572 u36 36) u100 100),Z989,Z989⟩,⟨Z2110,(R (R (R Z5198 u22 22) u36 36) u100 100),Z2110,Z2110⟩,⟨Z2859,(R Z6399 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z359,Z3769,(R Z7551 u88 88),Z359⟩,⟨(R Z1283 u90 90),(R (R Z4758 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R (R (R Z5378 u22 22) u36 36) u100 100),Z2241,Z2241⟩,⟨Z3042,(R Z6736 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z556 79),Z4028,Z7707,(R u79 Z556 79)⟩,⟨(R u26 Z1507 26),Z4903,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2505,Z5643,Z2505,Z2505⟩,⟨(R u110 Z3211 110),Z6938,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7113 u92 92),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4298 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1966 102),(R Z5075 u22 22),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2706 49),Z5979,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,Z7461,(R u65 Z225 65)⟩,⟨Z1052,Z4638,Z1052,Z1052⟩,⟨Z2145,Z5240,Z2145,Z2145⟩,⟨Z2897,Z6539,Z2897,Z2897⟩⟩,⟨⟨Z401,Z3826,(R Z7577 u92 92),Z401⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z4784 u22 22),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2271,(R Z5409 u22 22),Z2271,Z2271⟩,⟨Z3091,(R Z6793 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z590,(R Z4076 u76 76),Z7748,Z590⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R Z4935 u76 76),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2533 113),Z5690,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),Z6964,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7132,(R u65 Z66 65)⟩,⟨(R Z940 u17 17),Z4424,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2009,Z5099,Z2009,Z2009⟩,⟨(R (R Z2776 u22 22) u38 38),Z6071,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z276,Z3691,(R (R Z7503 u88 88) u92 92),Z276⟩,⟨(R (R Z1124 u82 82) u88 88),Z4692,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2171,(R (R Z5276 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7626,(R u65 Z446 65)⟩,⟨Z1381,Z4812,Z1381,Z1381⟩,⟨Z2347,Z5449,Z2347,Z2347⟩,⟨(R Z3120 u92 92),(R Z6818 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4126 u22 22),Z7800,(R u79 Z658 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5766 u36 36) u100 100),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3257 127),Z7002,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z7172,(R u65 Z127 65)⟩,⟨(R u18 Z973 18),Z4488,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5154 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2801,Z6163,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z309 15),Z3726,(R Z7524 u88 88),(R u15 Z309 15)⟩,⟨Z1189,(R Z4733 u76 76),Z1189,Z1189⟩,⟨Z2205,(R Z5325 u22 22),Z2205,Z2205⟩,⟨Z2986,Z6683,Z2986,Z2986⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3971,(R Z7666 u92 92),(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,(R (R Z4860 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5503,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6862,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u110 Z707 110),Z4178,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1813 u100 100),(R Z4999 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),Z7067,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3372,Z7100,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z741 15),Z4252,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1954 102),(R Z5055 u76 76),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2686,Z5857,Z2686,Z2686⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3595,(R Z7404 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4579 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2121,(R Z5205 u22 22),Z2121,Z2121⟩,⟨Z2872,Z6447,Z2872,Z2872⟩⟩,⟨⟨Z367,Z3791,(R Z7558 u88 88),Z367⟩,⟨(R u26 Z1289 26),Z4765,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2246,(R Z5393 u22 22),Z2246,Z2246⟩,⟨(R u127 Z3051 127),Z6742,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,Z4036,Z7718,Z573⟩,⟨(R u96 Z1529 96),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2514 49),Z5650,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3215 110),(R Z6948 u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,Z7118,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4306 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5081 u22 22),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2731 113),Z6003,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,Z7469,(R u65 Z237 65)⟩,⟨Z1059,Z4648,Z1059,Z1059⟩,⟨Z2152,Z5246,Z2152,Z2152⟩,⟨(R Z2907 u88 88),Z6551,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,Z3831,Z7588,Z406⟩,⟨(R u26 Z1311 26),(R Z4791 u22 22),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5414 u22 22),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3095,(R Z6798 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z620 15),(R Z4096 u76 76),Z7753,(R u15 Z620 15)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R (R Z4940 u22 22) u76 76),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z5698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),(R Z6973 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7144,Z88⟩,⟨Z950,Z4448,Z950,Z950⟩,⟨Z2024,Z5123,Z2024,Z2024⟩,⟨Z2781,Z6091,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z283 102),Z3699,(R (R Z7509 u88 88) u92 92),(R u102 Z283 102)⟩,⟨Z1130,Z4704,Z1130,Z1130⟩,⟨(R u110 Z2175 110),Z5297,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u113 Z2953 113),Z6625,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7636 u92 92),(R u65 Z452 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4833,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u110 Z2380 110),(R (R Z5466 u36 36) u100 100),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3124,(R Z6824 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4142,Z7822,Z671⟩,⟨(R u102 Z1755 102),(R Z4963 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2570 113),(R (R Z5770 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z7019,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3546,(R Z7313 u88 88),Z141⟩,⟨Z977,Z4500,Z977,Z977⟩,⟨Z2064,Z5171,Z2064,Z2064⟩,⟨(R u63 Z2821 63),Z6275,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R Z7529 u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4739 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2217,(R Z5346 u22 22),Z2217,Z2217⟩,⟨Z3005,Z6713,Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),Z3980,(R Z7671 u92 92),(R Z510 u90 90)⟩,⟨Z1478,(R (R Z4866 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5507,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),Z6868,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4188,Z711,Z711⟩,⟨Z1871,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7105,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4274 u22 22) u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5061,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2695,Z5864,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3632,(R Z7424 u92 92),(R u1 Z199 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4586 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2133,Z5210,Z2133,Z2133⟩,⟨Z2882,(R Z6476 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z377,Z3799,(R Z7565 u88 88),Z377⟩,⟨(R u26 (R u18 Z1297 18) 26),Z4771,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2254,(R Z5399 u22 22),Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R Z6767 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z580,Z4046,Z7730,Z580⟩,⟨(R u96 Z1540 96),(R (R Z4921 u22 22) u76 76),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2525 113),(R (R Z5666 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u110 Z3219 110),(R Z6952 u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3455,Z7123,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z793 79),Z4320,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1980,(R Z5086 u22 22),Z1980,Z1980⟩,⟨(R u113 Z2739 113),Z6023,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3670,(R Z7493 u88 88),Z249⟩,⟨Z1072,Z4664,Z1072,Z1072⟩,⟨(R u110 Z2163 110),Z5256,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z2911 u88 88),Z6571,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z423 1),Z3858,Z7596,(R u1 Z423 1)⟩,⟨Z1345,(R Z4795 u22 22),Z1345,Z1345⟩,⟨(R (R Z2294 u76 76) u100 100),Z5431,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3100,(R Z6804 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z634 15),(R Z4106 u76 76),Z7761,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4946 u22 22) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z5704,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3245 63),(R Z6981 u92 92),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7153,(R u1 Z102 1)⟩,⟨Z964,Z4458,Z964,Z964⟩,⟨Z2029,Z5134,Z2029,Z2029⟩,⟨Z2790,(R Z6115 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z288 102),Z3708,(R Z7515 u88 88),(R u102 Z288 102)⟩,⟨Z1155,Z4716,Z1155,Z1155⟩,⟨(R u110 Z2179 110),Z5309,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z2961,Z6643,Z2961,Z2961⟩⟩,⟨⟨(R u26 Z471 26),Z3884,(R Z7645 u92 92),(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),Z4837,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z5471 u36 36) u100 100),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3128 63),Z6834,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4158,Z7830,(R Z694 u46 46)⟩,⟨Z1782,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1782,Z1782⟩,⟨(R Z2593 u82 82),(R (R Z5774 u36 36) u100 100),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3270 63),Z7028,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z158,Z3563,(R Z7320 u92 92),Z158⟩,⟨(R u18 Z981 18),Z4510,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z2081 u100 100),Z5187,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2840 127),Z6311,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3759,(R Z7537 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R Z4748 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2224,(R Z5351 u22 22),Z2224,Z2224⟩,⟨(R Z3015 u90 90),Z6721,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4000,(R Z7679 u92 92),(R u15 Z517 15)⟩,⟨Z1482,Z4890,Z1482,Z1482⟩,⟨Z2454,(R (R Z5609 u36 36) u100 100),Z2454,Z2454⟩,⟨(R Z3198 u46 46),Z6881,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z717 110),Z4206,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1893 u38 38),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2645,Z5819,Z2645,Z2645⟩,⟨Z3322,(R Z7085 u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z7109 u92 92),(R u65 Z26 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4288 u22 22),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1962 102),Z5069,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2699 u100 100),Z5872,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3639,Z7445,(R u1 Z212 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4628,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2138,Z5220,Z2138,Z2138⟩,⟨Z2886,Z6495,Z2886,Z2886⟩⟩,⟨⟨Z390,Z3813,(R Z7569 u92 92),Z390⟩,⟨(R u26 Z1301 26),Z4780,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2263 u36 36),(R Z5404 u22 22),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3085,(R Z6779 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z586,(R (R Z4058 u22 22) u76 76),Z7741,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4930 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z5670 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u110 Z3223 110),(R Z6957 u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3462,Z7128,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4344,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R (R Z5092 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2750,(R Z6047 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3686,(R Z7499 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1111,Z4678,Z1111,Z1111⟩,⟨(R u110 Z2167 110),(R (R Z5271 u36 36) u100 100),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u49 Z2926 49),Z6595,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7617,(R u65 Z434 65)⟩,⟨Z1362,(R (R Z4803 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2315,Z5441,Z2315,Z2315⟩,⟨Z3111,Z6808,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z647 79),(R Z4118 u76 76),Z7768,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4950 u22 22) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),Z6996,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z7164,(R u65 Z116 65)⟩,⟨Z969,Z4468,Z969,Z969⟩,⟨Z2040,(R (R Z5150 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2794,Z6139,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z293 102),Z3719,(R Z7520 u88 88),(R u102 Z293 102)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4724,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2186,(R Z5315 u22 22),Z2186,Z2186⟩,⟨Z2977,Z6663,Z2977,Z2977⟩⟩,⟨⟨(R u26 Z476 26),Z3907,(R Z7653 u92 92),(R u26 Z476 26)⟩,⟨(R u26 Z1409 26),Z4845,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5492,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3151 127),Z6843,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4168,Z7846,Z702⟩,⟨(R Z1789 u36 36),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2609 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7036,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3572,(R Z7340 u92 92),(R Z166 u36 36)⟩,⟨(R u18 Z985 18),(R (R Z4562 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2104,Z5192,Z2104,Z2104⟩,⟨(R u127 Z2849 127),(R Z6371 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3763,(R Z7546 u88 88),Z353⟩,⟨Z1274,(R Z4752 u22 22),Z1274,Z1274⟩,⟨Z2236,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6726,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4018,(R Z7687 u92 92),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z4899,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2478 u46 46),(R (R Z5616 u36 36) u100 100),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R Z3203 u46 46),Z6891,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4216 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),(R Z5043 u76 76),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2665,Z5834,Z2665,Z2665⟩,⟨Z3327,(R Z7090 u88 88),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34973 ok34973)
