import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 7527055294175667142684) (lf 4362346513) (lf 4362346513)) (node (lf 15369609413) (lf 860285394758287372) (lf 15369609413) (lf 15369609413)) (node (lf 1876173) (lf 801717706465624076) (lf 1876173) (lf 1876173))) (node (node (lf 9731907719) (lf 878301993364799516) (lf 9731907719) (lf 9731907719)) (node (lf 58827026571307) (lf 918836583665713192) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458688525) (lf 1098983323445657636) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 6567788577942053109796) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956873) (lf 900827139535339566) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 1117024657037197356) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 108864469516348) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 11140792358) (lf 1958079) (lf 1958079))) (node (node (lf 101165137297544) (lf 981902379597906006) (lf 101165137297544) (lf 101165137297544)) (node (lf 136902151184565) (lf 7896134310629814681664) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 7305541231908302716936) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 945866977925742652) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 7527136358968959959068) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 990896930777956364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 9002893890470824935436) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 10939105320) (lf 11476885643) (lf 11476885643)) (node (lf 1351112876580175884) (lf 927853678659469352) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1504245711217672206) (lf 860288695306485802) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 113643749955258445950943288) (lf 801730900605157412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 927848737702264884) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7084387492795500675124) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398212635) (lf 945863686705791044) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 882798991359115306) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 900799095143464976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 9150566955237920948296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 765686710423339016) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 909834882774548548) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 95660598984744) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123517960) (lf 1004410478975811604) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443662547) (lf 738671708655091732) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479126669) (lf 131952334995496) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174817425) (lf 864790088797028396) (lf 16174817425) (lf 16174817425)) (node (lf 12470512453668770955282) (lf 105015306321970) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056411) (lf 882795693897973796) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 900827140340645946) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7896125296833490157620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 14966931530) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 945853784188928050) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 7600923328666862616592) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 1004384089891045384) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 9127526408) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 13556842570) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1116988373152940072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1004403882979688484) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114419) (lf 9932603412) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 113262784528428) (lf 11745239183) (lf 11745239183)) (node (lf 102816485367955) (lf 963875879145439276) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443285653) (lf 122607895019576) (lf 16443285653) (lf 16443285653)) (node (lf 1007727) (lf 1098968476817358884) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 1080969474624847936) (lf 1761431) (lf 1761431)) (node (lf 66524279136309) (lf 9150566945342316298294) (lf 66524279136309) (lf 66524279136309)) (node (lf 193522637176920) (lf 1004423677276291154) (lf 193522637176920) (lf 193522637176920)) (node (lf 3178789) (lf 909828285704781880) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 963856087935942684) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 909832137216704520) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 90169349013516) (lf 7181262891) (lf 7181262891)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 7379508363183486566428) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 105012756185100) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 828739304229896204) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490069641) (lf 878307490923020316) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 918839882200645672) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 1004403883113906214) (lf 13758980293) (lf 13758980293)) (node (lf 16577880279) (lf 6789167521225479897124) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 981880387217866798) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638464533) (lf 7527082325669036064814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1826876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034801) (lf 91266445148198) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 14764703804) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8855337961075482624028) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1098983321835044876) (lf 1646665) (lf 1646665)) (node (lf 202317723713640) (lf 115458116829196) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1155085) (lf 107214463729704) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1117004865827602472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 1004410480452206634) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956283577) (lf 101166076067876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7748434236364146507923) (lf 1080971125033140276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 8043618184630142189620) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191309338) (lf 1004423676336767044) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293443) (lf 828760191998033970) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 810727101253910544) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 9150548943038434689100) (lf 33539064504365) (lf 33539064504365)) (node (lf 2007269) (lf 101164197019656) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 134153572876356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 105557411594280) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 14966489108) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315731) (lf 747678906030800916) (lf 16846315731) (lf 16846315731))) (node (node (lf 918813498284261508) (lf 136352529055784) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131954281660560) (lf 1080962874132037676) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 891817741525762098) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 111061680865316) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286293) (lf 981886984287633466) (lf 1286293) (lf 1286293)) (node (lf 101717107957911) (lf 7896134304032744914996) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 1098989372571549770) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 990889781536456754) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 7896107262643771342864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564855) (lf 860280996443275272) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 74773770731528) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375437) (lf 14764703832) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 900818886352863272) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 1004410480049553444) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 119859854393388) (lf 11745222791) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 927851479636181036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134154513055892) (lf 1004413779926663224) (lf 134154513055892) (lf 134154513055892)) (node (lf 2105591) (lf 828753594928267302) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 918844288233209928) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 7527172404258653405242) (lf 35737953542185) (lf 35737953542185)) (node (lf 193522637144096) (lf 122610311200856) (lf 193522637144096) (lf 193522637144096)) (node (lf 3309861) (lf 945857082723811384) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 783712100156801052) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1004418174752014344) (lf 1630403) (lf 1630403)) (node (lf 1925291) (lf 6272640659568023879692) (lf 1925291) (lf 1925291)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 8855247889082935050268) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 1004411577950584844) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 945832893065166860) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 918820090991370268) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 1080969471201902632) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738501) (lf 1004413778718703654) (lf 14832738501) (lf 14832738501)) (node (lf 16577650871) (lf 765702102512386084) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 1116999921649516590) (lf 5570224147) (lf 5570224147)) (node (lf 64325524299813) (lf 7527172397661583638574) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901719) (lf 12818645052) (lf 8120901719) (lf 8120901719)) (node (lf 8657969217) (lf 7231952432688632627242) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 702640709660016656) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 8855355999663247949896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 120952453791804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 8043699236229295472668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 1004393986301149204) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974511) (lf 134149814779916) (lf 1974511) (lf 1974511))) (node (node (lf 42334217805837) (lf 105564055535656) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452175) (lf 1117010363385823272) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 12819185706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905708437688) (lf 9002839860469435924516) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1243008891726479364) (lf 878304194132918326) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1098979476296319140) (lf 9150449850652492824628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191345281055680184474) (lf 1004413780866187334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 9002839868166017318962) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569877) (lf 1080943082922672144) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 9150566958536455831630) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 74772696760328) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 1098986069003403332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 117653515894824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 105013293416468) (lf 1663051) (lf 1663051)) (node (lf 66528306159669) (lf 97866467393556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171471) (lf 102265520603180) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1080963973643681836) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 1004418177570586674) (lf 16443482323) (lf 16443482323)) (node (lf 2105589) (lf 11006705700) (lf 2105589) (lf 2105589))) (node (node (lf 12147990677) (lf 1116999922454822970) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 9150566944242804670516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1564760) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 101160975827000) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 8043744265628499492880) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 860288693024784392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129453998121) (lf 666609714691473420) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408207) (lf 134155183489116) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541129293829) (lf 89620666974236) (lf 22541129293829) (lf 22541129293829)) (node (lf 31338833158153) (lf 981883680853491752) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226456770) (lf 12819136548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114357) (lf 9932963860) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 136352529055788) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 981896874993221676) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 105015709204536) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 882796790993616934) (lf 2056439) (lf 2056439))) (node (node (lf 12416376969) (lf 1080973874818842696) (lf 12416376969) (lf 12416376969)) (node (lf 11511308769138242388008) (lf 9150548933142830039098) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 876647) (lf 1099000919389798492) (lf 876647) (lf 876647)) (node (lf 3522857) (lf 891820483057057852) (lf 3522857) (lf 3522857))) (node (node (lf 1564823) (lf 864776894657429532) (lf 1564823) (lf 1564823)) (node (lf 11953940561512800755778) (lf 1098983321566609416) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16846250155) (lf 747674510937079820) (lf 16846250155) (lf 16846250155)) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 7379535384781250838556) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 14966423564) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 1098955282677465100) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 981891931620196380) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 963880277192015912) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 122606687289382) (lf 1695823) (lf 1695823)) (node (lf 66528306077753) (lf 801730897652367396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 878304193998700596) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 7379517383576880857140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 1004411581708681284) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 93464394432554) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 7895909104260166680592) (lf 14698111123) (lf 14698111123)) (node (lf 855786745484361882) (lf 8043744296414825070664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 134148204068924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 8043744272225569259548) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 1004403881905946644) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852679219) (lf 1098955282677825548) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787531) (lf 113260637044776) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 900815587817930796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 1098983323848310826) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255135803) (lf 90166933291044) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243022086335799300) (lf 1116992774085738550) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1098979476296204436) (lf 8043681235024925491252) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810525) (lf 1004423676470984774) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 1098976173398392882) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 7896017190651223769104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658617006051033448476) (lf 122606552866852) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 108858631192646) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 810743593928343592) (lf 127005875298439) (lf 127005875298439)) (node (lf 50032947060747) (lf 1004396186398179364) (lf 50032947060747) (lf 50032947060747)) (node (lf 1675405039932162100) (lf 828743699323617300) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 3154239499) (lf 109955995164716) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 918836583665713196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400341) (lf 105015306682418) (lf 16443400341) (lf 16443400341)) (node (lf 1056891) (lf 90166933520420) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 927847087293972544) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1826920) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 107764488110136) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 837755296490520604) (lf 188431) (lf 188431)) (node (lf 17248559289) (lf 882810539452432392) (lf 17248559289) (lf 17248559289)) (node (lf 108807751456828358694338600) (lf 6125057699778824273932) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539279) (lf 990907373722501202) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 783715955829489692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 900819985864507432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634058124478159274122) (lf 105014367027236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 1098959680724205588) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 837765199141748782) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661834773) (lf 1117005965339246636) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788950) (lf 1098983324787834936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023663) (lf 91266444918822) (lf 2023663) (lf 2023663))) (node (node (lf 12416458889) (lf 1117004870861127756) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 9150485886046581620800) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 107759119401020) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627507527822) (lf 963856087935975452) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 860277698176778252) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925325) (lf 765688908372852748) (lf 1925325) (lf 1925325)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 270353) (lf 6715425576528734748700) (lf 270353) (lf 270353)) (node (lf 13758931077) (lf 1004400582834143244) (lf 13758931077) (lf 13758931077)) (node (lf 131957100675276) (lf 7231952416195958210572) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 13490004103) (lf 837759151358033948) (lf 13490004103) (lf 13490004103)) (node (lf 90068884532267570048622626) (lf 1080966172666970152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132458639373) (lf 1099000915631702052) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 747687702123823140) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 918829992434565166) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286629) (lf 6862999539014284247086) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 122608834625596) (lf 135804116066455) (lf 135804116066455)) (node (lf 1827007) (lf 120957419880486) (lf 1827007) (lf 1827007))) (node (node (lf 101165808402568) (lf 1117010366271782998) (lf 101165808402568) (lf 101165808402568)) (node (lf 16711622837) (lf 9150512907644345892928) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 76974940848136) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 111056580591676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1004423672578670604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 108861046964236) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 13086588968) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 963882476215304232) (lf 1433647) (lf 1433647)) (node (lf 1504262753983479822) (lf 105014769451050) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 113643749955258445950812216) (lf 9002812838871671652388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 963877534721294388) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 7379535397975390371892) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033349713947) (lf 1004418178778546244) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 120957688315946) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 918813493921382416) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9150666034429723279432) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 801715504489578504) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 13154058308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 30239321546759) (lf 98959536521256) (lf 30239321546759) (lf 30239321546759)) (node (lf 110514274869385) (lf 1004411578487455764) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 738671709728833556) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 136347495235619) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886327440) (lf 900818886352863276) (lf 12886327440) (lf 12886327440)) (node (lf 14698602707) (lf 122607492366386) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 9002893903664964468772) (lf 2056379) (lf 2056379))) (node (node (lf 10537312403) (lf 918836589504331834) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 8043699249423435006004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567303803656044572) (lf 1004418179181199434) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3490065) (lf 990889780731117618) (lf 3490065) (lf 3490065))) (node (node (lf 121506572181645) (lf 7896071233846752313360) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 860277697908342792) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 120955406614536) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 134153975529546) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 918823943845543952) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 819754091852234792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 105014366797860) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712114419) (lf 81369766526996) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 117658683621420) (lf 13892722831) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 1080969471201902636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184259268) (lf 882810542673657912) (lf 134155184259268) (lf 134155184259268)) (node (lf 974959) (lf 765703200144965670) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 7379562422871689527354) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520221224992) (lf 115461539561554) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195173) (lf 12348751928) (lf 3195173) (lf 3195173))) (node (node (lf 1564833) (lf 981870486713860124) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 12818907144) (lf 614467) (lf 614467)) (node (lf 1958123) (lf 738667310608580620) (lf 1958123) (lf 1958123)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 7527082315773431414812) (lf 12953329821) (lf 12953329821)) (node (lf 47834057990151) (lf 122604942229516) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211023) (lf 882782497342455820) (lf 7584211023) (lf 7584211023))) (node (node (lf 900799099506311300) (lf 900827138327379996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361715851) (lf 927847081589604392) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713566560397) (lf 122606687060006) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 765702100633337892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 981891932828155950) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 9150395804158429397038) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 122609640030268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056889) (lf 1098969576328855590) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 1117012567442522202) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 7600977402648716738632) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 6272631650169745866760) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 852028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 9150485866255372320796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 1099000914021089292) (lf 48933166964805) (lf 48933166964805)) (node (lf 202318730371182) (lf 9395961868) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 24740957921293) (lf 100066497314856) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 963883575726948392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 891817740988891178) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140754200477940) (lf 828752497295687716) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 1116991674574110772) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9150422829054728552500) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139091) (lf 107764958167108) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 101167015591986) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521685) (lf 837748699420786704) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504349) (lf 9150566957436944203852) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876165) (lf 828737104132898824) (lf 1876165) (lf 1876165)) (node (lf 3473729) (lf 945863679793578052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 109955994976296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514207752328) (lf 1004418175557320724) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315699) (lf 8117315071340380995604) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095555379338) (lf 95668450738220) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131954281660560) (lf 1116991671687872556) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698569875) (lf 1004411580500721714) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 909817290588504100) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220741) (lf 1080966176089964602) (lf 1220741) (lf 1220741)) (node (lf 135802102669491) (lf 9150512901047276126260) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853197) (lf 1099000918181838922) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 9003001997752602951730) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084556) (lf 9150485859658302554128) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564847) (lf 1004396184519131144) (lf 1564847) (lf 1564847)) (node (lf 66527500738601) (lf 6124985642184786214924) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 852056) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 981891930814890000) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 918833285130780712) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 891817740586237988) (lf 120410416439435) (lf 120410416439435)) (node (lf 2040053) (lf 882786896731209748) (lf 2040053) (lf 2040053))) (node (node (lf 13892706439) (lf 131952334995500) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 963880277192015916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269451923604) (lf 12819300408) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105583) (lf 101166210285606) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 963880282359513160) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 8855337977568157040698) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 12818645080) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 990893079266000952) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 810733698323677212) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 122604674023432) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 747674507984289804) (lf 16040943819) (lf 16040943819)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 9150395794262824747036) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 909832137485139980) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 76971720015884) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 918841536836894748) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 1116998268757737512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758931085) (lf 12819152934) (lf 13758931085) (lf 13758931085)) (node (lf 9150697582724241866934) (lf 8117333094534983532580) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 819754099167117364) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299797) (lf 8043699246124900122670) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 134153237332028) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056833) (lf 101166478721066) (lf 1056833) (lf 1056833))) (node (node (lf 12550643867) (lf 6641530507245635469328) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 9150503904843137646664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 738665111585325064) (lf 1925283) (lf 1925283)) (node (lf 3473719) (lf 6980042812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 8855355975473992138780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 1004396185324437524) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105585) (lf 990868890010189836) (lf 2105585) (lf 2105585))) (node (node (lf 81000834017446539126980612) (lf 107215269134376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1080983764853276712) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 14966669354) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 11006345252) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1243022086335799314) (lf 864791194952532022) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1098979476296319124) (lf 7527172400960118521908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 14966898758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 11945869362) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 7084333429808762830864) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 9150566962934502342742) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369543845) (lf 74773770502152) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 13288276038) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 89619861700624) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 119852807585832) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 1098983322371915796) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528306044981) (lf 801722103438393364) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1140973575) (lf 105564055535660) (lf 1140973575) (lf 1140973575)) (node (lf 30240126951443) (lf 1116992771199516716) (lf 30240126951443) (lf 30240126951443)) (node (lf 14832787605) (lf 105015306551346) (lf 14832787605) (lf 14832787605)) (node (lf 2105565) (lf 134151425392676) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150666023434607001652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 1826904) (lf 1810589) (lf 1810589)) (node (lf 3473693) (lf 990893079265771576) (lf 3473693) (lf 3473693))) (node (node (lf 270351) (lf 9150548910053085855760) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 1004403881100640264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500509225) (lf 81373255860236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440975) (lf 16375513192) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926016521) (lf 107212853018652) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 1080962874132037672) (lf 57728185999397) (lf 57728185999397)) (node (lf 8043708269824413548682) (lf 14966620196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 134150351650836) (lf 2007269) (lf 2007269))) (node (node (lf 10035172900632860393480) (lf 810743601377476654) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 1080976068271767596) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 122607895248952) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056431) (lf 11140562982) (lf 2056431) (lf 2056431))) (node (node (lf 10805747849) (lf 1117002669690388552) (lf 10805747849) (lf 10805747849)) (node (lf 106115288719541) (lf 7527172407557188288576) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 134153237332072) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 13153894460) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 900805692213264412) (lf 1826967) (lf 1826967)) (node (lf 11953832472922519257092) (lf 1099000913752653832) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772246187) (lf 765688906493804556) (lf 15772246187) (lf 15772246187)) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 7527109337371195686940) (lf 1351843) (lf 1351843)) (node (lf 127007083520135) (lf 945860934504169484) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943823) (lf 7305793435686459179020) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 1080953531236483100) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 981894675969933352) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 1004423674323501094) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305946681) (lf 97867541135396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7527091336166825705524) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133398278219) (lf 1004413780731969604) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018097) (lf 990885382684377130) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 79167790317584) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 8855401035659521736776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8929278100447367282850) (lf 747672310840082440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 108864805060676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 9150548916650155622428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 105013293056020) (lf 57729259970569) (lf 57729259970569)) (node (lf 7718199347) (lf 6567779561946705330196) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093899) (lf 113262784528424) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953444497) (lf 1116988373152940076) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421186) (lf 1099000916034355242) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13946292525157864652858) (lf 1098968476816998436) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 10537312403) (lf 1116999922186387510) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 8855337974269622157364) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 108864469794886) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 107764085456946) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280076) (lf 9150395787665754980368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 14965792828) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 882780299661443080) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 1098987168514900038) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 9597689991) (lf 9597689991)) (node (lf 819750800901554310) (lf 864786790262095912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 860285396368900132) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724918087124272316468) (lf 101165002326036) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 109964249595948) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1116994970222805036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 1098983324385181746) (lf 16443482309) (lf 16443482309)) (node (lf 1056887) (lf 1098968476817227812) (lf 1056887) (lf 1056887))) (node (node (lf 1237139) (lf 927848738507571264) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 7527172402059630149686) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 16376127604) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 882806687940509752) (lf 3408159) (lf 3408159))) (node (node (lf 10551816850932691550222) (lf 864776894657396764) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1153027620231119008) (lf 1004410478170505224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205353373736) (lf 6789140486433576091660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162451) (lf 120953259130968) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205152082650513412) (lf 878297595318222876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940896786378424328) (lf 1080963973643681832) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 122606553071652) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 990873288862040084) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 878304193596047406) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299827) (lf 1080981565829988396) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104419557713690646) (lf 1099000916973879352) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023647) (lf 1098969576328626214) (lf 2023647) (lf 2023647))) (node (node (lf 828750302433935496) (lf 963883583041880142) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 7896125303430559924288) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 909835981346619452) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 981870486713892892) (lf 2214830097) (lf 2214830097)) (node (lf 13758963909) (lf 1004392886252634124) (lf 13758963909) (lf 13758963909)) (node (lf 1974501) (lf 8117333081340843999244) (lf 1974501) (lf 1974501)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 532513) (lf 6862999529118679597084) (lf 532513) (lf 532513)) (node (lf 8412634141899923931268) (lf 860288693293219852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 878304192388087836) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 1116994970222805032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495245658989871116) (lf 1004396186532397094) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130775) (lf 91270471270436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 918841538044854318) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 7084360467899201519662) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 122609103093820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445859000902036996286) (lf 11140923430) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101165808386184) (lf 1117010368419266646) (lf 101165808386184) (lf 101165808386184)) (node (lf 16711688377) (lf 9150548936441364922432) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 630578721601978376) (lf 1876131) (lf 1876131)) (node (lf 3227955) (lf 14093533244) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 7527172387765978988572) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 105012756545548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 891789699013197836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 95668450738216) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 981896874993221672) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262753983447054) (lf 122606955495466) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 113643749955258445145505848) (lf 828752495416639524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 981891933230809140) (lf 14161240211) (lf 14161240211)) (node (lf 134702322573461) (lf 7527109350565335220276) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765561280206010400794) (lf 122608700555332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3219847) (lf 11409358890) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025429) (lf 1080943082922639376) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 8043708269816829296716) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 97865662087176) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 120959433146436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 100059182366760) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490503876) (lf 1004413777510744084) (lf 13490503876) (lf 13490503876)) (node (lf 16577880275) (lf 9002749779680795328532) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 136350381572136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107700398) (lf 918833285130780716) (lf 16107700398) (lf 16107700398)) (node (lf 16309215443) (lf 882810542271004722) (lf 16309215443) (lf 16309215443)) (node (lf 16846315707) (lf 108862657576996) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 8855355988668131672116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853197) (lf 122609103208522) (lf 14832853197) (lf 14832853197)) (node (lf 3522833) (lf 97863514914866) (lf 3522833) (lf 3522833))) (node (node (lf 720662262378037388) (lf 9150449830861283524624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581247) (lf 1004392885984198664) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 9127657480) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 111057654448202) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 837768490630152232) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 122606552842276) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007283) (lf 81370840268820) (lf 2007283) (lf 2007283))) (node (node (lf 11745222795) (lf 117660831105068) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 1116998268757737516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120960373522580) (lf 1004410481391730744) (lf 120960373522580) (lf 120960373522580)) (node (lf 14093889000144529899582) (lf 765703203097755686) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 7527136375461634375738) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337443753328672) (lf 1098993770618060882) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227941) (lf 12348883000) (lf 3227941) (lf 3227941))) (node (node (lf 1826977) (lf 1080949679992406044) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 14966390792) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 8117306059743079727116) (lf 2056427) (lf 2056427)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 7896017197248293535772) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 882810539720867852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 891789696731414540) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 918820090991108124) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 963875879145439272) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738507) (lf 1004410480183771174) (lf 14832738507) (lf 14832738507)) (node (lf 16577781975) (lf 7231889378995314442276) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1080959579020197934) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 14965997628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034753) (lf 801734196187250730) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 1117024662070427760) (lf 6107389979) (lf 6107389979)) (node (lf 67623924949035) (lf 7896125307828606435400) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 16375513148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 7600977378459460927516) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 860277698713649172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723048) (lf 120955675049996) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143965709) (lf 107214597963816) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 1080977167783411752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 1004411579963850794) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315284664) (lf 8117396144929766834212) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465171) (lf 1116999922052169780) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 7379562419573154644020) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410684874907) (lf 1098986074036666436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 8117396152626348228658) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 864770297587662864) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 9150666036628746534988) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876133) (lf 882780298319200264) (lf 1876133) (lf 1876133)) (node (lf 3506497) (lf 107759119564868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 734172510832263184) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 112155286667304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490503816) (lf 122605479329812) (lf 13490503816) (lf 13490503816)) (node (lf 16309182643) (lf 93468420816916) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 98966985670700) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16107700368) (lf 864791188308672556) (lf 16107700368) (lf 16107700368)) (node (lf 8929206034056095482002) (lf 1004413779524010034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056437) (lf 11006574628) (lf 2056437) (lf 2056437))) (node (node (lf 1482901) (lf 1080971125435793466) (lf 1482901) (lf 1482901)) (node (lf 101717107859607) (lf 8043744285419708792884) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 14094426194) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 882806686598266936) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 7896125277042280857616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 860285394489851912) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 6272559594774731063308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 16375513176) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 927840484519739432) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 1004411579561197604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114357) (lf 891794095985967124) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892968591) (lf 131954482479148) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 1080973869248479276) (lf 1482805) (lf 1482805)) (node (lf 134155184144532) (lf 14966784056) (lf 134155184144532) (lf 134155184144532)) (node (lf 2105567) (lf 828753596807315494) (lf 2105567) (lf 2105567))) (node (node (lf 10134659209) (lf 963880284506996808) (lf 10134659209) (lf 10134659209)) (node (lf 66524279119913) (lf 9150485882748046737466) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 134153237332056) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 101162049798200) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 819740897712635932) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 1004423672310235144) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 7527091322972686172188) (lf 319523) (lf 319523)) (node (lf 113812943986823) (lf 1004413776973873164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 990868890009960460) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 927848736091652124) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 918844280247222312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738445) (lf 14966636582) (lf 14832738445) (lf 14832738445)) (node (lf 2039929) (lf 765702103586127908) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878301994975412276) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 6863008549512073887796) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 134155384815676) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 828755796904312874) (lf 2105593) (lf 2105593))) (node (node (lf 14698127515) (lf 7379400270195359711248) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 7896134315027861192776) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 6272640657369000624136) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 134148203937852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 9150503880653881835548) (lf 98967120789636) (lf 98967120789636)) (node (lf 57729259986953) (lf 860285395295158292) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 76972793987084) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136196747268) (lf 109964249595944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 1117012562409111592) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 1004418177033715754) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200461496) (lf 90165859549220) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1243022085866012676) (lf 900827140072210486) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002839869819446395028) (lf 7600959377255090946100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 97862440943666) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 7379508356586416799760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33538661785629) (lf 9150666042126304673878) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1098953083654209544) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 120959567364166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 878300893047848976) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 131948911886376) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1099000914557960212) (lf 58829174317131) (lf 58829174317131)) (node (lf 1675405039932162148) (lf 801722104512135188) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3154255887) (lf 107215269134380) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 864793387331960876) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400389) (lf 122607492595762) (lf 16443400389) (lf 16443400389)) (node (lf 2007261) (lf 945846087607533604) (lf 2007261) (lf 2007261))) (node (node (lf 3691175955) (lf 918839888039215168) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 14967079004) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 101162049568824) (lf 3490077) (lf 3490077))) (node (node (lf 516129) (lf 85764860084252) (lf 516129) (lf 516129)) (node (lf 11806492703664705568800) (lf 105012487749640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820872) (lf 666609716570521612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457359) (lf 115455700959314) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061023700435124228) (lf 89620667007004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 1116991671687872552) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 945860936114782244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547829) (lf 990873288056700948) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035172900632860393480) (lf 878300895061114926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1117004865827602476) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1004423675531460664) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056415) (lf 91265371176998) (lf 2056415) (lf 2056415))) (node (node (lf 12416458901) (lf 1117002671837872200) (lf 12416458901) (lf 12416458901)) (node (lf 12416639157) (lf 7896107289032050409536) (lf 12416639157) (lf 12416639157)) (node (lf 843843) (lf 6051162634893771505672) (lf 843843) (lf 843843)) (node (lf 3244331) (lf 945863679390810172) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 918820090991181852) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 860268902083624972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974507) (lf 7231889365801174908940) (lf 1974507) (lf 1974507)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 9150422815860589019164) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 1004418175020449804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1080971123422527516) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 1080973869248479272) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 1099000915765919782) (lf 43435743043599) (lf 43435743043599)) (node (lf 66527500640313) (lf 801730899531415588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8855256909476329340980) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626206978131) (lf 13154902084) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018049) (lf 93465468174378) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 810727101253877776) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078618) (lf 9150548940839411433544) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 765686707470549000) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 891820484265033796) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 9150566931048665137180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 122605479100436) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577896691) (lf 738671706776043540) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 117660831105064) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174817455) (lf 819754091852234796) (lf 16174817455) (lf 16174817455)) (node (lf 12470404365078690807826) (lf 860288695843356722) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056435) (lf 107763145932836) (lf 2056435) (lf 2056435))) (node (node (lf 12147925139) (lf 864793393975787578) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 9150485879449511854132) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 1098987173548294214) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 11946229810) (lf 3408145) (lf 3408145))) (node (node (lf 86322065875085) (lf 7084369458605781860368) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 122608700391487) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 13556711498) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652258) (lf 900815587817930792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 1004400584444756004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1675403390463279156) (lf 8117396136133673811988) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9731956875) (lf 112161125400620) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 900825483422728236) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832672917) (lf 1099000916571226162) (lf 14832672917) (lf 14832672917)) (node (lf 1056879) (lf 990882084955062308) (lf 1056879) (lf 1056879))) (node (node (lf 1237127) (lf 981890282822516800) (lf 1237127) (lf 1237127)) (node (lf 35737953558581) (lf 9150485880549023481910) (lf 35737953558581) (lf 35737953558581)) (node (lf 8657805401) (lf 16376389748) (lf 8657805401) (lf 8657805401)) (node (lf 3490079) (lf 108863999754296) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 900805692213231644) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 891817738707189768) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 738667308729532428) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 134148204068952) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205152083120300038) (lf 810737553593761820) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1400875) (lf 1116992771199516712) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1004423674189283364) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147447) (lf 9003001981259928535060) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 864786796906020910) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 29140480991253) (lf 1117010363385823276) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419007622332438) (lf 107764957872188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))) (node (node (lf 87970997764232) (lf 981897981551394894) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711622839) (lf 8043699256020504772672) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 630578718649188360) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 13288128572) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 1080949679992438812) (lf 4362346525) (lf 4362346525)) (node (lf 15369576645) (lf 1004393985764278284) (lf 15369576645) (lf 15369576645)) (node (lf 16175112397) (lf 765688909446594572) (lf 16175112397) (lf 16175112397)) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 1319069) (lf 7084360458003596869660) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1004403881369075724) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 828739303156154380) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490004101) (lf 864780749122306076) (lf 13490004101) (lf 13490004101)) (node (lf 102816082649227) (lf 900825483422728232) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495245658989821964) (lf 1004400584578973734) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16712130743) (lf 747687704002871332) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 963877534318641198) (lf 10805715081) (lf 10805715081)) (node (lf 64325524332597) (lf 7379508373079091216430) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 1564732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105473) (lf 945847187119161382) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1080983768276009050) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 9150566950839874437184) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925351) (lf 666607515668217864) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 720956) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 7896107269240841109532) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466157489704943750) (lf 122604942589964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 111060070252556) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 98966985670696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1080976068271767592) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 882810541734133802) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554745) (lf 7231952429390097743908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 1080962877555081268) (lf 14161436819) (lf 14161436819)) (node (lf 101716973625493) (lf 7600896326860307644468) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374874) (lf 990899682979577924) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3285391) (lf 1098971775352111146) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069845) (lf 1116971880478474256) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 8043744298613848326220) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 828737102253850632) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 13154189380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 102258474057768) (lf 30239724199943) (lf 30239724199943)) (node (lf 110514207752328) (lf 12819005460) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880243) (lf 6567788569145960087572) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 136347495456808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16107552912) (lf 963869282075574316) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 1004410480989077554) (lf 14430134419) (lf 14430134419)) (node (lf 16846250203) (lf 891802892078989348) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147990677) (lf 927848738104918074) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957927) (lf 9150503893848021368884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 1004423676739420234) (lf 1810651) (lf 1810651)) (node (lf 3178773) (lf 1098976173398622258) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 7527172381168909221904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1004393985495842824) (lf 1564859) (lf 1564859)) (node (lf 1108016365720617126) (lf 134149546344456) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244363) (lf 1098989367538155594) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 927848735286345744) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 864790088797028392) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 882810541331480612) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662517) (lf 1098959680723976212) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 119857706909740) (lf 13892706443) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 918844280247222316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184259220) (lf 1004411580903374904) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105595) (lf 801731997163995174) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 918844286085726280) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 9150449853951027707962) (lf 66524279136297) (lf 66524279136297)) (node (lf 193522637176864) (lf 1099000918718709842) (lf 193522637176864) (lf 193522637176864)) (node (lf 3260709) (lf 134152767569976) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1116978477548240924) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 945860934235734024) (lf 1614019) (lf 1614019)) (node (lf 1925323) (lf 738667311682322444) (lf 1925323) (lf 1925323)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 1581217) (lf 8043591149838238384156) (lf 1581217) (lf 1581217)) (node (lf 98531217821732469624815622) (lf 1004410478438940684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960495) (lf 9395732492) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 918823944650850332) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 981890277923356712) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758980237) (lf 1004411579695415334) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 93469494558756) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1116988376039227438) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 9150449847353957941294) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401673) (lf 122610311200828) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 828755793951522858) (lf 1056881) (lf 1056881))) (node (node (lf 10537361555) (lf 702640709391581200) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 8043699260418551283784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 738665109706276872) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 115454627168316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 7896125283639350624284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1004392886789505044) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730371176) (lf 9396092940) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 42334217707533) (lf 102265520603176) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452199) (lf 1117005965339246632) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 1004413778987139114) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315284664) (lf 828752498369429540) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931262867980292) (lf 837769597188259894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 7527136372163099492404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 1099000917779185732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 828760194950823986) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 900799095143497744) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 9150548944137946316878) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 9127297032) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 1098986069003272260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 878287698908119056) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 113254932512808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490487432) (lf 1004423673115541524) (lf 13490487432) (lf 13490487432)) (node (lf 2007157) (lf 801722101559345172) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379332) (lf 100066497314860) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466419) (lf 900819985864507436) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 14966734898) (lf 14832787653) (lf 14832787653)) (node (lf 2056413) (lf 120957285662756) (lf 2056413) (lf 2056413))) (node (node (lf 10537312389) (lf 1116994973108994106) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 9150548929844295155764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810637) (lf 14966997074) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 12348522552) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489035404) (lf 7896134284241535614992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705601592) (lf 1004400582565707784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 6567707499954620760076) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 14764802140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541129293831) (lf 1116999919636250640) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241161) (lf 963869282075574312) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768011) (lf 1004413778584485924) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712114405) (lf 120956211920916) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 136350381572140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 1117002666804314156) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1004418177973239864) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 8117396146029278461990) (lf 2105535) (lf 2105535))) (node (node (lf 12416376981) (lf 981894683016511560) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023593) (lf 8043699252721969889338) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 134155384815704) (lf 942181) (lf 942181)) (node (lf 3457321) (lf 990893080071340088) (lf 3457321) (lf 3457321))) (node (node (lf 1237135) (lf 837755296490553372) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 105012488110088) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 8117315066942334484492) (lf 16846250187) (lf 16846250187)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 7084387479601361141788) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 12818939916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 76972793757708) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 963877533110681628) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 927851479636181032) (lf 33538124898341) (lf 33538124898341)) (node (lf 990904631520952460) (lf 1004418176765280294) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306077785) (lf 6789203550022498926628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 837768497676632116) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7084369478396991160372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510664) (lf 891820491177246788) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2105585) (lf 11408998442) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 7526974222785304559632) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 9150512912042392404040) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 747672308961034248) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 120953259130940) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 9150512887853136592924) (lf 125356406513826) (lf 125356406513826)) (node (lf 57730333745221) (lf 1004400583371014164) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679251) (lf 1098955282677694476) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 112161125400616) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452263) (lf 1117024657037197352) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 122606955724842) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 990882084149493796) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 963877534855512118) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 7896107282434980642868) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 122608834773062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 97863514685490) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 7527082309176361648144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658630518499585720364) (lf 9150666044325327929434) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 13288407110) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 4764803079) (lf 4764803079)) (node (lf 127005338427527) (lf 136347495268392) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979623499) (lf 1004393987374891044) (lf 58829979623499) (lf 58829979623499)) (node (lf 13724918087124272316468) (lf 9002812830075578630164) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 109962102112300) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 900822184887795756) (lf 63225878470707) (lf 63225878470707)) (node (lf 14161584277) (lf 1004423675128807474) (lf 14161584277) (lf 14161584277)) (node (lf 140754267570396) (lf 990882084149723172) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 5838659591) (lf 918841539252813888) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 7600923349557583544374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1564776) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 1098979471933276216) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 810733698323644444) (lf 221199) (lf 221199)) (node (lf 12953526433) (lf 122604673794056) (lf 12953526433) (lf 12953526433)) (node (lf 108807456308923179341512744) (lf 666609717644263436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 1098993765584666706) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740205138888510980100) (lf 107212853051420) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57728185999369) (lf 864791188308672552) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058123378647646346) (lf 1004418176631062564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007221) (lf 81370840498196) (lf 2007221) (lf 2007221))) (node (node (lf 1224988445433233416) (lf 819750800632234030) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661834789) (lf 1080977167783411756) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 105015709335608) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056383) (lf 990883183661121574) (lf 2056383) (lf 2056383))) (node (node (lf 12416360585) (lf 963882483530252364) (lf 12416360585) (lf 12416360585)) (node (lf 136901614297269) (lf 8043681241621995257920) (lf 136901614297269) (lf 136901614297269)) (node (lf 843811) (lf 6124949611188743929864) (lf 843811) (lf 843811)) (node (lf 3391789) (lf 107758045659196) (lf 3391789) (lf 3391789))) (node (node (lf 1826959) (lf 927827290380140572) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 1004384090159480844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175161549) (lf 93467883945996) (lf 16175161549) (lf 16175161549)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 7379562406379015110684) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 122604942458892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 882782499758440460) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 1116999920441557020) (lf 13624270987) (lf 13624270987)) (node (lf 1351104630041640972) (lf 1117002666804314152) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1504262753983479878) (lf 860285396771553322) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 113643749955258445950943320) (lf 8117369123332002562084) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 918841538447507508) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 9150404814656219037748) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626206978123) (lf 14966882372) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248952513) (lf 107763548586026) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 864770297587630096) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998013082) (lf 8855419050058031251528) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (node (lf 3178813) (lf 111063828348996) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10000343173) (lf 3309947) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 882810540257738772) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846332147) (lf 90169885884436) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787525) (lf 119857706909736) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174669969) (lf 837768490630152236) (lf 16174669969) (lf 16174669969)) (node (lf 12470512451469747699730) (lf 1004403883919212594) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056427) (lf 882795692824231972) (lf 2056427) (lf 2056427))) (node (node (lf 1220755) (lf 878307492936286266) (lf 1220755) (lf 1220755)) (node (lf 30239992635415) (lf 7600977391653600460852) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398229021) (lf 1099000917913403462) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440913) (lf 134152364916786) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230797) (lf 7084387473004291375120) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1004379691844468744) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 891787498916200456) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 120959835799626) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 864770297789153296) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583015338118) (lf 918829986595848232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 860288694903832612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1675405039932047412) (lf 828743702276407316) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 9731956871) (lf 113260637044780) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 918839882200645676) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482261) (lf 105015708975160) (lf 16443482261) (lf 16443482261)) (node (lf 1007735) (lf 9003001990056021557284) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 981891934036115520) (lf 1499287) (lf 1499287)) (node (lf 31339772813353) (lf 9150548930943806783542) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241853473) (lf 122609640079442) (lf 6241853473) (lf 6241853473)) (node (lf 3522847) (lf 111063023042616) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 918820090991149084) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1004411577682149384) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 7231862344203410636812) (lf 8255266891) (lf 8255266891)) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 878300893853155356) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 32438747504683) (lf 900822184887795752) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 105014367158308) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 6272640672762163413028) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 878307492130979886) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 1080983764853276716) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 122608700391484) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958111) (lf 882796792335859750) (lf 1958111) (lf 1958111))) (node (node (lf 101165808402580) (lf 1080977173353726030) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526453) (lf 9150503900445091135552) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 13556596796) (lf 3457327) (lf 3457327))) (node (node (lf 270365) (lf 1116978477548273692) (lf 270365) (lf 270365)) (node (lf 13490495621) (lf 860280996711710732) (lf 13490495621) (lf 13490495621)) (node (lf 1974477) (lf 801717703512834060) (lf 1974477) (lf 1974477)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p28401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5a1acc3c906b10e861e383a087370f1c1cd4399878e0e62130c21d04c1097610e825c84c708741314293843e0a4a171c22105c50b9e11082e6899b0fb4266425b843a096a212c3e9084914362ac850c8a17156428545098ab214221aac3c906a90bae11082ea85cb088417242e984420ba214ac21f0529109e1f4842688470fa4211441f87d2107a210c3e9084111d61f5847488ef0fac23b45058ab21412283c5590a0d0f6e1e283da9fdf185c7f745378aae14da299c5570a6514c62ab85308a6b155c29a4fe187d63f82877c3e921dd43961be90e4a19716b482950a3843e428a2ccc59921950cb62d8832ca123086c84850298ab240a20e7c221039d40b61e4902ca21305240be425f8b8a097a3adc75b03b5441e08790cc8f071e0c41d88250cb544160b08e4b02f91f9640087e48f2320cc3c8510380c607e2880c193038908ee12d825d001615f411d50ff807243f632d83f721f71ee441450f9821a433287bc2b1013a0a4287ac235105143ce2fa85fb0b3543c60ce901ea1df01ac2e28426a1db088436186bd05d543ae07480e500490fde1ef83f6a1d3004c2c18238a1cf162c00d9064a1cb0f24343815f06a9438e3898564a1c31b042a686d6a1bf058485f50dd8436010486290db8afa08e286cc19d01ba07e23abc1ff100606e43d88756a1af08340bd50d58d860e6a869c6150c26166a1a8c3c902be0d42868c7fb106320cc41850cf855e0a3a846c5b3211943361ef8039026a423c1fb4adb87da0f9c2744a1d95b6288c50e83a513fd42fe2ac868d082e142a725c5591fe24314346850a95b742fc57283a715b537be7258def035a3bda865c58b003609821cec3c70739432686190c4a18f0bac012828703360e7a862c05f04c1430e2e185bf0e090b6610c82d8a183081c0bd50bf875a0ecc5b350bd8d860e72825c717209542ee38c83daa17316b411c50b78b6e015c85ac5d900f642ce40987338fea1cca858c20d030542be0af8356a15b0f1410783daa01703541e0860d0e1e4174316877ba0161dea855c0d5055942a6104855521490e7e1e3839ea14f0f1c361839ea14b064c0e550a38be60294149423d843616c4191823c84a3085402a8250a143167c2ec509f8c4218742cd451789e2145a7dcc9c7144a02ac5734fad9f723eb421a8f9c9f7310ec2178fb8a13b10ec2cf83f6a1371bc437386b2a1330584284509783ba079c0be5095842e024c14247b98fea1ee2849c1dd03ce060a848c5b3009e08ea3a5d025026908d63fa874a808f011c11a508f8f761d363d1874ca11b013c11c4ff18b8a3fc2845c6f70de6095c15c50898c1a0f0c06a82aaa10f183431550798e1e159a196c21b065a41e2842d07d0e8d420e06787150e0942061f4855b0ab2109a83fc2b9013e03b423a507d90761e0a83dc21b064e41e6025823a830b038c08441818302077c0c25077824e13321a1c3c106851cc639887b4a0a30ef4828425f843a01ac15b825ea0eb026c23950738ab2059c012818f03f141c63d2906f908a1dea0fac1e303ea04220dbc567036e41b63fc875190821d42835c20f20d305840c15067a0161f3a067c6bf0d7a166a065c0cb001a033a832c21d04bd3fc610e8ff0a0c7075c07c5061831614a282fc60d0c5941763068241055912b62ad80ed0959416e04d8476a0b3081482890578ace41563d687ff90021ffa829c0470471414610283d4a09f057c10783790305413635c818d071d1b261e386c92097184c3825049809a1012823c23b009e012c27650458cd61b5a0e7c64d024e0b9a0e6c1cd03ba073a821c301021a04da820c5a1046140fe2dd8059081d40f6133822f00f240ee3b18731907a1cc281cc4b309c51ad636187048d631ad437486b0a06f09d411743f187be0fc281ac03d02060322819c21306220a5c11943f987be0fe2818c20702fd40be31382c68e4f1c9c413865ca05b1a440b58354a05705cc0b681f8a0531a440b58508a04f04dc812c7670e93205c3a4502380921012810c6a50f1e2114417501f8d8214ca80ec0990189406e0ba901982de07e280bc6c90735046604c82af0521045e08c811703f140263c1883b10491db6804876c895b188c25650158ab6188c258501384420c947f1501182be0dd40bd500f8ab612b23e0c7f50f814036372862d1086402e42288188f8b20ec3e247bd8b623ff2391c7230f79402641d880c8f9b207c3e6477390761dca803c16103f11f7e39387de901f16dc20647258e4a203a802c21b064e08d2801c21b046908e610d8238a00320ec3b64fff8f0a1dd641687749ffb086c11e4ffb8ace3fe607e87418ffa05a640f874082cf05940b4802482c7059c0b180249fef05740ad80249feb1b040ca85329fe7035407d4ff180d609827f7c55708c212b21e9c3bd07a53fb63068feb8e1e080c7f4c5670e5b1ff4396881d0c553f9e18e811b05cd3f967f2836b06ba0da453e4fe59fca2d641af8a929fcb0d841b68a769fc7046c32182e69fc306440ca84769fbf167434c86549b7f10b421d84371b7d08be109822e9e633cc47f08fde9e573cac7f182ef06063a6a7f1cf3305e23aca7f0cfe11d760bc479c4f319e620c1c17783031d453f8617a830b1d313f7e7ef8f319e620bec1888e969e633ac417b8f309fbf3a9479482ff1ead3cae7958ea905ee3d3a1f9c3df07e5) (q (ReplayFast.packedGroup 6 0xa7c243862b0c5209d42d38609046246cc85051b9841642928dbc04b1ff946d62ec91b38e4a1d8a8d8c7ad235f1ffc2b450afa15e072a8d6c0d50c1a427258fc1fb078a0af45858a751596035407c873b02d241bc3fe85670dba0aac413827d04fe09045958b1f0d86429c1cd81dd03da42ec1a58704a343150405681fb22161fe43fe875102d2418c8d691a1166146b60fd80ad0a82442c3fe816901f2076440e87fb0f223fe43878a750c5618a410786e304de09dc85d834523570de458f51a981aa03e28d3c6f905714696025817aa3471ff440e81690fee41bc06a860d20be209c13780faa3430ecc565519fa03e073c85e519d8bd20a3a803c559200d466e10080af22e946660a2813b0049465e3f184faa32b05240c05193840a44ba8c8c0c3029e071a8c7c0ab231146363b587baa3171d042b4518981aa09fc07c9089230f41bc39d51858d72114c294518381b612928c0c6cb0a6d44ce0ff80ab221644cc8bfc7fd03ae05a407c517d8cfe056427d517b82be0d52895c60b225545e606a9174a2ef0114063517587a6450407c51738c1a451e8a39171904618aa8b7c19f0a691d4e0dd875301f145b61fd8446a2d707840f7817ca2d3034407182ab0c222d2a8b3c4130b35459602f9064a0c7418c0dd5163a2820f4a8a1c1950a6941ce0f48108969f2cc41028b530e222b2c595892d12560304104914302120b141e5856922c62cf42878b4f0292021404090730322071a8b1c2090182022408451598c164564585516188c214d28afc5d10c5144ce0ff9132a2bb182c5a5515b840e05240e35155a2aa2d2a8accb4b22af118425651558406035c305862b10421d0c3eb80fb094a01b48a9c407088d13f627e8b4ea2a311848a7c19f0d9614d28a6c411095e452e37c850a8c5f2074314c62f0dba18a28a4c1ff0acd451e0fe91458e220f4a8a1c0d101c22c2c306827f055545063a187aca27f081438983d30f5a1ffc2b4912f0a1e14ec5a78b51227b15642618ff48ef30a843bc87aaa2771c4c1e95139895a0b1a89bc0411ff944d61fd844ea267442c898d06d037544be389905707a544b60c0815f070d44ae06b84a2a25317fc5a9512781c63fba88fd11f0c5944960c481baa247026c0665121837641b42b348238f5e208a88fd1190ad1447602d808aa237182c31651198ffe208288bc7cf0e75445630882aca22703ec888c7450c591d4e0b48752a21f1f7c3db510588fe3af286cc6270599433e24a80caa193442c3a080faa18f16b411b50b7900e1fda857c19516a13fee04e80a5201d017610180af1ff5016e02d805d03f142ae394875c9ff33fe4885480b83b6202a84ec0f90c561d163a28822a0ff185c25750598b4643f2825c2072211411e05d8024a08b1044285504381ae03ea820c04120051e761c8879d100540f6093864d05d140ce11090c69fdb14ec7f64e4b843a4412425c3c9215d212621a90b6908f087486441b783fe06da422c3eb20fd210e016903c9083086c823483f843a392a1dec3bd20b120f62ab90d8907700bc84e48338d7e412a416c21d219d209e1e190aa901f0f84407481f8b4a40ca400c21320811fd601c90428fdf1a0c35547b18e2a411208cc21f023108ae109822a87ab0ef41ea42ab87860aaa141c21705050a1610b8284881f0f84207434587820d12127c215049d092e10a824a849b085412642ad87860ab2154c3c305510d061e083408463084c118422d842608b2119c21304650b7610c82dc85b7086416d43d1877a0f421e7c3bd079d0fd61ef83f4897f0f9425f440d87c2103225dc3e5097512f61f284bc8eb31ec43ac47af8f621eba3cec7b10f391dc63d887708e8b1ec43a241db9002076a3aac8010ea91f5e40087d68f8720043f7474390021d0a3d1c8010f8500263d180088ed71e8c3b547398f461ce239ac7a30e691e263d187888e531fd4394481d903e20723eac81f0fa91dfe40f877e8ef3207c3bc476f903e1dba3c6c8330f191f8e41987e28fd721043f547cb90821f2a3cdc8410f351e2e420878a8eef21043bb4807908a201a395c8450e551fa642287e88f9f21143e74799908a1e623c7c8450f1d205e40b88268fe7205c3f947e7902e1f9a3d0c8170f411fc641687f08f8f20b43e34737905a1cda3cbc83d0f2d201641d88048e4320ec39047db90761f6a372c8470dc9202e42586e490132124372480790861b9235dc83f0d7515ee403857a900b20142bd475f901615ea3aec8090af5076e3ae81da8eb31d7c0ed472b8eb2076a004c72b00111ca639480088e431c84004438f877e0e3a1c8c3bf072111761f1845c88bf0f8c22f44c187ca130287bc21f21ed43c62ab90f0a1c7081487150d5878e435280fc557203d42ee1e290baa18b087486250998ab2426285ec3c7217942a606090a8a21b0dfc85640478436011a885c20320f142563899050a117178484a40e981d2422a83ac3eb20e941de3269076a0b70fac82d504d877e413281fc3e1207d41261f39048a0470f9c8115017878e405a7fac54d1fe94016025900485730f2c15c4237843608da258c55b09610a3610f828c8523087c148428f843e0a3a202c3e7080914be2ab852e88f30fac23c447387d611ca238c3eb08e13f9e1108fe69fc708847f144ab8ab612aa254c55b095112be2ad84ae86a70f241a943578792) (ReplayFast.packedGroup 6 0x29d61fa80b30e721eea496c7250f6924ae2e084248e8b1b048b0429f9fe21132144c289053e082458f8b31161603040818b4712562d4c38b8a75008e341c3a287131b86478c1de492b853e0a2458580c1168e03fc05e80b7163e2cc45658209125a24ac5a58b3d074a2cac1e38193217a072408d8025169e14ec5a885571fea475c0fc4b4f9aaa05740fc4b3d96960a2414f8b0b01822d1c58f8b3102060824684913f23262cf429d8b51032a3fd40e484d7089d2d2e144829f161603045a38b1f16621c4c10280ff015214e42a6856716a21fe43fe87cb103a1214315845108a618148078b4a96172c7c5988acb05120a7c1048b4f16a60afc5858d07214a072c5958191074a3f8e13f828d1e2d2d3e58f8b31053e081456582890412189c68390a516560e948c9913b215e1eb43d28b470ffe41bc5a74b1f95960a2414f8209125a24ac1e282c105762d4c585860d163e030405b80bd01fe011c5a38ff70e1e18ac41088190ffe41bc6838fe30a762d442ab819503f13f8e2b38f891d9e074c14b82aa9a0f154c14f4b1f85120b045a982bb161618341e18a75053e082485d870f163e2d1c857862b10421ffc2b381d323b646aa58fcb0b15960a2414f82090aaa42a40e581cd1656064480291f29427057c0bf49bb852e378214fca13053e2d1c565828903fe477459882c116a60a240ff9086853f284c14481ff15960a7c1d983ad16622cac16082bb0d862d4c585870f0c1a26ec31588210ffe159c29c853d16a2123c8b749bb85122b2c509829f07662cc41608b5305762c2c306870f075a2cac361871903fe18ac41087ff0ace14e429e81b303621b5c5a88dd3033e136429946e38b6208da14fca1303fe0a7c598912f0a7a2d4438985ff228e2d4a14fc28914ea0a7c081804709fb36bc75982751f150a7e1448acb05822d4c15d8b0b0c1a1c3c10890bb1a0e342450981ff1c1e18ac30085f91042206411b87ff20de3acc2b382990a7a06bc78b916916a23984147819f20310a264dd8acb163e080c14f8b31205e2d1c144819503262d44595853b074a44ba144d02f1fda0f2c14f8b3105123f8c0548b1f159626ec496892b09fa2d4c38b861914ea011c37183a516561b0c1cf839d0dae026432180c921e6003c02282e703921a3c0f287048dc7080c89d8eb30f5a1d0c7c5827501f913f68178b1f053e2cc41448fe3159613f41d28b2b0d860e7c04c80c9008a081c0e444fd93762c7c1018fed1fc602a414f8b310e2640bc5a38acb22ba342489d912f23361ea43d5853b03b2035c3f1881d16a22d2c3158ff50c4612bc37184b30986101c27e502f8bfe2d4c14f90d89fdb2c7c14f8b310e263f8c05489bb040645e4164429f85123f8c0548b1f1376082c38c829f057a2d4c53a8047205e44a47f65155882a12ba894cfe3053e0af45a9870f14ea02a44dd820322a940be387902e853f1c6458f820b05123f8c0548acb13762c2c8e8829f1fdb2d1c3a2c53b16a2155c8e3429f961644a44dd8b1f04063f8c05480d501f21cec8378acb23124224595827d239d0a267f180a913762c7c1018acb0a7215540df854d051247445a38b5116622c2c15e8b5314ea3fb47fc874500e22cac14f86c323d93f8e58f8acb125a24ac8f78b31051207348fb8c191c1e305c1d28b2b03261b0c1ce82cd0e2e1b5c3218fe30c6243cc3478704a3ef47bc4dd8acb015e2d1c8fac5ff05990a2658f87131376080c56585390aaa15348978567168e0e943fe80af165605a48e881930d860e7c07c8b0b05120a1c06b8477095a2d2a8f9d1f504fe0a346fb51ef959647bc58f820b2176073480291cd23e547d65958acb16160a3413f8e8f053a3c5a8f9ce2d1f1247c614e8ecea3df26ec58f8203159614e42aa854d168e2d4405791d116160af45a98a751ff23fb43a2807116560a7c367819323db09f41cf51a19b8a36441348d98a05f080c8f68566963f2b2c4dd8a13015640bc5a98b1f16620ecc70785ff01952c7e8178b530c6240bc5a98717159626ec50980ab163e15042ff8b46a05f2b2c4dd8a13015607ec313902f16620b241d987111c1e45d406580d71696123c256502fa34240bc53a80cb159626ec50980ab03f61c3c8aac48f09261d142569155167947b67fc8ecf0ffa09d431751a19596284c4dd80ab1c1e0eb459586c30e32468471686d70a7a06c45a88dd3033e136480f51a19376284c8d08b47205e2b2c05581fb0a72442c3fe816901f2035c5a5848d0959478e1388ece9fdb442c3fb87e90d7206348c28fed0a522d2c8f18b0aa3d71fac3fc51e987a606ec8b9c7550f59456606b80f8a28f451c8b99158a3cf46341fb51e58c16035c84e51e388a212b28f0c209010a00940c7813b0389477e3238692a3bb15041d9912ea3b7183482e91d98ef618aa8ebc163039d47560c78191004942be29c853b215d421e38785410ace1ff440e82bb210e2c2a3a2c5d100e618a43a280fca3a71fac3e851d18406035407c873b02d241bc3fe85670dba0aac13e827f1656473e0c990a6a39b14e48e5c1490399472620384a4a38f06547fa91c5a1c213640e451c38f9e128a8aec0d101da457484e517995962c2c8bc83a51656064c85380990bea0a428e0c6890e0946fe22991bd8c22128a8ddc6470e0946ce30882aa853f1c3c8858ff90ff21ff43bb87cb103a))) (q (q (ReplayFast.packedGroup 6 0x31ac2ec843517b2017c1318c758afa161c3014c6b8ed21ccc6498cf91a2e17349108bd9005a49fa207cc931ada33e493d8c931ada30b420782ef18d600ec1fb87bb0ed608c413a92210cee2fc2635cd6d0cee34b2631c27524ed316e016927698a30f1c1e4811b05d530b620782ef18ce31fc67c8c6b085a4a0462d814d1859103e1778c5118c6319c0f881e32442103c0be4c6398fe320491282890d2e31e2616d0f9185931461778cf918a2318c69d8d1707be00ec9108c9f17b9318e1e483cb078a318c63a8d731956096c910838700a22fbc67b842f241d32ae37786fd251a1ab263ac6ef0dfa31d43558caa997b00ec945823099570f241e2838698eb00ec1f086ef0dfa1ab41449221193e2fc434c8bd098a331d46284c9f84ea08c43b487b9107531d60959221244d31461778cf918ea32f40368c9f085e4a2462881f10dfa142c2258d6b166e13c426c8d62993f01b43278c9f05de33e469d843b248a32ac67c8d01078e0e2c2258b22997b33e46648cbd24e133269108bee997b193c63a8c9f19f20f1c1e483cb085a4a141398cc904b6097491080150b0e0a542258bc907162c8a63accf91a2e318e695927704ea00b421a805724192f0e3b4873300f50bbe1768d3d05de319c66282f719f90bbe1768d3d197a316c1778c5f251a32f41768d3d18b6103c61682f918c5103e63c8cf918d648845e18057005e31fc21685b724461ecc26c872318ea13c420742ef85de318a65ec2ed197a327c17b82f119923442911ccf907ee10e47d64d11807633e46888d01085a0fdc915922117a933269108cc91ae609d45f84cc987920f14664922319ed332613a8bd4993f34f467c8cc919b2327c13a92211799327e64f803b251e08ba64fd245193e0a5c660528f885a479a65ec2ed1a7a193c17f830b197a4a361e483c524594a2e3b1872524754a2601d842d04ea48ac1fb528780764a0a940c3c707920f2c940825aa50b00ec2169283a3ce08c2940c01705d6162412e527f80ae01ea69ec3c707920f2c17282e30b12005c1314765878e0f246968765198933261e383c919921d9469e527ba4f6345c93ec43524ed49ee67c842d087649c293cc08f016549de9108bd8a4eb0e2c56b4be199f20f241e5825b04ba488402880150b0e2f745f08475085a1264407527399f20f241e585b50b6e098c02f8bdca4e348845ee526fa3ce08ba915c02d0b6e10d402b83cb078a1eec3da87350e4a01e491585d6a4db0f1c1e585f3014a0a52935c02d05fe20026b6cc931ada0f2c1e4857d04b92c2e58585d8a4bf1c843b08230a35f46bc3ca4d6d9926497c6b6525d8b3a0c0492e47df881e12fc3dfc7df0f7d49a62d091b51001499e40b8654a4cb1c4c29d83bca4c740ec11748498b3a1a5c42452618ce21aaa812c10d05fa409292fc3c90796002c12d525d8c72494237bc6f703d6135426d85329adb49742024cf987920f2c2e2806b04c533c66788cf91ada1a646b54cf98d3a1a6c6b94cf199e233dc34b8cf8a4bb0f247f892210899496e2f3905aa4b3018421252578126178422f52558e4e1d9a929c74b0465494634b865aa49f0f1c1e4924d824e1934175524b808610127ffc4930809000e0018005050a3ffc16d524982060b0a91fc3c7079648fa923c00d047149161e383cb23391d9632182e48e6f1cdc3b2524388720fda920c697051148fe04c828ca04b04d48128800a47b00dc09a9025046148ee21685b7214148e631d8115097d48de11892358cb648ce40b8766a4630f1c1e482e505c61604917c00f1ff948b69128386a45703c431382caa4531d048fb522783e2078c0be52258dde1bf435552238cd60e1a3dec0410f7948861e483cb243f017c12d5175840245d290ed18d045d46ee32591baa43719f416883610681396e72d8f67062a3aa290cc0370455485e3328673213d1a7e33d85130d3d46f606d91bca42b05840be52138412072a908c4372141483e01682710b4a0c2c906c07b207608c2905c055005e01ec904c73107e5481e0cf86cb0a65481638a92038cd61aba900c0dd01be00928ffc191031e47f60428081004945068a083d4a3f714ec2298fbea3f31c4c8fb5159840645628fbc2030ad147ce33f8159068947be33d84f8a3db169c1fb513183fe062c29e91310ac937560d881b31ba9479633d86a3106e1ffc3f2856903a213e288dc5cf2235478e0b5850c8d4719ec35151dd831e0712090c125024207e28edc4c30a0940ce0919032a3af0f1c0c981f8a2ab03ac30b9154a213081c6839108a35709fc8d551d18c4603b42574b5382b22d4a8e3c2ed214a3cc28d5c2d11e1944ee102827f074a1ae40c6913b07221e6c3d35197813246462f48290a31341c41555179840a44ea8b7c1932179459e0f490f7073d11862a786c108c21d14300852f03d213242fc91670955418e0fd87430eaa418a8b4c70f040647928b0c1590cfe076c3ca8342a2bb04fc0a58024a28f00f4062513f89861422894c055049d43663ea87fca15f0b4482650a582360b8a843c16b0a15411e0b0850aa05f0fb41f585309fdb064c0e44d078aa2079c0ae815b22b646448234b538cfe0d0a5a8c467033a14d23e9d1970fa52d3e3ac87d8969706640fc4b47a22e03ea59ec53503d2403a598c23f104d2cae02280c4963f05848224b0b8e4a15ea565c4c32051) (ReplayFast.packedGroup 6 0x43bc5fe4c798b5a46da631c5570ab6314e2f38470988f15642ad8429087610b45df8c11187f01842104c3b8b3e15642ad923b182243bc5fe85b90bb210a421d842100c22efa60ac47d0906305261ac6cb033e0e7a614c71b0d651ad638b86b4984b043431c8301026a421416d4c2187e2306e49685d6982710dc2cf869d04da1762600c1dd20e52fd61c4829297e301641264bef84d2093a5eac09109022f525f3c57909811e1614e878497b3163c1494b058d8214ba581c5e90c051efe15791908f0b0c3c0d6902704651dd62f384748eb317cc23b474b832a14da377c34704c115b62dc912887771efc25e433f868e0b9a141c69123c5092620f842700c2113a123c03b0465069660081a505ee3022115d10f07f1069660485a70076309411987610ed241f43dc84d909be0fe460d8c210c76045423e82db0716304a06ccc7100ea08ac01d85a701b206946008bf51812309417e810d04661da411a8b05026d06960d2824705ee0bf461d42478b4e00ec5f387690f720fdc6a884371aad06962d3803b186a33041878be70ed21ee45f783f681b3169c01d8337050615b406c8cdb17ce1da43b387b9102e06941fb41a98aa607220d2c65f0a2a334a06cc5a700760f7c11183c707760f2c1e2874b18a6344c0868be70ec21da43b58235026e068c0d881a9034a1bbc19f824916422c0c12380d90eb2200c38985668493068c377838b049232e23a5c6390b4e00ec92a8be68adb0a0c2d3803b180230246128c29046618e492a4283988e30d418a8cda845731c403a8c0d198a088c61f822b021a0bf401b8cfd0e962f9c2b6856f247e329c14b838b24320b6c12087850eea0a0a3a5ccc5187e043417e80370e9508ae11183cb078a08ac133924917b108ae08682fd006e318c6968cfd18f22fc41154c79821a1d843b4907d046a0b6409b863b036234842688d2698c7169431c823105b2316e83e8760848708541218245215531460fe91e8988f0bfc17e8c52848f169c01d83df042a0904123925e985b045431d84c0960b06c436a8c208493088c10a83c707960f1416b83a7160a0924123875f0e4217740468294984b0a5c9228bfe97e30a5c91f8ca697df334c21b8cd897cf088c1e583c5046209a45f782c2962b1ebc41c4a0390721ebc1ea47658c720c042d1865c8ddf0f1c1e483c5162a2c5c1d38a0280eb01d43778c708e4f1c9c3db46ef8eca1bbc8658c288ecb0f1c1e4864306460b92377c76521961bbc602831b24611d961e383c906424292377c1e303d630240e2835b0c9e0f1c37786fd078a30943568699143901d6167822300ea169c2d28c0d0eca34b4176831f064a48fc6718cfd187e329c132803717e20a5c3a5921880eb01d42074bd1801e00740644519802a032203ac519188e088c616826501e22f4401d830904621da43b38733102e01d46288c63044600ec0788265061208c43b4873300ea1ee411a8be707f12fc60858c5a97cf11ec184803b0206493c1e383c917ce2fc40878643026e0bac0d18c6b801e00740664c63a49e040c5f18be698a3088c01d8265061208c43b48235249e318c60d4c2d8a3233ac92784e9078e0f24321831f05c92fbe111826702062fba5e8c519249e0b3c1118c0d1a4230fc01b8bd1081e3144635823104ce30b2635c63724a9314607882cf17a200dc11187651a5a0c7c671826504621da43998075185b040c5ec407580aa01d25e8c2ed062a1d9228cc5191a560f241e390a5063a0bb411183cb078a00ec616882b0ed608c41328bd124923012616c3c9078e429462890131ae618d4176865c97a3088c132826717a1146611183c7079209a468e803b0a32404c62890a50c6a0bb418e88010ece205c6ad8ceb182f1a6432d4519988e347401d822304d2493c63588010ece205c28c8d4d17c718dc32e4519982e146491f8cb08a3300ec111826910021da43dc82350a3230b408583df026e0fe441d81a308f62f8a28cc7690f7208d41ef82230b720f1c1e4810f026e0fe441d81a308f614641758be3801e0074063810317c5146631a86430a3131ae1e383c905da0c5418782e50c86344a28cc3df044608543b087690fb620143dc84c10bc20fe428c8d4908f6496a633c48f24b52f5628d845e84c710b41fa422384c6088c2498c93244207d42074bc980f242cc2eb42ef8d3a1762111cc932442319c68e8c9317aa355c2d0826308f633e45e483f517c61eec3b58c9318ce2f546ab85a1044609d4177880098cf2f5401d8d1d17aa00cc1318493182d304e5ff926d18252f566388bd51925318e087813498b7043c616c3c70792493c17586431ac9098e6498bd504c51f063e0875c97bb1cd403d4bd587920f2c12d800b07920f2c86d825c979310b421d8bdc84c735b41318bc90b42167c6334bc99a56169c63f426384c6355a207c3cb078a0b0a131cc931ada30b4177840f04c60f7c01d8bc904621da43dc883b05de30b45e4922117a92f86313860297ab00ec11887690f7233e45ee8bcd885a0fda5e4c03b07be084c1e383c9079609d412d825d24424a0493980150b0e2f3414a863917922f543b08723100a17845f04bd5878e0f2c14a8bc9103e2f52131cd6d1926318c6498d6d04c6316c1184263992633e46b68d170b6e1d8c392826324fa175a131c7630e4a324c67c8d6d1a2e16dc1e483cb0c4e)) (q (ReplayFast.packedGroup 6 0x2ecc5d5850f07f62e8220fc1110976107c6a0857b0902356437686fb0d56354c26b880b0a3628dc2af83fb02922d3e29e8a34946f10f42188be91a2234d2405c5590aae2eac5d983fb0a1e157a2bdc4bb0222107c6a0848109ae356451b8d6f1ace146c2ac85570a2214545cc83fb174d15e62bc86990d2e33ca2bccd6f0d3a33ea2afc557174214f40a48a2a8abb15642ad85b90b6e32448778d30896f2d3c251440b896e102c39045218b3e10ec13a85d889ef035c10184f5a31603ea24dc5590ab616e42db845b991a43bc68c441f897604446ac86ed0ab21bec2ad86ab0af2346c6978d250d2e126c27a8c8d09ee146c22d8d23085210c44208d190b12107a27bcc8d03e6156437d85571316138c83b8cc706b205dc5b0833d19c9116e2dc82150d2e16741f1851b1a46210422d86350b0215ec4028725104a176432d826905da13da27acd2f1a4a1a5c2ce83e30ab2155c2ad90ef1a3216dc27a851b1a460fb483b8841198e116c31a858104322014412865b05da0bfc27bd13718d113d60f985590df6155c4c584e320ee21042c4817706aa431224dcd591a5e349434b809107c62ef437d86ed0d5615642ab855b17b600a421e8bbb191a43bc68c844b172e2e845ce849d0936157c2ae85210a3e13dc27a880a9777349421e8d2f0d2e16742ac8557042a16e413780550bb2203440890010e42205c2b684e307da41dc4208cc70c6a0b4c32d45798df6044437686ab097635645dd8579146f1a5c6a94579946e15e25f7c5590ab632648778d36977735645dd85b90b6e1e2a5ddcd591ade10dc01a859f198a1eec39a86fb0dda1aac2bc869d19f6138c42085890b022eec83d8c8302ee2fcc13a927e977715642ad82491a7d28de2cf85730b7216dc3c580351a2633123c5c5590ab632748778d3e8af3120c01a859f07be02a42ac85570f16352c66287b30f8a15e427183ed20ee337410c880508b6125c5d5445b8ab6116c29e8149146d21062ac8557195515e62ac85570af218d45ea8cab1acd1e2e01a859f198a1edc40b878b09c51f7e08d82e88f17167c2ac8557023a13343adc6350ca912ee0888d590ab2155c6a38d710b3a12ec3ad8d290f1635841f69077023a335c6b484cd0c7210dc34b858121fa0bb417f884118f91e2e6a381111ab235c425d90390eb735646b8859d0dda1bec26b8d610d5635a434b875b087a10c45f68d111a711d6e22e85590ab61d6c2788d3921de344464d8bed00aa09bc85a475b8ab2155c2ad8bb3173a2ebc1fd8453175112ee22e8001000a00d40148d2917da135c6888d611ad234e431b84f108621f7a22ec5590ab616e42db8c9b21de34e2088cd590222313c62284810122117425d84d51882167c01a8cc50f761ce422f80b48977313c05481e503da071c625851b0aae27ec22fc1b3187908ce2d080330465117608885a9187a0a6c14e8c33185e08dc2f485a90dea07b4191839d248e0a4a192c51b18590c5e1c5908a848f190c08d832505d1044626c84e11ab204441968c6918fa31dc637859f006a120c662851b0f6e1fcc63281b30a8504466ac84e109b212ec05481e503da155c0e581111a46346c6948cff0a3606cc4fd41118066168408883f7198a10dc6b44111806616843d987bb0f8a1f6c39c876b048e08bc139826904ea044c23f8091016a1d6c6878d0b0a360442089cd0505ee044a088c64f185a0444089cc9119d233341a39012822330b423f809108ba02d422f80b30af207ec06b84c10222044c18b875b83662fb40bb8cf4862f2eec18b878b0eb512ee01985a10ab2156c14e8cff1a1e34346858d050a3633143d990010f8a1f6c5ea8c2d0ae215e466184c10976404c00384f10676340c8778bef191534ae2d382469a4f179c23c48099062202225ac4b51009348633582889a3b43443524d17891a318a689d2670f6d2f7603090808ebf2f743af4d118ab2156c6884b43941614f45a14d1180c2110c2104d0188fe0fe267ec6390cb933e60278ffc99d7155c2ad80a50be611e2671c64305d1336e00a80c499b31b742b34cd38ab2155c6534cc9a43a0fe2662c48307f132e637a86ed192719dc36b4c47821a18e42d28037026a43d432e4c3b83e6079426e817e984f036c8d9423d808208f260ed08f02613056389905101b618448c44c038e1e442c88c862c902715642ad8c270b3e311c60f8cc518063074409869d180e30541fb87bb0e6a05dc5df8c3b182243bc5fe805500f530ee3dd873524fd305601d832d17f5204e6628c03183a309c623859f1876204c3dc83f108f6318c60a84df184530766138c93065a301c5fd827502ee2efa601ccc5183e309c623859f0dda1bec61586ab0d2e32e41768c1d21fa00ec6018bfa983b15642ab86350c6e3074655c11d0999300e1768c470b3e32ac1908c071806324c31c8c3b0cb6205c4084cb98512302c1888cb8998b307c6138c470b3e1bb437d8bf700720fdc3db8817198a30ac355869719920a241898c0a99931a5c176865e998b309c5fb8039188e167c1fb87bb0e9a0fbc5fb8cc5026a302c5fb85590aae0be460186430daa139409384cc998b15642ab810b021e043460e8c030c9a133265ccc7917f532ae176832706520c6c5fb8c2b180600e431c872707ed329e1f69076993f0cec16c4c9384e609dc5fd8bbf1903010485c4c7f9822) (ReplayFast.packedGroup 6 0x35642ac85570bb220344089001102e1d6c19d856d0496295c5588ab5118e2f2c5f4828109691d6e3ad8fe68edb16845fe8c1f177e09a434b8c2c8e9f322c64c857986224902124cc49022604440468d5917f6320c12882490bd2465c151811918ae09442ce817718f62f1434b826f00aa17643b6824c84a315642ad85788493155c6338c6f18b2178410b859d19a631dc31b83e5100a20943a74113989204440468d590aae13640898c7717f6319c27084df18de31a463e859f08fa0fc43d990010fb60c9462e8247202609241a38c570b72094437a81ed232e0e7a131c09905210946809834718ae0cec151825102ee2f12124cc492026091c046811117f61bd40f981ed0df60d5c1cf81578bd20462089cc491ab2055c089824909be098c67a83031a1d098e27084df1a5200ec2d083f70f66400426f845d0dea07b468782f719ae091c809839f06760d1c2f48099052230cc64d4249989202341318c228227055c6ac85a1189202342ab85231026319c5e682490aba346c01d83f70f661eec800876b1886044c682826905ee08bc6668297202632bc19d85e9013230c41484c43860634125e6c55718ce14e46ac85a109b2348c5e6803b07ea1ecc8008c4319de0c0c6854c439ab2136437a81ed1a160bdc668824720260e7c19d83470bd2026464b82910b7230ce1348c318546092a616c02d00aa42d2124c51b011a148c40981571ab231242ac85570ab609245cc8c2d21de303c68f8c9517ca11f4134920a985b354c2788d32981f15642ad8c3e849315642ad8445089e0fa412480610b1a30b40bb8c0e985b011437a81ed0236091c0128099073d303e60782f10606330a607cce105ee32fa0abcc4902ae138468f4bf780aa48325f6c4f11765055e0ab8d590b424a1a5e6cd6108fa350a409c813181d148e2708c4882af31240468d5904e609a413a81570a462f1c0bb8c888a47138402285590ab643bc5e68bd30206017c2914bcd82ee2f925dec5ab00923ffa5dcc2bf01912e762ab855b013611e25b0c5570ab6122c83a4a379896329c61b48438c6e357239cc431085a3492395c2031ff1098e40984dd181d055e40984e1181d04460468b0b21962fda05ac04b047102362ab855b022233ac0598c630bce122423c800d04c6023485c8c58811b155c2ad85e708f20234631848908f6345c6ac8d551a3e055c68487bb0e720a6c0d980b4897710dc908892d07e9117e02a8842816704440598299053a33ac65240b38222318c244847b006635642d080b30f7612ec68f40b38aae04442ad85e708f20054046800d18c6122423d8d17006635642d087390ed602d4059822f046603c413982690e56117c0bb8bed03662f5a22fc45f189d1cae2ac855b19122f4c8778523888a022a119c5a1206d055e2cf84ba8223312408884dd02ae08cc019826284672c2c291872b09a631dc6ac84dd0466137c51b8c830f6e18dc40b874f8caa1a5c63d472b89be0a742918d5909ba08cc51b8d151ab2137411987b50e4a15642ad874f044a1cac91d8d0321de322c2dc92111a191d3e2698d0b0c6e1edc40b865b0e571a5c686452389ba2c2c634829d19fd08ce2d0852282af044462484dd1ab208cc13181570a47167c2ce8c69065a34ba131c027006a42e463441578222312411984dd16c2055c23f8d4082af04446248233173a1eec26e82630f662d843db88170fb63564585873909be0f7c269853918ba320c63b8bb918de086408a863b185a02442918009097e02d405980d302ae07ec3958c7b0e9e1a5c0dc82fb0cb52eee2f48292973b137451b8d1e96c331a4585c04b217108ce26984df046512ee1fa84371aa508ce0198d590b4213741198d2f146e1eec3b5822f04e609d467d817717e508ce0198d590b42098c25d8a370f761dac119882d86220bfc66144bb806635642d0821304c6137437686fb1a36348c24d8cc707c6045431d82ff04661d843b4907d100a1ee416d85dd0bc20e24654882d191a09a425d4a758bc2201251bcd011a8115e62dc85b70643315c8778c6c84c7098c26f84dd1ab20c8463c8c728643334c1768321063a31a46418c7718f615e42cf80350c6e102e21b90fc84c7356426e8263081628dc134827502ee2f1a51bc4df09ba35642d08033045e1da43dc86ed0df612ee35584ba91d3081438983d520aa438a25dc55914a2295c2888d251a023512205c0331ab216840f986ed0df60d5c80986ad081633946748c8908fe09a4664440b8dda07941398a4514ae0d941ed8a4884c700cc2d082130236334c11084dd015207dc2ac81ed0aae156c87784bb014e098c1398275146e33946778ce919ce2f4c1ef847f085a024401f805f07ea00943d988e911c2102c4724a37863a1bd40f6834710170e7c85242638066168411787690f72098c68d8bcd1a61098e2d08033045e1da43dc855714a6156c52784531a3e098c69944bb8ab6156487786ed03ca17a4157882d2322023400a825b068e0b7c1ed82c301e2202c25d8d08901700cc2d08ce519d2339c23f842d14e912ee1398303148512e639084b91009107e34b8b0a822302a40f281ed0222107c6278c45038e12ec276457b8ab2156c2dc85b7186243bc62144bb890231546ac86ed0df631343558697097615ec2af83fb169d15ee21e843117823444621455f8a7a28aa25dc5590aae)))) (q (q (q (ReplayFast.packedGroup 6 0x12246314321803a003c06242518dea07b402f83470dde096c2c482e5055e0e7a020c5b10081092667586f503da155c2ad839f0bce0ba400e8478816702cc1248577049715642ad8320849302cc14282750b4215642ab82491892092c2b683ed20ee136426b845d0f162fbc12882ff0e5d092e22d878b07ca092462480b3050a1bd4376824b0ed21ee441d84c104a1092e0598285005a168420583110495116e1248c4908b61384128445b849202cc142843b022509462ac855b08b509260598157825604660f281f302f902ce1288d0304a2126c2be8119049202cc0208c6c8167126c2c485a1016504661288c8f00be055c24d85890b0e15f401e9053020631b404585a10852323c0898119006e15ac1878cad052e494a059c0b30ad615e601b87848ad715642ab810b021e13342b642518ab615648778c94849b04ac0894157893616342c58587000615642ad878b0b3a09340ab90ef1a2201846078bef191a10a434b856b025604441288c5708ba00ec17f90fc8ad71e2c12685590aae3124274803920ee43f4180845c84a30f7c04681111892092462b803f02362e74109803b004a32441fb80990f6629d4642424d8ab2155c31b86390ada41dc22e41578ad631b41098c8f0f16167424d85890b0e000c1288157011a31241248841173a15b469883e5100a178408c8cac82af15ac636878b0b3a00dc18a824d02ae1a641399236849b323c02f878b0ad631b4128907d062a093412d80370b3a0abc6568bef24a220ac3b5881f1a0509462ce88250af20c541284579904a323c2ce849b0b1231242bc8177182e055a2bcc2ff061611740ab83471fcd15ae24d857d0083010411c4523a0fa086440282db0bba2fd224dcbdd1a65107e19487bc84a349445f74007807a040c04540038b6a16e42db8003050a2f7424d8c49000e117420f817702ad001e2da85b90b6e000c1428bdd0936044412880070a46055c1818d028a472f742b5449b8b7216dc0018285000e0bb42da8c8f0a46094489b87bd0b021e2c186830102ae126c22e452385fa0c2422e852302ad15de0f981e50ae2044220fc00705e20bcc20f400380da07cc0f2818300da07cc0f280030ae304ac0be449b991e0d1c17380170ddd000e24d843d0005126e2db85b917dd11762ac855b0ae1001e2db85b9000e2fba205c2750461093619d83471996043416c40078b6e16e4003878b049a126c22e840b083f0444128424d8b6e16e4003878b049a107c0a68c48883f16dc2dc80070f16093420f85b5025607cc0f2817d06ea34448628c8e8ad7323c291c05f0ddd130626e86d688171a5c2b585730815117634b856b0ae610dc87f40078b6e16e42b585590aae001c2b684d909aa19042bd849b099a10dc08590cc800f130422e85af0aee001c67c8250800f16e42db8285087a15ac016827504621da411a873300f6001c2914577883e16dc2dc85730b6a344464790c500be1bbc19d90911996094408a82d90f0e08d4291c5230abb00dc09a44c188ba107c2db85b90ad615cc2da832906560c7c128857b006e043c09a87470e9241f43b3823104ea0a146888c8f1996327c862445d8ad6126c21b845d09be441c2bd445d893610dc259841f09ca04ac001441f8b7216dc2bc856d02ae15dc088825104e63124046824917de15ac2b9872f09362d842ae84e10f16107c412882b0fb61dac11880050982146c26e845c8e5f00ec21b92828af315dc0888251189216e42db815717de1a742b5857309b2135c3c5849b081700ec205457783e607942bac12b02fd15c666590ef190d15b62ac855b192e43bc69a44b5864644da20fc56b0ae6305a142c5590ab62f7c8778bc6849b193c2db85b90dda1bec355924117dd092e68185590ab643bc64541578ab2156c67390ef1911000e03c8113189204440468d590aae16d42bb85750ad616e42db82510f160924633855d0006323c643908100a200540308281178e00b493587610ed21ee40ab8c8501261c8408a8c9709ae0fdc24d41578dea07b42f4839d0525000e6ac85590ab643bc0ab85b719960bfc2ab8c670aba15cc2b88cad0126340c1c58297050a000c3b98761103d09262ac855b18fd01e60468d590ab2156c12585b90b6e31fc6ac824b0b72044c2db878b0b6a092462480790b420c7437a81ed073e42941a38c8f190a322c8408297062201440308281178e08b40168bc280f301146ac85b90b6e1e2c2ba85b50b4212d404c8c8f210201440308c8b05022f1c188802d04621da439987b900f203c406484931076126a125cd5904923124089808d049630ac20f8c9d04d2155c6338d4b19a6359c1f285a1042605dc5f9802d00aa01ec3979001049a15b4151833b1fce465c31a8a751975107e18e86f503da0d1c25a880a8497092462481130dda1bec12583471fce162486286ab18920d1c18e90a50dea07b41cf8c49063a156c2ac90ef011a356425a8c11083e09d40168849183d12d61a38fe70b1e0462125c24918920c74089808d1ab21bb437d81770d561db4140824b232e0a8c3a7841f005a015403d824d20021cba20fcbeb0af22f5a140c26904ea2f1a125c55718ce35642d0821319a6092c64b8c91190a32641f286370bc2107a125c55718ce05dc6ac85a10426334c1258697196e35146af8beb07c6178431b802d00aa1d7a125c17719a6) (ReplayFast.packedGroup 6 0x1a5c7b34fcd9ec63f3434c8fca87a30dac1e84e599cb23ca417e8ea4a25308142b44d438e26350a07ac0f50acd3246385867b0a223242860c147218144960a38338a1670b7c859839ca247080c66d4cb78e1a32da88fd26300f5443e08e84e2991b064c646839c9a371c0437f811f1a35443673d8edd05fa3d22881cf3f05ee3b4a87fceb31e660bfc7c650fd8b7a109a87ac64305cd43be07184aa970f14f45c34b158e1a2c5267cccf91db140866e08fa308763f2a5dbc53d176d18962be86249f5b40847d650878c86421a86dd0db0a2a14444b650e386d62d7251dc50f1475436e4c2850f12e92dd628a851116e918962bf8624a1b307f41d883d122e606d2868c95311160ec448e4d35812e02540fc44fb8cf6102469a84fa8bdb17b414850b785a22d4a5dac50f15612e8e05081f897372e6c5da850f17452e6e28a8511173542d60de80cca167079c1aa50ab87da0f9c27150a58016005406650878c9a13a22a2c5450a5d054e0a98358993b32745d344958de61bac24a86d6a10315040db5077848247ca839c3a3148d41b6204856921b2460a3e9c0db0fa50f460fe83b107a132a61b58ca8957f41b44f583a7157d41b61d883a313dd41760cd8290a0af0fec27650518aa2073281cc6f30dd61b5c2a790378bc6180a5cec61f1739409e00980210199409686c849ea0430fb41f485048c9b08841f6864d0b353ffe47788f10b353fe61898eda9feb0c0474e4afd8a2a143c57e4fb38b9a174c52a4fad82ce142a262c4c521313d7626285049cdb152c29a4d43840a0ec46a14e6b82c244fa6dec1ff1b7936fe05891309b7b158c3fc80b10ea206ea6ddc09d052136de7e58fa3085a3eca6b9cc4323a631123e9c159081219fc3e94d719eca3d742168f588883174c2204d6d9796292a6b5c54d228535a638585689acb02b44f940ef803a005c0774d639e4a10ec78f4d6182d60d626adc541015a38b26abd06d1a8d13e60ac84f89aa305dc2274d4d8dd61be435547578eae159a6a5c70b156d1f4e3e984a49a9339ac736842d1ced351e0ff83ad2249350e2a09057185934f638785689a771c3c2b04d1d8b9a347269cc791068934d60ec84a499933eb46644d1d8a2a3472696c5b724d134a601d83f89a3b1c3c88f4d1b824607e2654c3b11951344e0b583569a1f00ec11840f58e8203d25f8c5bb17e1341e81091f29a070b447994d018f1e0d1267cce7705fa3d1239bc03324f21cdc1174cf580ce0982679d03d06b1336e3858c9699af3b3475e84391b21333603590649977019c65d4b1587a22c543524cc99b9236fc6dd4cc58a8a130c2714cbd8016336a65dc34d04c1327e1028c9e996f081464b4cad881213ea655c11b05cd32a687190551859327e38991b11859327635c90b6993704842664c99829a0ce264bc515192334742b44c8f8cfa1a92646c31d0389322e8688568991302640644c87807a0322642c209038931fe0308422983718e408682da87eb306c1fa4157821a055a63ec015052112ee2cf84ba98b314448f24c178b3a305a0d2c0750349315e01c8d00989f00dc8124c4d8b3e32f2625c1df1a0d211e9108846908b0f2c4224bc382462f0a5d3c1ff174d06ee29e81ba88171684205457b806e15ea35ac3c70d69304e2dc8c12988b036c8df4c43831a4612619c203225d08ee10d823a98630f0c82e4233805a08ca3a2c54b0e8920ee1ef883a985b1c4c1e74c238256044260fc0e320fd304638c910c981b155c7fa43a183260e82245c0490916448a601c5a324852ff6348908697eb19f41a14bef8ace43642524be783ce077c0e34bdf8b7a108a032c06503f12f565ea8e5305ee39025eac30f05f23a725e6c20901be07e25e5cbd517962f3421a8fa697972f2c6dc4bd597aa2f2c6db4bd59f362f3621d842f1f6d2f2e6e2842d1b7906960d28c0c978f430c130815d22052f0e0f681eb23760ba25dfc21d07d217140674ba78a7a1592128c51104a11fc623e851b064a150c3f887dc973b186c2cd43bd8e260ef25b0c0d70c1612925a5c099052528e638a86aa918f083441e91fd0aae2d2a420c2090182061240fc20b07b5204e33886b09017182c60141bb831606ea3dcc1ff037106ee0ff81ba84a31c2c35141578c720b62096cd53025a055c11ec4db1aa9055e059843102ae04b40f281ed0a7208f4278825109c2071c3c3c76d0f0b15642ab85410a7a2e9a3b6c5590aae28bc29d8a3884a313c429c855903ca07b43b6825109c2071a3b6c4f10ab2155c1fd875f8a7a2e62128c3fb144d08f609684d51a9d055e09684d50166354c2498d4f09b613846aa8b610ab207940f6855709e2350428d8ba70a82072451c412d81661ce40898d1f0b3e02cc39c8c9500720fdc3dd874d0ed6055c3b68cd30c8608f4128810b021e1d7c63b812d100209cc6778347063f0c7c17342518b3e04ac64a90cd05da07cc0f282508edb02cc0ab8d1f0e72167c3b690cd05da1e143de8c728f0b0bf4667476d82161d3c3b6425184a205fa3b6c10f021a33423afc13902620bb4085810d0f7a1d3c6688c770c860b9c184834719dd1d6e1bc817e8e9f15642ab872f8c821332377d08f026d17762d88329046d15ee18482308ad720142ee8b9c89831c2c898449b98fa06c4632447988f231741878cc288f30bf417c8c6488bb146c5f38bd488b7)) (q (ReplayFast.packedGroup 6 0x49f638d905a8137026c81a47e78fce204293dc043088646ca93cc09b008a032293bc48f01360322939c2a3058d025604a809b201d49c624980ca823b0474012526d8d0a426216cc63b05b1176e34e843d0bb549ae04090b09ff7185c7fd9190a4c70f2434387048eb302943ac406b80d6498a933c011003e03226b2c0af1ac9498e2e28422a4bf1a342854645a3760b9231fc6490c8a1c12286c6890e0a1924286414f8c7e18f438241438286053c875525b84020e941e9511581b6445292ac6110482209a929c7111c4b081471252518d061a042cd51ff8e3a0e0440f51418c1618aa678c20119e1417e1be884aa0b71a143554fe18e2a19ac3f78a390d0243ca678d14101f50b4e169834298631bc48b84a038e320e048c548418e1e47da419c70b06d6280c128477b88224742280c5cf0e12035482f877b186101fe2ff820901c6140460f807f07d2185c807855b0bea32047f08c8510661bf41e483c702ee04ec0a38c2905c6072c36a8f3119e20a22419d02b23fe164c7f04501820601fe92880e30c2e403c60f855b04120424420807f0ab6185c4198c670e2e2ef42fd850080ff1bf42e085e71fc2416c0fc807f181920ce38b88330e0a1b0482d525181124942330c6611471494638b86170412038c8078109089e319c606854d0d82135436b42a1844a0a82280cc0d0152414c06c84d921c101fe2808069084901f6342850a800301fc000807ca48f2b741b78aeea3c3170438245138a264782920c5cd14e548c610e82b8a433428c15c51a7a34e0d62397c4ed0e5e1392598d06f1661478e38491e2a3c3182c38485cd0c5a206c41087e323c105ee0af817aa3c31f5c27d4cad8cf6144c6565163a2c603f28dec1490391235e46b88db004946ce030808aa3630dfc40f4cf382d62ff48148ccd19e545c63358a38a28b1c3410290950a2a46c27aecc27237a1f5c3c04139825a3562099c71122e20f3a002c139000a04ca772c3e924813666106814723fe07126cacf59086e3d926c2c6891eb9300e0178c02881700b42054d6b8d8235aa262c6890989344e3488d12999b171466644b987ca12e263fc08123c1193633b83388c4b451419ad25106ce0dbc5aa41858c4a48c48d981851902486437c8631058a3b94310862318fe212c82383351b3219345da8efd1b0a494434d869d0cee3f4a326d2471b6e451219ac5e30b56365433b814d09ce193419a4d999ec648ec5dacbb51b3149465ae836316f149262e785d3173f2e7c29e8a28866b19dc19a5247a48e09cc1368e86a48f3b641328f08a4873bfc1328ebea48316f42cd523b9eca3bac1348ea88acb1c2c2b252378a9e180a7dbcf0504ca3b42777cb4f17552b7e7778f6f04d23ab2312c6310c492b6656f8ad913e937c61348e2e9b4336147cd84311f4d361621b842b1f6d189631286011b092f7e0308bde8c4b304431247019d9a3c041348fca8ceb05c40fc46259b4240dc2d686750b0616040c287010de61bfc31280e1041a02140bb817106ea02046f881f8a46302240c2522b88222ff2912ce1705323c72911d2231d1e0a6c6f04ef39de63acc1348f8a96ef14f45bb4e2788fa389a296c0a30a5a068273fc2991e2d37666ec829b1cfd488e14e82971bd209a46fe4ddf9bbe0a5c14e8df4a443277c54083ad14993bf675e8efd04d23e9a69dc20d02f9061631881848e5b1c3c3968d3aa37f16fc12e4fe98e1e3fa28a2ca87153e0d9453c4495877a2a1a108c3bd151106168a282bb042212540c286251b09451624a82c501c208340845039950e292c1d989dc9047208c8a24e8d840a07fc4ed4d858cee40e26c0cd81085a3612411c823237d377e746829b1bbd37a614e82971bd13c667098eb505323c6290ec2971af140ce87887749be340cc19b4de79bce099c6f85219842242ea6bbcd771aea362e14d8d8a9b2b12442d590369aef35dc14c8d949aef35dc1348d84a3cf379c1378dd89dcb16fc77282b704220b12695cd2b0b4e00ec8f352118b463b82907c36f06ce2b32906c339068e0cda6d0c623058936566d082691b29482e9058db31b1e09a46cb520ba4163ae41378e82a417099c13a8ef888bf168422f4dc19b823b341338f009b332a7c2888a98976b14545da4d1b9b32482c68d8d90a41709ac1388e849b333bac75482671b51346e1328d98892b19dc24a86310bc6180c90582b30b02041433b90cb01fe1bcc0a6909703020dd419b839f1a35482e3188c11058946866b191a0a3d319b451c4ee5856e0b1412e837321752eb62e985d117593a5674a826f04ea39fa74ace9504ce3b926b1cd6304de09d47424d639da2099c7824b639ac6367a56bcdaf1f1610ec7b94a199432287c56e83ad16c5286650c83b3074e2b5a50cc9f3074a286256cc3a707662b625b2c3ad16c92c5633d8b14a3cb004400f80cca3c7173431647b9831614f43dc47378b421cda4c3c89b0a7a261a8e9c71107a946fe388862aa23344643144e25a3624252217c42f1c4946de10287130ad241548bc51b38dd61be48c5c66d0d5d3c3e13f8f0e8e6f0a6439b505da1aa417485e518983be07bc084518587d20f9c2235183824e13a268dcd1b05d53d7e23f8f5e99171c2c2888c8b04a145ce0f381ef014e3fda890c203015a1504890424f80b2093a8a1c1510399199e3338336a27f0c3c739512f9eca) (ReplayFast.packedGroup 6 0x18b23e4c7c900420f9c2aa80c11a4d235600d801300460084251889d0e7a44143e4895f07ce14e429e8d27018222223e4c54b0f9122761f483eb21dd1cf639e895f10c3151c3e4473d92b6074c47f853b08a631146b987d10f9e24fc3f587f70e7a22248e7827d1eb91cf683086d92569128e0e982c90036004c0118021094617fc88244a38946218410181d311fe0fac1f688d5015e46a48c3873b04fe1f3c49f8c4525cd1ade10180f88947256c1f483eb25c5074e0e982bb03a61cf4251895f0f92152c35b44a38946222429e81ff25ca256c0e9862d0d6e1cf615f89628d6f160c2c88be08c5b17fc35b89628947074c15f85830b220f9c1f586030182155424b41d3894618b439e82bd113a074a470ce4f1cad22762c185910aa2180a0e9c2bd03a614e49728895113a182c7f548a38e12228a45dc1690ffa159a451c0d70c16173c8894867869e09823a5c3eb07da25048c0896e8e7b128c31681d30a720af439681a30042004c06292e521d21cf447088ed1146202c2e7838511e11cf60fd92e507d60fb4055874b12fe456439e81690ea21ff46a38567129a26348c08381131224a41da81ba8e9702ac97288670e9622ea433c0ab0036162c1bc82610e56215e8f382751bcd1d2e8ac874122151cb638c90ac83a7074c15e886c83a7074c42781ff25ca219c29c86b78c163fa2141c1dd07b5074e97288670a72165401180210026082c14188570782074c437870b0cfa0af4436860b0e961fdc40386b70e5a216c0c9839d05ce15546ad80c919191d2e38585610a223a7a396c3eb07da1adc35c874b10d5074e15e8539050647fc2ca802305ce4b9443383eb10da182c387855522de35ac432885b03a621aa141c28324f221ba141c3e907da0a0c43492e510ce144415e886d0c161cb276fcedf05fa3d2a74fc95310d118b63168d7d87ce0fb40a484e4931b1c2c387898c9aeb125c3014d5b841642ea316c4a30042004c06283eb07ce125c3164cd98e8603ea4abcd7d243a35d23e6cedf1d3e0bd475647c987d60fb4582462d8b06164415e86028947128c4af85471ab5128e6ad853910c2080c972895b0c5a255c06b84530946121405788d489471f243e687cf0ffa33642514d5ba5ca256c316886112ae008400983eb23f6257c8178889018e356a976c15109d518b62ff862c92cb031424b495387d20fb4459c1610a0d18b6459896510c20f9c1f4862d00e6112c4a9462d92c64b944ad860b01ae18b24b2c96310c24b944ad860b01ae01b4316c2030e1e03ec0b487430ffa2084885862d0a72173c4b2866b21554bae056872aa5d30f9c1f48444a5cb188c97252e7a302257a972c3e907d603b4258525b83ce077c0e451f982ee1ac2826d04d1145415638991f920aa496a971c617095140be0ca902ea30f45648c38c26a02b03b480a52e1840e051c0e4504d91520ebc45941b9831207fc3858511174e1fec3fb87f910621e643a8904d03720bcc18086a28283063c0a081c89ecf081c8eb4ea39ece3b4c1818f8c9c8b16a43014e3b9c760c4472b4e3b9d46391417d8e3a9d470be41898ea2a5bf1b4c3678704a5bb14541b58c9ea5b70d5c2e0869124b14b661bc8350992f19f464b52d7a056071a689c3791a254b562e0868524b12f7e30b8bdea5a7178c2f28704a4df169c93752d19cf2390417f8e52a59f3e247b984831c1d4b3636686cf09d94b2e3439204a5933584093c12720514b1e81e819b20554b1637c86eb0d6511b6073846ca4df00ec93752c39db21a6476d52c18796039405181f89d43170434284269c87390c17c8ea0a57f0fa420b84c50b354af607180dd08e93ac675786971d6111b6236900ea50f169c94346ef821a1bba95dc61721f94ae634286b2a56f038c94152b583fe14f42b352b39c1e4ac673f8eb2a55f15047f452ad9f964aae1398ecc962f0d9c58b4d69840635a2954c15f19e935863488d609e73083c0bd4d659aca26ba2f9c0a50be60a42733c2350009393e17f8311062a393a72bce5705fa0c3c79c4e579cce0bdc72b505f8d0e417a8b1c201076602ac8b152a78e3a4a22952c7ab238320748a04f2985a23ca2628c5592381310e8dd82ea8dbf02c462841d388a61ae40c68c430dbe1fb40e987d509454a8e15a9064a543140c213411d8412072207ec03f023903de07b81d301f947ae29d84530dbd2d1e10080d7168e2d8236fc56723d614a21c7c6df071d31f612e825b0b0e31f2947c0a922d1446688c910aa4f31c74947448f832a35ac2a681c90396123c93c4ba3851a02745d1529f86de42528c7c1fb231d44164ab895500490b6608a82d8845b16841164ec9a20a3b220d2c1a517f13d7e7028f5f1eb1349e6938496a423167c9085231843e48c294ecbfd199a344a94dd1d5038916ce02785b308094a661348c4e9a030f1c1e4831d05c5325e28a870b0ba60d9c1208c8f192e20bc0e88d00a52f320408452958dea1bb436b5293908241548e946638cde198c2cd46218796188438246418c8242620ccc19d03314a46103817ca51f0dec40f528b833e1b2c1ce5289870a42b28edc6852089151630f841d095d14de208907e83330664012446f898636148ed85070de21a340f381670b3611bc29b446588ca1512942c5e708ed46060cf9180a507185c80752818bca179c297527f8c621c1260bc30d182d))) (q (q (ReplayFast.packedGroup 6 0x8ac0e984a30e7a0efc277818d124a21fc48c88f50f0632720c6c3bf0e1619ec3f8889910ee221443d818d0d720ea413f83910f361b94302861105ba2252277c1490aa613bc0e647f18e1608ac0ff87f10372242c32d889d12f906e61d5853d03711fc60ff822b11f6196c44e89468e7b1654011859120ba42ec1bc82e6852b0f74385835110c208ac01083e7123a25bc14a888b11b60ed43c4913112d202a42a7889d1a4d0a561a883dd123a00842c883e707da05242a984eb0c9e1fac0e9873d1202250414a88db04fe0ea478b47eb840a20ca250c7f70f9e1fec3f18cad0812076425047e1876636f216ec3e907d60b723eec70b174d0efe1df83c311f51f4648f85ff12511f1e2a983e707da19dc9764789876a36fa113c2271e311e0e1f4860d0c2224a460f89208e9708ac135465b8c2241b232bc71f236108ae4a9822a8b770f9c1f6814d09c91666251820f03a6244446484f3127614961bc90ba89e70d7c83b422b84560f9c1f684e30cd64ba486d44ef87ce0fa40818bca8457154c115854f204d12de1be92ca87bb053433b8ada8657079c0bf42dd81c612c2115c22b065613bc1f383ed0a1e4ba486d85530daa1b4c27482dd25120534868432b8a9e08ac1f383ed0a22143c4bc89690cd613a41f383e923f2112a115c95304562614385822b0aa6225c2a790db0a4a25da115c553112e14e41f483eb0d2a0cac25185470a9e26044bb822b0e2625ec27983dd10d20ec40718923030a12c2195c69506550cf62a9854f11250b7616e833d08fe12da292c4f306a221a2279c5471302062c29c80ad036e04ac36a8ada896f0f9c1f483ed1eea13c47b843dd87d20fac61990ef10d10d460449184867b0fa41f68e0d09e23842195d2a713090b761f483eb07da3dec2788f808457062c1f383ed03fe08ac4bc866b254e13a4251812b029a1c4c48f83b10ead08ae0ff818b0456128c19e92a705ba2612115c45303fe062c38985670fee1fa411587cf065508ae38981ff07ce0fb44c2866b09d204ac0a68757076208aa19ec1d309464a9c488432b8a52149437084f1093d0b7622983c3188a184406d87d1096e1fac279852485b70de41e681d321ce0d42115c953124508a60e988f4844f235c113829d052e37e2113d0e911ae378c14d8e90822b07b438240938076169c1154009a1d20f9c16e82270012024c08a8eab1eb6169c01d8656822b0f9c1f68d2106561392049d0ab0013089c10c90e904d600841ee83e70b160fa41f583ed0daa08a40048ebf1d963b547638edb022a168c3c1865b067620948628e870b76201429185e11d2100261f686d50452089c10c826b004216441ee83e70b160fa41f580091f3a3e847d58faf022a169432d882520fa0b6416d833b071243141498eff1e4216ec53a40098b4e00ec1f68229044e086413580210b220f741f3858b07d20fac0498f9d1f423eac7d781150cb62094415907d05b20b6c19d8389218a0a4c77f80091e41024e1f68229126a0fdc3d987bb20fa024a114c63b0c723f5a049c227043209ac010859107ba162c1f483eb07da41647e38fd71f76045416c82db06760e2486282931e163c9c004c05901260022113c8d7067a089c17b822905fa0bfc2cc465787ce0fac1f68f5b1ed23d841158f6a8b330f9c1f583ed1eee3e3c7ca8f831cc6137c7c8822b88fa08ac192433d859e43a446b83e707d60fb475f8ecb1daa3ad41da82fb17aa1fc476d84df1dad0b7687480210b220f9c1f583ed0cae0cf417982f11c823afc7658ed51db6045431d84df1dae1d2c23e83250fc21f743c487c724ae3a448c8829303a60e241ae82dc867b0cf487492ac867b22d41ad833d115a25342cc88c912c622a24bfc5a71a1d22b645688c8867b195c19d833d0b323c2c46486711151253687483ed1d0e3c1c2d382d918b6343a32bd0e907ce18e417a894d12fe166419d898905b21e0c83e8ebf104a169432b498987da3f523c1c5a30c721e0a4bfc97f05ea18e487483e707da490c2d18f01067a099476a87838f060b624bfc2f50c720d6c87488c9115222b445a85a312fe3a1c91a8d0e92ff16644b1c68711a922b61ad82cf047e0cf4456895f8d0e0d4a4a6c64f21d20d6c35892ab119124fe0c9839891af235c49ac3e707d236da47fc311061e39e2476c55309c5235e01080230036004c97488d6916b0f9c7d1474b87d60fb4765851b1da909ae1f383e919921d2c8c289350b3224fc47f88b51e1209ac13388ed1db123fe45a827504ee09bc77688ff1d0d24fe8c288b51b363724134826d1b2623fc6d54935a30a22d449a893f1b9209cc8748d92927f1d2c1ba8daa926b1d2c8748375230a3d8c45a827104ee3b6247fc58320f60ca456d48ed8b060f9c1f68f6d20f60ca4274474ba30a23b448e859500460fac1f688ff1d963b5449f893505ce3a74168874b0a363b5c75a8e9d05f62f5426f8eda927f461447688ff127e24744a6895f06d222d24afd04f0945256e29c88e8929b23b41f68ed507d63b2c48e894d116a256c1d188e90a361d2a4adc1d321ce3a1c1378ed8929b23b475a493f9b2623fe8c2891d116a089446d48ed8b06004c7fe48d58e2a462a127c5bb049d222605591a88f9314ec6b9473d8042164414891ce8c5b154c8fd44a38946008c00d8021002622744ad873d220a23543e4888903fe) (ReplayFast.packedGroup 6 0x252c15083a904110a86475821b1d660894104cc11124d04ce16683a109f6038491886f30dd60aec10d81850a9608243ce86d70c9e04cc469891b044a3aca099c4fb05761e7407092310df2088410e82a102660d6c1b4836306a6244a099c4fb05761e7407092310c0a04ca150c21b11d6226c4939179044a0da43d487a71d6e1e343bb8319035e0a82104c54b09f6038491886ff07960304104819525ae04221d0c4fb01c248c437986ff0c0a0aec1e5869f0182082408483a10f8e24f44b088d312ba1c3c31588190f3206142aa891b075242bc96b878312651f1e27d82bb0d3e03048e687c68743088410f83a08f8f13ec07092310c0a1f1c3e8c2051fd11f1e27d82bb23261cf43a5469f89f6038491886050f3a1a7c3e347cd8cd6353234fc4fb01c248c430291930d3e261a3e3c961110e257429e81ff1fd11e7639e879b11a6221c1d6893c8f371e6c43a83a711a11e6e1d283b311051e5e10091d28f07088410e821f03ce07a48d3462f8c5e20d23a5c8eb12c20e944a5473d8442087c1cc839b03d21bcc91846e58b0a164c301459181da188c91844fb8b220b14372890309f6164447e873d232614e42a0853b10f224240ca915a8e7b13ec2c888fd23261b948f292671206007c2c9853b121201fc23a8d6a8dcb16442ff82c48dbf087436f8deb04d2385a36fc21d043e0a6477186b984d23c7234fc205104519b673f8e0e89f7232c2c888fd074a13ec47c45998d821b5a2cac1df07b51646110821d0b224b6447b45918b22304447945918b2a0e1427d859111f116562cc820f114a243c2ca83670b7624342e78f548b771c7c1ed45998b2a13ec47c822104360dfc47988a505a2232c1128e988b2b13ec47c859506fe088410d859911e619dc198459989f623e41d58d5b10f1165647983a91195164616888cb114a088410d835f044a3a5a2c5c5cf1d71160e36087b08a7f0c2c3e6438f871e0d0a27dc221043e4352260c61d0571128e3868cf0828b002410681452332480405b810887d70dcc40f42838de21ba4141839c87d3002460080bd23a90f9e3858c8e87bb00240818d9886a31bc451c42dd873a0e642f8826284d700e40878c1d07ed08ae021808a844f1c4c67841d3818e45dc01e92148043383c7c481af1cc10026115800911ad006e2d183f6801308ac874826b0012189c010859100360a441638103044d006e2c180090c4e1644301822b04d60b741f383eb03a60f34166810312b6125a009c2032359002697480090982128c00d822b00260b041ee400985ba00241f383e906a225c426084a3070a35c21a8c4fb06a221b227dd2e909f514961c282cc89f7004c00d80f101161d2a277c6110fa5130616e822b0679128638d86aa867b1c4c71242dd89820b7487484a1079a0d6c00483b3075e0e9419e8363209a21cc3369124867b43a427790e906b6002427d891510fe417c19e91ce89f719b464c44ef8012246449888850cda417c0a3920c8983128411591b68943128c953800887db1f5c62243dd811609aa1e8c7970ec50efe37986d685931c7438d82c887231b0c2a787b0867b0abc87342db841e149214ac70b0ac108a637886d6831b062c29f83b30dbd008e6f48dd880130634430898b045600244ba802303a6128c488820f18220a24114886f09de23c439e889f12a207fc0c5853d076a1ae413f879d0ac508a60c6802303a6244406a820309463044144800912ea254c4c288c90b3201cc66c8794804706342ca85830b22162c7ff822b0e2644a440187af040a0f4c0c683af07660a243e3889e8013063411583e707da0d4413588d710de01b4004871322c60a5444f4009831a08ac46488d7001243a42ca802303a6128c1078c110e7a0a2417482251d3906369748953031a08ac4b6822905b621a41018d690ffa05a419e914506d6248c3e3839111c90cf60e984a3120e0de46ad88e51112225a16dc229031a254c4b688bd05b60dbc8a242db841a165401181d30946304416d873d05d108a60c6895312da24dc33e88bd0ba6325c1b38907196e074a0dcc5d306ce448a0c6c18d00420f9c00983eb0372153c4b281b90a9e35f20dcc22b0e1606e48fb88030f5e1ff40b482dd031a21840108013019208a42dd83bf23960cf21dfc203015646a41df81d3076645e21dfc22b120a23d43c4890a867b08a42dd822b0e1606e48fb87fd02d2080c16e887f077e224a114c22b0e1606e48fb87fd02d2080c16e88610a72154c1c8822907a20cf41dfc3bf015e074c8d4887a87a3080c11580ab19520ed48d481d30982242a114c2030456247c492887f015e1f848d48228872308ac38591f710061ebc33b8c11029a128c82a909506ca45e41ad83b30666221416f888083730b74385818d10c208ac43581b90a72154c2a7884f10ca1f843c484a3182221520dcc18d10c221ac11585bb10aa35f4427853d037232a442d81d30946083c39e42dd8456235a14ac1490aa613920c6c22b0e160f7414a818d22521fec41882dd077e21fc1c8864f0d3e174c45443bf84561c2c89488030f5e08141b583d487230f9c1f688ec85bb08ac385912910061ebc43082dd07a2249216ec22b0e1644a43fb87cf0ff61f8c29e8ca905ba23d4972892109f6128430584530fa10b76102870b04560fa43c1865b1242307c68e8928831b1c2c106867b10c2)) (q (ReplayFast.packedGroup 6 0x4a82236c6c11cd90f0e2d39210871b0de479c437b82ba49aa1a9c6810cc10c6630d846c855b046c68042a780120a8c09990ea854b07fc3ab40f5840603d210dc589210d076e287865a82a70f048b0401f8e163162008c1330022007c13f821f02a63c5a00fc8a102a61632008c011003e1d2a008c221043e435400881db115e1c5c468815323621ddc39e41db8fa6007e0ed85ff003d076e008801f0182088410f90d502a622bc3ce837b0dbe234200fc6e50442087c86a894302a6004400f859300fe0b0423a893d1ad6252429d919282a700440a981db018200442aa81cd029200420edc1db0c4e1b920edc1530022076c06086e5043600440a981db0182088410f90d5003e164c03f82c108ea35ac1528945128618b44a4421b8022054c0ed80c10442087c86a8133003e164c46888eb11ba01fc23a821b11bd0a9609983a512aa25643e4895c843735ac15241db83b6228410d821f06a626ec6fb42a58f92239a0edc1db0442087c86a82a50d72086c10e821f24450a96099821f11d6252c13f83531bed076e2c2859308f6180c008847b02a6086c00f8593043a087c03f82c108ea35ac18c922306b6234c93288e681c7038c80741538fa600443a5871703b6054c45083a92362229a0a9c0110e961c5c0ed81330436087410f82a50482054c09982410442086c10e91b1119a0b44740830f0292391a152c2a50eee233a152c3a923621ddc48941db8fa61d2c110821f21aa04cc10d821d0eee2344457892f0482054e01185ff24cd004e3878012803345e483882ac8023162c0088221043e43542cb879b1822234a008c58b10ea07fc110821f21aa23440c480190022088410f90d511a2086c74c838d0266087474182a5054e1a7c46781530eee234a0a9c1330786088410e871322f21eb43d281db02a6201a34fc78d026500462c5887503fe088410f90d511a200642c28593043a00443bc8ee7071a1e0c160869f246e3bda34fc8eb1142087429c853d11ce1b043d8869f11dd1e0e43a8133043a234c8bc87ad0f4a1f0c837911511be038c3ce92b708a21e0c4738fef11ba15042a38ef68f0714f4830477982661e0c110821d1ac2238c3bc87770f391de616088d31142099413487a711de144458a40118b161d2c00881330ef21e0e3c688ce8ef304cc151877705850046008801f018a214c43a821d1bd602b435c474ba4e604ca2c5c0190266007c008827f0e96162c14c8779018a383a3bcc221043e43543bc86df115d1de60818221043e435410d821d241622ba2c5c74b0442087c86a813304fe007c008858b015203143bc9179127a0b041bd458b8442086c10f90d5110604cc1518ddd0162250c2ff82c506f7088410f90d51296087410d8e83026622bc120892f06f6162c4a7474b8442087c86a813304fe220c1d98597182224f235cc5ff11b900663c188a10032088410f90d50d7100663c18221043e435409982a3043a234c45082c3058a1e6c77191790e9609043d28d9d119e41bc6b08c270032307c46f47838442087c86a87f1105624f43cd821f044243543c188ae9057088410f90d5115e1ae64278133043a087c77182410d711fc641583ad0fe204cc151821f10660b143c188b122f244ec3d288bf20de309c45c912723ca22dc0588df2906720ac1d688330d73087c10d8e8b043a3b8c35c8777115520ce10f83ad04423c3410e8ee3026609041688c11114d20ae110821f21aa20ac1d285971822221a415c78310e11fc6110821f21aa04cc00f8011018a1fc44158887109a20cc44d8835109f30442cb4835843e37cc2ff80af111d20ce306870f23b24222415c1330546087c1d68df3015602c443185ff058d1fc6110821f21aa1e6c78b47e186ba3ca23e9c13305460b0a2c6c21b043a3bca00cc0190b1a022421241538cf2054a3e3c20723791e9e099821d0482417c467479d82660a8c162478d848222821bdc221043a0dea3c1c21b043a087c77186b91d150dee1bd895e8eef088410e92d88e97086c10e821f1dc6099c745473d8266086c10e8917125e08941208e828d3f173c77c45978b2e1a7c46883b511051a7e1d483ab10e9165e4668917075a21f203ec16100f9164633586b089f71c3c305911122b104ce09984fb0b22165c42882bf01c248c445088b111821814102873d115e0e944114597857621422c8c13309f61a7c3a58591117222c415e88a10b2e23023a5c69f026613ec2c8821b043e22e445882bd1142230478b8eb3053245a234fc77709f604cc34f8627079a03c4166469f87120f3434f80d70f061d2c06b87130436087c8ba92b111d51e0e38988a1074a466c2ff88b68eef04cc27d873d115d1a7e2c888b88b2f45a41a9c21b043e0a6c14e8e8e826713ec099821d057e087c15e8619057203441a9821b043a358c18c835b044e17fc469821b043a255493383a1815e0e666f68df11bc10d4e10e821f09f604cc30c82b903d20af415f822110ba214c1cc8859074a464c29c85ff10c6499c2a0915b10990c6618c821b043a48ec10d821d1f6d0c6610d821d247609b41398e848413035c67841338dca13ec09982090e7a1cb4110821b043a087c8d0817706fe0e141bc83190b9e3e2c7688f3d1e4a39c417e829711990c662cb82210b0a164c2c689391ffe0a244a783a91a050a860559168841313ec09988eb0e7a) (ReplayFast.packedGroup 6 0x147462484e102261ce4124843b086e11545f542498e7215642ad8d251a3210f461f8bda8227044c28e42198abe2e820f6cc951ab2007c1fd85d70a7215642ab824d189207b413483f308f2329c27241ed849a31240fb8d59003e0fec214851d0bae11ec29c85590aae07b4634849b0b3e0fc43db87f307e611e46538643049208642a143f3803e0fec21483f319a61bba0f6c51d06b6175c0fb824d0a7207940f681c91892356421488090b42000c327801f08f615642ab83f1250e1ecc3db87b508f20c3c3ed87f30e4a329c3218d0b0bb209240878d050a36150c25e81ab1915202600f83fb19fe06c418789d6849b1474214824c8ddf007c23d853918d2317424d859f07e200e4377478798d24a6466343f3803e0fec214847b0a7230bc6348c770936043c01c8137211e0fca17fc5a505fe33f23b5c6370c721dac63b47859a5246344bf476d803e0fec5de476b99a63172381c5b10c8648bc17345d78bba175a37fc5cd0ba2279a2ebc539184642342764455981e34da140c23f050209bc5e243bb8c161c3c89590670c55006606d861100310866637851b18ed07de29c8cb883ab1bb437d9202838f351428d8d5e803f175c00f86dd03aa071c10c855707761db451889df03ee18445a78a010a22115437f82bd14411bfe84a87ad0ffe47dc15f899688ab086422a836f1441007e2eb801e8deb040c28cc03d0a32022a2ebc53903ca07b48de4593802a022a250c36f13bd115610c85390dea21a42eb8454803f075410c81c703ee28d438585390dea1bb400f41f78df612820eac1c704321bec2ab853d0f0a07545be81f71756128633584a083ef155c57883b30a22327c1b78aa483ab155c10c853d15e2068c3c285390dea1bec43481d508aa2eac1da8592838f08642ab81c703ee068c0a684550f0e14f457883b50e061bfc5be47038df6155c8db851122e22eaa37fc6fb0aae07545d585938a2234320fbc1f70292071a28ec539252907de0e382190df60eec3b689f51466182c0a6845503ee28840ea8a350a22354a0fbc205075e208a0e3c2190a7207940f681f7038e164c51986f50dda14e41dd860b0e1e007e00f86d683ab0e14902401f8aae086451887870c9e19dc3358455146a144433d85d7003e322c351851d03aa20222ebc36d13bd164e0fb8c49035e306222bccd505fa31ea22ac2190aae2d0a0fbc5390dea1bb40fb86d687c7163c2c0860283ef155c2ad9075043214e437f86f503ee15640f281ed0b52180c0e4858f0bd231ac1cf84cd189204e411f82b907c6341465781b108a90f8e1f186f503da0e7c10c851b0a7a32d422aca1b13ea09fc50043e38dea07b41cf82190aae28c45788b6f162606c413f8ca4877708642ab855b174a14f451642338362342a10ccc631a8211f468f8c631a82120411981f30ab2156c2d58219183234cc68886030b0e109c82590a48433318c6a0848107c6356400186ed0df6155c2ad8c19177a10a46a983bb1aba1aac2ce86970b26353c26b8cd31892333c10c863924ba2094402845508ae2ec22c9c5590aae164a1ddc139022613546a7851b021e13c41dd903e8b27146c5f642338466156c2ab859308e2350202bc05500ae02ca119c23308fa120468f8bbd183108ce23e848107c6164c31385391a3e30642d58049105632cc2f088770466432c6394233809216ac4158cb3042e356400184290b42175c4068815100a1dac3818be504660a5c68447038c6a1c0c37f86f50dda156437d85570886040c0088bd10b3613342e38d4f10c2210a43bc0491ab21bd437690b918e609a409686d68b27161c2c785930d011b9e00585188cff18dc31c8d2319a6331a2cac35706b20dd4174402380463b8c6f582991d0513e633f84f885070dcc14190b306aa1b9c2ca45fd8c6649fa2fbc5f70bfa166a33ac0a102f219d23e0cccd17f903ae07380eb0dc91b2e3e081650a0d067e0cf86cb186a0e742f981cf23010cae103915b02920caa439c4c30a0d21be324817c80cb01a4032486d8e1e45223f7c0ad20c513261fd866b0e2a1fbc27186010bf213242cd486b833e467a434c7191925219607c86dd23861cea431d12d2095218611f81392185217675d83011d3115361058719032a30342a691c490b703ac012485998621ec242ac3751425214e0ca854d25c121461d99192909f153c36b484d840e079c0e28835816e02f432445498a9206543e3483384064322415c099232e2ee458147c18a0a2ff434482e6881b1f042064807812e42d23f8c1ff255d051637c86eb0d5904ee09d81448b7b16f48f040fd82a2450c86583388013002407e46638012198a237c00908dd066600481988fa7002494d41438012050a3e1c00923a91e9e00492508f3b00247f0479b801245ca3c6c00917391e0e00488c68ef3002490b4777801247f23abc00924011d2e00491088e7b00248cc46e58012457236fc009213d1ae60048c4a88c30024230469f801231fa340c00921e5198600490d28cb7002484140cf8012033a0b1c00902c519260048ff682cf00240b34025801200922cdc0090b350e3e3d487a50f221e641c7462d891a314a295c6490a56133230dc61b12e614444b5461b8a2a143c4c145978112492a2c6c6310c6604560f581148437160410d41b98cfa06e22c5c20525250b4e0aa82d289df143c27745858b82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35540f981e502fa137c26e8c8322a6016201cc01f0072015c14486971ab1015e6768119063a04ac04981110aee007c0028d5509ba042c02b8c5d18d200bc60190590f661f6c28892388217044400f802d1ab2000c34b827524d1024e0888577003e00146aa85590aae15bc31a876b0c7218dc0a981a7012606ac26684cf0216433433f41ab805a15b46ac82751091069e2ac8557146d054e0028d5509a60c7466841358dda1bec9304057800a355463b84d3185d00e608885770dda1bec35580051aaa13446ac801f00ae136c6348c77007204c62cf9106825b04440028d5503e61bb40f286fb025a1aac26f817c825b007c0f9855903ca05f40a68b37022714441444111887a3562049c02d04ce2fda02bc01f1ab204e402b840a811f168c17a407b8ab2155c5e78ca717d101666978bf300b21e2a03cc0791ab10166016805923d901e6214843704910166398807a80af40ec03d402b800a08f200fc09300b2015c6418d15061e35bc0158cdd18aa007c0028d5509ba05dc6978bf3087201e202cc059011d01ee016805504ce01ea047c05718ca0c5461e801f000a35546ac800309ba05dc6868cff17ae1a5c601892d0a41016602b801f00560c441898c5d00b231a46ac8c7b086e01e202cc311062601646174057805600146aa8057011e13446698cdc811f044c02b82ed1ab20444371808f05da30ac096904117e504b60d682ed1ace4244697859f087609aa089c057000a355436a8d1480af044418980571816023e176804680af155c2ac8c230226329c08883131a16043c31b83e51ab2167400182ed006204b46528217011e04d43ae872900ae04c209ac0051aaa155c2ad85e10c5a3412096c11106260bb4096909119fd04b6088831319d6341404880311ab216741768c57025a04c68208bd6825b356402b87b30aae156400f8c230226329c08883131a16043c1f282ed0e42085464a8347055e08ea089c02b19860c4c61b401f803e024c67d8ce106220c4c0888c608127001436a8d54805700ac17d82f905ee00e462a8c23190500e60028d5509be3122015c2cf003e00146aa80390602338423c8d15083e2f5c0158d59027209bc02a8d0d087a01ec39a87bb1076136c67f4039859e00e202cc00509ba355201cc03902260444632403980b230f200fc35b03e6007c6118038803f04d437d835b0dda00146aa81310d5e007c269809306da0da40f9855903ca0f6c7f28b8506ae08fc0968c7709e2092a049c135026200146aa81531906024c12584d318ee0d6c37685590df6007c35784f10d362ac20a9c12d026b0d6c0028d5509be06aa049c35b012606aa098c13119060c34617413186120c2c62a409380b2007c02c815305da024c096c30b06063452049cd590d3a00146aa84d306b61bec0f9823f06ae079463b8c5d02360b9c0c18c3b0b1231a45ee8437182631b43f3851680b3001426f8d54803f35bc1858c7a800b01640f981e50aea04b402c86fb03e6147409c823f06ae356400285a10426000c00f847b1892023427084d92026301c6728cef197e0f7c69480930c761ecc2b58ce8825b016437d81f30a3a04e411f83571ab200141348003003e11ec0988c4903aa1384809812d0d3a07dc14482f1198e00ec25d41318a3a04e46ac800504d216842bd8309247a1da408582350e9e069a002c005184601640f9803983ca05fa002c0051ab201646308c690072320c3b6876b17f602340d78c17061a399c414403980b207cc0f284e102fd00160028039022231ca002cd590b3e007c23d83f90f6e205c12780050262093409c413180b231846ac8c830ed63f7a002cd590b3e007c23d83f90f761d341f7823300b214e40f986fb184604440028c95027213ac0988cd3179e0d5486e400598460fbc29c823f000a13b2098c059021a04d4179830119f5001602c86fb03e60d5c0888d590b3e007c23d83f90f761d341198005036204c4661810d060a04d421682f317a6303c673413180b21bec0f9835706461c0a002c131000a042c086810f05da1d3c87a8cd0849f35642cf801f08f60fe43da872507de10a46398c23049e0bfc18283f1182614e42728cd319a90fc62d8823300b22f4c25a8cbe860b04446ac859f00b2043486682f305f2338217fc01f0a72415a17ac30121f1093e611801f0a7204e482b424d80b231846ac859f003e11ec1fc87b50e4a304c63d423380da01640f6c1f303ca060a0eac05903a9071e3e287db08b906ae0d581c718720c0c61e41c786120c3c67041ab98c230bc1828c64834f1574002810f0465055e29c849682a70bd41788c82825b007c23d8d2519aa169c1788784822720b468a82f719b9016602c851d047e04e206dc15720120bfa02cc0590bae31ca02ccd5903da01646a98431087a2f946078d3280b314740f6811300b204ac096826903e607940a980db1a2205f20a9c5571535036e28e805909aa054c06d8d4e82a7116c0e340db8a3614740f68059025a09a406d84f108b634c206dc55915310166089812b0a3a04b40f685d706b614e42ac85570ab60934272872f19a6042c00b84210f0e00dc2d08269003e11ec1f892870f661eec17e872320021d34665813100b2093c5f8880f207e069c0d580db02a50936089851d025a09a40f685d70256168400f847b0a7213941248cd30f0a10dc22b411383da) (ReplayFast.packedGroup 6 0x452295c52b09d11bbe0a78119066d1bb62fa85fb019e10ba268cb8f16222dcc89d8b68861b1344186830b1ce513fe27f84e48dc715d48bd46cb83de07840bf46c981420a4a35ac4c70a0d1a9638486a48d5f053c0d584e88d5701144034127824e40b22dec3c700f202cc2de468b9eb21a647d4467f8f4e1aaa33ac0610ce31c5c31d80788cb7151c80f464580b218fe08f841e849346442f48dbb0491184e38e92b8819b0754066456d8c2615b231dc24b084a18b63448680894f118c80740c7818e129c02c45e184d6096a217c57500f10dde2f08d81087610ba151c68706ee2352099c619054604cc1e5871b0f4e01e2310c37522f517f608582608bdf01e4085857504c1178670d8e1f086a35fa2ecc34f00f1175e0e786ca8b7b1b142cd45b198a21a342cd43f9a5a20fe47fa8eda8af7105c2e340f58c320a8c09983cb0bf603d22bbce210d32387a211c24b084515d6347868b0b3515b63318d4c8ad717bc03c455b82323f9a2accb5506c22de22abc3cb0c920382063c069018d146e28d85571f321a6c7c945578d321a747ca4543840e071209bc1371c1d10b67b98f8b085a3df228ecdaf0a3a3e2a09bcf891efe398409b8f848a631e9c3564521816202bc4ca451d886a3df228dcf571eaa1a5c7a845178b8e033a16ec09905ba0a32062c0970189143634982168a07170c43344bd897a3dca269c1e903c20722268c30d1c7d12fe5bb8a1e862b0c547c644bd9f1211f47bf40f58f4e03d225dc6d1029d12d6024849301910fd62cf83f4893b05e40b881d4893705e40b8805880ab01542dc8bc888f30754064446598521ac42d487a688bb041407f8058825307a40f7812888b719248184457a08e0fca186c309061a3b4a22ac1670a0d00e601c82888857028c04f8138864719f41914315862a3982210c3151f29107e08c82e6881f1b0403c435586aa26a20d3c40f034d102e0a68332838f1b040d04137821e06bc01881c70e8e04da01cc51500710fe6968831505fa3d1a1fbc4670a610fce57e8aef0a222baa1f8c19b050b065c012417395862cb459c8b0722762c8a063c5031255016e022816d02e6075414280c7037a016a1f2c0a308ed0f7e6d08db6870304b48524355957a06e4561432384820d9c6834305874a46da17fc3c902be0162070c20d01c2016217ac8e110ba38f2179c37521810a0e16f828285e3130c232428580220754022873d018d0a0615382b884d7019c031805884cf1b0c36b424f81420162126c20b220105ae348816b19e64b24012875703360162071c6f90b82038c21140659fca298c144836514cd000e00180648497000c2de4249800619d211ec0030bf908ee0018644846b000c960423380064b1a10bc00325a508560018f6683f3000c96f41f780062e8a0f9c003188507b6001862083cb000c28641d5800634d20d5c0030c7d053e001814e834f000c88e41538006498a09cc003205504d60018bc6825b000c5e6412180061ad208cc0032375045e00191d68223000c090405b8006016a085c003218503f6001884681eb000c32d40b380061b22049c00320350236001901880f7000c08b407980061c1202cc00303f1015e1038be702fd00ae001863f1935007e2a9867701f90016001821d0d9a1b442fc90c30b35000e6a9800300ae13c46a78003005610ac0028d5509a2134c6698d5d199e023c62440039a6601646ac80b3005610dc0018bdd0afa306400f905318e501666ac80b30056167c21b8003006a02341fb87b70f6a205c3928c13003e01645ee857d19da31cc89b841f0636357492e8cce80b3356401584370166007c02c8c6c803f00ac00f8269250d01666ac80b3005610dc2cf803507ee1ed43928c1319ce1edc40b808d0006007c37686fb083e1aac69f869724ba0a2418d8cca80af00ac215805900ae00146aa8d171a81016600f80050dda156437d855b16922e5402c86710d5e0d6c1c083bd170101662ac855b003e2d24001800503e607945d7870b0112273c555814d040605fc2b3837f10062e043d7929e80af00ac215849d00ae0164015842b00f2000c03681f30ab2079403d8b8d011227340a6817f06b60dfc1138b7a80f700142a78d5480f3000c036801f000a35542ac8289166e2d0438580891372154407a8a0d01562b1a02cc02b0856127402b801f000a35542ac81350a9e2d0202bc02b0ab2155c23f84531732015c5d985590aae007c09a8b4c80af15642ab800300da001438580f501122742015c003000a355437685590df6155c2ad802b1a3e34443168491099e35643558d5d1a6635046a98d4f0d2e13c45d48bb308a62eba01cc511166d00ae01580051aaa07cc0f284df02fd00ae0028d5509a200ac6918003003e107c0bb8c691882043c01b855d0e921d9c6ac813904d22002001c00306b607b2001cd53007215dc5e2801f000a355402b85a500b2000c5ed803b23da1edc40b807909a62f8c5f440798aee2f14327805900062f6c01d91ed0f6e205c5e084e909661d9403d40038aee2f142d2801f000a355426e84cf17822fa401b8637021e01e425f84f1050a35640018697050249a203cc01f0fb620945f14059800a35540f981e500b22f6c26e817c80b30fbc03c4057800a35545f984db17b601e42bb8bc517e6007c94385771ab20a0409c4039822200e40968577000a)) (q (ReplayFast.packedGroup 6 0x8f40fc86cd0d82203c07f8105079215ec01584e7100e0bfa05bc53b0a82278a03ac0550b56019c1e4807b0c620afc16080111802462405e9049080a321400691910bea429c2ba823d03f21b343609285256e4acc50c813d0546483419c8a1d00ea02dc1ad851503ea209205ec07b231201542d58067079218cc31882bf002217d43768575024208f40fc86cd0d82203c05e413d827a0ebc1d483b5142d04f6298840b01b30eb450340bd8b1215ec1ab8359194e0dd43ef84e6816f01d41ab835b01b1015603383c900f618cc31882bf058200442fa85fb0dda15d4090823d03f24674360813d00aa319c0b9866709a212f450c80b7017a058c22e83e904b246820fac53b067a2a3a0c6c3a50766286a02ac07b057e18c42fa8067002217ec2ba8121233a04f41e481f9047a1b041608c0100aa134496792131431015603d9189057e18c42fa8067002217ec2ba8121233a04f41e481f9047a1b0436686330dda0b0431380f10892210c6668c5300ea008c1ab835b01b24b3c3dd8ddf053a0a5c1e180551bf9036652f8a8104fe1cc203ad20b1aee3a5414d885680cf01ec06c85fb041a191c2fd85f501b201ec15f82c1002207d40549197027a019c33a8d1b14f22a1c52e8a95031a0fd43d388d5078e31c403a864514d229fc18187e0831b2a1c3128a9f0e1a06341cd406780f60afc0fa823f04b6088c03386ab070119d603d82bf03ea465c09e85fb0bea036431882c1002219d45438a5d152a1cd41c187a70e0629a409083af14fe09fc6514735950e2a7c386818d14fe09fc1d28f16831b473c61a89dd031a2a6a381c5fb0bea18c415f82c100221e9c090823d0d82199a355c6ab212d07d610685f501b201ec15f82c103ea300408485e121ee4af409e8023214e19d439a8a7f150e29743dd827f074a39fc6f9439b873629fa33ac07b2341199e53f8a8714ba44ec54d4647977a412440a413d95ae335c14b8b6281b301ec09e81f503e20364858464599be328414b8c5e81b302a406c922709c2053494640d99aa2036209ec07b057e0044106813d02e642c40f39189106a17848cb848b1a36429c95b8181089a1ce427091c7029a1b043e4413d8bf601ec3198631058200440b9879d0c8a1b3436086cf019e437c1c3820d027a03fc015814d09cd1916008807b0f3a0b041c38633089a092c0a686468a632ca459291fb164d102e1d283b314090fd62fd85f50c661e9c29886cd04790e6e1d28f0e865f0e7c0cb841f0735069678d8e1505323ada0b9c44f00f718cc3188011020e04042fa85fb0cce01ec1e482ff0aea1b8c090823d17861b3464c407b820601ec922882d18122ffc14b8bf880f7199c2fa81a50202041c3198631057e01ec381905d0726191409c864c80f70afc90f86670bea069404487b3010a0204430810305820044313832f10ce01ec1ef874f1ebe0fd203dc011010a17d4040886101121ecc0d28667065e219c0cc81e7057e040c08081070c6618c416080e30cea0484366817f00f6471c42481f308160a2428a8172865f02240808103020e18cc31882c10022016485390070272056c42481f3065e00e47988fe51cb21b343c58a188ccf17ec2fa80890f66040408382bf002205dc1428667079215d4966823c850b021492282848ccf05dc04487b310f6040c42482bf243e008c00881070202020404280890f6617d40bb817110fa0694160838710fe0f7c39a87bb0c8e497c5da884710ed191e2fd86330c620044067868100f2191c333487f802205dc0448631259a19d243ec5f310ce016443dc82d01b1069604487b3020618cc31882bf002217d42fd87a714720484366919d00f220b40d280d88f6b00443ce45b98792058c012805902460d621fac0230fe61ed42dc83f51bb63a2414d8ea490f30044232c5f508c9212678c88491bf20a5c6f1484985360a747484847908e212243bc2692449219e0cc83e490c3040c0838011010202140a487d290bb154c0e648498f760a746f648478f7609a414e8e2e9087104c60f441d883a307a39cc739047920b6658829918e1188616f8620905716ac2274829841a2052412c8e915122a2c8fd8a8e90472ef440ad18902f9203e666844c9013005421347c994d629945368a590f9229c2403c6ab18011cd654a8735162120065c68511172507960f2925f0b351fce78a8e0905323aba35ac1671f5a497c34485f682cb059435a47e79b0a166c3e2c68d0af51eee7648de08f6f18cc31881eb022a092c3408689084d1ed67888e0305323a9a3d9c5ab24951e2e6b88f130cea301414c8c5e8033090400c4787878e0162032cfe500c91e16724808f1dcd1db68468db31b2e36d46d6826d1b4e401418d8d87011e368a3b5c06902c2109a09ed189070e08340be813d02111d962c384268ebb0e6c0d043f580760fd202acd7900aa37d21fac26907e90156017826f00a904f609e804d0ead0a1610f808102e201640fb80a105091d3e044862488673b1476684331b211d3605c80bf004a01ec4374749841a412c0664739820a117400185848e6b09045ad4077805e482403b473195122a8460a8a5e8be317c403c4723867a2a1a322c3c707261912277ca6f14c629642778a6c8e4335840358bfc8e0b3b6413b8d9280cb0194144836f162d1c0e14785870be201e414781f70b1e058434946fb872e) (ReplayFast.packedGroup 6 0x39d203fc71500fd17de37f8a3f0ba627922edc78d095d16f654a8b930b9e2e422d8c5ab0912492a2caca330b9e28d22c9c5a90da2085c301458d83f6228a2c2c585061e0bdc72a45859e6e0bf4732456583be0712002c6010009156600887d288172afc1d7840a81eb17d407a43f783e218fa10dc58f04350bc636382f0863f190c18f419d833a0fda133c71904cd14c600885f680d301a42c2452b8bf617d4008859a821708fc085445f8c161f4222ec709223510b613b85da883b1a44679441980221a7a1f6c09d014204e2186c30d1cb50f76006859287a73efc716847f1f490e8e1d183d306d60fa455443d395120db45bf43a394d60fa4597433f8b0e005483242f38ab20d7487142c18246016215fc161208e1bf40f242a397aa398c75a82fd1e690a1671d88e11d6d0966587824116b1067e27281110e5d061629584ec82f71a14902416b8bf61c5c34080cf18a1051e2d8807882771e9c8b840e1a552083413580e120c904b630c91be820b0fcc22b86f10b6101fe3d381050cfd012e1b683e915c9006602582bf058200640b58a4900fe04ec1e4801102f604b4521819320e504ee4ea83a70762291c52185f504b101fe0b5804b00320b045248a45002201fc4ea83a70762291c52183c70d860614090813b14ae0d9438b86770dae17ec2fa85390b621914474413b87060fd203fc16b009600641608a49148a0afc520807f149e051c52183a306ba291c84a90a9033e1eb452683ed14a504b6106815f05fe04b422e81010276150a0bdc15f07ba0bca0b5c04b02d60b043da8ae5050a05ec56e85d31f950a16160804b02d6083400887b515ca14542888add15c202248348161242a053409f814b070e1d5c1e48bfd021210643a6874884b30b7c82e41db8336401a0b5c7b503b60fa40b5833c83b719dc0a6820d03b60dd48088c810671076e02582c10f6a05ac2b6833c82f70afc044844f089a42346668dc082d71ed4106804b00220b0415f842d07e60584262828502d619d490a8387027e052c1e482590d220cfc2ca8757200e1b0c2c6416b885a1ed402583f3050a083400882bf010202140bd8bfd199a05aa0bdc7b5085a012c1f9828507d20a8c84a87a520de0b0415f838703b60f4c28a817a850b13140b0820d00220afc0c2814d0cee215490a817f243e040c08080810bfe4a5c14287b30d020cdc96684e90d1a10742e3924d0f6e0e7a216c2bf0112113c226908d199a4682151c04b05460fcc0b081490aa6412c08181cc87d30da41b78288828f004410683dd028e21340be43d395722b3c574909504821c0a1e7c38310250a8e04481fd80220a8a0edc717003200441608617083a1a042fd86bd0d1216f46288a19143a174c67b417b95762b4c12083e882c70d6c19e41078e2e1bb2082c6cd00f1006600c804b020e295c082866700960b0400c91b71491041e43c81058032012c3da8a5706b60414525804b058200648a28a48820b00641ad804b058229243da8a57079e1e948378625020a004415f80f10852058c227908d020d058e52b820d0a2211342278a51242a10641ff814d0e71041e6d88f931dea117c75a410580960064082810105822924008810714ae199c3868f5106d60d945218a4507ba0f240af89d50f0607f452983d30f5a1ffc3ee410790f20416081810700960b0400c8a49002205dc0448081010a1f4c52589d51d1a45e43d687ff020a295c28a85651cc606bc709410580960b0400c8a490e26022452582bf1482041460f807d149e076c5284105a5aa45c200cc20d020a058c00c804b058205cc355856d161605ea082c0850112058c00c804b05820afc355856d02be491c298810508591aae00c8f4e820b423408291650afa191e2ff840482c7058c00c81731026191a0b9c1730d563ae41388db28d5709cc13b8d8e82e73d5475282751b4d058e00c871b057e320408291650d061aca082c1051d4a3a0c1368eb8820b041413982651df100660b9873100320d6c16082bf0096058c11f8ccd183e147439a41638e62482c8468ad702c6431a1e7c70d079d05ce39882bf0d55058e905900506360ca40b9876d02c609bc3c28efa8e730e1c0b5c3c902d51cd65778add15722ba4386911520e20f3a398c7350032012c15f808919021cc45fe83f31f0d1cd664082bf199a3bca00cc37d07061cd439c82c1057e012c355920b199a307c28e80188e730834023900510291cd61be838320820afc398d21f1de5065e0cb877680332b7455c8acf00322ba2381d07122291aae227844d211a33349054675a0d20fca333c20d0096144428a8a5114960224834462580960afc3128a408c8f0834023900323124692322c51114a1189611f8ccd222a307c527457b85fe028c3bb456da41e2b941b18ad28a63333496d44d19d563db413a8daa897b15d42e343e99576445457c439b8d2204821c0c23f04ba042e111810a8227044c563435781ba037c37240b38b0e163c34980b28547412c41a918884b31f046b041f5889a1dac0be40558c2a15b2025c0551902432c8c490b9009634ea0b9cf791cca3e640478f3682c736b41378ef0827b320422740558bfe0152082cee904d23d5205ec2991b3901ee6f2829b1d2501d614e82971bf5019e7a88eab053a381a02ac6330c620afc008807b00ce0f2402a85ab00ea2ef42fa86ed0aea))) (q (q (ReplayFast.packedGroup 6 0x3942189c8431cc23e341808f3285f70bec18983011e690bee72982fb1cc5185630a81469087210c72883131e7d210e17c82fb1ce520d60f481e1038910e65158511144d10de8108439086e10f46dc44399f4e10e46e2439586920d2c1ca811500b118be38485cf0c5e1a82412c2f91c7d19d680981cf09c913ae33a84ea81cf039c42d47dfa4661962375c3150fbe19ca1abc4af01ce4a12084d189041a04241ab817c877f1bac1df42298dd208a23cdc79b02f920268198c528a13198428446738ce643fa3dbccbb0501059e053816684bf3fc412f842e8de7033c36b439580b20e543ce45a5878616942d08fb08c2b1bcc30a475da4da40a41c346ed8dd21bb2382c5cf0c511bb637886f9028d14b67f382e702b605f21fbccab07ee05f2092c1250a591ab605680f68b1b26dc5358b45167e1634505469f8a1621cc378875c8d1313a433ac1cf05e900d601a8de08ce71a7c88146618de21be437e814687cb179c1f246418d5a0b9a2f8d1d11fe20cfa241c24b0b350c5618a84831da60c4c71f45579fe21112025c04b0aad16ee0e08478838f097408586c3038d088e2be85870b121f7c37141c7847e088c12e825b0bc2042c00a8017038d15b615382c2831b06345b28a2083c7078c52545579492295c1b58a42849f45f4546409d813a093a070c0e1104a0a241b38abc8a1b030c05d864889a3075459543f587ea3ee2225c84505850c6618c880887eb14846b243e98e0a277c05589a287a348fc2f88b4a8737027c02c437189761b34125852a86c327c405689ac866b0cf4524432d8cca19cc2cd42e99512277c552853d07790a1e1f48a8714d20dac54f42318ba22c020f2c37107a208c20f1c9a10156277205ac11f05cd019e2c8919500ce02d452b872d149206044ea814d18f2290c1d8836b0a363d4475284e10a2a49bc7a6413582c2051c0f286f90c823b92033c181029a31e40a4872d016a424c008806706f642c4372815f026a0cd48e382c3050e429a09ac181029a1cb403390b102be01940b08135016a1b440f18bb51ec5019e0088181029a31e409f81490e5a04d405a8067066a3cc416682c30c6217d42fd8717083e1bb42ba82551095019e0088181029a1cb436886cd0b5219940338065059a17d4330842e80cf1cb416686650302138436686d1016a04d439682e9029a31e40a4852b0bfe092c065844b176a019a174c14d18f204fc0a484c5065a0cd479882cd0c620ba41cd82e6866b0a244eb8a670766146a196c4c509b24264346828f8a560b320f1c019226a0f8c22785ab0c06161c2864183841e16ea0b9c16117fa497c130413583c607c40c140e194ae29141b08a42816b02d4162818101c21ac4962909b065a346c09a82cd06f61c54344413580220fd2070c0b5058a0604849820f209e1c74358909b065a04d468d40b583022c2c05a82c3106a0abc008828f0302038402685ab177a4124244879b216247d2070c0b5058620d415b8011058a03840af82552162041c16640e189a202d441a828f03023fc4070856d07e635c43d2814d158613640e78f3081c3038414780b5058620d47f882af07be0cd40b940e1a126060416280b5058620d40a48011008a19d400c80e10aae02e463a4675816a47d406543e987d22de41b68b2c816b0a3c0c0820f209e41ac0c188351fe233d42be80b50302134433a814d00721f24112836d06be10cc5ae428f906a0b14849828f01c217162e2844c851f1edc1618835056e0b141668633051d20d60c08b0b1a35012e1f4804b158120b614582b8904b0db41af8ad28f6f0604585904f0f6d203e311901501da4862403d19110911fce581903705711c1605880af131d0cfe311833e89a31c14268428f80220a3a19fc0ed05710a3e22685c50dda3fc2141c2af0fa60b0c141828f067e0a323f0c5ad16051f7685d81dd214d1f4e1578c7c8f1701e4125869282e705cc3f9878b04ea376c14d8e888cbf047c17546598cbe15bc32c47d188a212123e4cf651b5209d4754431186223d3a0efc1df21760b323e2c53d15691f065b087cf1032450204cc0990bdb0acc2f647b7853e346a3d2d0291fe2141428385c319e90b161e282c48e0b1c1413882731b9106ee05581ba8f3b047c174478b9b1a369c14e8d7a8f0f1e342544785821a043c7a042c587960b0e16282c285fb3d0c73a82fd1dad1db685184ac8ed7064c5dd46ffa1da1b5a2dcc6ff0b711d3e79982fd1cc1120e188913e862b0c5475943d387a6120624184808e9b47c471642699f9e3c0c1348ece8983161c86284c08e933adc6f782691f2d0b1600c82c4863b0c7410d46ff803a1bfc02c42f59c760bd239cc5851d711cd636886cd085d1cc631190fc8e5f1d6425644838906389a2b2c1e70ac90b062a984ec823f047c16046158f8a033a2e3c6150b8d1c6e5258aef0b9e2bb2381ce5f1d5e0bf4797422f8b4246d411746ff86b2066c671456b8ad611c2363d0f50c861ab6091811f0f0e0b92355c2890d5629a42e78b3a8d57174c92045bd8b7a2eb455385cd155117ae38a86ac881f1c64207456b8bd615aa23fcfc308fe38c2240ce1d09023e7a34fc2fb06223a6a31fcfa70c7e3f02344c1530bf91a0608d918283cb452c0f2467f9c563ef42408fc88ccf1c5436b442f879210ba322cf891c5a06b4737463f88fe38ba312ce33035a) (ReplayFast.packedGroup 6 0x1354335867703020214106817f002219240ce815f02c2056c04480190f7a43d4396806505fa12fc17b42fd8d5600e47b642259d5a3cb47b78e5d15be313a10cc74f1d36209475941979f1239bc1878ece823b3f3c1348ecf1c5a1cdc79140e38336065a05ac4db09c202d408e8191212e040c20c40b581c602d2087c2fd0d563f6a071c4db09aa138437b901f03ce07a484b80110f0502d610686650cee19ac2eb84db09aa138400c86df080608641bc9091064a043c05a82fd221a089484c88b3242a0184071422597362ed41f985cf0ba208942dd8a2a816b0de410680b50a59043e10680190d560a2473d8fd91dba3f6c087855d007214443a392150fb602d491c8f48864b175c00c84e109aa136c33586770cca1b7c201821906f2157c3558289064a145459c853d14110c968488e771faa3b64087855d0e8e1f6c2dc80b51e8a0c942448fc48b730834411455f8cee138426a84db0bae19ac33286df0806086484883790abe020405a82a305b2426445980e38912038a05ac3c5041a040405a455f86f2083490a852d097f0a8c16cc7310abd086636f85af041a00643548171226e02041c3875d067612fc10c86ab007239dc7ea8ed91e8a1e142ae908505b108661c383c904320bf48868bb51736173c2e88b7914560ec45de80050e9112fe1c38221068e0d2c08083c90b710866327887d06b608643988cf9097e1fac92485cd15311cc628a85110e6108663af821924a6215c40a487d973e21f428a8cf9249217dc29e8ab290fb2edc51f455f902a157c42bc53d147520565d0850f17651d7e5c38a228e631d7c51344bf96ea33e42e684be8dbf16bc1069023249620522ebc66b09c2022484b8665041a45ac17f9215244e0fec2eb46af910a3bba354d16b041a425c17f83868baf006420f45bb876a3ada27fc87d051112f65fe85d6890717ec2fa84bd020d107e63a86930b250d4e42b841e851f032c02285ba83e307c4008828f0b521aa435386cd06a61114162821709050a3e0f8838506a628e4341828e83e31abc36a85a90d9a1b440f8844f00220b3416282c702ee020c1bc844509fe163c0a781350e6113fe36f807909fe1e2a357c1f1089e05dc44c84ec83e318c40f882c50c660dc422241f18c6207c42fd85f50e2e00446a886af070e4b3421746af80221c5c2fa85fb113a11146a882c50c2a0de4357489d858a113c2fd805f0a0608f45df844491370b140a341f1889e0dd42ab8c811aa217ec2fa871700220cdc44d863103e1226e6a8844f06ea1114030871725760b14357468f89d2151c18e8681099907b634781ec8d5f1abc966878a905b0ed41d489d880f7002c00b807a82cf11c40b34663905a0a22111d1650446487a284c6630f4e07b217bcf531d5a0bdc79642f985f21422416c51113710c1e443830705110fb61f686e484db09b476847c98f9220b46e282731b2120b613b82711da11ace3d386b282530ae409482808bb71d4c0d28f31078e046204fc09f0bb500de2268037084d041e1e481068ea7471c186440f878a103a072c0e5105918ee374863a881b07ec3a943e187c210322bdc20d0af5092692282488993152c26440c78dfa031a402c6070c1220120e5d1b9039606445dd48998a9e06a244bc07b094d105634e869b1c720a7477041a5861a32ac798407b882a216a03ac07500f606920b3c1e703de059a44acd8b1b1d224e1d58a468c8b0ed420583a9142d00860108644911707240c78195099922262f490f6835306a4397cc11059906360c68ad88b1727c44fe858b132116362f4905d233911fe0568a4c85cb1cbc19f41a9859a1cb40d48177002231d438c844f0b56137437941df93ae290c1d68a64835306a40658c7507c600440ef82e50b560ffc3018b03019e179c16683c50e320de410786d7042e1e6c2678693088622ca172c2e50512077c86381a9019631d4276854711260e1c1e2820f089e0b1c0368171218a22240e084ad0e023bf42c6847f0d2e18fa0efc1df1115224e0af888b06f20b32445c17f041e0b323dbc66d2342290a172d0c70629048e17382e50246429a336c88b112619b206cc40b16420364560439b81562b12160c0af132507061f2839b250906a644a81a9008a32240e183bf038231d41668bd1078a356c23c87b7058d06a644a82cd04160b0425a8191035122560a4885c80eb01d40d24893853a0a5c6fb488b9bc23a3c14d8eb28cc3021c012c08300490c463748660860f0c44751830706163aca443cfcd110e44ba444ca6b133a29cc4eb854125d50c4675183111d51221e34d869d1fa522162a0853b14791a2e3458fa69107047c1714421884223fc7fc8e40910310d47da461f8c3e0b9243fc5e5078e405c197861f87920d2c10b45098c3e2d0a0f8c61503e2493c28444219cc6108475a487d8a222d0230fc53b0a82283a255d00f0956187c212487b9dbe39f2115c05f045521e67c38f8b0d2e3e323c6cfd10d2e3f3a073c9e70a22278201bc0e70f1a403a018c879006200dc6f048799c7e00cc6e94021908a008243bc0eb201d218607584ae8b4b0f2491643c38b4a0f0c761859d1d81216e07384ae90af0f1c17144a7804a039c25348558b82477a421c4e310861332426ce691ce210ec6c4464b85c6192c1cf4847882a1b92422c1b10366374a421d10f09d91d3e3a7830f05ee)) (q (ReplayFast.packedGroup 6 0x36e2fb89dd1456173c51440cd8eda17c205fc26305ba163c32040b9822a0e5c1e840b583be20b444989d48147028c23a408d86d20d7c56640858022033c3334081801617f203bc66d00420c544f54065856e1762028c0a107262f643ce40478c86048a01bc047010a020401b8149041a040c2ac404783fa00de0328103002201441068077027e052c3ab82ff02be01941e481d50dca03340a68047015200dc8279135030e053409582c304a6417c21b8287234202fa03bc051041a057c0be405180ca040c0338037089e019407f8037041a006405c814d02de04fc80282c503aa023406d838505760f6421b805100ee13147f380df016a1aac58c8a69160e090478240b5a34202d203bc20d003203740e3807681bb0a243558b19166e29a4583803901b901de05a8dc107e60ed421c4051806e10dc05c801102de083403282c503aa1b94028814b06a211ec03b40df9fe21f4c34f40db817200440b7820d00ca0b140ea86e500a2052c0a6835108f600dc1c3843701b60e4450c40db806e01de0788076817f2a1c53489dd0e26436203bcf7300ee36ba044c08913e60ec456e40b980ca432c01b820d242a05f40ae843700ca004405c9227003202fc1bf83850576096c06d8dc10072047c34440bf806e083490a821b006e08340be843700ca004405c801903d6425c05f82f7241631d495440bfa17a286205cc0b9017e192206ec70b064502d652583b513b902261d783b5143d019605a801100ca07bc06e80df0dca040486b4065821a004405a820d00ca05840bf814d01120f240cd4089816a083485d80b5041a01940b0817f021a0dec008815b00ca13140868085217202d4106816102fe05340d2883f00220dec0448019058a0b0c80383ed0572038c0a2810e80cb043404290b9011202d4008820d003201940af82ff02fe038c0a681250272091c8728f2b021d04e6358830680cb02d410690bb021a021485c80b500ca19dc64c4065821a021404480b506f6004401b820d0032019409c815b8b52137c372816d006e083400c82c505860fb411a84c11ae904e600880b50032083401b810d010a022403290b9058a04e407187530d62043a032d0b902fe079c0ad819d09d206140e7839d0d6201920cec15b03ce42e487a866b217a01920cdc19b20510496008820d07b60aec37482231095019603281250e06396402b8108824b1aac06c8f54821f1aac06c8f8a821b02d403340db81b62a52084c2fd0e363ecc11840db94ba27740ed8a9c816b042405a8085217102d600880db0212022405a838506f20dfc1e2817102ee00dc106810105761e0c02c921f01c6043c0fb810c823b16147218738821b1b5400c80f109ca049424b83d30b7a04747388f3d05f23e2a06dc109016a0dfc044838500320de40bb80370d121aac00884ed09d20f140b8820d02020aec02c921f01c604940fb863f0a9e2b145358b091636090401140b5802204240b88177016a0df41ba80db06ea0f24084817102ee04043c186d5079200dc10684e50336067a06dc3c90022022401b801909d20f0c0cd819d05ea1aac01c8e771f2638d47a28ed9021a15e205ac0b5021219dc06d431d93d227544f989ff192e27b206dc011010a05c40bb8037041a0cdc274831d0d020bac06d924f0eae038c80340b582120e1c008817102ee00dc8b8866b0df21bf434280b509d10cae56a83ab13e10426008810885b300543b2408f86ee387c6eb8e39011e380211cc5a30e4d086e33b83370d1e13b20f5c17d02be086c296411f87c6107a087c1eb03d2047c18f40578c8a036201bc057029200dc08781030301043e01b80570aa60caa02bc33b01121ecc19d840100ae021411c40578a9e043c01b8057044b1ac40a68306821f006419d8089010a00dc02b820d02fe139c19c81e700221924087846708d9043e0af81cf02c2056c35884cd0b124aa41128039021d089635883f905b2089219dc03700cd089643d853f044900de19d8103067602140408037029208342ac4403858a016219dc1fd006f00dc0bb801102960cec1fd810902de08341a8c2c501990ba605b82e8867700dc0bb8011177a042217bce611f163acc6278f32818313bc534403785ee083400880c1009221bc05c848b02fa05740ad9215003216ac5de83e318ea00da192c64b0a590c3e52b8a510a220cd217eca571f66292a17bc0c1105108862d58b0283b718343f840c181120304088c4910f650306042817100ae083427380c106ea004411084c70eae1ddc088924f03b64932110c05709ce036c088d08d066d036e927819c816b02d40428081041a0404161811100b21ddc26680a10b12098414040c180ae139c0448085041a006484880c10022036c1e28379039e0bd40878039098e1d5c3bb9007012e0284010866d13d5036e00880c100ae139c0b883870b4a0cec06d819b8112021410684c70eae1ddc803857b033640f420e84ad0e41043e1fc86ab1fba39dc76c8c471e89036e848805709ce02240408019033a043c11086ab00723f7473b8ed901b63d12110c19d01120fe430d80b505b1043e8488019021e00e45da910d10f61a5c5cd85d116f2117c3d98b9709120404255419d844202d465340c180ae0d443d840b5841a132c41e877680af16bc27084db016a06042cb819d0182015a0cec5af09c202d40c0859709b6) (ReplayFast.packedGroup 6 0x1b9c04a80c90416123c0228c6702624a0c33886cf09a50d5e5c889c704063fa429c81cd0042289211bd06f0551051e2d68c11046d004e0548b910196271c105848f22d2004c6338b8b095a2c42050c601019e051a02cc2c521ee0abc3df87d3058602841a68058869719bc358433b86763b442cf8ebc867716842d38fa6865748a435b431d8aa2134a138c03d020649da090c27102410c0615e8379243d03666c180d91c5d0bf61b080ad074e26aa17cc845039a024a0e1c1c3219d0bbe16682c30c320ae20c7c43d0ae615bc13b82ee812f081c008854323ba198484b4025840e00440e481cd212e025c0c7803d004909ae1358a6885ef18dc1f041ab858a06aa16ec6c705450a3e0108092827f046409f421b8bce086a143c3f1214d0a0e13085890cbd09ae535826b0506154c7e442838a761524538426b84d61454144426b8e2a143c335905b14dd098e374834b06a505062a987190416054433b83eb22860504865813884bb060c163425381aa1c2c28a807309e9093e0f7828f08f200f48b5423586ae314a118c6ed0a09088e4e585111391086e2d584890c0507f602f800683bb1a1c2f5408b806e022a0edcc8100cd00ae006802b232107063b9879e835f222c27241a58ba22b22074c0e90e7901661eb8058833f212408a419d9d621a7434d8ee083370ec41d7809282a7080c7f940ff83d2064c07f413f872a190208ac1cd022a024a086c01903e103ee08b810c8083010403340f58c9e1ac2075c0370599024e01b80eb059a275409f80eb13e2024c01b89910e26089c10480d101aa27dc4f4815313fe06941e581af01f627ec38b86c100f21a0c07a41538382054c4f9853713f104fe07589f106b60d8c4f692cb06de27fa07dc0eb24ca27c2075c0eb254e27fa075c0eb038227ca075c0eb02a603ec4fc89f502c2131485f853081d727540498037132227f410188a302a627dc4fc922b0ef627b428089e8812701b4049818101d627e401b815313fe0e143da82cc812703ac4fc81af029a04fc0a589eb03360d6c0a989ff06fa0e144ea89ed13e20ef484a85390f521e4427990b723e627a44f7823f07960a9c15c8093072e1ec20a9c511033d03ae0ed89f301d606744fe40eb82a627fc0ed89f300da00dc4c881dd0dfa1a444f681fd242a03ac4fb821b080e2d843e7881908ba275210dc1db13e6054c4ff81dd0d2227b40fe806d242a083645984d7088d03ae0a5813f02c206bc43a841101d6225c43984b107ca401a0fec70902c200dc4c881e1041e27c41b287970f5647048a689f683bb076c4f9816100da00dc4c89045208e27dc2038b610fb21ebc0ee817d0302083c1ad879713e107768238407006e26440ed89f302c241144fb8b610fb21ebc84c815313fe01b40a684d713d6077410789f106d61e5a0eec03703e241a20edc03703b626420e0c515033d054e9368685035e1c5461891e902a601e44f581cf13da0f141e389f113de102c1688cc0833f07044fe8717033e07744f8820f03d70de41ed41dd833e275419e836f096e27fa0cfc9d513da067c60889f106c60cf20cfc9ed13aa07044fe89eb06be0cf44f892a7033e27fa0e0c1c113fe00dc4c882031a7a1ff440e870513a9070601b8627096e27b495389f10b160d741e789ea835f1f344ff81af13e614540e089fd0c2e27dc00c89910f9a27fc0d789f30e1613dc0edc07313a907063e689ff035e27cc30286f923c620843eb8037132207042898b6113f2101c82341af83b607744fb8037035e26420efc3fb03e1077624c81db038200dc4c841db8f9a27fa0e0c9f70c4627a430b89fd0e12181437c82031a3a27cc58f89f90a2235a48d189d4835f080c06b81af0406070482180d70c0a35a43fb87cf094a101c0368d6910061ebc8b689f501f627c494f89d4835f1c2c30286f90a2227e484c90470986101c4fd84a517de1f3c29d8819035e27d20e0c0d70c0a1be439d81690f9e1ff42528d69080e144482389f8835f18142ff862b13f906962ff89f481f703ec4fe819f98220b6c15e89e913d600dc4c8820313aa1c2c34a89ed063a06744fc8511235e13ca0cec4c521be14aa07dc0371322080c4ea85cf182203ec4f585390a760db44fd8c910d8227e42618acb1cd6481c299852f0f4a27b437c81e92146402c15c89e881f71c2c01b89910406159c3fe881d02d21fdc83787fb0f2230444f5820f0d2a21d44ea870513fa1cb415e837913d227b418e80d509e6495407d89f913ee01b490a8617082221820cdc06d00cd061e2f38e44830b1634336416d8e1e352a0aec74101ed04c625484af03de0702090c02d223d023e1808c1a805716b42f490052196423464090c706520c6c85c800d177605741e5801903e21864945800b05da004431990f702da17fc09090bd0d860c4431d81dd00562f2c1fa808f1c3a374c0988e2882db159410a415da172003486383290b5a00dc5dd8b03059a153c133415b801e005c04541398dfe0cda05ec957112a0a7405e4125849e29da091c26b0a05047e1418dc0810b13742d58084821f1c2c0874115822a375431241159cc6384c0d78f90821f1c3c58040bf910619040c986c5017e0e7a06cc4351c4501461a4805100b1015e205805706560362086c79d06b10406161837904b903fe36482b881c719cc3db40df8496109206ec7c513cd)))) (q (q (q (ReplayFast.packedGroup 6 0x277c1b3809082e70e143094091946a083c4ef8037132e020c043806d0022080c0488a330b2a228c5168411245605cc50a900b140203b480a833f074e06643ac4091841e074c4ef90df057a45945008091253a28541208eea81230af4500809313be0de41bf8a1520820904124802280ab05840c0817d041e28841ad888f01221be402a904702f728d43868037132e08041ea87ad0fae101c2088a2d01ae12943028091a1be223c0b5407d946601f42038037132e058421c8a2d23b628940bd835b0f2e02444ef44398e221f02215c20101ae082482184a30dba1cec51a87cf239201f20afc20f02be1d6a212c2030b9e13ec451806d1da20a7427e4423a36e2b8a20fc15d1ad106ae27181ab10851076385832a8833200428785151751102e00884a683ab2dd45c241af82164192046c6cd0da2011403c823d00221de41bd40458c7a00442d486d5008a17e4188808d0926052410381ae811b1b548e54007806e05240e6925b004a1b9c003904a809300dc3974045808a03ac33580450da218f463a86d504160f6c1bc86930292485401581cc808b18f437c80110b521b3436886d50cd600642ff85f50a56051c2ba8311021619dc8638049011a011422286750072052410c408d9ad6153443590a30895011636a80190bfe004437c81470da21b3431e852b021616a42fa80490cee16d4022808c809313840e6925b0dce12d402481d4811b051c86386270daa0f7c7e48fcb06761c047d18fbd08fa3082025c04b081612dc0468a4906ba2912205ca431582012c1b184b715790fe6178831087db04fc17a43eb841e48521e0c5a90da217e4125859a86ef02bc049433386ee209a12ec25d05850b4e04380830e7a116a121c207006e4a44041808707960cca04bc5430322025a0dfc03d037e069a048c7ab103a457a014c67d0782173c10187090c1613ec22e88a310164034014881b104201bc3c888310fae0b4c350912b0ca61944048851f0bbe090c394921b0d750f1e03c86c1078d0f4e22b811484db10bc1a94265a47609b413282731e0909b61368e84858b0f4c0c385992509074e16281d281430b14050434d858a0d321f4c2c509350a0e162828287cb0b1424e43e1858a10aa04ec2c50139093e162824e81f70b1407d4231858a08c206fc2c501bd01461628050827f0b1409f40bf858a02fa032c2c500c90f461628882879f0b1430a4147858a051a1e5c2c508f104d6162813487930b143c543c7858a15aa1e2c2c50b2505ae162816a80ff0b1403f43c3858a1bba082c2c502090ede162867087670b1421143ab858a12ea002c2c50009000e162800284970b14125423d858a08f211dc2c5047508ce1628232842f0b1410b41f9858a07e20fbc2c503ed07ce16281f2829f0b140a743a7858a401a08cc2c5023101e61628078873b0b142f74397977e097a013cc79004e0f6a1cac037072319ac29285ea86f700dc16341d5858a081c0ea833286e7010c1c8433789260dca199c2070ab10ca619b802706650b9e0ad82e680570b140154327806e110c0f8408981122b0c59683b31411027e162809e863727940558a548473009c863419d833a4b0c75541ad843641fc3ba408f804e4102027c20b038900ae24e9034804f08e4027831b06523204015908d011e0ca418d804f0472432c640908d2172009c1768327035a360a193cdb51b4618e46da8dad15ae006a047cda51b72371c6d78d9f07161fd4842808e847308e419390cb10b908e68468239053700dc0f84239853600dc09e802b073a432c846831b06520bb400c90d507ea0e547058e191bfe0dec70b401b8472006a14dd08d00da10da09ec37f059904b60558e0e809f0e0c85c804f027a0c9c6408d89064e39c419390cb2172013c015831b1902002c42683971cc224fc0e682c5025a3944726829b24e904b66e78dcd071629fc5b6826f0b9e372c5b58375025a140c0fc4397864e0c6c64090cb2172013c015884d072e0e7601b837f23e90e5e86a803707ea37441cac37f14310dee2cf863906f50e4e3ac928b21450e46030844301150dee32e90fb10750d361a685e086ef34e43be41c1a11607041db41d382c207540e942ad855a156a143c011050d048e37e812280b70b1402d42638df2098a020c5dd0081018e03192a286e700dc64440e58c3a03921b8c2ed09d50da617686888397082c0e543618bc621fa12fc21d04bd0d6617686ea865f0f1c197435780221ad20e9c03703a50a462c7861e849b0b1426841478e2e0dc2098c5a90e69047601b899a819307fc2a080b11aae41e204fc09d052102061f4809308fe266a022c477013e11c2015c02b2171004e02283e3006e004c0ad8c810e5a4a9c1bf837902ee16f459982e70239004e01b804500261cb40408a951722468458582c70fc20d5c19f860b17150206022871918ea0f144b380c90b5a431c85c80cf06e60202064c04515ce00dc00982c7055e19b2022c037138e01145c582bd152a2c4430880c90152432c28c915923422cc439d40c9806e2b9c15e8b11152a01145c589c704061c7c064881f0262309c3c087431fe601b48d88379218e19b43e991a082632b9c13e827f0cda2da4585824c8193271c5738a2507ea383c8c383ad076a09f45b48b330cda435418d87dc808b0af47fd8ae7006e259c02281470cd9011630b83c50196) (ReplayFast.packedGroup 6 0x18c0888bbd01163e2c27081cd004203ac1c280da811721e47c3803100c63e2c042908d00860dcc0458f7d00be10c477980eb070a2a7a042cc810b22021464c8306810b00c408885b1177a138426a8e611e9e04dc1848eb280c700c42ff87b2806316ac0218011006e0fec2218f870062021403184db09c213540518f7d1f0a13c4053808d24e1029e0e680211c1e002404980af1331028e008846f0a0e11541188c5303ce07bc92d85e90196029a042c6170145018e0188627088610a47c58f7d10f23e342db859d0baa204440b806319020c5432c406389ae3e1431b8654806300dc22183fb18ea3e2c7be85b7017a035c065809300c606a4042908d00620422031c4db00c504267598f8b006e31d42148879035208bc358837d218a3bca06bc08d0aa600a451c81a8817b00dc1fd85ab160632043369271005602342c881a881470fec8aa92e310b6179c11a88670996196a035c37f010600441f882e10ada0fa2032c08302f2096c15a83e9041a0a0a00bc30b0d3234b2009c037043a1c6416382b70026017c03285f90c020e7400b80ce80cb004c63a82db2189004e1638719014601ac2bf85e50bf2085c03380650a06004c7f8800b089a1012051c017058d01ae05186030b5216ac2d68013017a3fc40358199035102f61638d5b01960abc3e4866d089235b2009c1f100d6004c5e58a951496268454e8a97015e45a2051c21d0c02033c38c82c7056e213c0a7800480c7138401040178b7e170c0fc840f04aa0aec63a801700c60f740fe822b1a4d018e1fd8556802f30442df85c300fa1c6408586c30b120954031835905760abc00b8a6d14862674539928f0cd9005e12a85c30b0e16fc03e871902161b0c03182bb0f920f5c128801680c707ac863401798ea095c15a82af04aa16fc2e1871902161b0c03e806b07b60a0c11c867309fa005c5e58a3906fe2cec1448ac3166a10944da40178ce60f3424984890cda005c0848a03034a2b0a00bcf251f823cf41c581c080270b1c0358719055e08e400b857f0bca179c2fc821700ca140c862800b0dce10145e580130f7618fc24080bc802f0adc15783d71976018c20187190022028c30080cf0b3601e41ce83ab023208a400a801721aa152c2aa81a0814708e415783d71976018c201806b0c06028c2d485ab04a60d3c2818229218a1b9c29c8bcb00261eec31f80bd84ea02f44d78aed15d2035c4194253856e01ac38c81f906f243141308bcb002a1b9c162801284a31714008882b019e180c01b82c703e247d415b84910e3208a403c424187c21b92106c083010e0fc20f9c21721ee02745dd82b30df6100a0f6c0ad06ed07ae58590b90652003c0f941d38a9e074c2a981ed006e0fd40f541ed8daa1ac40f68037035107b610681ed0bea17ec00886cf047a0c442ba86d508ca17fc369824103b60ce419884dd10aa1112120c63100323d8c12090c70bb5090633184ff015e044a119c0090582024a106c553003207aa0f6c5f50bf60044367823d062211942ff801903a63d8c1f984190aa614840f5d0cf1c09074e21481d3092207762d5924b00cd074e6ca8f6283331a1c1e281dc82e7080406b886522e9059e1038149242905966e188811f9d056617683ed0619049e925857d24b1041e36686d1029e0f02080c50b08de059a079c6d5035102461bf8c9880fb1b34368807880df1b5424b4055806e0abc12e404584163fb2014c0450451009e38b86c121c2011403c40238c321c5c0f681068013008c02a8233005200644cb820313be008c0048a2f041e1c7c15e80931402009c03e80d5048247cc3ca87930e861dbc3bf80f304f20a6415440278332277c04885cb0b92174c01482bd1402006402a899700460024517867b111a01bc1378027142a05648f983330f2a1e3c308860f0fca20bc27c917d05ee0942013c06d0e3e083c1bc838d004e1f22048c20f00521c7c0cc870b057a28044ef8009145e0154191807d83d6285202ac009145e14440cc4029801228bc0cc851103321a544ef85951466008c0048a2f0cf61a9441b87ff006e05cc4cb40238052008c50a402983320d9c4ef4023804628840cc89df06da282c0a6815e804712840cc40098046288403e81990012289401191451441008e1298009033205940938a24801302444ef80290e3e058486f8009041e01540e982bd209e41a404980271402040450a8241004617a404f4029806e265c0cc888d112228cc0b08009041e277c827906902fa28541ad837f141600a451684110419094e01b899684670cf45104199846606640754233a54e28d20ccc7b5146905ee3d381f882e71444420416582ca289451985cd1eca289401b899706f228540dc89de82cb277c1b68c111415049e10182bd13be094c500407d86b60f340488a2500fa28d41b2836b142a282c28a86910c4206348db407d8d0a30a403e4091944200dc4cb812700da02444ef8a1517fa1a449158407145a10ac5a3835b06de28cc6148a34824f28840938a3524da01f493e84d900a9049e51084a10e1a1a5401b899704020f543d687d7089a101c208817b145a2d845194091806e265c008806d010e277c1b1842b145a2c7c20886f902ca216a004c173146a020c04390df002205840489065107e1e940af8379024e002481682a7110e091c16f82328123344c50a8173146a)) (q (ReplayFast.packedGroup 6 0x10a40a48207242a425c28781d5077a14e4970414388520524103803707e613140b3815b025a050617580ee822f045c1e8412d9fda06fc880412986261ef410c4127910e007a080c20504062712074c453031603a48f585290dba1fb43ea849e81d31b643709025256900d638a803481cb185c20540dd83ce0d3202cc5e900b102c601b80b081a7110c093408b8032022a064c1a305f9030e08c83f6814317e405040bd8a720be2058c1e1049d026e1a586b2812317a41b0407b87ba056c01e9147034e1dac140406b9ad21d040a9405d843a1624130858f0c861b8a013c6c10c2e2cf402e84690e2e01e400880270cee0cb42e091d1095e3fec86381e90196407c26c819e80bb1c5c36b40278c2e009a022c39b136d00be11981ed016226a200fca5700ba011455b801f13ce00bc29c854101ba453c554915108a22abc03d80ab2256445c8ac402f808a2adc00f89e7006e269c017913280bb2a140228ab7003e279c52b805d01922aa202ec01f13ce2a1452b83ad03120174549806b00f700dc4d3405d8a9e007c4f38a8514ae0eb40228ab700f603743608b510122269c8c78a6100ba011455b801f13ce0a8452b409194ae2a1415d8fe314c101ee00f89e714ae0eb40c4804502da2adc43682a50ff204ac3a88d4701520082035c3cd008a05b400f89e7186644848bc80dd155203c455b92a5059601768ab8aae808b007c4f38a570bfe2aa42a088511526011455a805d076a0a24360854710d1017600c89a70bfe295c00f89e7019604b2022c019134e17fc5548a57003e279c2a08851152602ac0c58045081a03540354045803e279c2ff8aa914ae1504017c85115260ed46088288803f007c55b80910089007e00f862701d5007e01b805d1552295c03d8ab70416230c4d3848f040602bc00f8ab51fd241e439591190dc2182430387f70ff21ff43f487cb02d2121c24286b7087642842cf802f08b2075c069880d0972149a02ec05d00f62ada02ec0370aaa00a46ad87190c4e082c46282c700ba06440c9809b20a2029c300808d0dae03a406740a785660a4c35f807881370b1c2aa8029118a030c0de87c302120adc12b80790c02033a02ec8c50392050c05e40459ab600dc16689a701362ad452b8a930e26019c03680450bfe017455440458a760114554409b806e356c16182cd0c32009a00fc0f1118a150429d89e7156a15346b5913d1526114404d801f0512295c05783af02e646dc5578bb508d60b4c033409b8a9a0b34048c35b0bfe2aa403d8a93077a14e429d8ab5032a35ac0a4915b10a6026c431407b8032269c2ff8aa90406082c15e8a5714c202bc06a91a90e7605a483787fd091e2ad429d85670dba0aac13e827f239e2a12035c2bd14c1011652b88c502921ae4022831d042a2a141d283a91526195c144404580d6231410381490aa203c452b874b07ba01ec549871f236201140af82bd0512410418e8085150a0a341b886c714fa46ac530407b918a1ae40a4820702fe0d6c3a5806d00d61c4c10491b719e22abc5da80d10a8a1314298406b82921544012406389ba0bd202ac00903e1013e31885170479002600485f50c6616ac03d804f04be0392027c0090c6216ac31980110bea01ec217807f00aa4234027844d0056018c1c382bd02ee092405340638012013c226806300860154319807b211a19dc36b84dd0aa60ca4048806b0319039600486310b5618cc00885f500f610bc44d823d00fe423400c927b028e0f2442a91a10dae19cc53584dd078501ee00480110b5617d4318807f009e423400c86330de2033c36186bd0d9a0d6403d83cf0b8e49ec8d08a4d15522a8c5408a6b10f21444182922102822a2203dc6cd0d7a1b3c36086f1001217d402a908d009e004431986310b5601641cb844d046a1e1c015804302ee139c08080a7194e0ca203ac021039a19b4049405b8dce00ac28191a080ab013c846800900320044318846501ca135c27084dd00ce221c03d8af5155220241328b0500aa2eac0a4805b169e01d2072c0090022119484680190252193405380cb011a0c1a053c0e50daa029a094c04f00120ffc84685ab066e004423285f50c6618c43268111057a0abc1d182651d5238147a7829d149901de0e68076814f023405340e58cda0c54562404f83ba013c2d58405001616cc811924b001218cc07282bd025206bc09bc66d23422932094c5ab2046412400486310251039602785ab080a002c2d990232092492c004863101ca04a637881f9023f073405340e5858618cc00c823d0a060bbc19f81e9106a0ecc1cf818d2416147454a404f86b616ac202800f001a16cc824924b0012004431986310bd246445dd82bd0d86008c44d8133070e19dc09c85390832047c1084009806e16ac10d8603211a088416382cd095a004c07284b5001219b45264009858e0b3410d84ad002642348d085ab0c060b3438c82c7043612b400987f303d2088485381e12176039425a8c11052240dc0bb8043009e04a400484cf004104468ce91910b1a1b0c00e826c82130b3438c808d04520efc92d84d303e60ae2077c67702a20ca206dc6771485035e11b873a806b19a42844033806a00ec0198e1c806b00d475e40bd82de05d4201407b802201ec1208876814f008400440a388e20b64239408b8c32185c0774065868e0192042c0850062) (ReplayFast.packedGroup 6 0xea485740e1806e007c54e851501aa2a9c0248a73134a05b48fb87fd02d21fe43a8820313ca0384548820f01ce012c18d81bb083a107c8ac8ab303ae01b45568745036a079c2b840e7876a2952070c3b125b9035601b872f14e600dc23d8027003e2a7428a816d134a03544f280ad01c2151c559878914a903860658e2c81ab29cc01381490aa6431c0cb40b986b60dac1ae801f259629ea045c2e301160f42055c0d5083902861f29146813709cc00f407180221bca025c0eb00e22b241bf804b10262c02025c0eb0096026c0af8ad08137028457d851101d601c4564837f01e63d8a038c0eb009600dc4d880a115f601c4580810f0a22026c1bc8ad1015602e43ca40ab81422bec28889b1015620dc05cc7ff1ad102ae1ad8b53059e0bec351409b81422bec0388b010a220bb4075804b02be03847b1407181d6083c0258037002212dc1c286cb030205fc038809b010e0b1c260828b0c9101c60508afb15da143c073404b806e26c40508afb02920534564804b041e4a9c58090bb05b6144452a80e101722b4403881b903be2bb2038c09315e602ac2a080711c65039e7b180e714a9012e0a6814902562b24571819b012645e43d687550f722bfc0508afb0022012c2a08af30846143c2888aed09922c02025cae300960ef2050c0e90142135c26e84e104524262050c0f101d2024c07b80a115c60fac608908d06e62b2445984bd099e135414240a1812603dc01b89b103f61c4c1de835b030201b40508af311761ab2050c0e901ee153c20080a081ef03a400885410a7a2bcc57f840107f239aa074c0e901e3154c07b40e981f200dc4d880930202151c2a78aff15e602ac0c580e90d0a043c84092b502561ff40b486ad00da06041f5835b01e103a60498037136204042a780ab01962bcc2a38aff01f2080c0b0850b080e03a457b8b1f15da38ac28a83911601040607c81010c0202860b080a10a1600442fc92bf072a2bb458085151f91028600886e90df21a340504101812603e401b89b1019602ac71640f9802214e407b80930a8214f45798aff1cd60bc4662868d065903de0b080370292081c1bd817f01d60de4725810881e70d9c52a40f1877a2b8a039c1d30dad01c62a78af31a862b8c95382030a720bb4580810f0ace1fec3fe82db02d2295456880f70d6e19f403881d703b201ca077c56722fe4482073c36d06be2c0425b8ad0815707b40558af280e701cc03680f10a72153c2a980cb01de039c5148067070a03ca073c8310f2201b407c904f00ce2b441ad838501ce0d0c580810f05a21a8461281b681f30ed470740ef90621e440368b4514222b24033904f06b60e1458e83430512039c38586a1036e44841d68c2481cf09dc1378344808b0af42a780190aa600bc06580110e2e17ec2fa86cf0c62431c2178111070219b41cc80d6805f08cc0178044808307c439640278a72009c23d8006804f11ec05b85410a7200dc4c782030b06007c01389e50082277428a8d3d0ffa207407740418b0600dc43880410986020406580e6804f14e423d80b70a8200dc2c188710102032c01389dd0082130c073c0e71c55009e01b847b010214e405b8541131e160c00f870b040614541958569004e07643fd84b309861f8c8f789e0804f2c14013880881df27742fb862913c90106360853303d22c1490390f1006e202494082930196024c07780410cd903be27184e7108e06b204dc71d070a026a06bc11d01e2024c2a7808101ae1c4c3858a49254e007a06bc54f149a07fc29c85670ff21ff43e5816901f2456406a8a4f148203363e884ac817300dc0ba816f049901ae2c3831880530dd41c1837f06b600dc0968029066a0cf44d68acd03722b92014c12d06ea0e0c1bf835b0292081c01b80291fda14e403580b9133e26f44e285d307ce20dc3ff8294817301ac0a4820700523fb429c9101015200dc0c9812d06ea0e0c1bf835b01721c2c6b4841d083e1fec06880730fc620c41d38a77191e10d409240b9803e01cc080815d0ac501ae1ad812d00520524103895b1fd900a6014812d02c500a606b812d06ea0dfc1ad803700d600a453b8073137900a601b867d019a267c2e98c970e16336c64789b303a220dc41787ff0f1e15841a28539047e0524103803702121c5c31892e10052134c0e680b905dd033633e806d00e61c2c8fb91230ff610d43f18167024901ae06b812d06ea0dfc1ad80370e1601ac4cf89bf137a217c2e9867d192e323c66d89b3106e20bc41c81d10ffe1e8c3c7877117ea0d1414a8441087e050413d82d7047e091429c85a70076101c40789c10812270c0b080cd05de07a497040cd87de04b41768149040e068c04e85230e8e04bc6a4406b8e1601ac27b80ef03722c340668b5681df296c0668a8a81af04b41ba838306fe0d6c0a48037003e058c4e28b5916ce040403980d7028605a407787fd047e47dc2b18d3d0e0e14e45c492e1005218c42698191014f029c15c4143803e27145b380d70202410c0668b8281df00dc4e2873f02d21e443fe91f70db603bc1a040d7961e09640a980d504fe035a096c37507060dfc1ad8143025a053a0a0c2d502aa2fd2096c149040e01b401b8429025a054401b8207029210a4096815b098a05020a8c0370852143c28a81d516be2dc44e99095074a089c0eb81d9071e03be16780ee829f))) (q (q (ReplayFast.packedGroup 6 0xb348d083d9058e003431184ad01da008a006c003004a101c01b8021086e26840068a968043000c01b82c7059a08e400885ab0922124c33685e90566072c03f8107003e21e4133837f0169003e4cd8a4f001b1c3c3e0400b839a0a3a003c02113ad000e0018029226a002c2a980068017000c01b8055005218c400582c3053616ac31982390022032c2fa800d001e04ec2268397028e4afc8d082e50146007c05b878d0cfd003e2fa85ab00221b04649800e801b000c01485f50c62002c161829b0b5600440fc86cf001a1b5426e85750622003c1948855089900a6001829b064e16ac319803d006e05e404381710796015400582c302ee020c318823900220d6c04285590bea01fc15f802907d20ac415a866d050e024c18780c9073100a60bb8083010e07a41f886c900ae0ae433b8028800717fc0018037001608e4008835b0dea1ecc020838306ea18cc02186f101fa17d42fd8311008e0f7c0248bb507e610641d0822280931c04391404780c2037a021c6310c660dd401b800302ee056c11c807d03f204e2020c00b0586000c37a82390022010437885f50bf6003a020c6310c66000c0bc817102ee07cc03e81f900ed00f61fd829a805301941944023891a179c2318601020e0e5c1148267014d00761008711213900362fd85f502f5000e11c87170bfe007400680370016000c31883c30a560e0c06585f50bf60d6c0118059072e042c2e186cf0cda0f4a011c0370196008c010811f2342276c01383bc804700dc06586cf0496468404080d92072383a00ec5f50bf617fc11c800300160d6c00882c3001e1b0436786c300ae3e2427e82e8801f008c09983868007000c007801d001a08e4103800b06b600dc0468631007a4b84014853903f2071402d8494807b18c400582c30bea17ec008803d0906013c3d38386807b0ad409182ff14720e1a00ec00d212d003e0069097040e004400786b90805003e006916a8007003400582c30c6618c42fd85f5072e03fc007820700060ecc36787c6801f081c8b5904b250612bc06381f924b500360068437009a16ac323400d82ea00dc0a4816f049a002c2ff83f5029a0224707400b801a003c1bc871f0c620ab40a4820f006e05bc126837f0016400c02082bd070a06143398062801f00341bc871f0c620ab40b7817706fe002c8018041057a0e14107801109c2022c2d48043001e051c2fa8104801b010415e837f06f2083c006803d0b1a0074006837f0016400c01b808d0bfe032c3364043a00602342c685ff06a219b201ec037063e1b1c0ad916a803b00dc1c2837906fe0104031800d0016400c107801d07e600f40f782dc807b0e14020801d07e600dc1bc837f00c600340059003057a1c7c107809f008e0a8a00ec0370082002c1078161242a00441ee91b31f5a497c316400d86fe002c8018041057a1c7c1bc8385041e0044006803d10de05f48b59215002a007406e863101ca0564021403d841e0e141bc837f0082002c8018045001a00f415e871f006e0f740d391b3100e07a4318835702b200e2022c03700d2018c17a8421039e0fcc4598373242900361bf800b200601041bc8385041e00dc006806900c6101417a858105ce14b2006c049007a0dfc005900300820af438f8385041e00dc318804502fa45ac90a80dd02b200e4144802f1b820032024c03d06fe002c801804106f20e1410780370aca20d4825811705ea0114031403d86fe002c8018041057a0de41c2820f006e00f437a80cb0dce02c490a825b017e0bd401c8dc104d500f61bf800b2006010415e8379070a083c01b803d01420c8465e80c5203a4854072825b064a0bd4021c0391b82030201ec0370022143405d904b037e12d4276400b80820dfc1bc8385006e002c0478177007a010c022804900d30da4031c28906aa290a024c3850082002c0bb803d008a1c7c00886310b52051c2fa86d5020a0452022c08f057a0924336400f886e3704525400d933a02ac52c400b8bfe002c01b80ad0195002e11c814b057a0de4005825b001e003438f837f0c6246441a980e32342086433680da808304341fe83fb01660dfc02482bd0e3e0de41c2820f0022018c0bb81710602021422182430c62092402786f1065e010405a85f50fce01140cf92230252044a022c4db05ea0112031c3fd01660dfc02482bd0e3e0de41c2820f002218c4061829f089a01a42098411019e08f41e4863d0dae018c0224069889a0ff41ff8011017201a443784e10dca106c038406980d205bc270809d01c501a622683fd07fe0fec008921502fa01ac0348111078e1e6a05cc44d09ba07e42e081f4816700dc14d9271096a18c41fd81490486001c1f28095089a01a40fc409f83ee02cc04f40ad8aa6412c0a4925a81170af438f8379041e0c0406e904b038d0126846810c8083022c11d40258082216401240418aa6009495389e50a722a444288a54804b012406a802513ca05b453980b901ce02b41fd8037008102b601b89a504062a9c01380ad01dd02e606a8a91004a27941d880b9185a1eb43a18755006e035401289e5134a0044025831b037645645598aad08c200dc4d28aa7004e1fba012c1490aa6009206ac16d003e00dc4d28a9d0a2a47dc3fb879901aa2a9c2a7804914e603840a482071fda2a0c0748a9101724512074cd5b0a9a0de40258ab314f6) (ReplayFast.packedGroup 5 0x4234132801303060b0a009d21f006e057c16540019f4e000c7ac8013003a000c0008f1f0042426c00a402180061be42f68631013205141e280a500dd00567d3800f1d7a000c7ac827300023c7c44485e9006e087c01082c9232e46442f980790066005480787a71d4216a47cd83df002e3ea2010c0011e3e17a410f8021006a3ea2010c00301e900060008f72803b000c7ac800f1d7a026c7d3400180063d640078ebd052e0c0c0008fa91f4e1a2c13987df0459004e34e8fa28003003c75e829700023874009800f1d7a000c7ac83031f4e09cc11687670f421b541dc81b31f49004e000800f07120e2c79d824704fa1b5403a4001801e3af414b80031eb20c0c0548013001e3af46dc802d00063d647d38273045a1d8c39287690e661d8419d82131f46113c21b869d031e10b446c81210002079440280530039004e0078ebd00063d641818fa704e60a5c11687610ee6040c1388f9f062e422c79d8389048e39a40468093219e06c47d2400f8006076a002c08d000a032a006c149012d001e0338003800e01640018037058e0b341bc85f10025001e0018037000e0b34006803d070a06a2006c003006e003400382c7059a0f5c11c837f070a05dc1bc8045062a1aac7688f8b052e0a747928e2f056601ea003c5a90c9e00340018239006e0d6c16682c70d9a0f6400387011de6003c0158b03030e0f143f992230daa023433c86a703d2012c134862f0a6a1aba007c0030d9a00dc16685a9001a08e4008803d02b60dfc1c2837902ee43d42fc8219026a00e2003c03700060b341eb82c70b52003411c800f007a056c1bf837902ee1b5487a810904320284003400f8006009401b82c7001a01b411c802b16061fcc33680d1149a266c0138832801b000c11c80372342003400785a916060b1c0c386cd0fe61b5404681e90196020429a8137016e38b2007c003047246840068021006e0b341eb83d9004a0b1c1f1800f005229ac521899d015e008a014c03700060b341eb83d904720d6433980910d86099c7f3811b04c6459c0e18051069203ec33680d6804729ac4ce802722d23fac5368605095a03b419f813f0725008601b8003004a08e418a82c7001e29ac521899d004e02bc88591690ff229b43e580cc801f00dc001813c801b08e48d0803d001a003c24884930006009411c8037059a0b1c8e8802102ca147421980d9053a06cc05e8149012500864d08a4b152e19b48b481cb03c5003e0018025006e10dc4d082c723a22a5c305916907763fac054845102ad003601b800323420094203800d001e00f48d080210912000c01b9138804310dc525400d807a000c01b80110472)) (q (ReplayFast.packedGroup 4 0x3aa000c01100061194002800f0036003400c8011000617fc38b85f5011a1b34065863102620eac295810b04ca001c00a83f5000238147158e231c5e378439682f30d3a3132003c00f0006001436687170bfe18c41d5852b0216099400c808d01961b54003800d088a004c00480310016009c3a6400580061ac4443800d002e00142224017800e005c2ff86f4802f000c3588887001e006c0068019003a11140198aef139617fc5c980af1c0a38bc6f08273002d007600186b1110e00161f78005003d005e7028e231c5e378400b8e30803700341ef84290029003600185ff004218c400d8717028e003403390e100c2034c21385c103f206aa006c01b0c6200742ff8019000e003404a8c86803700742ff8019019618c401084290022000c2fd871708ca051c01184130a56033c31a811900e6001c0698c8106623cc4144802f0a3606742bb8d2b0076006c20a8e36804718c40a38717004217fc001806700c2034c21385c1049607e436081aa8043007400884170c6205aa00ec0030032019c8d9803f17be0dcc0308011259a0eda00ac0030bfe0772009c4e100061ac40934005800a0004001908d09c20892002c001211a004c00080070006099400a85af00be017415784db00ea00dc0024015861a1ac444383390511004e00380010006) (ReplayFast.packedGroup 0 0x80030e5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28401 : (runProg 6 (evenMask 217) (s28401,get4 s28401 0) p28401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z5093,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z1755 106),Z6050,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6968 u116 116),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u76 Z172 76),Z4140,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1027,(R Z5249 u84 84),Z1027,Z1027⟩,⟨Z1933,Z6230,Z1933,Z1933⟩,⟨(R u127 Z3045 127),Z7175,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4332,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1298,(R Z5415 u86 86),Z1298,Z1298⟩,⟨Z2230,(R Z6498 u94 94),Z2230,Z2230⟩,⟨(R u127 Z3261 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4676,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1433,Z5726,Z1433,Z1433⟩,⟨(R u113 Z2527 113),Z6722,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R Z7706 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5139,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,Z6086,Z1813,Z1813⟩,⟨(R u127 Z2850 127),Z7000,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4190 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5277 u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6302,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z3093,(R Z7224 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z4392,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5521,Z1322,Z1322⟩,⟨Z2304,Z6546,Z2304,Z2304⟩,⟨Z3317,(R Z7448 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z669,(R Z4774 u84 84),Z669,Z669⟩,⟨Z1499,Z5781,Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6790 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3602,(R Z7743 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R (R Z5193 u84 84) u86 86),Z922,Z922⟩,⟨(R Z1844 u40 40),Z6132,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2946 113),(R Z7048 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z288,(R Z4242 u84 84),Z288,Z288⟩,⟨(R u88 Z1228 88),(R Z5329 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2108 u42 42),(R Z6406 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7254 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z491,Z4476,Z491,Z491⟩,⟨Z1363,Z5553,Z1363,Z1363⟩,⟨(R u48 Z2363 48),(R (R Z6604 u40 40) u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R Z7618 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z708,Z4851,Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5960,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),(R Z5220 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z6188,Z1899,Z1899⟩,⟨(R u126 Z2992 126),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4284 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1267,(R Z5367 u86 86),Z1267,Z1267⟩,⟨(R u106 Z2182 106),(R Z6452 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3238 63),(R Z7291 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4542,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,Z5645,Z1398,Z1398⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6660,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3488,(R Z7662 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),(R Z5067 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5998,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z5105,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R Z6058 u94 94),Z1770,Z1770⟩,⟨(R u63 Z2811 63),(R Z6979 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z185 76),Z4148,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1064,(R Z5259 u84 84),Z1064,Z1064⟩,⟨(R u118 Z1956 118),Z6248,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z3056 127),Z7190,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4350,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1302,Z5422,Z1302,Z1302⟩,⟨(R Z2238 u108 108),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z7389 u108 108) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3561,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5154,Z882,Z882⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R Z7016 u40 40) u104 104),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z247,(R Z4200 u84 84),Z247,Z247⟩,⟨(R Z1150 u24 24),(R Z5283 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),Z6312,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3110,(R (R Z7231 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨Z455,Z4412,Z455,Z455⟩,⟨Z1329,Z5527,Z1329,Z1329⟩,⟨(R Z2319 u47 47),Z6556,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3325,(R Z7567 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z683,(R Z4785 u86 86),Z683,Z683⟩,⟨Z1505,Z5805,Z1505,Z1505⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6822 u40 40) u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3616,(R (R Z7753 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R (R Z5197 u84 84) u86 86),Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6144 u40 40) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7057 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4248 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5337 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2115 106),Z6414,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4494,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1370,Z5560,Z1370,Z1370⟩,⟨(R u106 Z2381 106),Z6626,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3417,(R Z7627 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u94 94),Z4862,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5970,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R (R Z6875 u108 108) u116 116),Z2656,Z2656⟩,⟨Z3671,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z974,(R Z5225 u84 84),Z974,Z974⟩,⟨Z1911,Z6196,Z1911,Z1911⟩,⟨(R u126 Z3002 126),(R (R Z7130 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4296 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1286,(R Z5374 u86 86),Z1286,Z1286⟩,⟨(R (R u106 Z2186 106) u108 108),Z6464,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3249 127),(R Z7332 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4556,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1405,Z5663,Z1405,Z1405⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6676 u108 108),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3495,(R Z7673 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R Z5073 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6917,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),Z5112,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1796,Z6068,Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z6986 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4155,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R Z5265 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1967 118),Z6264,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z3063 127),(R Z7197 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4364,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1306,Z5464,Z1306,Z1306⟩,⟨(R u48 Z2248 48),(R (R Z6522 u94 94) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3273 63),Z7424,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4752 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,Z5758,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R (R Z7723 u94 94) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,Z5160,Z888,Z888⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7021 u40 40) u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z267,(R Z4210 u84 84),Z267,Z267⟩,⟨(R u88 Z1158 88),(R Z5301 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R (R Z6322 u40 40) u104 104),Z2029,Z2029⟩,⟨(R (R Z3121 u108 108) u116 116),Z7237,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4424,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1336 u94 94),Z5540,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2343,Z6572,Z2343,Z2343⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨Z690,(R Z4796 u86 86),Z690,Z690⟩,⟨Z1512,Z5830,Z1512,Z1512⟩,⟨(R u113 Z2576 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3620,(R Z7767 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),Z88,Z88⟩,⟨Z943,(R (R Z5202 u84 84) u86 86),Z943,Z943⟩,⟨Z1871,(R Z6158 u116 116),Z1871,Z1871⟩,⟨Z2969,(R (R Z7100 u40 40) u104 104),Z2969,Z2969⟩⟩,⟨⟨Z300,(R Z4266 u86 86),Z300,Z300⟩,⟨Z1236,(R Z5349 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z6428,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u126 (R u118 Z3214 118) 126),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u106 Z504 106),Z4508,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1388,Z5579,Z1388,Z1388⟩,⟨(R u106 Z2392 106),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3452,(R (R Z7638 u94 94) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z727 15),Z4889,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,Z5982,Z1629,Z1629⟩,⟨Z2666,(R Z6890 u94 94),Z2666,Z2666⟩,⟨Z3682,(R (R Z7829 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z153,(R Z4122 u84 84),Z153,Z153⟩,⟨Z984,(R Z5230 u84 84),Z984,Z984⟩,⟨Z1918,(R (R Z6206 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u106 Z3007 106),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,(R Z4308 u86 86),Z353,Z353⟩,⟨Z1290,(R Z5385 u86 86),Z1290,Z1290⟩,⟨Z2191,(R Z6474 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3253 127),(R Z7343 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4580,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1420 u12 12),Z5696,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u49 Z2514 49),Z6700,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3515,(R Z7688 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z752 79),(R Z5077 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1733 u42 42),Z6026,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2744 113),(R Z6929 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,(R (R Z6076 u40 40) u104 104),Z1800,Z1800⟩,⟨(R u127 Z2841 127),(R Z6991 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z5271 u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z6276 u108 108),Z1977,Z1977⟩,⟨Z3086,(R Z7216 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4376,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,Z5511,Z1314,Z1314⟩,⟨Z2295,Z6536,Z2295,Z2295⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7439 u94 94) u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4762,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),Z5774,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2539 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,(R (R Z7731 u94 94) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z5178,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1833,Z6124,Z1833,Z1833⟩,⟨(R u49 Z2921 49),(R Z7035 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z277,(R Z4222 u84 84),Z277,Z277⟩,⟨Z1181,(R Z5317 u86 86),Z1181,Z1181⟩,⟨Z2102,Z6346,Z2102,Z2102⟩,⟨(R u63 Z3140 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4462,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1340 u94 94),Z5546,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2348,Z6588,Z2348,Z2348⟩,⟨Z3380,(R Z7587 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z694,Z4820,Z694,Z694⟩,⟨(R Z1525 u62 62),Z5886,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2598 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3639,(R (R Z7788 u108 108) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z963,(R Z5208 u84 84),Z963,Z963⟩,⟨Z1880,Z6176,Z1880,Z1880⟩,⟨(R (R Z2988 u42 42) u62 62),(R Z7107 u94 94),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4275 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1259,(R Z5354 u86 86),Z1259,Z1259⟩,⟨(R u106 Z2172 106),(R Z6438 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3232 63),(R (R Z7284 u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4522,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R (R Z7645 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z5061 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1650 88),Z5990,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2671,Z6901,Z2671,Z2671⟩,⟨Z3688,(R Z7837 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,Z4130,Z164,Z164⟩,⟨(R Z991 u24 24),(R Z5237 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1923,(R Z6214 u108 108),Z1923,Z1923⟩,⟨Z3018,(R Z7166 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4322,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1294,(R Z5395 u86 86),Z1294,Z1294⟩,⟨(R Z2212 u47 47),Z6490,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3257 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4616,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1426 76),Z5715,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3531,(R (R Z7694 u94 94) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z757 79),(R Z5082 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u42 42),Z6034,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6941 u108 108),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5102,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u106 Z1756 106),Z6052,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6972,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u76 Z176 76),Z4142,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1045,(R Z5255 u84 84),Z1045,Z1045⟩,⟨Z1942,Z6232,Z1942,Z1942⟩,⟨(R u127 Z3049 127),(R Z7177 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4334,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1299,Z5419,Z1299,Z1299⟩,⟨Z2235,(R Z6500 u94 94),Z2235,Z2235⟩,⟨(R u127 Z3262 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4686,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1436 76),Z5730,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2528 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,(R (R Z7707 u94 94) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5146,Z864,Z864⟩,⟨Z1814,Z6088,Z1814,Z1814⟩,⟨(R u127 Z2852 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4192 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R Z5279 u84 84),Z1129,Z1129⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6306 u94 94),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3094,Z7226,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),Z4400,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z5522,Z1323,Z1323⟩,⟨Z2313,Z6548,Z2313,Z2313⟩,⟨Z3318,(R (R Z7470 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z671,(R Z4775 u84 84),Z671,Z671⟩,⟨Z1501,Z5786,Z1501,Z1501⟩,⟨(R u49 Z2549 49),(R Z6807 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,(R (R Z5194 u84 84) u86 86),Z925,Z925⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨(R u113 Z2947 113),(R Z7050 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z291,(R Z4245 u84 84),Z291,Z291⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5330 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2110 106),(R Z6408 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7256,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4478,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1364,Z5554,Z1364,Z1364⟩,⟨(R (R Z2373 u42 42) u62 62),Z6608,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3397,(R Z7623 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z715,Z4853,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5962,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3658,(R (R Z7802 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R Z5222 u84 84),Z969,Z969⟩,⟨Z1901,(R Z6190 u94 94),Z1901,Z1901⟩,⟨(R u106 Z2994 106),(R (R Z7123 u94 94) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4290 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1282,(R Z5370 u86 86),Z1282,Z1282⟩,⟨(R (R u106 Z2183 106) u108 108),Z6454,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3241 63),(R Z7296 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4544,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,Z5653,Z1399,Z1399⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z6662 u116 116),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3489,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),(R Z5068 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6002 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6912 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z5106,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1783,(R Z6060 u94 94),Z1783,Z1783⟩,⟨(R u63 Z2814 63),(R Z6982 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4152,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1065,(R Z5260 u84 84),Z1065,Z1065⟩,⟨Z1957,(R Z6252 u94 94),Z1957,Z1957⟩,⟨(R u127 Z3057 127),(R Z7191 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4352,Z406,Z406⟩,⟨Z1303,Z5429,Z1303,Z1303⟩,⟨(R Z2240 u108 108),(R Z6512 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7391 u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4704,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,Z5753,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6749,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3564,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z885,Z5155,Z885,Z885⟩,⟨Z1820,Z6100,Z1820,Z1820⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z7017 u40 40) u104 104) u108 108),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z261,(R Z4202 u84 84),Z261,Z261⟩,⟨(R Z1153 u24 24),(R Z5286 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z6314,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7233 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨Z2327,(R Z6558 u116 116),Z2327,Z2327⟩,⟨Z3327,(R (R Z7571 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z684,(R Z4787 u86 86),Z684,Z684⟩,⟨Z1506,Z5809,Z1506,Z1506⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6824 u108 108),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3617,(R Z7754 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z939,(R (R Z5198 u84 84) u86 86),Z939,Z939⟩,⟨(R (R Z1868 u108 108) u116 116),Z6148,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2956 113),Z7064,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4254 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5338 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2116 106),Z6416,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),(R Z7267 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4502,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1371,Z5564,Z1371,Z1371⟩,⟨(R u126 Z2382 126),Z6628,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3418,Z7629,Z3418,Z3418⟩⟩,⟨⟨(R Z721 u94 94),Z4866,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5972,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,⟨Z3672,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z978,(R Z5226 u84 84),Z978,Z978⟩,⟨Z1912,Z6198,Z1912,Z1912⟩,⟨(R u126 (R u106 Z3003 106) 126),(R Z7132 u108 108),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4302 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5376 u86 86),Z1287,Z1287⟩,⟨(R u106 Z2187 106),(R (R Z6466 u40 40) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3250 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4566,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1407,Z5669,Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R (R Z6678 u108 108) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R Z7678 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R Z5074 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6012 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6921 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5113,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,Z6070,Z1797,Z1797⟩,⟨(R u127 Z2834 127),(R (R Z6987 u94 94) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z5266 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u118 Z1969 118),(R (R Z6266 u40 40) u104 104),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3068,Z7198,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),Z4370,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1307,Z5476,Z1307,Z1307⟩,⟨Z2250,(R Z6530 u94 94),Z2250,Z2250⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7427 u40 40) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4754,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5759,Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6759 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3577,(R (R (R Z7724 u94 94) u108 108) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z889,Z5162,Z889,Z889⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7027 u108 108),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z270,(R Z4212 u84 84),Z270,Z270⟩,⟨(R u88 Z1159 88),(R Z5304 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R (R Z6324 u40 40) u104 104),Z2083,Z2083⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R (R Z7241 u40 40) u94 94) u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4426,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1337 u94 94),Z5542,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,(R (R Z6576 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3357,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z691,Z4802,Z691,Z691⟩,⟨Z1514,Z5855,Z1514,Z1514⟩,⟨(R u113 Z2577 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3632,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3986 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R (R Z5203 u84 84) u86 86),Z960,Z960⟩,⟨Z1873,Z6166,Z1873,Z1873⟩,⟨Z2980,(R Z7102 u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z305 15),(R Z4270 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1238,(R Z5350 u86 86),Z1238,Z1238⟩,⟨(R u106 Z2169 106),(R Z6430 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R (R Z7277 u40 40) u104 104),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨Z1389,Z5584,Z1389,Z1389⟩,⟨(R u126 (R u106 Z2393 106) 126),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3455,(R Z7639 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z728 15),Z4892,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),Z5984,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2667,(R (R Z6894 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3683,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),Z160,Z160⟩,⟨Z985,(R Z5232 u84 84),Z985,Z985⟩,⟨Z1919,(R (R Z6208 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u126 (R u106 Z3008 106) 126),(R (R Z7157 u40 40) u104 104),(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R Z374 u24 24),Z4314,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1291,(R Z5387 u86 86),Z1291,Z1291⟩,⟨Z2193,(R Z6476 u108 108),Z2193,Z2193⟩,⟨(R u127 Z3254 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4582,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1421,Z5708,Z1421,Z1421⟩,⟨(R u49 Z2515 49),(R Z6706 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),(R Z5078 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1734 u42 42),Z6028,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2745 113),(R Z6935 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5129,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1801,Z6078,Z1801,Z1801⟩,⟨(R u127 Z2846 127),Z6992,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4178,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,(R Z5272 u84 84),Z1084,Z1084⟩,⟨Z1989,Z6280,Z1989,Z1989⟩,⟨Z3087,(R (R Z7220 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5512,Z1316,Z1316⟩,⟨Z2300,Z6540,Z2300,Z2300⟩,⟨(R u127 Z3295 127),(R Z7440 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4768 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),Z5776,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2540 113),(R Z6774 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R (R Z7734 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),Z5181,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1834,(R Z6126 u94 94),Z1834,Z1834⟩,⟨(R u49 Z2932 49),Z7040,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z282,(R Z4224 u84 84),Z282,Z282⟩,⟨(R u88 Z1216 88),(R Z5325 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2104 u42 42),Z6348,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3149 u62 62),(R Z7247 u94 94),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u76 Z486 76),Z4464,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1341,Z5548,Z1341,Z1341⟩,⟨(R u48 Z2350 48),(R Z6590 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R (R Z7590 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z695,Z4824,Z695,Z695⟩,⟨Z1553,(R Z5910 u94 94),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6843 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,(R Z7790 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z5211 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z6182,Z1885,Z1885⟩,⟨(R Z2989 u42 42),(R (R Z7111 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4276 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R Z5361 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z6446,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3233 63),(R Z7286 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4524,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,Z5608,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6650 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z7647 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5062 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1655 u94 94),Z5992,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2673,Z6905,Z2673,Z2673⟩,⟨Z3697,(R (R Z7843 u108 108) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4132,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z996 u24 24),(R Z5244 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1924,(R Z6216 u108 108),Z1924,Z1924⟩,⟨(R u63 Z3024 63),(R Z7167 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4324,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1295,(R Z5405 u86 86),Z1295,Z1295⟩,⟨(R Z2214 u47 47),Z6492,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3258 127),(R Z7352 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4628,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1427,Z5719,Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z6719,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7697 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R Z5083 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1749 106),Z6036,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6942,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5103,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1761,Z6054,Z1761,Z1761⟩,⟨Z2806,(R (R Z6975 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z178 76),Z4144,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1048,(R Z5256 u84 84),Z1048,Z1048⟩,⟨(R (R Z1948 u40 40) u54 54),Z6236,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3050 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4336,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1300,Z5420,Z1300,Z1300⟩,⟨(R Z2236 u108 108),(R Z6504 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3263 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4688,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5741,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2529 113),(R Z6728 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3557,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,Z5148,Z875,Z875⟩,⟨Z1815,(R Z6090 u116 116),Z1815,Z1815⟩,⟨Z2855,(R Z7006 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4194 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R Z5280 u84 84),Z1141,Z1141⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6308 u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3096,(R Z7227 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),Z4404,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1324,Z5523,Z1324,Z1324⟩,⟨(R Z2317 u47 47),(R Z6552 u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3320,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z677,(R Z4781 u84 84),Z677,Z677⟩,⟨Z1502,Z5791,Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,(R (R Z7750 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R Z5195 u84 84) u86 86),Z926,Z926⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6140,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2952 113),Z7052,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4246 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5331 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2112 106),Z6410,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3163 127),(R (R Z7258 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4482,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1366,Z5556,Z1366,Z1366⟩,⟨(R u106 Z2379 106),(R Z6612 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3399,(R (R Z7624 u108 108) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z718 u94 94),Z4857,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5964,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,(R (R Z7809 u108 108) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,(R Z5223 u84 84),Z972,Z972⟩,⟨Z1905,(R Z6192 u94 94),Z1905,Z1905⟩,⟨(R u126 (R u106 Z2997 106) 126),(R (R Z7125 u94 94) u116 116),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4292 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1283,(R Z5371 u86 86),Z1283,Z1283⟩,⟨(R (R u106 Z2184 106) u108 108),Z6456,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7304 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4548,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,Z5654,Z1401,Z1401⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6670,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3491,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),(R Z5070 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6004 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6913,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5109,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1788,Z6062,Z1788,Z1788⟩,⟨(R u63 Z2815 63),(R Z6983 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z4153,Z194,Z194⟩,⟨(R Z1070 u86 86),(R Z5262 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1958 118),Z6256,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3061 127),Z7192,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4358,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨Z2241,(R (R Z6516 u94 94) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3271 63),(R Z7412 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4724,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1465,Z5755,Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6752,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3566,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z886,Z5157,Z886,Z886⟩,⟨Z1821,Z6102,Z1821,Z1821⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7018 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z262,(R Z4204 u84 84),Z262,Z262⟩,⟨(R Z1154 u24 24),(R Z5289 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z6316,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3119 u116 116),Z7234,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z465,Z4416,Z465,Z465⟩,⟨Z1334,Z5532,Z1334,Z1334⟩,⟨Z2339,Z6566,Z2339,Z2339⟩,⟨Z3335,Z7574,Z3335,Z3335⟩⟩,⟨⟨Z688,(R Z4788 u86 86),Z688,Z688⟩,⟨Z1508,Z5814,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6829 u94 94),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3618,(R (R Z7760 u108 108) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R (R Z5199 u84 84) u86 86),Z940,Z940⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6152 u108 108),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2958 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4258 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5341 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨(R u126 (R u118 Z3208 118) 126),(R (R (R Z7273 u40 40) u104 104) u108 108),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4504,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1375,Z5572,Z1375,Z1375⟩,⟨(R u126 Z2384 126),(R (R Z6630 u40 40) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7633 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z722 u94 94),Z4870,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨Z2664,Z6886,Z2664,Z2664⟩,⟨Z3675,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨Z979,(R Z5227 u84 84),Z979,Z979⟩,⟨Z1913,Z6200,Z1913,Z1913⟩,⟨(R u126 Z3004 126),(R Z7140 u108 108),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4304 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1288,(R Z5379 u86 86),Z1288,Z1288⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6468 u40 40) u104 104),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3251 127),(R Z7338 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4568,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1409,Z5670,Z1409,Z1409⟩,⟨(R u49 Z2510 49),(R Z6686 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R (R Z7679 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R Z5075 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5118,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1798,Z6072,Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R Z6988 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R Z5268 u84 84),Z1075,Z1075⟩,⟨(R u118 Z1970 118),(R (R Z6268 u40 40) u104 104),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3071,(R Z7199 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4372,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,Z5509,Z1308,Z1308⟩,⟨(R u48 Z2259 48),(R Z6532 u94 94),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7431 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4758,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z5762,Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z6764,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R (R Z7726 u94 94) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z5163,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨Z2912,(R (R Z7028 u108 108) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z272,(R Z4216 u84 84),Z272,Z272⟩,⟨(R u88 Z1161 88),(R Z5305 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,Z6328,Z2095,Z2095⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7243 u94 94) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4432,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1338,Z5543,Z1338,Z1338⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨Z3359,(R (R Z7583 u94 94) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z692,Z4816,Z692,Z692⟩,⟨Z1517,Z5860,Z1517,Z1517⟩,⟨Z2594,(R Z6838 u94 94),Z2594,Z2594⟩,⟨Z3633,(R (R Z7778 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R (R Z5205 u84 84) u86 86),Z961,Z961⟩,⟨Z1874,Z6168,Z1874,Z1874⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z7104 u116 116),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4272 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R Z5352 u86 86),Z1247,Z1247⟩,⟨(R u106 Z2170 106),(R Z6432 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z7278 u108 108),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4518,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1390,Z5598,Z1390,Z1390⟩,⟨(R u126 Z2394 126),(R (R Z6640 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R (R Z7640 u94 94) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5057 u84 84) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1631 u24 24),(R Z5986 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2668,(R Z6896 u108 108),Z2668,Z2668⟩,⟨Z3684,(R (R Z7834 u108 108) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4126 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z986,(R Z5233 u84 84),Z986,Z986⟩,⟨Z1920,Z6210,Z1920,Z1920⟩,⟨(R u126 Z3009 126),(R Z7163 u108 108),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R Z375 u40 40),Z4316,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1292,(R Z5388 u86 86),Z1292,Z1292⟩,⟨Z2197,Z6480,Z2197,Z2197⟩,⟨(R u127 Z3255 127),(R (R Z7348 u94 94) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4584,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1423 76),Z5711,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2516 49),Z6714,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3521,(R Z7691 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),(R Z5079 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6936,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5136,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4180,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R Z5274 u84 84),Z1093,Z1093⟩,⟨Z1990,Z6292,Z1990,Z1990⟩,⟨Z3091,(R Z7222 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4384,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,Z5518,Z1317,Z1317⟩,⟨Z2301,(R (R Z6542 u40 40) u104 104),Z2301,Z2301⟩,⟨(R u127 Z3297 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4770 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),Z5777,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6782 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3596,(R Z7736 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u86 86),Z5185,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1838,(R Z6128 u94 94),Z1838,Z1838⟩,⟨(R u113 Z2940 113),(R Z7042 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,(R Z4232 u84 84),Z284,Z284⟩,⟨(R u88 Z1217 88),(R Z5327 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2105 u42 42),Z6402,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7250 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4470,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1343,Z5549,Z1343,Z1343⟩,⟨(R u48 Z2352 48),Z6598,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z702,Z4827,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5914,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R Z5212 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,⟨(R (R Z2990 u42 42) u62 62),Z7114,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4278 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1261,(R Z5363 u86 86),Z1261,Z1261⟩,⟨(R u106 Z2180 106),Z6448,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3234 63),(R Z7287 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4534,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,Z5615,Z1395,Z1395⟩,⟨(R u48 Z2466 48),(R (R Z6652 u40 40) u104 104),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3465,(R (R Z7653 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R Z5063 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨Z2700,(R Z6906 u94 94),Z2700,Z2700⟩,⟨Z3701,(R (R Z7847 u108 108) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4134,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1023,(R Z5245 u84 84),Z1023,Z1023⟩,⟨Z1929,Z6220,Z1929,Z1929⟩,⟨(R u63 Z3025 63),Z7169,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4326,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1296,(R Z5406 u86 86),Z1296,Z1296⟩,⟨(R Z2215 u47 47),(R Z6494 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3259 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4632,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5720,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),(R Z6720 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3539,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),(R Z5085 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z1752 106),Z6040,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u118 Z2791 118),(R Z6943 u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5104,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R u63 Z2808 63),(R Z6977 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z182 76),Z4146,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1063,(R Z5258 u84 84),Z1063,Z1063⟩,⟨(R (R Z1950 u40 40) u54 54),Z6244,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u127 Z3051 127),(R Z7183 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4348,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1301,Z5421,Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3264,(R Z7383 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4698,Z618,Z618⟩,⟨(R Z1442 u84 84),Z5745,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2530 113),(R Z6737 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z881,Z5151,Z881,Z881⟩,⟨Z1817,(R Z6092 u116 116),Z1817,Z1817⟩,⟨Z2859,(R (R Z7009 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4198 u84 84),Z244,Z244⟩,⟨Z1142,(R Z5282 u84 84),Z1142,Z1142⟩,⟨Z2016,Z6310,Z2016,Z2016⟩,⟨Z3101,Z7228,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4410,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z5524,Z1328,Z1328⟩,⟨(R Z2318 u47 47),Z6554,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3324,(R Z7482 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z678,(R Z4782 u84 84),Z678,Z678⟩,⟨Z1503,Z5802,Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R Z6818 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z5196 u84 84) u86 86),Z934,Z934⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6142 u40 40) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2953 113),Z7055,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,(R Z4247 u84 84),Z295,Z295⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5334 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),Z6412,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3164 127),(R Z7260 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4484,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1369,Z5557,Z1369,Z1369⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6616,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3412,(R Z7626 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z719,Z4859,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5968,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z6868 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3665,(R Z7811 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z973,(R Z5224 u84 84),Z973,Z973⟩,⟨Z1906,Z6194,Z1906,Z1906⟩,⟨(R u126 Z2998 126),(R Z7127 u94 94),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4294 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1285,(R Z5373 u86 86),Z1285,Z1285⟩,⟨(R (R u106 Z2185 106) u108 108),Z6460,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3248 127),(R Z7321 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4554,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,Z5661,Z1403,Z1403⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6672,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3493,(R (R Z7672 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z5071 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6006,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6914 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5110,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1789,Z6064,Z1789,Z1789⟩,⟨(R u63 Z2821 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4154,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R Z5263 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u118 Z1960 118),Z6260,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3062 127),(R (R Z7195 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4362,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,Z5462,Z1305,Z1305⟩,⟨(R u48 Z2247 48),(R Z6520 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7423 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4751 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z5756,Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6753 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,(R (R Z7718 u94 94) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,Z5159,Z887,Z887⟩,⟨Z1822,Z6104,Z1822,Z1822⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z263,(R Z4206 u84 84),Z263,Z263⟩,⟨(R u88 Z1156 88),(R Z5290 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z6320,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3120 u108 108),(R Z7235 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z480 u12 12),Z4422,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1335 u94 94),Z5533,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨Z3351,(R Z7575 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z4789 u86 86),Z689,Z689⟩,⟨Z1511,Z5826,Z1511,Z1511⟩,⟨(R u113 Z2575 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,(R Z7762 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R Z5200 u84 84) u86 86),Z941,Z941⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6156,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2965,(R Z7096 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u86 86),(R Z4262 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1235,(R Z5342 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2167 106),(R (R Z6424 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R (R Z7274 u40 40) u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u106 Z503 106),Z4506,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1376,Z5575,Z1376,Z1376⟩,⟨(R u126 (R u106 Z2391 106) 126),(R (R Z6632 u40 40) u104 104),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3451,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z723 u94 94),Z4877,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1628 u24 24),Z5980,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,⟨Z3680,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z147,Z4044,Z147,Z147⟩,⟨Z980,(R Z5229 u84 84),Z980,Z980⟩,⟨Z1917,Z6204,Z1917,Z1917⟩,⟨(R u106 Z3005 106),(R (R Z7154 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z349,(R Z4306 u86 86),Z349,Z349⟩,⟨Z1289,(R Z5380 u86 86),Z1289,Z1289⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,⟨(R u127 Z3252 127),Z7339,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4572,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z6688 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3512,(R Z7682 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z751 79),(R Z5076 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z6018 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6928,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5127,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,(R (R Z6074 u40 40) u104 104),Z1799,Z1799⟩,⟨(R u127 Z2840 127),(R (R Z6989 u94 94) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4168,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1081,(R Z5269 u84 84),Z1081,Z1081⟩,⟨(R Z1972 u104 104),Z6272,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3085,Z7215,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5510,Z1311,Z1311⟩,⟨(R (R Z2266 u12 12) u42 42),Z6534,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4759,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,Z5766,Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6768 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3582,(R (R Z7727 u94 94) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z5170,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨(R u49 Z2920 49),(R Z7030 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,(R Z4218 u84 84),Z275,Z275⟩,⟨(R u88 Z1162 88),(R Z5310 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R Z6332 u108 108),Z2096,Z2096⟩,⟨Z3124,(R Z7244 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),Z4448,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1339 u94 94),Z5545,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,(R Z6584 u108 108),Z2347,Z2347⟩,⟨Z3375,(R (R Z7585 u94 94) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z693,Z4817,Z693,Z693⟩,⟨(R Z1522 u62 62),Z5866,(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2597 49),Z6839,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3637,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,(R (R Z5206 u84 84) u86 86),Z962,Z962⟩,⟨Z1879,Z6172,Z1879,Z1879⟩,⟨(R Z2987 u62 62),Z7106,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4274 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,(R Z5353 u86 86),Z1248,Z1248⟩,⟨(R u106 Z2171 106),Z6436,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 (R Z3226 u94 94) 126),(R Z7283 u108 108),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z530 15),Z4520,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1392,Z5600,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R Z7642 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z5059 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1649 88),(R Z5988 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2670,(R Z6898 u116 116),Z2670,Z2670⟩,⟨Z3686,(R Z7836 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4128 u86 86),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z990,(R Z5236 u84 84),Z990,Z990⟩,⟨Z1922,Z6212,Z1922,Z1922⟩,⟨(R u126 (R u106 Z3010 106) 126),(R (R Z7164 u108 108) u116 116),(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4318,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1293,(R Z5394 u86 86),Z1293,Z1293⟩,⟨Z2198,(R Z6482 u116 116),Z2198,Z2198⟩,⟨(R u127 Z3256 127),(R Z7349 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4600,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1424,Z5712,Z1424,Z1424⟩,⟨(R u49 Z2517 49),Z6715,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3528,(R (R Z7692 u94 94) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z755 79),(R Z5080 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u42 42),Z6032,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u118 Z2782 118),(R (R Z6939 u40 40) u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5138,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R Z6084 u108 108),Z1812,Z1812⟩,⟨(R u127 Z2849 127),(R Z6998 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5275 u84 84),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6298,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z3092,Z7223,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4388,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,Z5519,Z1318,Z1318⟩,⟨Z2303,(R (R Z6544 u40 40) u104 104),Z2303,Z2303⟩,⟨(R u127 Z3299 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4773 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),Z5780,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3598,(R (R Z7741 u40 40) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3871,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5190,Z917,Z917⟩,⟨(R Z1843 u40 40),Z6130,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7046 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z286,(R Z4234 u84 84),Z286,Z286⟩,⟨(R u88 Z1218 88),(R Z5328 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2107 u42 42),Z6404,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7252 u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4472,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1355,Z5551,Z1355,Z1355⟩,⟨Z2357,Z6600,Z2357,Z2357⟩,⟨Z3394,(R (R Z7617 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z706,Z4838,Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5956,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6851 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,(R (R Z7799 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R Z5213 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1896,Z6186,Z1896,Z1896⟩,⟨(R (R Z2991 u42 42) u62 62),(R Z7115 u116 116),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4282 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,(R Z5364 u86 86),Z1262,Z1262⟩,⟨(R u106 Z2181 106),(R Z6450 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3237 63),Z7289,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4536,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1396,Z5641,Z1396,Z1396⟩,⟨(R u48 Z2467 48),(R Z6656 u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3467,(R (R Z7660 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z5064 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),Z6907,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3703⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4136,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1025,(R Z5248 u84 84),Z1025,Z1025⟩,⟨Z1931,(R Z6222 u116 116),Z1931,Z1931⟩,⟨(R u63 Z3037 63),Z7173,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4328,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1297,(R Z5409 u86 86),Z1297,Z1297⟩,⟨Z2229,(R Z6496 u94 94),Z2229,Z2229⟩,⟨(R u127 Z3260 127),(R Z7357 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4640,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1432 76),Z5723,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2526 113),Z6721,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3540,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5086 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u106 Z1753 106),Z6042,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6960 u94 94),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28401 ok28401)
