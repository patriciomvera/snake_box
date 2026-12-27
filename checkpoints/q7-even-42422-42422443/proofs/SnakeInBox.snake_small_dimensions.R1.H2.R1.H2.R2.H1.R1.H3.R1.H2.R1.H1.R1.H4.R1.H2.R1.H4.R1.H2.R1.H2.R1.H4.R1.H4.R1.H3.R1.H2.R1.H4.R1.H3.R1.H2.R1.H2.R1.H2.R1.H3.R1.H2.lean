import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s15229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134992876326748188) (lf 57349) (lf 57349)) (node (lf 1107986125593821334) (lf 8117450179329202356244) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040927463) (lf 3227987)) (node (node (lf 15944059559947) (lf 1117010363385823304) (lf 15944059559947) (lf 15944059559947)) (lf 1459221259681833026) (lf 7718199347) (lf 89620666875928)) (node (node (lf 84628054252200188107210760) (lf 1062942977796333610) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12470404365078690807826) (lf 16846315739) (lf 1008926174237950042)) (node (node (lf 319497) (lf 8707628889501600137224) (lf 319497) (lf 319497)) (lf 16980353243) (lf 3440913) (lf 85764994203672))) (node (node (node (lf 1597587) (lf 138546787188782) (lf 1597587) (lf 1597587)) (node (lf 94905178124558541550600218) (lf 7305793449980110340134) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136355080093924) (lf 3490145)) (node (node (lf 13892706443) (lf 9298167937122211463254) (lf 13892706443) (lf 13892706443)) (lf 963883583311200390) (lf 16443662517) (lf 89620667023388)) (node (node (lf 33537050976269) (lf 1062958370959122502) (lf 33537050976269) (lf 33537050976269)) (lf 16443285653) (lf 141304224719085) (lf 4832034832)) (node (node (lf 1400973) (lf 8560117987306438590472) (lf 1400973) (lf 1400973)) (lf 1827035) (lf 3178789) (lf 117659824472088))) (node (node (node (lf 1105927) (lf 12080513096) (lf 1105927) (lf 1105927)) (node (lf 12685107381) (lf 8117450199120411656248) (lf 12685107381) (lf 12685107381)) (lf 68727060930661) (lf 3277173)) (node (node (lf 14161191059) (lf 74773166751752) (lf 14161191059) (lf 14161191059)) (lf 12175328519691862294538) (lf 16712130775) (lf 10939662382)) (node (node (lf 188431) (lf 5460866824533992112136) (lf 188431) (lf 188431)) (lf 66526963769431) (lf 2105595) (lf 102258474074128)) (node (node (lf 1378164162030886930) (lf 9002893888271801679880) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1925349) (lf 3162419) (lf 1117010363385823256))) (node (node (node (lf 40133852274697) (lf 1008906378532159542) (lf 40133852274697) (lf 40133852274697)) (node (lf 516151) (lf 8560235109484052758588) (lf 516151) (lf 516151)) (lf 16040943823) (lf 3473791)) (node (node (lf 1677910023) (lf 1044912086343999500) (lf 1677910023) (lf 1677910023)) (lf 1941725) (lf 141303956283577) (lf 1116992774085738550)) (node (node (lf 6509830169) (lf 8559955857719852957704) (lf 6509830169) (lf 6509830169)) (lf 8191345281055680184474) (lf 2105597) (lf 138550545711120)) (node (node (lf 1098981675520925874) (lf 8117414146134136815628) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 860261) (lf 3260741) (lf 1008905283047260188)))) (node (node (node (node (lf 155659) (lf 123157382692910) (lf 155659) (lf 155659)) (node (lf 66524279136281) (lf 9002812839971183280166) (lf 66524279136281) (lf 66524279136281)) (lf 16040911047) (lf 3277145)) (node (node (lf 1206980094170578948) (lf 1135026961187029064) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1876165) (lf 16443662515) (lf 100066497314840)) (node (node (lf 6107144219) (lf 909830485197799484) (lf 6107144219) (lf 6107144219)) (lf 14430134419) (lf 16846119099) (lf 123156241973344)) (node (node (lf 466953) (lf 7231925392399170682888) (lf 466953) (lf 466953)) (lf 15101304989) (lf 3293461) (lf 981870486713761816))) (node (node (node (lf 4630585349) (lf 136347495825454) (lf 4630585349) (lf 4630585349)) (node (lf 138001260109979) (lf 9002893904764476096550) (lf 138001260109979) (lf 138001260109979)) (lf 16644907238) (lf 3342691)) (node (node (lf 1224988445433233416) (lf 1135026961187209306) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 57729259987013) (lf 16712114357) (lf 1008895937198424092)) (node (node (lf 85837127663781805736280084) (lf 990902975072010314) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 134154513055892) (lf 9445872513900345000124) (lf 7516389392)) (node (node (lf 1548429) (lf 7305757404690416893960) (lf 1548429) (lf 1548429)) (lf 53332555800609) (lf 3326245) (lf 138550545711128))) (node (node (node (lf 9597689991) (lf 1008923976355545174) (lf 9597689991) (lf 9597689991)) (node (lf 12685107381) (lf 945857082723811384) (lf 12685107381) (lf 12685107381)) (lf 16980484331) (lf 3408249)) (node (node (lf 15944596496403) (lf 666609717040283660) (lf 15944596496403) (lf 15944596496403)) (lf 14698504331) (lf 16577781975) (lf 13087703112)) (node (node (lf 1319063) (lf 7231754255613330292744) (lf 1319063) (lf 1319063)) (lf 66526426882073) (lf 2056431) (lf 123151745138704)) (node (node (lf 8929061901273753084066) (lf 9002920909869565952008) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1925351) (lf 3424567) (lf 123152819290136))) (node (node (node (lf 9195012228) (lf 9150593966940080570422) (lf 9195012228) (lf 9195012228)) (node (lf 1515681) (lf 9003056046445689634876) (lf 1515681) (lf 1515681)) (lf 70926084186217) (lf 10938941456)) (node (node (lf 5838921751) (lf 882786897200971796) (lf 5838921751) (lf 5838921751)) (lf 1695823) (lf 9445854497302812360888) (lf 102265521045562)) (node (node (lf 1843361) (lf 6936723444023752441864) (lf 1843361) (lf 1843361)) (lf 68725987057755) (lf 3162371) (lf 7516782608)) (node (node (lf 65424633258007) (lf 8560172032700990390284) (lf 65424633258007) (lf 65424633258007)) (lf 7852564549) (lf 3211591) (lf 927827290380369948)))) (node (node (node (node (lf 1335429) (lf 837769590141796398) (lf 1335429) (lf 1335429)) (node (lf 16711622837) (lf 8560118003799113007142) (lf 16711622837) (lf 16711622837)) (lf 15503777959) (lf 3244381)) (node (node (lf 1286285) (lf 136347495825480) (lf 1286285) (lf 1286285)) (lf 98530627489893313900199942) (lf 16846315699) (lf 117660831105048)) (node (node (lf 14698127515) (lf 909834883244310596) (lf 14698127515) (lf 14698127515)) (lf 14832787653) (lf 68727329366077) (lf 1135030264486920288)) (node (node (lf 1400875) (lf 9002812823478508863496) (lf 1400875) (lf 1400875)) (lf 1810589) (lf 3391773) (lf 4832215064))) (node (node (node (lf 172037) (lf 981884786405228598) (lf 172037) (lf 172037)) (node (lf 1126003273486450842) (lf 9003056034351061729318) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7181262891) (lf 3309933)) (node (node (lf 1204243) (lf 1135043453861691504) (lf 1204243) (lf 1204243)) (lf 57729259986953) (lf 8121147479) (lf 1135014318951071772)) (node (node (lf 103914654638229) (lf 1062964968028889170) (lf 103914654638229) (lf 103914654638229)) (lf 48934106587159) (lf 1056891) (lf 98966515712016)) (node (node (lf 11142112669538808283150) (lf 8560136001704948105224) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12987084341976450662432) (lf 3244331) (lf 1135007169977434136))) (node (node (node (lf 11208351879) (lf 119858847940698) (lf 11208351879) (lf 11208351879)) (node (lf 12685058205) (lf 1098979471933505592) (lf 12685058205) (lf 12685058205)) (lf 16980484325) (lf 3187075)) (node (node (lf 10537312403) (lf 828739303625916428) (lf 10537312403) (lf 10537312403)) (lf 1810635) (lf 66528306077785) (lf 123157383241824)) (node (node (lf 1826971) (lf 8117197971152999383048) (lf 1826971) (lf 1826971)) (lf 66526426767385) (lf 8658067577) (lf 100067638165520)) (node (node (lf 101716973740181) (lf 8707908112678497615880) (lf 101716973740181) (lf 101716973740181)) (lf 1925315) (lf 3522875) (lf 138546787516440))) (node (node (node (lf 2885787659) (lf 102262098165818) (lf 2885787659) (lf 2885787659)) (node (lf 581699) (lf 945863679793578052) (lf 581699) (lf 581699)) (lf 1657395039200706664) (lf 12080144400)) (node (node (lf 14429642887) (lf 990873288258060308) (lf 14429642887) (lf 14429642887)) (lf 13893198023) (lf 1153058410180968632) (lf 123158389325896)) (node (node (lf 19596607492) (lf 8560036922513145774088) (lf 19596607492) (lf 19596607492)) (lf 1567320846489067610) (lf 3285391) (lf 119854284357648)) (node (node (lf 101717107957911) (lf 6936723450620822208532) (lf 101717107957911) (lf 101717107957911)) (lf 16443580645) (lf 3195211) (lf 85769423749148)))) (node (node (node (node (lf 1335431) (lf 1135007169977434158) (lf 1335431) (lf 1335431)) (node (lf 33539064422427) (lf 7453331373773036159014) (lf 33539064422427) (lf 33539064422427)) (lf 66528037642313) (lf 3375457)) (node (node (lf 5301739535) (lf 8265105228598277226574) (lf 5301739535) (lf 5301739535)) (lf 127008023109831) (lf 1675407239156768882) (lf 10939662360)) (node (node (lf 8043618171440365453450) (lf 1044942872669577284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16443400341) (lf 114852675792889672658419772) (lf 3087204368)) (node (node (lf 1342130966965346314) (lf 7453313342881852227592) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 778331) (lf 3440927) (lf 136347495284760))) (node (node (node (lf 10000343173) (lf 102266661568570) (lf 10000343173) (lf 10000343173)) (node (lf 68723570860061) (lf 9003056040948131495986) (lf 68723570860061) (lf 68723570860061)) (lf 16846250155) (lf 3457393)) (node (node (lf 5570453523) (lf 828737104602660872) (lf 5570453523) (lf 5570453523)) (lf 57730333745161) (lf 7986798647) (lf 102265520603182)) (node (node (lf 8117414157133615890572) (lf 1062970465587028060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1108007568553951382) (lf 974959) (lf 1116978477548142608)) (node (node (lf 1466419) (lf 882780299661443080) (lf 1466419) (lf 1466419)) (lf 942181) (lf 3440943) (lf 7516782616))) (node (node (node (lf 13356032135) (lf 1135030263480287328) (lf 13356032135) (lf 13356032135)) (node (lf 12685058205) (lf 8560172059089269456956) (lf 12685058205) (lf 12685058205)) (lf 7584210991) (lf 3441021)) (node (node (lf 12147925125) (lf 909804096918732812) (lf 12147925125) (lf 12147925125)) (lf 14832722061) (lf 136905775554793) (lf 837769597188259894)) (node (node (lf 2214830105) (lf 6789068426640514777096) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357961242) (lf 8658034785) (lf 119858847760400)) (node (node (lf 134702859493557) (lf 6936723446222775697420) (lf 134702859493557) (lf 134702859493557)) (lf 8929278100447367282850) (lf 3547567) (lf 1116978477548290076))) (node (node (node (lf 11476885643) (lf 1135020364117164104) (lf 11476885643) (lf 11476885643)) (node (lf 1630403) (lf 1044943972181147718) (lf 1630403) (lf 1630403)) (lf 7986896979) (lf 123156241842192)) (node (node (lf 48932092846101) (lf 909818390569893926) (lf 48932092846101) (lf 48932092846101)) (lf 1843407) (lf 8255135803) (lf 1008923975214694486)) (node (node (lf 126456052375714) (lf 6936741458422261956616) (lf 126456052375714) (lf 126456052375714)) (lf 139103322218715) (lf 3178765) (lf 1135030259721961488)) (node (node (lf 828762948696850582) (lf 8560117993903508357140) (lf 828762948696850582) (lf 828762948696850582)) (lf 1099008067021611204) (lf 3342667) (lf 981870488190664732))))) (node (node (node (node (node (lf 90117) (lf 100067638165550) (lf 90117) (lf 90117)) (node (lf 1515577) (lf 8560280123490093989908) (lf 1515577) (lf 1515577)) (lf 16577798375) (lf 3277139)) (node (node (lf 15944059559941) (lf 1135024762163740744) (lf 15944059559941) (lf 15944059559941)) (lf 1459205866317692932) (lf 16577896691) (lf 10939121688)) (node (node (lf 84628054252200188107194376) (lf 1098971775352168490) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12470512453668770955282) (lf 16846315707) (lf 1008926176385433690)) (node (node (lf 860199) (lf 9002776794681489833992) (lf 860199) (lf 860199)) (lf 14832853149) (lf 3457297) (lf 98966515712024))) (node (node (node (lf 7158066364012550996100) (lf 1117005965339246638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 138001394393267) (lf 882796792335859750) (lf 138001394393267) (lf 138001394393267)) (lf 136355080093924) (lf 3514795)) (node (node (lf 13892706439) (lf 1008926170815397978) (lf 13892706439) (lf 13892706439)) (lf 1035941177349128326) (lf 16980582645) (lf 98966986522652)) (node (node (lf 51129237020685) (lf 1098987168514957382) (lf 51129237020685) (lf 51129237020685)) (lf 134155184259268) (lf 141304224653533) (lf 117653515730960)) (node (node (lf 1941675) (lf 8707691939896383438856) (lf 1941675) (lf 1941675)) (lf 1827031) (lf 3227941) (lf 119858847760408))) (node (node (node (lf 2617319431) (lf 136351522422856) (lf 2617319431) (lf 2617319431)) (node (lf 1548475) (lf 8560172056890246201400) (lf 1548475) (lf 1548475)) (lf 13429788193594314408036) (lf 3342709)) (node (node (lf 12013756563) (lf 1044909887320743944) (lf 12013756563) (lf 12013756563)) (lf 99740291233317385788735498) (lf 16712130743) (lf 136350381572142)) (node (node (lf 778255) (lf 6124949611188743929864) (lf 778255) (lf 778255)) (lf 53332287348761) (lf 2105591) (lf 4832215056)) (node (node (lf 102816619602099) (lf 891787498916200456) (lf 102816619602099) (lf 102816619602099)) (lf 1990885) (lf 3227955) (lf 1135024762163740696))) (node (node (node (lf 4899086345) (lf 100063074910262) (lf 4899086345) (lf 4899086345)) (node (lf 516143) (lf 1044938474623008828) (lf 516143) (lf 516143)) (lf 16040911055) (lf 3506559)) (node (node (lf 3691192343) (lf 1062926485121916940) (lf 3691192343) (lf 3691192343)) (lf 1810573) (lf 136905641238713) (lf 1135007172595253302)) (node (node (lf 6509830161) (lf 6272640657369000624136) (lf 6509830161) (lf 6509830161)) (lf 9224371956933029675162) (lf 17249018081) (lf 100063074762768)) (node (node (lf 1098979476296319124) (lf 8560136003903971360780) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7852630117) (lf 3293509) (lf 98966516400156)))) (node (node (node (node (lf 9518817189505810874372) (lf 12080513070) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 8120639513) (lf 6936804525309719674918) (lf 8120639513) (lf 8120639513)) (lf 16040911015) (lf 3359067)) (node (node (lf 1206980094371930116) (lf 123152819290184) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1613957) (lf 16577880275) (lf 10939334680)) (node (node (lf 6107389979) (lf 990895278490615868) (lf 6107389979) (lf 6107389979)) (lf 16309248211) (lf 9298289549712696230074) (lf 1117015863829921888)) (node (node (lf 860217) (lf 8117369107938839773192) (lf 860217) (lf 860217)) (lf 15101304989) (lf 3375385) (lf 1008892084880637976))) (node (node (node (lf 1409392645) (lf 138546787516462) (lf 1409392645) (lf 1409392645)) (node (lf 138001260044443) (lf 1044926379995103270) (lf 138001260044443) (lf 138001260044443)) (lf 16644907236) (lf 3539303)) (node (node (lf 1224996691971784716) (lf 1117015860944175200) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 40136939708425) (lf 16980549813) (lf 1008913529384468508)) (node (node (lf 85837127663781805736280076) (lf 1062960569982378058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 134155184144532) (lf 9445872513899808129212) (lf 136347495104528)) (node (node (lf 1941693) (lf 7453331357280361742344) (lf 1941693) (lf 1941693)) (lf 12986944728738600517664) (lf 3424553) (lf 100060390408216))) (node (node (node (lf 10134560903) (lf 117659824685142) (lf 10134560903) (lf 10134560903)) (node (lf 139100906021045) (lf 990893079266000952) (lf 139100906021045) (lf 139100906021045)) (lf 16980484331) (lf 3424633)) (node (node (lf 15944596496389) (lf 747674510333100044) (lf 15944596496389) (lf 15944596496389)) (lf 129207314800843) (lf 16577781943) (lf 117659825102934)) (node (node (lf 1319055) (lf 7453115184498247565320) (lf 1319055) (lf 1319055)) (lf 66526963769417) (lf 2023663) (lf 7516569616)) (node (node (lf 8929043885775664726162) (lf 1044909887320686600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990887) (lf 3506487) (lf 1117015860944044056))) (node (node (node (lf 9195012228) (lf 1116992771199991862) (lf 9195012228) (lf 9195012228)) (node (lf 2105529) (lf 891820484265033796) (lf 2105529) (lf 2105529)) (lf 1657386792662171752) (lf 89620666875920)) (node (node (lf 12282159251) (lf 909808494965243924) (lf 12282159251) (lf 12282159251)) (lf 61028197556295) (lf 1153058410315284664) (lf 1116994973108994106)) (node (node (lf 1368227) (lf 7231871349203642138632) (lf 1368227) (lf 1368227)) (lf 53332555816989) (lf 3187075) (lf 136347495497744)) (node (node (lf 93696104730989123407855638) (lf 1044912086343942156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 958565) (lf 3227975) (lf 963856087936204828)))) (node (node (node (node (lf 1597573) (lf 1008906378532012078) (lf 1597573) (lf 1597573)) (node (lf 136351858475188) (lf 8707691956389057855526) (lf 136351858475188) (lf 136351858475188)) (lf 9076870068535266164902) (lf 3277149)) (node (node (lf 1171471) (lf 138546787516488) (lf 1171471) (lf 1171471)) (lf 98531217785703672605851654) (lf 16309182643) (lf 119857706909720)) (node (node (lf 14698111123) (lf 945863680263340100) (lf 14698111123) (lf 14698111123)) (lf 14832787605) (lf 68727329235005) (lf 136350381572208)) (node (node (lf 32438747488267) (lf 6936804508817045258248) (lf 32438747488267) (lf 32438747488267)) (lf 16980353181) (lf 3440925) (lf 119852807602200))) (node (node (node (lf 4630683653) (lf 1008906384169500726) (lf 4630683653) (lf 4630683653)) (node (lf 1126003273486385306) (lf 8117414162626811232298) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16040960235) (lf 3342701)) (node (node (lf 3422724115) (lf 630578720997998600) (lf 3422724115) (lf 3422724115)) (lf 57730333745221) (lf 8121147447) (lf 12080930862)) (node (node (lf 8117288054694580748428) (lf 127550328922200) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366625961301253300994070) (lf 1056879) (lf 85766739034128)) (node (node (lf 11142328850567594852390) (lf 8707709954294892953608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1153045214564941984) (lf 3309867) (lf 113254932742168))) (node (node (node (lf 13355835527) (lf 1117012566435889242) (lf 13355835527) (lf 13355835527)) (node (lf 16980091061) (lf 7305793462074738245692) (lf 16980091061) (lf 16980091061)) (lf 1941733) (lf 3219847)) (node (node (lf 12147925139) (lf 846753702135431180) (lf 12147925139) (lf 12147925139)) (lf 1941707) (lf 113643749955258445950943288) (lf 123158390014048)) (node (node (lf 1237135) (lf 8559919828922833928200) (lf 1237135) (lf 1237135)) (lf 12691900407449987498056) (lf 8658067569) (lf 102266661453840)) (node (node (lf 134702591025331) (lf 9003056017858387312648) (lf 134702591025331) (lf 134702591025331)) (lf 1990851) (lf 3277117) (lf 98966515859484))) (node (node (node (lf 5033271307) (lf 963883575726948424) (lf 5033271307) (lf 5033271307)) (node (lf 614467) (lf 990899676335767620) (lf 614467) (lf 614467)) (lf 1990771) (lf 100066497314832)) (node (node (lf 14429905047) (lf 1062930883168428052) (lf 14429905047) (lf 14429905047)) (lf 16040714439) (lf 2056315) (lf 7516782659)) (node (node (lf 1368103) (lf 8707610875103090622472) (lf 1368103) (lf 1368103)) (lf 1567305453124927516) (lf 3293443) (lf 1117012562409111568)) (node (node (lf 135802102669491) (lf 8560036929110215540756) (lf 135802102669491) (lf 135802102669491)) (lf 15638241477) (lf 3244363) (lf 1116978477548503068)))) (node (node (node (node (lf 1597575) (lf 123151745351726) (lf 1597575) (lf 1597575)) (node (lf 32439015923739) (lf 8560136018197622521894) (lf 32439015923739) (lf 32439015923739)) (lf 8121098345) (lf 3408225)) (node (node (lf 3154239499) (lf 8265123242996786741326) (lf 3154239499) (lf 3154239499)) (lf 118211393151111) (lf 1675405039932162148) (lf 136350381572120)) (node (node (lf 1286173) (lf 1062957271447494724) (lf 1286173) (lf 1286173)) (lf 16443482309) (lf 114852675792889672658288700) (lf 12079792144)) (node (node (lf 15772115115) (lf 7748461248061741924360) (lf 15772115115) (lf 15772115115)) (lf 778327) (lf 3473695) (lf 138546786975768))) (node (node (node (lf 10000375941) (lf 1008908583192756282) (lf 10000375941) (lf 10000375941)) (node (lf 173726931304476) (lf 8560136028093227171896) (lf 173726931304476) (lf 173726931304476)) (lf 15772246187) (lf 3482023)) (node (node (lf 10134659219) (lf 882780300131205128) (lf 10134659219) (lf 10134659219)) (lf 12175328519692063694914) (lf 7986667575) (lf 10939334702)) (node (node (lf 270351) (lf 1062977062656868447) (lf 270351) (lf 270351)) (lf 1108007568553853078) (lf 909407) (lf 1134992876326060048)) (node (node (lf 32439284424723) (lf 8117450172732132589576) (lf 32439284424723) (lf 32439284424723)) (lf 942187) (lf 3457327) (lf 136347495497752))) (node (node (node (lf 7305658333200028598407) (lf 136351522422896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16980091061) (lf 8560181066288524214332) (lf 16980091061) (lf 16980091061)) (lf 7449960495) (lf 3539325)) (node (node (lf 810733704834072708) (lf 945832893937762316) (lf 810733704834072708) (lf 810733704834072708)) (lf 1810629) (lf 136905775554745) (lf 981884785264377910)) (node (node (lf 2214830097) (lf 6936642379230459625480) (lf 2214830097) (lf 2214830097)) (lf 104576584825608357357895706) (lf 8657969249) (lf 123157382692880)) (node (node (lf 134702591025301) (lf 8117315066942334484492) (lf 134702591025301) (lf 134702591025301)) (lf 1876069) (lf 3178821) (lf 819754098697355292))) (node (node (node (lf 13624500363) (lf 981902372551442504) (lf 13624500363) (lf 13624500363)) (node (lf 1663171) (lf 9003074085033454960744) (lf 1663171) (lf 1663171)) (lf 7986896947) (lf 10939662352)) (node (node (lf 84626873552489231146975240) (lf 91265841168422) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1835214) (lf 16980599019) (lf 1008923977362178134)) (node (node (lf 126455045701766) (lf 7231889363602151653384) (lf 126455045701766) (lf 126455045701766)) (lf 1810651) (lf 3293453) (lf 136347495825424)) (node (node (lf 1107986675685277862) (lf 7231970434992514236436) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1892455) (lf 3490127) (lf 1008892085954936860))))) (node (node (node (node (node (lf 155653) (lf 102266661453870) (lf 155653) (lf 155653)) (node (lf 3825655833) (lf 8560054953404329705510) (lf 3825655833) (lf 3825655833)) (lf 15638257863) (lf 3424599)) (node (node (lf 1206973497100812292) (lf 1008926169741606984) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 11953940559313576148996) (lf 16846332147) (lf 12080930840)) (node (node (lf 1269787) (lf 882806688410271800) (lf 1269787) (lf 1269787)) (lf 14698602707) (lf 16846250203) (lf 119857707090010)) (node (node (lf 3825524745) (lf 6789203534629336137736) (lf 3825524745) (lf 3825524745)) (lf 1843421) (lf 3490065) (lf 85766739034136))) (node (node (node (lf 872488965) (lf 1117012562409111598) (lf 872488965) (lf 872488965)) (node (lf 102816351084699) (lf 8560172046994641551398) (lf 102816351084699) (lf 102816351084699)) (lf 15638249700) (lf 3539297)) (node (node (lf 113259295359110) (lf 9150593986731289870426) (lf 113259295359110) (lf 113259295359110)) (lf 1035945575395639430) (lf 139104933028021) (lf 819744752848519196)) (node (node (lf 51131384569877) (lf 945866978798223434) (lf 51131384569877) (lf 51131384569877)) (lf 120960373522580) (lf 139104664527069) (lf 119852807421968)) (node (node (lf 12684976269) (lf 9002839845076273135624) (lf 12684976269) (lf 12684976269)) (lf 1827023) (lf 3260709) (lf 123157382692888))) (node (node (node (lf 4764803079) (lf 138550545711176) (lf 4764803079) (lf 4764803079)) (node (lf 12685107357) (lf 891813887195267128) (lf 12685107357) (lf 12685107357)) (lf 1639371844329750628) (lf 3252619)) (node (node (lf 14161436819) (lf 1062924286098661384) (lf 14161436819) (lf 14161436819)) (lf 14698537163) (lf 16577880279) (lf 138549404860462)) (node (node (lf 86441664369572614215221262) (lf 6789032397843495747592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 66526426882121) (lf 2105583) (lf 117653515911184)) (node (node (lf 133603213615283) (lf 8560181037701221892104) (lf 133603213615283) (lf 133603213615283)) (lf 1876163) (lf 3277107) (lf 1008926169741606936))) (node (node (node (lf 4899151881) (lf 1135007169977581622) (lf 4899151881) (lf 4899151881)) (node (lf 1548473) (lf 8560280145480326545468) (lf 1548473) (lf 1548473)) (lf 131407344877774) (lf 3539327)) (node (node (lf 5838675991) (lf 1098955282677751820) (lf 5838675991) (lf 5838675991)) (lf 1941645) (lf 141303956185273) (lf 1008908582051905594)) (node (node (lf 1319069) (lf 6567788562548890320904) (lf 1319069) (lf 1319069)) (lf 9224371956933029609626) (lf 2105593) (lf 1116992771199516688)) (node (node (lf 1098981675319574676) (lf 882782498684698636) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7315693637) (lf 3342661) (lf 1116991674104348700)))) (node (node (node (node (lf 1106053) (lf 136351522422830) (lf 1106053) (lf 1106053)) (node (lf 12416639157) (lf 7231952430489609371686) (lf 12416639157) (lf 12416639157)) (lf 16577781959) (lf 3391835)) (node (node (lf 10537246853) (lf 1117015860944044104) (lf 10537246853) (lf 10537246853)) (lf 1630279) (lf 16577880243) (lf 13086818328)) (node (node (lf 10537361547) (lf 1062952873400983612) (lf 10537361547) (lf 10537361547)) (lf 14698569875) (lf 2072701) (lf 1117015865977405536)) (node (node (lf 860169) (lf 8560090965708674318344) (lf 860169) (lf 860169)) (lf 139103322218653) (lf 3424537) (lf 1134992876326060056))) (node (node (node (lf 106501) (lf 1135043453861691438) (lf 106501) (lf 106501)) (node (lf 846779546229620890) (lf 8560280133385698639910) (lf 846779546229620890) (lf 846779546229620890)) (lf 7315742795) (lf 3178861)) (node (node (lf 1224996691971784712) (lf 1135030259722092640) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 57730333745223) (lf 9298276040563618513076) (lf 89620667564060)) (node (node (lf 86322065875085) (lf 1098989367538212938) (lf 86322065875085) (lf 86322065875085)) (lf 1761367) (lf 9335178535360133824700) (lf 138546786795536)) (node (node (lf 1941645) (lf 846751502642413576) (lf 1941645) (lf 1941645)) (lf 106390194929471084095537184) (lf 3522857) (lf 1008906378532012056))) (node (node (node (lf 11208302727) (lf 1135024765922148438) (lf 11208302727) (lf 11208302727)) (node (lf 12685107357) (lf 1044936275599753272) (lf 12685107357) (lf 12685107357)) (lf 1941739) (lf 3449251)) (node (node (lf 1243006692703223812) (lf 765688908842614796) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8634058124478159274122) (lf 16577650871) (lf 117660831875158)) (node (node (lf 1269911) (lf 7748263089678137262088) (lf 1269911) (lf 1269911)) (lf 53332287234073) (lf 1958111) (lf 136347495284752)) (node (node (lf 8929061900174174208146) (lf 8560280116893024223240) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892547) (lf 3522871) (lf 1135030259721961496))) (node (node (node (lf 1122438) (lf 1135007169977909302) (lf 1122438) (lf 1122438)) (node (lf 140750106329248) (lf 8560181070686570725444) (lf 140750106329248) (lf 140750106329248)) (lf 1657395039200723052) (lf 10939121680)) (node (node (lf 14429642899) (lf 945837291984273428) (lf 14429642899) (lf 14429642899)) (lf 43435743043599) (lf 1121531563521933496) (lf 117660831105096)) (node (node (lf 1400995) (lf 747672310840082440) (lf 1400995) (lf 1400995)) (lf 68725718605853) (lf 3219847) (lf 138546787188752)) (node (node (lf 93696104730989123407757334) (lf 8560280119092047478796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 827461) (lf 3260743) (lf 981870486714122268)))) (node (node (node (node (lf 1138823) (lf 100063074762798) (lf 1138823) (lf 1138823)) (node (lf 1531963) (lf 9002839861568947552294) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3342685)) (node (node (lf 1140973575) (lf 1135043453861691464) (lf 1140973575) (lf 1140973575)) (lf 98531217821732469624815622) (lf 2007157) (lf 123156241842200)) (node (node (lf 14698111115) (lf 107758515585092) (lf 14698111115) (lf 14698111115)) (lf 16443400389) (lf 68726792364093) (lf 138549404860528)) (node (node (lf 58827831894059) (lf 7231952413996934955016) (lf 58827831894059) (lf 58827831894059)) (lf 16980353181) (lf 3522845) (lf 123151745138712))) (node (node (node (lf 565253) (lf 100067638640694) (lf 565253) (lf 565253)) (node (lf 1126002723126591642) (lf 882798991359115306) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16846266603) (lf 3285391)) (node (node (lf 5570207763) (lf 747672311309844488) (lf 5570207763) (lf 5570207763)) (lf 48933166948361) (lf 7986896983) (lf 12080144430)) (node (node (lf 8117414157133615939724) (lf 129749620613208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1108007568553951430) (lf 1056863) (lf 981870486713761808)) (node (node (lf 11142328850567594852366) (lf 9002857859474782650376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 843877) (lf 3326251) (lf 117653516124184))) (node (node (node (lf 11208417415) (lf 123157382824032) (lf 11208417415) (lf 11208417415)) (node (lf 1548445) (lf 882808886963765308) (lf 1548445) (lf 1548445)) (lf 2072813) (lf 3391869)) (node (node (lf 10537312389) (lf 882782499154460684) (lf 10537312389) (lf 10537312389)) (lf 1663117) (lf 113643749955258445950812216) (lf 12080930928)) (node (node (lf 999887088542466190) (lf 9002641686692668473352) (lf 999887088542466190) (lf 999887088542466190)) (lf 12691792317210438467608) (lf 8658067553) (lf 12080185360)) (node (node (lf 134702859460787) (lf 9003074032256896827400) (lf 134702859460787) (lf 134702859460787)) (lf 1990819) (lf 3309885) (lf 819740897712652316))) (node (node (node (lf 5033517067) (lf 981897974504865864) (lf 5033517067) (lf 5033517067)) (node (lf 680003) (lf 1044942872669519940) (lf 680003) (lf 680003)) (lf 7852679251) (lf 102265520603152)) (node (node (lf 48929945346069) (lf 801731999512805414) (lf 48929945346069) (lf 48929945346069)) (lf 16040714383) (lf 8389615707) (lf 136352529055816)) (node (node (lf 3691372583) (lf 9002758780282980319240) (lf 3691372583) (lf 3691372583)) (lf 12839492374438441861148) (lf 3318163) (lf 1135026961187029008)) (node (node (lf 101717107859607) (lf 6936804515414115024916) (lf 101717107859607) (lf 101717107859607)) (lf 16443613413) (lf 3260747) (lf 1134992876326420508)))) (node (node (node (node (lf 1204363) (lf 7516782638) (lf 1204363) (lf 1204363)) (node (lf 67623924949035) (lf 8707709970787567370278) (lf 67623924949035) (lf 67623924949035)) (lf 7584161865) (lf 3440993)) (node (node (lf 3154239495) (lf 8265123247394833252438) (lf 3154239495) (lf 3154239495)) (lf 127007486173319) (lf 1675407239156768868) (lf 136352529055768)) (node (node (lf 33537051025421) (lf 1098986069003329604) (lf 33537051025421) (lf 33537051025421)) (lf 14832672917) (lf 114852675792889672121417788) (lf 100059182202896)) (node (node (lf 1053944578863022218) (lf 828737104132898824) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 778319) (lf 3490079) (lf 100067638165528))) (node (node (node (lf 13221666949) (lf 119858847760456) (lf 13221666949) (lf 13221666949)) (node (lf 173731159187514) (lf 7305793459875714990136) (lf 173731159187514) (lf 173731159187514)) (lf 1941613) (lf 3506545)) (node (node (lf 10403094675) (lf 891787499385962504) (lf 10403094675) (lf 10403094675)) (lf 12175256455500754599946) (lf 16712130803) (lf 117658683621422)) (node (node (lf 778273) (lf 1099005860212703327) (lf 778273) (lf 778273)) (lf 9076798001593970114710) (lf 909375) (lf 12079972368)) (node (node (lf 63225878470707) (lf 8560172030501967134728) (lf 63225878470707) (lf 63225878470707)) (lf 13060808272824844976194) (lf 3506479) (lf 138546787188760))) (node (node (node (lf 1122313) (lf 138550545711216) (lf 1122313) (lf 1122313)) (node (lf 16980091037) (lf 8117477222917199183932) (lf 16980091037) (lf 16980091037)) (lf 7449927727) (lf 3359103)) (node (node (lf 1237015) (lf 76972190007308) (lf 1237015) (lf 1237015)) (lf 1941701) (lf 136905775456441) (lf 1008906383028650038)) (node (node (lf 6509830173) (lf 7231790284410349322248) (lf 6509830173) (lf 6509830173)) (lf 138003407855819) (lf 17249050873) (lf 12080513040)) (node (node (lf 134702859460757) (lf 8560036924712169029644) (lf 134702859460757) (lf 134702859460757)) (lf 7315726437) (lf 3195205) (lf 98966516072476))) (node (node (node (lf 7453250302387237781643) (lf 1008923970718318664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1728707) (lf 8255332435) (lf 136350381572112)) (node (node (lf 84628054144109948558278664) (lf 1098969576328912934) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1728595) (lf 16980599003) (lf 1117010368419266646)) (node (node (lf 1035927981061849222) (lf 7453250292487068925960) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16980353243) (lf 3326221) (lf 138546787516432)) (node (node (lf 1107986675685277846) (lf 846758099712180244) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 6912794663) (lf 3162451) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 90119) (lf 12080185390) (lf 90119) (lf 90119)) (node (lf 8120639543) (lf 6936777503711955402790) (lf 8120639543) (lf 8120639543)) (lf 15638257831) (lf 3211609)) (node (node (lf 1206980094371930122) (lf 119854284357704) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 1459221259480481796) (lf 16443662547) (lf 13087703064)) (node (node (lf 3959660571) (lf 882808887433527356) (lf 3959660571) (lf 3959660571)) (lf 16309215443) (lf 16846250171) (lf 1135026965952036954)) (node (node (lf 7046750217) (lf 6936777487219280986120) (lf 7046750217) (lf 7046750217)) (lf 16980386013) (lf 3522833) (lf 963856087935844376))) (node (node (node (lf 73733) (lf 1117015860944044078) (lf 73733) (lf 73733)) (node (lf 138001260109995) (lf 8707745999584586399782) (lf 138001260109995) (lf 138001260109995)) (lf 136355080093924) (lf 3162467)) (node (node (lf 10035172900632860393480) (lf 1117012562409291866) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 48933166964805) (lf 16712114405) (lf 981891931620196380)) (node (node (lf 51131384569869) (lf 111057050468426) (lf 51131384569869) (lf 51131384569869)) (lf 134155184259220) (lf 9445872513900345131228) (lf 123151744958480)) (node (node (lf 15906349227) (lf 7231970428395444469768) (lf 15906349227) (lf 15906349227)) (lf 1843297) (lf 3309861) (lf 12080513048))) (node (node (node (lf 4765048839) (lf 1117005969366122574) (lf 4765048839) (lf 4765048839)) (node (lf 16980091067) (lf 909828285704781880) (lf 16980091067) (lf 16980091067)) (lf 1639378441399517284) (lf 3375481)) (node (node (lf 1220629) (lf 1098953083654496264) (lf 1220629) (lf 1220629)) (lf 13893197963) (lf 16577880247) (lf 100067639058486)) (node (node (lf 1319067) (lf 6936606350433440595976) (lf 1319067) (lf 1319067)) (lf 48934106505241) (lf 2056439) (lf 119852807602192)) (node (node (lf 133603213631667) (lf 8560199052099731406856) (lf 133603213631667) (lf 133603213631667)) (lf 1876131) (lf 3359031) (lf 1135026961187029016))) (node (node (node (lf 9195012228) (lf 8265123229802647207990) (lf 9195012228) (lf 9195012228)) (node (lf 1548449) (lf 8707908141265799938108) (lf 1548449) (lf 1548449)) (lf 62129856946281) (lf 123156241842243)) (node (node (lf 5838659603) (lf 801722103908155412) (lf 5838659603) (lf 5838659603)) (lf 1062970471896088716) (lf 1153058410315284712) (lf 1008913531397734458)) (node (node (lf 15100813469) (lf 6789149491433807593480) (lf 15100813469) (lf 15100813469)) (lf 1810525) (lf 2105569) (lf 1135007169977434128)) (node (node (lf 1098981675520925844) (lf 8117450174931155845132) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 893029) (lf 3162439) (lf 819740898920677404)))) (node (node (node (node (lf 1204357) (lf 138550545711150) (lf 1204357) (lf 1204357)) (node (lf 16711622839) (lf 828753596807315494) (lf 16711622839) (lf 16711622839)) (lf 16577781927) (lf 3178845)) (node (node (lf 1155205) (lf 1135030259721961544) (lf 1155205) (lf 1155205)) (lf 98531217821735768226848834) (lf 16846315731) (lf 117658683621400)) (node (node (lf 12550643867) (lf 891820484734795844) (lf 12550643867) (lf 12550643867)) (lf 8929206034056095482002) (lf 68727329366109) (lf 1135030262339436640)) (node (node (lf 1333122668064718856) (lf 8707664918298619166728) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 2072797) (lf 3490073) (lf 12079972376))) (node (node (node (lf 4630618117) (lf 100067638313014) (lf 4630618117) (lf 4630618117)) (node (lf 1126003273486450858) (lf 8707908129171172032550) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7315742763) (lf 3244397)) (node (node (lf 1224996691971768328) (lf 9298276029010826690656) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 48933166964745) (lf 2023543) (lf 1116982328255512604)) (node (node (lf 103914386186389) (lf 990907373118521426) (lf 103914386186389) (lf 103914386186389)) (lf 48934106587207) (lf 9445872510601273245884) (lf 85764994203664)) (node (node (lf 129754989936780) (lf 8117414143935113560072) (lf 129754989936780) (lf 129754989936780)) (lf 12987084341976450695200) (lf 3162411) (lf 1116992771199516696))) (node (node (node (lf 13355786375) (lf 1008926175378800730) (lf 13355786375) (lf 13355786375)) (node (lf 1548469) (lf 1062950674377670712) (lf 1548469) (lf 1548469)) (lf 16980484325) (lf 3506553)) (node (node (lf 1243008891726479364) (lf 801717705861644300) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1663173) (lf 2039929) (lf 119858848358490)) (node (node (lf 1269903) (lf 630578720528236552) (lf 1269903) (lf 1269903)) (lf 66526963769369) (lf 1153058960071049438) (lf 138546786975760)) (node (node (lf 8929061901273685835922) (lf 9003001974662858768392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892515) (lf 3359035) (lf 136347495825432))) (node (node (node (lf 1122436) (lf 9298276005921082507318) (lf 1122436) (lf 1122436)) (node (lf 565315) (lf 909834882774548548) (lf 565315) (lf 565315)) (lf 1657395039200723048) (lf 12080930832)) (node (node (lf 12282159239) (lf 81370236518420) (lf 12282159239) (lf 12282159239)) (lf 12322920488879339945998) (lf 1153058410315186360) (lf 123156241842248)) (node (node (lf 1466531) (lf 8117315064743311228936) (lf 1466531) (lf 1466531)) (lf 68725987057693) (lf 3260675) (lf 1008926169741606928)) (node (node (lf 101717107957927) (lf 6789149498030877360148) (lf 101717107957927) (lf 101717107957927)) (lf 15906709733) (lf 3162443) (lf 1008892084880998428)))) (node (node (node (node (lf 1204359) (lf 1116992771199516718) (lf 1204359) (lf 1204359)) (node (lf 33539064487979) (lf 7231970444888118886438) (lf 33539064487979) (lf 33539064487979)) (lf 7584161895) (lf 3318163)) (node (node (lf 3154255887) (lf 8043744299713359953998) (lf 3154255887) (lf 3154255887)) (lf 98531217821735768159698950) (lf 13724936103172250681444) (lf 123158389325848)) (node (node (lf 14698373275) (lf 990899676537126980) (lf 14698373275) (lf 14698373275)) (lf 14161584277) (lf 114852675792889672658419804) (lf 85763786211344)) (node (node (lf 1342130966160039946) (lf 7305739390291907379208) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 794719) (lf 3359007) (lf 7516569624))) (node (node (node (lf 9463472261) (lf 1135007173736103990) (lf 9463472261) (lf 9463472261)) (node (lf 1548349) (lf 882803389405626418) (lf 1548349) (lf 1548349)) (lf 16040943787) (lf 3375473)) (node (node (lf 5570224147) (lf 828737102455177224) (lf 5570224147) (lf 5570224147)) (lf 57729259970569) (lf 7986896951) (lf 100066497314862)) (node (node (lf 8117414155484147122316) (lf 134148203995224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 999917328870719638) (lf 1007727) (lf 1008892084880637968)) (node (node (lf 11142328850567594819598) (lf 7305793433487435923464) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 876645) (lf 3359023) (lf 123151745351704))) (node (node (node (lf 13355901063) (lf 1117015864970772576) (lf 13355901063) (lf 13355901063)) (node (lf 2072765) (lf 8117450201319434911804) (lf 2072765) (lf 2072765)) (lf 7584211023) (lf 3416479)) (node (node (lf 12147990677) (lf 891789698409218060) (lf 12147990677) (lf 12147990677)) (lf 13624713357) (lf 113643749955258445145505848) (lf 138550546030716)) (node (node (lf 1318945) (lf 6124985639985762959368) (lf 1318945) (lf 1318945)) (lf 51133398278219) (lf 8658034801) (lf 117659824472080)) (node (node (lf 134702322573461) (lf 7231790286609372577804) (lf 134702322573461) (lf 134702322573461)) (lf 1597603) (lf 3350935) (lf 85766739181596))) (node (node (node (lf 11476787339) (lf 1008919572671742024) (lf 11476787339) (lf 11476787339)) (node (lf 1614019) (lf 9003074065242245660740) (lf 1614019) (lf 1614019)) (lf 7852679219) (lf 10939334672)) (node (node (lf 48929945329673) (lf 882796792805621798) (lf 48929945329673) (lf 48929945329673)) (lf 8781650092016033906830) (lf 8389615675) (lf 138549404860488)) (node (node (lf 100066766635142) (lf 6789167505832317108232) (lf 100066766635142) (lf 100066766635142)) (lf 15101305051) (lf 3326211) (lf 1117015860944044048)) (node (node (lf 135802102669479) (lf 7231952420594004721684) (lf 135802102669479) (lf 135802102669479)) (lf 16443547845) (lf 3293515) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335443) (lf 136347495497774) (lf 1335443) (lf 1335443)) (node (lf 94905178124558541550665754) (lf 9002857875967457067046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121032777) (lf 3473761)) (node (node (lf 5301985295) (lf 9150593984532266614870) (lf 5301985295) (lf 5301985295)) (lf 1035945575865442498) (lf 16712114419) (lf 138549404860440)) (node (node (lf 33537319477261) (lf 108858027212870) (lf 33537319477261) (lf 33537319477261)) (lf 16443482261) (lf 139105067245805) (lf 102258473893904)) (node (node (lf 1548459) (lf 8117396129536604045320) (lf 1548459) (lf 1548459)) (lf 1843423) (lf 3522847) (lf 12080185368))) (node (node (node (lf 882786900221427845) (lf 123157382692936) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 173731159187484) (lf 882806687940509752) (lf 173731159187484) (lf 173731159187484)) (lf 68727060930667) (lf 3539313)) (node (node (lf 12013707411) (lf 909801897895477256) (lf 12013707411) (lf 12013707411)) (lf 12175328513094792527882) (lf 16712130791) (lf 123156241842222)) (node (node (lf 221207) (lf 1099008059235991647) (lf 221207) (lf 221207)) (lf 53332287348809) (lf 115457138689183988937637950) (lf 100059182383120)) (node (node (lf 1378164161762451474) (lf 8707745983091911983112) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1892581) (lf 3522863) (lf 1008923970718318616))) (node (node (node (lf 1677860873) (lf 1135043457619820664) (lf 1677860873) (lf 1677860873)) (node (lf 516155) (lf 8560199080687033729084) (lf 516155) (lf 516155)) (lf 7449731119) (lf 3383707)) (node (node (lf 1677910035) (lf 990868890211549196) (lf 1677910035) (lf 1677910035)) (lf 1613965) (lf 141303956283625) (lf 100066497790006)) (node (node (lf 2214797329) (lf 8117233999950018412552) (lf 2214797329) (lf 2214797329)) (lf 9224371956933029675210) (lf 17249050849) (lf 136351522422800)) (node (node (lf 846777897163571348) (lf 828739303156154380) (lf 846777897163571348) (lf 846777897163571348)) (lf 7047258181) (lf 3227973) (lf 981883685282988060))) (node (node (node (lf 1155085) (lf 117655261069384) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 8255332403) (lf 138549404860432)) (node (node (lf 84628054252200188107210772) (lf 882798991828877354) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12470512453668972421186) (lf 16980598971) (lf 1135024764781297750)) (node (node (lf 466983) (lf 8560054936911655288840) (lf 466983) (lf 466983)) (lf 14832853149) (lf 3375377) (lf 1135043453861691408)) (node (node (lf 1107986675685179542) (lf 8560136008302017871892) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 108203214782563847118569510) (lf 3195219) (lf 1116978477548830748))))))
set_option maxRecDepth 524288 in
private def p15229 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2bd616283648cc7095c3314a93858e01f2331c2550fca217c3af815b0cc6210a423c15b05f22a4c423858508ae18f42374af3858a11c608b850906c911ae238853308d52b6e0ae83ae9583160c0564ab18cca0ec254fc16707652a4e056809905f2211a544c3af0ccb188431e466380c6203442d80970aa6107455c86618b0e02b231fc385076516b62d6863e8cbf02b42c3846e8cbb15c42f040cf819e002404446578a3a18d430d465595a6194e54380ac8097044442940498092012c0aa465195122b4a313c1450c4d1936055846d0b0f161c31f45d18ba21892323c0c509260732322c51b07c61472320c397152518ee1038a9e8c470d24323406f841201ba30bc3e3156117ee1048ac0870f0e7c1c345c380ea170a2ecc26315b50a1e1378286858700c454b41b584c606d2139c27305850ebe1cb83ae851f09c4147429584e20a520f6c26103d906de13181b68363098c0d842bf84e60afa0d9c26303650bfe0198282852309c4148429384e20a4a14bc271052d09d613a82fe860309d4180435b87320d6a177c39d05dd16662ec85988ba317642e845cd8bb217322dfc5d90b7d16b62ec85ac8b0f17642c341458c4605122ebc6230bf5161631185848017175c00545a98bae16a22bec5d70af915ce30b85728af7185c2bd46398c7618e22ddc63b0b75181632686048c6b195c32a460d8cae18322cfc65f0b3d15de32f85768c17197c30545cf8cbe173a2e3c65f0b8d18ae31a86408c2718d430946098c6a18222e9c6350ba5184632286108be719142f946078ca6181a1dec651077915a632885688bfb19442fe453f8cc214fa314c6650a7d189e331853e8b3f197429f43ff8c560ffa1dec6270779167631483bc828b16740a2459b8b3605122ccc59f0289165e2cc81448aef165c0a2400b8aee002a2b9c573001515be2b7800a8ad315a4005421f84be087a110c25f04410d661cc835886670e6c19942bd84e60af2160c27305810aee13982ba860709d418143ad872e0eb21d5c39707552b4e0b18ac8958f10c45694a9d89262b1a54cc26f15312a0e1f38aac8aeb059c54e43a184e215d217bc3a505ed0d7e1d0835e859b09ec16643d782de2a0a0bec16b02f905e60b58178839705bc0e5430f84fa0c3a0bbc16b02ed0a9613c82a4867b0e8c19e433b87460cea19cc3a30671073e0b781ce839305bc0e441cd82de07320cec16d03390a8e13c82a2853f09e414f42a184f20a8219ac3a306690cde1d1833687670e7c1d9436387420d8a1b0c3a106c10d961d0836480370f5c00d4a9587462a5209cc16f02712bc657080da95df18742c6c64d0b192bb61e584ac8b5719342d545c98c9a1722575c40f080e13a2142c26f05090e1e1c383b295d3041c094442787de109a2cac5d90b29257e27f822e87630e5c1d8464b8c9a192a4a0cae912be0494093894092bf257c090895095d3256c4a38123135d2b9e01c806695cb09f413b83288ed71eec02f876a80370f3400d817c8b6b175c2da4ae38026006c0334ae1802e019a56fc40f0816153a56ec16b080e05e2547c09704c211642ad8ab708de16de54785b695b7025c0db4a79821e04d2535ca7914ea0ac45354a79856e0aac53c4ad986a221f2446c34906860d1c4464ad78a8e15042774ad58aa6146a2e1c2730862170c569c07503310a1e1f282868b13185c2c44ad187920f2c2854a8588222a12567c56702d209b2566c5610a552b2e22c8263012e06d2564c3970ab60eba551c3e31545137626e84e50a9d170632885c0941b06240c08a0c94ef0fac1f38a76958f031418741eb84c207aa562c65f0b6d2b0e30d85918cae1642560c34f00dd2a7e2598a9e82f705ac0bd4a8582d62a1255fc1ab04d92af61f884a308452aee1f884e308452ae622c846e956f11640ba81b6956b097429646218c46188254fc26102ea11640db814103d92a761cf83890765178e1d085090a9d04e624980c5039504de09b8147027115d61fe804705290f6e1ed8a9d149a0fcc51f803502e2169c2ba85e3153a29341f98a9e953b2a74278c18d133913b6278854309d92ace31785a29563143c2234aaf8ad6176a550caa1050309bc1404aa38a22111a54ecaa315392ab60168170955710b42224aa9954a178c2ba85a7154f00d40b84aa584de0a1a317c6450c5d2a8e0268183141d2a761e383bf03062a7254fca3f006a2a7a550c5e30aea169c0b84a9f84de0f6c14345ef8bde19442ed4a9d82f6283a54dc5ef0ca2168254cc3e900660a1a54bc3eb02e12a5626680f306712a4e0ae8145075a165c32f8618952309d423a80b506052a2e2f786510af1193e26c84df0a9d191e07284b10202163e26b852f8b1e188c327406f84c2038c25981ed09ae171c32f864680db01bc006806c817702ec06d40bd885a111a05dc0bd01760552296c52d0a8214ba540c16f03ae2a022d7ca8b0b5d2a3e32f86368bcf19442f7456b8ad6179a301c6510b5d17a621781968ae315c430145c58ae217122b6c56d0bd12a362f986450c01170e15f85c30b652a2e328862c8bef154c23745c38aea17da2d8c5c30c8a16c2544c0af150f187c2c1c63b0b0503b607680f100452a1602c817c9507074405f81ca950302fc24481ca838f043c0e3822c94ff052c0a7813493870aa415b82b313850a0e137828294fb009c018802d1281) (q (ReplayFast.packedGroup 6 0x13e42ca4b7d829a07f24a7c2b7129d19061b581090c812dee200842496f305d44b8443b81c612cc21d40ef83fa07ec077817a875b18741d64b77860e0ce2185c30b058a0d7a5bac03b01b52dce0e1823088c70e4409b446188c61182577caef01f92dc61838b6f86720cd407882a289f309f413c8334821713e408583588b2b03b419d412989ea042428d859502512db6071834d16d7155432d443b887613522e6c0f3040112ee10784e881d3098425d85cd01d12d7e0a3836287fb2d7c44583511155022e071820907fa022a5b4c0e30cb52d5e0718b568b9715640b085ca94d7156c1d845cb8f960d3c2e549c394d6270a037c41906a201ba297c03515490fe62a6854b040208940aa428985120fe21fec52f02010a5e1fe829696cf03cc0ff406f8aae01ba5b2c34d161525ee013803512f52d8e1c2866282fb01540be45278c8e08021c0c3810a4d2d8608b82348fcb01640bd458f8966163c3f249c39396270c4dc4b5f869a0d3c4484b5d8ab205841a783b0811712cc26b40878116000c0434b2f809e2cba081c16102051f960af87e485030f941404a8782c62a1a5adc02f154902f61f280bc811b0e440464ab784c62ada2fdc5590bf52c9e01a8b26843f08e410f4afd87062bf22f4c0710bd1215e266885696b31004201854e96ab0dfc5aa4b57896607aa5aac305110304441b142a180ae0a82348c14d029204ca029c05302a9073624681cc8d1f1a3c34883d88f6f133c44087b696a718443004b51904e025c3bb446188c20f62543c097150e2b4a331c1690cc52d3e0b2826c969b12a42764b4b890e0c3a598c489095907560ea84ac90930d5c5988b22809b013401b40cd80620332400c7a110921e923d0c341069e1e82328c1630ca115ce2b9880096931794454c5a9150515ce454836b11590e962b98284873f0e941cf82fa8b8317040564b47817e0732556c3e115592d1624480bf03ae07325a1c12701112d0632e8b24967f17942d48aa6967b011c1fe82929677082c3114b398bde0a1a3e3c4ab0a511e263c48b390f8a0dbc3e34b3986d60db43e64b3782ba2cd659983ae8bbb0d5430385dc8b8b11542e24b338cca11ba54fc04d15cd21261a48848953b09f454e438d8abe0e3454f4af78a12045c119478d80b22bda3c4c7890f1a1e2a591c07316452cc61dd8302965f10141514b2d80e60212595c073085a0afa594c18312e90cf6266833c964f00b40138948954f0fb45534b25817212041814037806e01a2591c35705812c8603982be963f14545594b1d8b92165a21dc52f01fd01ee21d807b0339188621882be8b9718842e54ab387ce05c455980bc955300d41f68aa89543009c1f682b51541125e0398088892716943158496818b031424981ce8c5316fc3144b1b80e2022258cc03505051e8e3d183690f51126e23b849a8c870fac23b849b0c862c5e2d4817090731f74422823910711236248848c8a3b13dc28e42ef813e0bba58ac1170a120d8a589c55d094613aa588c56309d52c3e1c48563153d087e08384f7043d2c362aa8369075d18fe2b1863e9617058c1d840e9897603a40f64ad9837212540f244d389660824269488d84122c2a3e5c20901c612cc0f647bf91021f2c3dbc7b7068a1efa440c88d15b2227a3e0c881069a1f0219ec0f30679196e0b0865a8f1b0da43c64881961a22041a787b4961b0d041a187ba8f830d2c19f87c09617038c57fc55902c20d3c32d47e580c21f92549c0a1152510ae1c08afe885310a41df842a950f2a1c055459b8b3602aa07ac163072e02b42bf85830aee187c07a83b096130c1419c4b0587ea12b242fc15d1609216e048824d14f1215e079833a8b9b173431446578aaa195a306c60d060a151c1b1480d84fa09ec1b0460d860a0d8419c82c901d9181600b80da81bb097c2e78577043e03740dc81fc8b670c1454a45738afa1792283c5730b65066e283819b04650cce1a180e507620ccc302861c8b8b0e3c566456f8c1a186a0dfc15f01c3017c05640df81c2037c0df85c50add0886083823904411f9607181008ebf044409a459b8b06166a025c04b0fca0e2e1c581670cc7159c1d944fb883a018c32f410387622bbc081404b901a012c42f885710b6156c3af81630fca198c0b2856116062b4c1b3810d8122115453c81350a56043427d819d035d012e42b87e50122216c3af880d0ab6058c0b2804b16062b4a583c4c50a9d0bbe22f82ee891b12342a7485382ca29e2310c6210761211e01780888097198c1b38369009604d21bcc4fd06f214aa421c169070f157c1c3464d812e116432641978472065a3f2c75f0fca214c42d8843083a018c2b38169108e154c1c3885e90a71f9442b885b0ebe2c2442f8561160e11544294b078ab6056c58383ae9613056c2aa8b0510b62c1e581880c960b0dbc2aa83ae9607187c31c85830c322b1404b8459157217640c380ac90a7198c1b3836b0a5613f4429422189ee0882580c06101592bfe27e8afd82222bd257dc16300c20d3432dc3b115de0402046c08d01aa04ca322c5a90bc9170654383b0888b2b142bf419789ee041c12f836f0aaa05741cb86190c36173c2c886350442087c094812b0a3a146c3228071085e11dc05984450c5a180c2e083bd032e06fc25c845d0b3d16562ca865a8caf195c1d74af9880e05ea57bc4110549) (ReplayFast.packedGroup 6 0x12065878ae50da502e624080b88d1f2fec38643cd870a0f345fb8b5b079b0f345f5838507a21a34378834f0de90f465f583d1069a0d4438643d197d61a5c1a5869c879b0f345fc86fc879b0f3437686b10df50f361c483cd15ca1b321e6c6fb07a60f141e883cd0d1e1bf25fec15f00be1112572c0d709522b925fdc3490d2d2fe61e983c507a20f341c286fb0d1f0d3c3474bf78d2e0d1c3784bf58dda2d6e1a1833f0d191bb61e983c507a20f34347834d0dd902be2ed80ae958f080c13645b1898613aa0a8c1510a9d070626181fa817302e410b81c10b622b1a571c5e70bb62d6a364c10f045919062aa864080372b8c1e28277079a09e400d84251385006e1e283cd0d92006c5fa8425145706340c08a2a97eb2fdc5cd46c997ea1b245fb818b13952fde1e283cd08491b26364820d13392fd6364820d03120f141e6818d084a29325f9c31f05cd2e5e03a8431172d1b9e04b816301551ac61c287028d4f1a9c37386b08cbf155c04c84570836197a32dc0e50686196a4eec18d13b92fc621e846c97df051c1364bed970625bc28a8a1a8e0f0f4c1e2827704fa0c945f683228dcf1b9c3884703804209dc009827d064a0c8c25480da8dcf0dac383446b88d6018c3304197832e217a094c7030dce08e409446a78d4e0db41b787028d4f1aac1b486a697db035c25645278696149a5f5c4c109f1147611c851c886b10d41a8834b0f4910d641f834f0f3d0e561bd8394886710cc21a854e97d3114c22683d897c315945f043398a860ce226bc10909ad2f9e0ae836b075d2abe5578b18956310742ad834d1561173626685cc97cb0bc45d54b43977617b258ec3cb07861082583c40708490a8e17882a28b5f038c58e880c8adf111c2d78ac68257041c11c812a89af05741b58ac90ade0d621d1c83702ea203a186c073168504ee1d18b068227044c1868360815f0fb45ad40a9815204ec057435b875e15bc1ad4187830a061c26b4acd89fe2b32332c66515a514062b28500888b05d404b84590bb211140564be3841a1f925f0c20f17bf130c2774bdd869a0ec2599c4590ab62ccc5854bdb8836063a5ecc3c90782108a5ebc3cf078e108a5eac8570c1a1f925e9c4c303f92cbe1788b2e97a310bc2234bcf83560b9a55dc4071575166e04b859a8a0b130419a44a7894e127c1ec4115822a14125aac50916a92f3618283608a03083c5a742cb8a020f641658364979708345674881890a121c4404bc9822e1424118458f951a2ee2282c11300450826104858e8a03140428283d88cbb0fa432e44c5880613141ec4bc3873a0e645e14bc7805e2ee42f78284978b0e741cc8075086209ca307cbbd0c1e2efa5e1c5eb0ad617cc2ed82bd00060a125dcc39d07322ee2189c31311b51976142865d178311d41cc839b04e92d4e1cc839b08ea2efc5a98274977f0e641cb850f06e12ef61ce8399085a0aea5ddc60906a92ee603982bc976f048c5d98b5306e52ed6091837297670e641cd80b506012ec615e860f8bce183a5d7c04505210b0621682c085df027c177458f86a2163a59dc15f00be2cea5d5c05917552eb63cf805f0ea92eae20882a297530194031871a8677132419d4ba7891e122c2a74483890a120c2a7430b8a020c2a5d2c4bf097a0f625d1c565042209445a74ab195622ae2585c55b161516de20d8557012e2ae42db8ab69717130419d4b4b88b2025c27d477396b210823b8c5630765175e1958b4b0649117e2ab8b8a85df117c17785d7036d18a61ce826308be18a40db474789fa1d1c3b9877109462e362a0854709d51dc627e87470ee608443ac474789fa1d1c3b884590eb2210c3b7825309fa12ac296836707261cd420d8b368a4f155c5c640f381e6215c54a860d0a4d2e3e255852c8baf175c2de4b77880a109259bc55b166d2d9e45188ad06da1fea235c41d08d52d5e2628b76901b08245ab47e5899a2d9a306c4110fc90e56406860c81bf038c06f410d872a0432535cb8f14d52e86445888706d61fc2577c16115dd2e7e2008b9d87e61092232c40108c901be0ba806e951305341b14a2d8c22177a50fca690306287a4b7c96f031a0604516440b881605e2505ca0b0302264a509c55b151211b24b9ca13031205fc4b94a13934606045094b9b9396060c4b64b83970628bc0c089d0970706340c1897288131024179846497032e0c5c04b99883e10743e7462180ea18824b7c96f030627324eec18113b928560c481811429250e4a1818312a519165538645163129ee1f08a7a942328445cc818b02fe25c25cccb99134128460c4818d030228423e3c2530f8d2e660c18966972f176c2f382c0972b25fc0c189629437286c4d8818312d1286e0c0818d14352e4e2008b9187de1092507c99d0302283a59ac55b166928160c6818114092576018895c971f156c599443b841210ea5c6ca6b08322cca5c5c41908dd1996332846a8ba313d4084836d06b1088642f85d104412dfe1fa8b308a9b153421b819d16fe01dc0aa4b8981ae04da231c0d708c52e1e1718662970b09241194b7d84ae115456645178c6a145a2e2c2570b890a6e0e18b7d04610a5e023829680b70a6c02d40c181820c8a5bfc07916fd20f6422883f06d220f25c1cb8305660ae44d34b8394b20ad44d84b8194c6295415b89ac96ff10dc0ce47c190ae1efe3e087be8b2b))) (q (ReplayFast.packedGroup 6 0x274022845d0972110c55b85bf07fd0f1e00f816b02ea27620f1c0ff02da01fc0f1438b8032004411a827780ce2f5c13b425381fe05bc1c5420182da006400882010e121b441a4806708321c2c5eb841b12fd08060b7816d01fe257c00f82530dd219d422c855b15962b1431b8bf10401094e00c801100ce007c1e3816b079e05b420c896312f205d40c1817f04a625dc211820f06921b1a20cc3c702d60f3c0b68a0508460d24337805f0d0908060b681af01fe05ac1e782e305aa0b7c296820108322af4502441981fe14340b6898112fa25ec559438b89560782128c4310add01a60348968846b05bc0b5825083f3052413640ff803e05bc0b581f9083203fc33f871502c6156c5818b0b0d3e017c1a184450dfe173437140ff840207e420c816b071619ec0b184810e0a08d437483ad17ae09dc07f851504720d9c5c186ad035a0f42240c163078e0f3c1b480ff08460eb61a486d481ff15540b58a110daa080c1a4820d0e261a6436f834f01fe0eb21c5c20103f2106400f816b07161204508866f041a0d24339867d0cd205d420d85fa89030f1c1e78423069219ba236c09107a10e2e00f84590aaa05ac04b816316062b4c42f8b0d06ce11b403f864d015610f42c28bed0c7a0e2a236c01f012e11640b681af087a11b431e8585037e1a4c34083d182ca1d7a128c20f038107e60fc8715003e05ac100824d0dee0f4420e897102ea1b8c5e586d683f30f1c1e781f90402109413b424d878e0f3c21241f983f2094433b805f0d1507e6567801f03f20d24107866f0d0a1b54363815f088907e600c801100ce007c0b58bd7049a07e433d867d083625c40ba8673179619ba126c01f02d61a6434d841b12e205d43448bcb0d0907e65eb80190022019c567816f02d6057c0fc82130b9a1b54025855308362cec36541f982d62f2c0fc8481070a25bc5f6812705ca0932240c01f02d61ab435784810d4907e600f816f02d605b40fc84d304a6135436f817512ca085c4b144d5803e106c22286e084a705bc0b6825289a7007c0b586e90dd61b64240c41b16f1106633c869500be1c3c36883490e1619e400c80110e12154c033869502be2f5c0b58a110406007c0b7841b0c4625c437c81750b9a1b7213bc16b04ee28421eac38f171d0d260b7821106910e2e20a846e869312a40f0425180c60194334424d82d6092e4ee894284030064008806683f7060c4f141f982de05b412686c883c711540d7401f83f2007c362825704a21acc0f1841883f3007c36284ab0d65007e359825103f61a8412a86c10aa6007c10086b909ee092c28c86590d0619b40af834903f21adc5d186c301fe0d3c1c586be849705b421e8091035d07ee10086b909ee0d24128801f03f618d4360824b15a90d260fc86b7040a1a0a0fdc64903f21adc3418251003e00640b5801103f61acc108824f0d8615442698067082a286a0fdc68304a20064008866d00ce017c240899283f309440fc820f03f6007c10683c707aa12b413283c702d60f3c2118a1e83f71a0c0b7816b0b9a1af40fc820f0d860d2412880190022095c336806700be26b20fcc16f02d607ec0fc8543029209b4240c24f0d65094635982510d06084436182010d7205bc00c816d002219b403386c117ae017c20d825392fe085c4c64251846e080435c816f0d6607840ef84ab0d8a08e4129401f82de125400f823704a2078435942518406007c11b849502de1acc0f28211041a031c12886b684a7035c35042518d06038c36182010d7200641e383cf02da0044336806700be08b42c585c7101a1f2c10b8183084625fa116c15f00be03ea00fc6b3003e1a8424a816f04a2035c0f2401f803e1b1411686b304a6106600c83c702d60f3c00880670846286a116c01f0d8a12540f186b2841313f45be41e382de084412981e0803f046c24a816f003e004410481e301b6084411641e3892a078c10886b283c705bc0f186b28413125435986830412092e1b3836f0cc61afa116c24f03c10826361824f041605642a882010d7205bc0f081e5041a031c35b81290b2603fc1a886ba840305bc0b686b3048208b40a3822f0a8209b4341816b029a151c10086b704961b1410886c30aa219b4360841b04121aea11ac1170469092e0b7816d0496257a118c5470a8609045f7823081ff12cc071858d0b92192c07f880d09aa031c56c43d3911e1fbc1b6888487a319fc03186f685631a8c368836b0d9d08d60b7816d0a1208d2154c2a9134e0ac452c42a985560aa44d843cd883a2cca1e2c3e905090e3617b82fa868b159412a8b4e867b130c0ff427d8aae1064104427b8416012a13cc1630ca509de1328a1a825308e45744021845a08bc0a3854104d9006e28b861a8027006c0108277002609e413d827d079a0d1427c83370a86151c0a483b306be0f4419183250252036c25581dd03b61a9c5638645148104a613e83cd04ee0c9406b834517d6012c094834f0d0d04a613c827d068a0cdc0a483cd09f2150c1d98277064604a438884ab0da504a61e6827d04ee0d1413c8337029213e42a183b30d2e2fac3868323067a0c9454080c7092a09ec2a3835f029a0f4c1e2850d0aa21c1c35384ad0d5607740ac823102510d161e68bf5068a198c37d4345879a0e34381834506920d1c37a43458d3a0d14346438d879a1204347838d0e0d) (q (ReplayFast.packedGroup 6 0x290c0c68994845f195411789948ccf0d1c3f7450b8872142a0bdc23502f50a865d582a08cc30ae44db465f86422fca310c40500a517be2f786208abf191451f440d8abe283a150c7e5053e0a8420681fe8cb3130415244f189e2062c32c4185830a0abc15a8a2089a31ee420d87ba894f017c0af865e893b178426884a6893312741dc84988cb306244e5424184820c8a0beca8502fa2e2a1b6c36d0edd103e54a8a85066a0cdc207817c8cab0ad415389968ca72f540bb860d02f203c419d464f933e143c4d140c3818608ca326c82f040a1e7a2eac565169d08ee06785d5047519265548a748a5f14bc0cf8bc887ab07e42a7425b84b60f5205cca3714e229bc05c8a348c8f191c4f3812513ad191e093812114010f5622a83d48c670efc57645638ac62f7a314c255026d188e3ad871b06861d5a302c8550f4e0d0c42544e18096107c20d884087a309541e841e389c2078a228c451097914a62ae85288793052c17b43c187920f0421240cf8242033a2a8c64514a9153e3228a728a07107420f87fe801f003c57044db8f42012a0f1c4db0866078a266c3a70a9d08661b5821889230f9c5e841c58a060712230c5570aa1117e2b0845e8563083c15841cf8922073a1d7c40f07bd03ce26680f2818b0314194422f855e28f20e2c1c5045d0d1e3c583470fed067603c819c8037155400d83ae827704ec1ef417b88c205ea2fdcaa914a9043e088810e8a3328ac5cd410f82a2043c28c45cd8c8a269a2dfc18902fe25a22d7c5af0b77062c0c489b08b5f28ec0c689928b2b256c0c089f08b2726c415689a88ae705fc4b5456f941a2652278c4f11499157e0c4817f12d90f4e11a817883f30f4c0fc87f506d6222208ac11506c108a64d7818d14c9073e11480c3039d027e04f862889931e540ba87ac8827132420941fb83f627622a8c5590aa222b22a7c57306de0da43fc45458a961514275453f880a0cea273c1b709cd14be2848b608a3310cc285444f889e1124265444388862c1222bc56508ad145e2b28aea80a7014c15244f988c205da26ec2e10cc504ee09d84c900d5123624689c28997132c263806a89ab2bbc0a240a588460f5a03bc077014912f60db84e885530aa425e8a5289a727ac4a789e4898b151c2a084e8897b296c15b89a8897710d402540cf805616242bd80ce867b0cf40ff8403084112e60168b2c894f18241a9448d9002012a238c42303950b261a388a0845708ac0ce42418c8e11c454e407d822a0b2403e41f986de0da43f641bb837616520e1c1c3048207e2241c3ef16ed12061f6852e88c30154028815488bf13fc123852888af130c25d40998132115c27d439f898213ba029c39f00a510ce1cf8432839b0e7c0e6445d873e1dca223c39f174d110e1cf848288630e7c5ac4423873e1232024c39f009110661cf84dc87ff0e7c32740bb873e02ea1efc39f0a9d05561cf815487b306dc275412d873e04b405d43cf87be0a121c5c3cb071500360068604878f179c2fe884884ef09dc1b783690fbd036e01c80da875b101c5ce438b878610921bcc88f05361ef21adc4e308510d2619783a0861702445ba42d7962e18ca165c73b0e6a0da439b429b86860d34441423184ee21620fec55515f507e61068231053607f42a081f8856315940fc8bd285072e5c58c42778fc20db4427425d898213aa02bc55b08dd014e02b805284a7156c56d4249822e14241248b72849b15843e34235873e2b7a10ec0a30045086e1c7852c843304240ae835a8413058c32a420186ee0ecc0a48b0883d3057c030866108bd004e0098be883c7004c25341bd80260b2a0ddc013098904560098114836f004c5d2419580261182076c01301d9008e009802280d7004c1ec40198722216a008c01f04ca0064008806b02d609345084193940a2e520b7c02f050505160b08bdc821b058455840a7897a029a07fc37b061503a612e810c814f0f2c5b8409d873603a2034c05f014d007e00f80ff02ca158408640678abe0de200fc0ff108605bc0b680ff12be007c131816b040201a4033809d0dca1aa433c8219042e056c0ba80970da223d41a4870b0b5e1a5204ec09d03260e5c0338069040205bc0b680ff12be007c13186e90cf6086410b80970daa0d2438985af0d3102760b6801f08b206f40d7807f013a2a1c3358b37083619bc1a4867c813b03fc1b38b7d0a5a13f425582b080cf019c36e809d0da1019e03386df0daa0276106825280cf156c0c9801f00ce19cc3638b0306922c2c370834f0d11019e0b7801902d600442e6823500ce2f5c04e8a11041a19ba04ec55b003e2c0c3df8b0a80d30e2c034809d01fe1a940c9801f0ce61b7c2ad8b03075e2f9c1b382090db50276034819302de05b407f895f003e027433a86e9088a0634547409d803e027422c801900221b541a48276813b05bc0b581bb140e080410e821b003e06540348193072e098c0f181b7013a16f42dd814503d214fa0f1c0ff08aa05ac00f8201013e03fc286816d035e28741f384470c5a18cc2f385a90c422a9c50c82d7142d06f622a80fe837705d400f419382c60574335409d8ab2156c1d6871280d30e2c36e8201003e05bc0b680ff12be1b940c981e3078e0654333850d003205ac00881ad02ea281c50e81bd037601a41f3801f02ea063401381710b42168c2b483bd0c5e) (ReplayFast.packedGroup 6 0x8d60168aa911fe244411a8a96815f0e641cb837080b3016449f82dd123a0b4c49682e511ca2ee42f380ae846b2a6c5e24227805e0f941424059846a0a3448e805912460aac557804480b3089c472828d123a08d41f38283178e06040c6892d11fa016449e4283846a0a3448e82b5126d01161ce839b008a0aac1484227851a247411a83990342240c49b82b50506089a146c28d127a0fcc11a8181160e23f2146c18d046b01b4463422785aa24b2112c1ab026d07ce4e181f305660fb20f9c1f3055e0ab44de41f38cc229b2030c06102be187430f858d0b0604040a080a483e305fc0c58a2e81e32c241828a88806f013c01b40bf86de057442f8ac3025502960af8b0080a709a40cf822500a60a3417a80bf07160f5a029c4e503a2106402984ff014902fe0f881ef07f21532052c1d1017e07cc0528053082603c2112c1d1017e07cc134823503e209ac58e8bd9168e089c11283df02aa0bd42324235963a0f5a0b5c4c1161101ae1fa816b09122dfc035851f0a4208d2265c2c505ed0c9e16d8326875b138402e84cb13fe13544fd83ad0b29135626a84e180da256a26acaa113f913361f98b76899701b40c6895a898f01b416e801513ea06244ad4217842e01d40cc44a785c60caa250c21704a107d60fa84f8830f2d7430e864b069e15642e584b3030e2232215cac50b8e18ea199c20502ea063a146c43708c9091e1f28aaa81a3053c06841f38a9607ca0acc2471599044e0ae8158814304441bf801108562bf416282f91126152433781131116155417e830501421da443f82f702c60a3419987b88143052c04680a0891f045c2848b8487a30e0c04883d082db0ecc57f41158b7e282a03dc16d162a01ec08a42a18542215a246c4a908ad015e056858700ad122e1278ace88e30a64282446b899a2d9a1b6c36f06d9071e1fa81c688c7077c19081e083ef151c2a1823503ed07ce2a181f308e111862b2820f0b61101e1a889ca854715641a580630b81015602a8a090302101a02cc0590545015602a8a39031a101e036899080ab2be402a840702f210a41078bd288bb28b45524451931e261c2888990884718fc17d43b38c3e050456041e9812e11640f44199885e06621d2c02f074a211a151c405054508061bb830504020ecc2a38b5e87db0ad415389c483ef07dc0bc422f883a22c2078c42301e20f7a115c18b031226f20a8c525045d01e603c8151087208aa15fc3ed14ed002e00585f9057d112e10a8b448437128c10d44338b260ae41578a5a82b3056433544138bc607cc5e444098eca05d43a643d58aaa0ec21d7c84d06862162152c2a500950d1e1cb839b073a2262187c31506c10c260bc840b15a20eba152c75b06821d5a122c05f0f4908be225852308a10876048822e80a301440bb41c9848a214a096c3a7043903561a684d481a3051c09640c38122118a011c0d501a2008a047c1cb0186072201fc08f007d04c60b0866881df0f2c26380ee8233150c08c412f85ba005207fc0ff0cce1fac1a18784809304c409780488033059400c429d86460304187422f872218a2109c5ef02dd078e4c486431381071e28f852108b90306060832a838b14dc509419d8246049c4ff4135826a29e40ce413982720ca200acb63002906de3b687bd10f2129c449410f93a6060451840d3831a2ca2049c18312ad005600a806d035606b421e80d30422083c17082fb08a60b4c05c810f09062dec21282f70126054c53f853f036e2aa432c41b781fe188c302815b08d5043e06982fb002a083c169844d08a60b840d5826b04d2115403681ad170202e400f81b7045e139c24f81e3032a104c28c810f12de049c07fc347069a0cfc3c340d3802a08441078676817318340bb840b00a20bda03eca8102720c9200ac0b9035a06ac23182d305c2114c036801f05f6071c00a81db0942004c0ca803f003e0c9403e87bf05320c2405082f680fb10a42fd864900fa08bc28181270c8d01f615287e70fae1fcc39985b70fe1005621480b904d20bec16982e108aa01b40d581a3035a118c229801f06560c8c06980150026065403e40158796071407f8307002a118203ec32b0646034c06c80a105ee0a7414c802300fa0c3a0e3c20d0173115403681ab034609ac17d8429042602e40e387bf09c219220e3c29910ad02e600f844d08a6132c21482d305c2004c07f83d5038e03cc3df8433166212142438409138602e2219c0f3085210cc07987bf107a153a1eac4290916121420487c107a9122e2148323091e0c1c20484618f7e0f564e183d488670c8c247848b0812123210ec4610aaa156c45840a181420872204c43308120f7a2a8ca170302269a05cc5510c8a02e2209c299082519de403879f10821d545fe882e8ceb25ac0c189bc89270fac24981708c8f250433a8647056e280c09089ec8ceb26bc52b82b714c919ce20d8ab88cdf04441b0438d85a60e32336c9c1030228a232cc9b90302288a087c10f0269073e0bc84f9039e08d22cdc2630b35134e2e9823e8477048411d42a58c8a191a09dc8590fc208e441d41198a8e152c09d4053817e073200ac2a500a6005408c422f89a608bc4a982b3129108be15a82b913d1028e117899d014628fa285c4bf0cb103c6113850a80b703c402d40a38556291202dc0a300b519ae0ad87268cd3058c0ae87168cab)))) (q (q (ReplayFast.packedGroup 6 0x1f4027827f0a760e6409e81430a6a0e5c17382c5110a02be45184fb0edd01f603e8399072e0e7444d8347002a013c13f82d1060a0c9203ec399072e0e7444d8111068e0e0c5e64015815e01f4027827f00520c7c18c835f06c215040a3865f002a2afa057c0af00fa00a41cc83970cbe228c0148399072e1dbc18c839b113a2a544338885073a226c38087c504fa229424f8471002502be014831f0cc501f605780c7005212541cc813d0a6a0e5c18c807d152a198c07882f10a0a0cd419b8547029a0d8c43388a50f8a10ec1a8888481e302bc33182fa816308042a180b080fb198c1cc839b072e0d1c162889c809f002407c804f00520c8418d82cf05ba0c54078813300f903c61cc8397125223ac5db892480fb23cc495829f1271013e027891900520fc458388f7085200a4271817f1209013e0b380f9001201f448d8915057222ec48b82ad121e013c1698911053e2b9c47440b18a8203c203ec167122e03e4004802907320e6c1cb81a70ae2184c03e8373120e046c09188e906320774489891506020ae405883d6834f03e4004839d0bea2cac488818311ee24545f282ad121d059e0b382e11235059e07c800905a22444099c39d1656179c31685f90afa14ec09e81430a6a0f9c25c84fb155503e61ce839b072e03e443e82f910e503e602c81bd11d2002409980f9122e048c0d340f9870a04cc02c81bd11d20024014839907360e5c3f788850242241c182891512262ecc2ff860706aa0d4c07c843503b22412099c399072e04cc1c4837f110904ce02c839d073207540b3813302220be443a41d580b20e641cb88850222059409941bd80b200a41ce839907360e5c1fb81d504e60d9c1678275110a21dc43e86ef110204440de819502660a641e4427583aa1a440b38133022200a41cc839b10f60c5419c857484e70164014831b03aa046c00488f100560b3c4948bb91516125a0eac009059e0b6c14182db059e0b7447888f311d62ee42fa85710c12184c03e83ad00520fdc1cc839b072e0c541b888ed11de1434139827506a6239c23984cf03a90a0e0148315034e048c49789290b1e2eca139c399164a18042f982cf177223aa0d3c39d072e1fa417c87ee834b0fc45bb407d87320e5c093851506e9016602c807c824b0e741cd828d052222ec0208ae680b30164092806d1175049602c8029031206044828abb11ed01f602c891900fa063445d407d9232060c54f88f680b30c84014400980520164464800906422352004c059119200a41cc828311ae069c46d81a50012075c4678b411631002614188d7024a06940d388db04fe01644648029073a0e641cd8b190bb6179c2fe8b2504ea0c0446783bb00122d1403e8273162a2a5446c82f1112d0a0e141856b0bb617b42b888dd054e0164464802907320e6c18c88db04ea0c041dc800505090a0e02c88c9052e01144658a9f1165069646e82b3056a238445980350349069e02c88c9063200a2092c059119202be18f802880b3237414388e3034e2354019805911be031c014839907360e5c192848705060bfc2f086090c260d541a980af06e603e4267850d024a234458281d911a50a0e0d3828311a90a1e0d388d500660e6c1cb82870bc2182446e82c306aa0a0e159828311c10b0e46e80f700da22ca141c1a711aa00cc15a82a71166069446b423585660f3a0d3c029062a236c5d986010be60b3c46c8bc5119a184418d88df07320e5c1b9812511a62ef40d388e2834b2cbc46c82c30906238a02cc2e105a2238c16188d880530a0c17a823511c600a402c81a511b60c4446f860f059e23620d2c05907320a0c17a81a511922a4430085f3050608d417a88e300520b3c5de88d8834b0a0c11a82f511c600a402c81a511b60c745a988de86270e6c1cb80f7055e2d0c14642f585be00a2146c39d07362eba0d2c31700530f1414683e300520c4c17a82d503490bd614683e3078a00a4189823507da24e20d2c05907d22a942f086130bb6179c11a8399072e0bd41b8892b0a262f1448681a512010f8e02c823512360a3448b860f12220a0c16a88d4878b0a34141823500b20f1446a891b122e183c16a8910878b0f14146823507c624e401a83ed85860b5449443e3846a0fb402c803505e90f16146803506250bd61f482f4862701641f48283046a238c46f82f588ba2efa161cb3917790a36141823500b20b8c16888e311aa23645de85f50bce15c42ed8a9911922f04189428385060164146802f07c62d245524283851a016417a83c5059e0b6c16180c705050b0e17a83c5059e0fe418b88ea850724a44758bbf05060b0a1fcc3c505ea0a3402c83f9124a2f043008611177e0b6c49443f9859e0f1617a8911051a0f1402c43d781b622ea1e2c2d1122e2efc454861485eb0a341ce8b2b115217e214bc39d07360a5a14fc073073a0e645d883d6851b08d4146891b059e24ac0398235051a246c02c839d07320af42fa85710c262f04498831711e60f5c1888938851b08d402c83e9005e24d414682f5127624ac1e28921165e0a7c4628931056a19721e2c23500b20a9c1e285db0ad601141f6c06d11890a7e1ce8399165e101417888c5053e0ad41828874851b0e6c1cb828c87af0e641cb8bb485eb2b8c5dc428d856612741e24235835a08d402c42838b52185211ac1a305a60b7411a8aa911a9) (q (ReplayFast.packedGroup 6 0x28c254871a81471054051805709521e3a02bc459012e015a051c03515ba028c1ad840c814700d41ad804d159e01cc17d84df04da052c56e83f116f6109420282f709520b3c0c2864c80e712a41ad806d039a0072026c24304ce06ac0d4825709be0fc45bd842503120dec2118103058a053c18782e6808f13641ad8b12806b13641ad83f1160e07fc07581490382137c5bd84a9028609b2017c0351565007600e82e1134601cc0518945009a011a00ec073132a028c4a2802f133e00744d182d3009a26640b781ab0bca264c2be830c803b01cc0518945087a0074173407385b60b3c4cf80731331028e4ca82e505c60b544d1899f13320f940d481a1132625dc09f851509420944003844b130901ce19082df000e251403e8315133501360d280a2803b0fc416782d1003a2ddc051401d803a0b4c4d1401d932a089c2ed856b07e22c1c4b3842916f60f0421283ff080a00944cb834907422cf44cd832d05d20c641ae82cd003a175a023c2d113320fc45838967132a089c2ed85e700e60b04595842d0bbe18bc2f2857d0ad60f94017826f116e10a45bd842507fe0fec20284f3077a265c1d28b2d048e02f417682eb008e0e84084815b0aa615a407384b5009901f605a807c828b025c07040d582c605141d980d480d3025c034428584ca06ba0b3c37902ce0a6c164415783de073a0a8c7dd0fa61f8c39883cd0fc1043638d810d10861d6a086c7550eba043439e412584062b3c2ea856504da055c092855302a20a041b7828315a62c0c3c7820510050a0e3a882050e350a063d28205106505463c182050fb504963d38205106900262ae800917222e4c25f812509d5002600881ab02a2002213fc4550726128c55a4275832a0e32139c56507b1096616a82f6844b0594112424d88aa095c10d40db8eda223c027889280932aa44dd400f801e2b9c02480da846b0f9c53d422f898212a42b2821109d508960488a78844708bc44a42018f4a1e0c1b787a883eb067c0f341ed82c60a8a027c41b009d07762ab867281a305340fa40af806a02ba01dc03b01a1076627e837d0499030e12c80c281d305942b080e883ab2e6426841cd97522eb20e3c259171104ce0ac80f2804f109c0d74005886e10e420c4003826601b4593832100da04cc1748b27059e009c18e8317005a25544a58951129a11d4002800306ae0c0c54682bc826701b453e4061869a01845b2408985f60b1c17b405d8a3e04ca004c4a300110096012806d133900960e38a4d00ba009402e80890abd071e20a805d09e100964ce83db05be0b3c214842513be0b6c16e8a47080600945258a4f085a07642b284ea811307740e381cd13be26741678a4700e60094190831b000e292c09180890af20b742f38a4f05820d5c0ea41dd838e077416e8a4e83bb29440e381cd13be26741678a4700e6009421682db1496185c318857b00c602120ecc0730642001c09180890af2179c59181d5862a29220e3c1c7133907364ce82df038f28fc1ed82ab056e29145bb8a4c837b0c8400341a78776124a058c37701610626568843082cf1f0c19f87cc82870f7c11181cc827f00c458f412d825a0ec209ec3c905f5049e27c81110611015e0b1805680fb00ac091807c800f049c09e89f900da001a09ec3f3160e27bc0c0806d12b104ce29083de824f2aa44fb411b82ea176429c81ec8207101421884cb15a103e61918447053903d627484c509860f4a078c653142103761938328815f009c4ae407d878e15e424b405985960db43ba836b0ef1013e0b1855900be0d3c1058a6b15fe040c29e8141027e03d2000c0010b3501360008626808b000406e40378002165a019c0010aed00a60008598802b00042cf4009898a14a2003c18d12b100060008007080a00a41f88424800f0024003818d1265002600388c1001200060038001123d002601b8008800f00540268029000e230c1f8803311722c1c0bf88b48067001c00a804d00520d6c4614015808a00540198b3f0469013600480370002001c03688bc800f011400a82b501ee001a00ac0010012005416f890e802b03c40048015006e22ea00ac0f10052013448c801509c606244824015802a00a2026c04501ee03c41ce82b9009e013448882f10f65013e02280f707360e5c5dd85f4809b2ef408d891a808b0024554804f1552016200ac3f1080a1082003c39b072e177458c400181e20024000891501f217c42b68297015e01f2000c00905aa046c00085eb0be6001c1538935177a249a003c56b0bb6001c2f585f3073a0e645e183b70575001e140892a8003002416a839d07320e6c0228297002a0a9c148828f000e00041da82850bb6179c15e88bf009a23e2092c1c70a3e0ffa08dc1ad001103e600482e505aa246c5de891080fb23a447b831300f903c616f8008815f0a5c47b812500120abc03ec04d1175013e16f88e8802b0024460804d11f5002600482d10cc601f2004c009002a2ee42f385db0902013a00ac0af002a013c0048399072e24a4475812306e6184c2f08480815f0e1403ec399072e01f4442853b027a050c29a80ae80fb0dec027827f05f60b14173807d0a7604f40a18535072e046c07c80f10fde1cdc27d87fa8237013c13f82c5179d03e600a80091212131c14f890a81e300540048121024e23c203ec01500fa0b84112407d8722) (ReplayFast.packedGroup 6 0x175a047c83903f2297451989e10426295a035c4dd05f50136035804d011e072c1e58178811f01ac00b804d02ed01ae0d1812f00da2844026812f08520e2c0d58035171a023a026c0b1025e01342b180b7070e112405080b5029201ac0ff40b7816204bc026856316fe02d609782dd05a60b8417c82a104810136097804d085102c6058812f08a602d4583833d0fca05340a481530c4210a42a2838c816b02c409784ed016a01b4097860d0f8213c205ac12f00da2842058c3f5006a11545f08b30815f09e4585402984c6025c01440798f7a017c3b6405d806201e2008c01100b900de00880368157004413940a380220462050c011089d027e00884bc813b00440dd40138022004a046c01101d901ee1bf846c80f30b5c248407180e200ea01fc28b007d01565088035142a01544d2405d87ea2c140ca805c807700ec020c003085100ee2d78a1b007604bc4d9806707c2183402089471506168c3178aab13560b3c15485cc80eb09a403d4051825e008c14240418c1a010416f85cc808310cc4d6403b8b5e04bc4d9806703060f8450d818b083a119c2348417083604bc4d9807900a2251c4bc842f0c1a26a4134803d04d6261c01d8211041a05dc1e9804109e601d42d08aa7011901d6138856b077a0a54149847b013a027c40b403b84e2012c107817709f20f4c020803b09e60eb401880b302e216842b58569052a0a4c03a809d05de200a03cc02303ee012c1348565041e13e4205807880a301fc21e8284804707dc106826904d601442058022811b0b7c4d3404380be05b45ae400b912a036c3de400181461fc40008871011a224c11c80a08003207442081c310c6002c055889304c6000444380a30fe22d8c44587690f72025c07180430c8102ae255845e81431ee4055800116c6028c5d0800b01421da2055c24f1081028e10e80d710810286036805f135d023612d884080872d8c44583fd068621fc117884080172d8c445876902c60004443838f112613d42aa86f305f62c341c882e90c32187c31287f1158a182c2c181090432065c2e885c3103a098c04b81b1005202ac05681b5008602dc040808308b6002a000c08d06ee05a43b88000811b0bec1bd808d1126222c37980a115e61fc40cb8870811b0764420407d825e284203dc20d09f101de07184b7002a11fc0f5407388f211f400a4071831a019e038807700fe01cc51d812f14ce01b416d8a6500ce04dc0ce807b14d214b428787f514c610cc3068a1a80f701dc16d8a65059e297c03383ad00fa0c54530406780da019a03bc9e315520b7c52c407380da16ea038caa914b1019e2d7812f14ce286c1908317063a298c5348a61081e08a4296850f0f1a10cc52d832f110500de088816b072a052404640018ace00042ba87f0800322443b4815b000221041278bcb0f72218c40e826101c605d43e58097006d008e068807902a900060b48567020a041c0848871110e090c2848001023a05ec214806d143500060b4856700ce0004082810710e2090c2848af7159e06840bd81fb004610a2033c1690ace08dc567812f00ce224c11c884110e20844247806d0a5e10a40d08157049500063b4815b016221fc3dc80e50002207202dc7610eb60da43ac405987d608d201bc5c9006d01560bf89748037071400d405382ea06ca026c563098600d45884049875e1ea201ec1ef04d209ac0e7401f84ca000a002c0710a0e17a2001c003006a1182001c565004609b40a58acf003e0e2c17d800307de120c13a4003800600d4002802300da2b7401e84a7035d00f60fa81cd155215cc2b740238422083c0028035000604e41088005006a000c011832b00da04bc26781cd057e06bc16c803d008f02bc0b8403d8b421694301862b007a27544da80551306085c4e4403d8936114424c402380da084400280350006133c0d08a7d039a2aa40f14005806a008c002856504ba09b40a5854505a2011c17b878d05c20e3c0368acf00060454206897302ce1444554866c804700d41088203000a10540e68461004604343b0875d0ea21cf438d855308b20ccc2d6846e80470d9c0638391070a008c401883500ae20ca011c0230f4e1e94547878e8047057c07180fb0b16163456285c70c3a046c404880b04a61f4a002c023007a00d4097852d0aca0014112846d03121092002c03d0006084401a80c100da198c097852d018e0bec0248004804700f4108803500060304185820f0cc604bc296806d018e007c1df83c305f6012414e817d00b60b9c163802300090126097846d058a2dd4173403d806a000c2b28acf04da09740a382fb171a151457a80f8800b07340248201046207e402c846b0ab60352001c4cd000a000c036856505be0b3c5cf8629007a2b3c09e826c807b084433182fb05ee054c5c581cd128203fc0a8400580060014271831101b9000e18e800505be000a002c56507e6007c01a83c107b1000e331803d00da133c09784e3041e084429681af062e00140298269026a133456e80bb001a141403b807b000601cc0e6804d074625b2039c52d02ce01360e682771316190c4e74035806a10a2023c42302d20bea01ac35b082a00d40268acf00e6028c02384c90e4e1f243ca8459050217642528ac50f9a18dc2a98ab88147028c023c073009a00d402384a9040a049441b40a380da028c25487a68147))) (q (ReplayFast.packedGroup 6 0x2044e5404d801a22ac414877b012e018c0b180ad0b06187c09683ab0ac2095c1b3852b09fa229c1b580e90ffd012e458886f00f222bc3bf8a8f1059010e11586548073018c054403783c2001200cc1df000900560f38004800f00e400a872d000e00da00ac4ff0b89001e39480390e321164131824300321c9427a80070e52156c38b8be709ae186417e8015095e010c39580030aca13bc022c2110009010e25984b10e3a2a543914039800e1c5c5b181130e3e001c38b800f0e5a1ca45b180270e4d006600c803796c61c9a00cc00500321cb439480070e2e04c4013871f0486142408b82330322217c30c8ac504921c74394871908b2014a013c85f0c3618d42c886190b9e0dbc27b8239043e04a456a80050372031c24a824f03c9006600387171086044c393800d09fa1ca438c845900721cac2938720801f096c0024007818600165b1800f000a010c398827f000e0f4402d40078032001400381610e3500660038037159218643058027000a010c398873d08b209fc3b080870af2284c21f8441166a098c338855b082e0ef400c83d100e61d4c08587588087001401b80070e7a1164021824d0ec20dbc59b841d0ea9010e01b80050e7a1164003815d0096077420d863714d62cd421582a506d61d442d98758804f010c0258005004e1cc400380370ab601343b080490eb201145f3404d8086012c0038005004e1cc401b885f008b187c31c81dd0e79010e0038005004e1cc40ae8671006e156c126876106de217c05f861d0c32187c3a985c9158a18e438d82430e7a000c13184591572284c1ee8417087e2f843a8828300ee05d455b859d0366026c2da8198804f0064002800f0e7a09fc0b282550aca1404093807b0ea2016c0ba83910122276a007c04b000a00dc003873d0e362d7430f863903b9001601380050f52003c04b8037000e01340278bfd00ae02bc0258837082a15941078044804f003c0038163006e156c006824d00962c0c02785b715a62c2c3ce83670266136a007c005006e001c407824d004d00160038037001e0014013c04b009e1e3a002c037000e003c02187d310be187c2c1861d0b1a0dbc2b286b502c61e3c02f81bf0ca205040308b6b01fa080c10281210192200c00284c3004e2012030c34d100d010e0078007006e156c1a2878f04060184403400f8086001c0b180370a1a156c5818ad316162c3404a804b001e136c2db83d101e620c204ac007006e058c2ad8b0315a60954280807b10622ff43d14043808600dc00381630ab62d2c3ee4043800e058c01b855b1606217a002cad30c3616440b18005019604a201bc007006e012c3ae80430f4d00de3ae8037012e202a01bc007049a21743d3875d02c603842c1861f07aa2c3442f8605006e2142024c4fd06fa2df201bc0370fc5010e0b1827b0085011600387a900920d3c1cf804a801f012c003834f09b62d543d140078f4a001c101828104f61594261800f004f090c00184ee801f1e94003827b049a216414084c30eb601143f08027040620ec09d84f7020e003c04b8808801f003c0df4045800e080c1a2827b0f49009e3ad815f0f49003e022857e800f01b4003800f107e215420e875b001a0994047880900ce1164013802f80fe025c22c89d1050a06445418acb0b4a16f456285d30b0a18dc05685f7023e08fa013c855107e107400689d10eb602a44a9858505aa0b7c31e89c7137a17dc0174007800e0074007c2450eb5001e04a8007004e003c2ea409589760092003c06d004a001c00e80f70f49023e00f842880f3002c20f822280171ef4005888f00f2080c245884480f301e43b68001012a002c44782f9011d01e603680790039002e03c80010eda002c057876d012e2082005c00b0f7a0a6c1178844812b083c4328bfd1041002e1d3800a811f06dc44a408d97061444044c0d3021d020603280630e5501f618d89d2809b1ea402f8760805701b400ecaa9132a007416e89a2803b2aa44ca807d037a01f45548995010200740cf803b1552265409f82cf133100764bb807d003a26845548995009a251455685a70b4615ec317802b01030c6c4cf407d934a01344a2802d087a2aa44ca82db059e193c5598998809b2aa416f8994805710bc55489950c2e00ac0de89a48057048c0158b1a807f063451240298b0215fc2e48ac5023500161b78ad30c3618d42c886190b9e18942aa825f0a3a087c083812b09ee0884040851b08ee037c0148005006500e6251855d0701001604a80048013086c0978008804f00e4578401d86b60072009c4dd00190046288866c801b003402681a3035a1134229806d014600fc0138013060e2d5c0088b6e804f01b40d6800d004e01f401f804d0346104419d801105f5009e006806d007e114c22681ab035a068c02680270802101429f809d02a60222013c013004e2d5c00880a6809b0034036812f03561134229804d085201ae3df84f0807f036401f404d89521594001809e80230534549808c801b0044214801107de00340978017878202aa008c00d025e13b426e806d097613c2006c1ab08aa0b740978017006a00340358547090a2b5c0084017825e01b401a83f5009a1594256863301de05e4508400d825e013426e81a3004201b401a8b4f04da051c03582e905c20b941698365011e07cc179844307be142c2608017001a) (q (ReplayFast.packedGroup 6 0x2c012802b004e0d6c00840038c8a008c214802a800300141088265035e001401d8017004600040c8820300da000c22c820d005e092c5c1802d1506169c2d1857b0c5e00c40da85b9158a16ac31b803d002a00bc001800100da00e400e800717b6002c0ba884310c100f600081dd0ed500ee022800e802b076c0678014807301b45c18089003a069c551400d800a003400b806d049e00e40e98acf09e203c45a687be8073093c00680170072074401d81ad00b201b40d0803d002a2e0c00e805d032500ee127800d002e01b4009803b03a2074c0288a7d00b205c40178015003a092c2d2812109a500ee1278039095201b4006801714222b3c01d4039801a005c0368a11049e2b3c01c806d002e284401dc65300d500e62b280f48063025c04d8084805f01b4038401580da0052015c02b030200fa015c06d0ce900360068004802b01240c68092801b0034108812f03a60744007820d007a01b415f80470b4a174c01986450cda00940138511002a08f2013c06d137e0604513402580da154200ac2150189003600280330082009400681d700da28440bc851700290096019800d0082075c22b8015801e191400d400d8066005401a800d0009007e01a800d803612a4006401b80da010a006c00f0c89001e0068003005e001c105834f030e2d74012861f0b0605143b1820d0009001e0068003000e025c0f68000801b006c20d800308b20e9c006802f03ba29ac59a863d0c6e0d3c1b38585158a001c0ac8acb0dce064403f81c90f12090c57b401b805e000c22c852708360774535863d0c6e0d3c1a08585158a10ac00d87ab01e61ed200dc003000e1b9c03f84590bb205cc0178b350f560d9c1d3800d17c6093c0e38b8f0f0e0dbc3e14003807209340018031005600e412680030f36081440c804d0009000e5b18003003e006c01387970f2a10fc01d8ad30c3e013c2c1804b015201b43c8841d139a0e4416882db0f02271c4de808316722c82025c0270095013e0138b630f2a00bc00f87970aa602643c84027804e00e400f805f0055009e00f815f00722d8c00685650006080c1028345000a093c1368147009a20543ea8813004e20440cd84a90512027a026c0390006123200dc03900062f8400f804d00be00e45b1801b10260814015c0450055006e00f804d00362054071820503fa000200dc04f003e01340af805f00722d8c00685650006014c1b7885f004e006c50986510412187424a85370282163432b823b000a08b410880f503e1014e3ea820516da1f5a027c04f0071013601c804d0f02013e5d18004809b007c3cb8b630f2a0dbc332841d0f2100e601c800f103d000e21480030067093c002401f80721d2c3a68b630e9200bc126874f0066007c001834504861cbc01387408067001c01c874d16c61d24019804d00721d343a58b630e92156c02787450cb6080c5a68004809f1d2c5b187490ab615941cf8be104062da439f403380661d0a026c3430e8a08bc0024039807200cc026805f0e85013601c804b80661e4201dc36f06d21e041e88792807300e4267800f009500e600288430916083401c882b0e9e20643cd827d001500e62458039025e133c036842913a2003c13286450076145428889bd00fa273201cc4cf083e00e2025c791103e1d0c000804f103501264f9818112c100e640f841b000100c63a7805f0f3500be0b18161000d005e1f98035011e005c214402985f6284416280b8803b023450d400f80660014007848b00da099401d8031085204bc4e88005041a003c00e884300521dfc204851512e227341718050805301b4132803b006210a40978005041a080c007801d0052210c01c8953005e1e64416815f0aa6026417c8822807301fc01c85810afe16ac562818f02e6012c04b8ab700921eba025c82d05c62fb2024c15f16962ff42a9886e80531dec3e7815f049e122c5e58829040621ac0718175005225c4034807f00a100c600e8005001e10740ea824f091620a43bd8bcb0406025c43580e30052029200ec41f085201b4024801d025e274401889d3000a003c4218265041a00ec2888053009601340af877d00de1d3a029c0070f621f442db879a809b107c1a8804b01c6022c08085330aae162c415877d158a05d42ec404b90da1d9c0f4881880930014024800e8063003c00280310093080c2454031883e00140368429003a04bc0ed81d313a225844c683e7006202cc0b885a70b12101c066400f809210a4007841f00da00cc4d0804b13960d2c3db820717aa1eb2025c00f083e00cc214806d080d0126007841f08520994033803300da003421489d1155226f416f82db059e254c4e689c7005a2c7a019c06300ca001a007c04d001a10a4007816504aa01b404087bf007600cc20e89d1072203a442d80c3139a03cc28a804a801f003c019c3fd0f9d003e007841d00922d4441387770ffa098c22c806302b6111405684fb10d215fc2988553115e015c305877702b604241ac803305fa0cc454a889e8093156c1a680490e721f640b18b4a80932cdc22c8798801f003c45587ff06d60dbc45380491161003e006800f0ab60ea4029873916961f62029c55b06ce0dac1b7805b1696014a02dc77f0e8e2df2007cb51104e1ddc3fe845902b613ec2a9800f115d015e02488a480a720b40248824809b013420e842900da) (ReplayFast.packedGroup 2 0x2600340368001035206840018019006e125401a8321000a006c02a8645001e00242458021056215940148308800700141088001000a10a40078645041a0b7c01580750c1a102c0a78259170e0bea000c00d00020014019803708c6007a000c06d04ca06bc01d80050046191400080030012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15229 : (runProg 6 (evenMask 217) (s15229,get4 s15229 0) p15229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h96 h100 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5191 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1393 u95 95),Z7133,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2621 113),Z3701⟩,⟨⟨Z249,(R Z5777 u100 100),Z249,Z249⟩,(R (R Z1733 u38 38) u42 42),(R u49 Z2932 49),(R Z4050 u76 76)⟩,⟨⟨Z590,Z6343,Z590,Z590⟩,(R Z2105 u42 42),(R u127 Z3162 127),Z4694⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6791,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,(R u102 Z2382 102),Z3394,(R (R Z4906 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5472 u87 87) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1471,Z7353,Z1471,Z1471⟩,(R (R Z2694 u100 100) u120 120),Z3762⟩,⟨⟨(R u79 Z341 79),Z5859,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1813 u100 100),(R u106 Z3001 106),(R Z4130 u87 87)⟩,⟨⟨Z688,Z6595,Z688,Z688⟩,(R u106 Z2182 106),Z3214,(R (R (R Z4741 u72 72) u76 76) u100 100)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6826,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3488,(R (R Z4973 u26 26) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5548 u26 26) u100 100) u120 120),Z88,Z88⟩,⟨(R u96 Z1527 96),Z7648,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2764,Z3847⟩,⟨⟨(R u65 Z441 65),(R Z6011 u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1896 u38 38),(R u127 Z3050 127),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u15 Z735 15),Z6713,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2248,(R u127 Z3248 127),(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R (R Z1260 u17 17) u26 26),Z6847,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2526 113),Z3553,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5613 u100 100),Z159,Z159⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7720,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2846 127),Z3884⟩,⟨⟨(R u15 Z517 15),Z6091,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u104 (R u102 Z1964 102) 104),Z3110,Z4462⟩,⟨⟨(R u15 Z765 15),Z6745,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2343,(R u127 (R u96 Z3294 96) 127),(R (R Z4825 u26 26) u72 72)⟩,⟨⟨(R Z1336 u82 82),Z6988,(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u49 (R u18 Z2545 18) 49),Z3637,(R Z5111 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5427 u26 26) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1404,Z7331,Z1404,Z1404⟩,(R u113 Z2632 113),Z3729⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5782 u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u106 (R u102 Z1755 102) 106),(R u113 Z2947 113),(R Z4070 u76 76)⟩,⟨⟨(R u15 Z622 15),Z6503,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u106 Z2113 106),(R u127 Z3166 127),(R Z4710 u120 120)⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6808,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,(R u106 Z2387 106),Z3418,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5506 u87 87) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1492,Z7361,Z1492,Z1492⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3774⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5867 u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1821,(R u106 Z3007 106),Z4174⟩,⟨⟨Z694,Z6615,Z694,Z694⟩,(R (R u106 Z2186 106) u108 108),Z3226,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6830,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,Z2467,Z3496,(R (R Z4978 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5573 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1531 86),(R Z7673 u108 108),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u102 Z2787 102),Z3859⟩,⟨⟨Z460,Z6031,Z460,Z460⟩,(R u102 Z1906 102),(R u127 Z3061 127),(R (R Z4384 u26 26) u100 100)⟩,⟨⟨(R u79 Z743 79),Z6721,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2252,(R u127 Z3254 127),(R (R Z4809 u72 72) u87 87)⟩,⟨⟨Z1283,Z6862,Z1283,Z1283⟩,(R u113 Z2530 113),Z3575,(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5648,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z7731,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,Z2870,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z531 15),Z6131,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1977,Z3119,(R Z4502 u120 120)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6768,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2351,Z3317,(R (R (R Z4865 u72 72) u100 100) u120 120)⟩,⟨⟨Z1357,Z6998,Z1357,Z1357⟩,(R u49 Z2549 49),Z3644,(R Z5149 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5431 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1433 96),Z7340,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u113 Z2636 113),Z3745⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5786 u100 100) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,Z1787,(R u113 Z2956 113),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6539,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u106 Z2167 106),Z3195,Z4720⟩,⟨⟨Z1023,Z6817,Z1023,Z1023⟩,(R u106 (R u102 Z2392 102) 106),Z3452,(R (R (R Z4956 u76 76) u87 87) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5516 u26 26),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1496 u95 95),Z7396,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2719 49),Z3816⟩,⟨⟨Z406,(R Z5872 u120 120),Z406,Z406⟩,Z1828,(R u63 Z3024 63),Z4188⟩,⟨⟨Z709,Z6667,Z709,Z709⟩,Z2193,(R u63 Z3232 63),(R (R Z4754 u26 26) u72 72)⟩,⟨⟨(R Z1150 u24 24),Z6836,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R Z2479 u40 40),Z3521,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5578 u26 26) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1538 96),(R Z7681 u108 108),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u86 Z2797 86),Z3866⟩,⟨⟨(R u106 Z492 106),Z6055,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u104 (R u102 Z1952 102) 104),Z3085,(R Z4406 u26 26)⟩,⟨⟨(R u79 Z750 79),Z6727,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2262,(R u63 Z3265 63),(R (R Z4813 u26 26) u72 72)⟩,⟨⟨Z1317,Z6881,Z1317,Z1317⟩,(R u113 Z2535 113),Z3596,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5669 u100 100) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7754 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2885 u24 24) u40 40),(R (R Z3995 u26 26) u72 72)⟩,⟨⟨(R u79 Z556 79),Z6155,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u104 Z2004 104),(R Z3123 u108 108),(R Z4576 u100 100)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z6776,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,(R (R Z2369 u38 38) u42 42),Z3324,(R (R Z4895 u72 72) u120 120)⟩,⟨⟨Z1370,Z7057,Z1370,Z1370⟩,(R u113 Z2569 113),Z3663,(R (R Z5154 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5442 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1455,Z7345,Z1455,Z1455⟩,Z2664,Z3758⟩,⟨⟨(R u15 Z309 15),Z5824,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1808,(R (R Z2988 u26 26) u42 42),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z669,Z6559,Z669,Z669⟩,(R u106 Z2172 106),Z3199,(R (R (R Z4736 u72 72) u76 76) u87 87)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6821,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u63 (R u15 Z2417 15) 63),Z3463,(R (R Z4964 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5522 u26 26) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1510,Z7631,Z1510,Z1510⟩,(R u113 Z2744 113),Z3829⟩,⟨⟨(R u1 Z426 1),Z5983,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1838,(R u63 Z3036 63),(R Z4322 u87 87)⟩,⟨⟨Z723,Z6695,Z723,Z723⟩,(R Z2238 u108 108),(R u63 Z3241 63),(R Z4766 u72 72)⟩,⟨⟨Z1235,(R Z6843 u108 108),Z1235,Z1235⟩,(R u49 Z2511 49),Z3539,(R (R (R Z5018 u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5583 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1543 86),Z7694,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u63 Z2815 63),Z3876⟩,⟨⟨(R u106 Z505 106),Z6071,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u102 Z1959 102),Z3099,Z4422⟩,⟨⟨(R u15 Z759 15),Z6736,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2318,(R u63 Z3270 63),(R (R Z4821 u26 26) u72 72)⟩,⟨⟨Z1327,Z6921,Z1327,Z1327⟩,(R u113 Z2540 113),Z3620,(R Z5100 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5767 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7788 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2926 49),(R Z4034 u72 72)⟩,⟨⟨Z581,Z6263,Z581,Z581⟩,(R u104 (R u102 Z2058 102) 104),(R u63 Z3140 63),Z4678⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z6782,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,Z2377,Z3372,(R Z4900 u72 72)⟩,⟨⟨(R Z1388 u95 95),Z7115,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2593 u82 82),Z3670,(R Z5184 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5418 u26 26) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1394,Z7167,Z1394,Z1394⟩,(R u113 Z2622 113),Z3703⟩,⟨⟨Z258,(R Z5778 u100 100),Z258,Z258⟩,(R (R Z1734 u38 38) u42 42),(R u113 Z2940 113),(R (R Z4062 u76 76) u87 87)⟩,⟨⟨Z591,Z6347,Z591,Z591⟩,(R Z2108 u42 42),(R u127 Z3163 127),Z4696⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6792,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,(R u102 Z2383 102),Z3395,(R (R Z4907 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5486 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1480,(R Z7357 u108 108),Z1480,Z1480⟩,(R (R Z2695 u84 84) u120 120),Z3763⟩,⟨⟨(R u79 Z344 79),(R Z5863 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1814 u100 100),(R u106 Z3003 106),(R Z4134 u26 26)⟩,⟨⟨Z689,Z6599,Z689,Z689⟩,(R (R u106 Z2183 106) u108 108),Z3217,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6827,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3491,(R (R Z4974 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5549 u26 26) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z7649,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R Z2775 u22 22),Z3849⟩,⟨⟨(R u65 Z449 65),Z6019,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1897,(R u127 Z3051 127),(R Z4362 u87 87)⟩,⟨⟨(R u15 Z739 15),Z6715,(R u15 Z739 15),(R u15 Z739 15)⟩,Z2249,(R u127 Z3249 127),(R (R (R Z4803 u72 72) u87 87) u100 100)⟩,⟨⟨Z1262,(R Z6851 u108 108),Z1262,Z1262⟩,(R u113 Z2527 113),Z3557,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5614 u100 100) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7724 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2849 127),Z3885⟩,⟨⟨(R u15 Z518 15),Z6095,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u104 (R u102 Z1965 102) 104),Z3112,Z4466⟩,⟨⟨(R u15 Z767 15),Z6764,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2344,(R u127 Z3296 127),(R (R Z4835 u72 72) u120 120)⟩,⟨⟨(R Z1338 u82 82),Z6989,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u49 Z2546 49),Z3639,(R (R Z5112 u26 26) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z5428 u26 26) u87 87) u120 120),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 Z1414 20),Z7332,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u113 Z2633 113),Z3733⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5783 u100 100) u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u106 (R u102 Z1756 102) 106),(R u113 Z2952 113),(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R u15 Z634 15),Z6519,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u106 Z2115 106),Z3175,Z4714⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6814,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,(R u102 Z2389 102),Z3432,(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5507 u87 87) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1493,(R Z7389 u108 108),Z1493,Z1493⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3792⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5869 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1822,(R u106 Z3010 106),Z4176⟩,⟨⟨Z695,Z6623,Z695,Z695⟩,(R (R u106 Z2188 106) u108 108),Z3227,(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6831,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R Z2476 u40 40),Z3510,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5574 u26 26) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1533,(R Z7678 u108 108),Z1533,Z1533⟩,(R u86 Z2788 86),Z3860⟩,⟨⟨Z470,Z6039,Z470,Z470⟩,Z1911,(R u127 Z3062 127),(R Z4398 u26 26)⟩,⟨⟨(R u79 Z744 79),Z6723,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2259,(R u127 Z3257 127),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨Z1285,(R Z6875 u108 108),Z1285,Z1285⟩,(R u113 Z2531 113),Z3578,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5650 u120 120),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z7736 u108 108),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R (R Z2882 u24 24) u40 40),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z550 79),Z6139,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1989,(R Z3120 u108 108),Z4506⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6769,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2352,Z3318,(R (R Z4866 u72 72) u100 100)⟩,⟨⟨Z1364,(R Z7028 u108 108),Z1364,Z1364⟩,(R u49 (R u18 Z2550 18) 49),Z3645,(R Z5151 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5439 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z7341,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2645,Z3746⟩,⟨⟨Z300,(R (R Z5787 u100 100) u120 120),Z300,Z300⟩,Z1788,(R u113 Z2958 113),(R Z4102 u76 76)⟩,⟨⟨(R u79 Z657 79),Z6547,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u106 Z2169 106),Z3196,(R Z4722 u120 120)⟩,⟨⟨Z1037,Z6818,Z1037,Z1037⟩,(R u106 Z2393 106),Z3454,(R (R Z4961 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5517 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1497 u95 95),Z7440,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2727 113),Z3817⟩,⟨⟨(R u1 Z414 1),Z5955,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1832,(R u63 Z3025 63),(R (R Z4314 u26 26) u87 87)⟩,⟨⟨Z719,(R Z6679 u108 108),Z719,Z719⟩,Z2211,(R u63 Z3234 63),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R Z1151 u24 24),Z6837,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R Z2503 u108 108),Z3524,(R (R Z5013 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5579 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1539 96),Z7688,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u102 (R u86 Z2798 86) 102),Z3868⟩,⟨⟨(R u106 Z495 106),Z6059,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u104 (R u102 Z1953 102) 104),Z3093,(R Z4408 u26 26)⟩,⟨⟨(R u79 Z751 79),Z6728,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2263 u42 42),(R u63 Z3266 63),(R (R Z4814 u26 26) u72 72)⟩,⟨⟨Z1318,Z6882,Z1318,Z1318⟩,(R u113 Z2537 113),Z3602,(R (R Z5088 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5762 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7759 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2912,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z557 79),Z6163,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u104 Z2009 104),Z3124,(R (R Z4579 u100 100) u120 120)⟩,⟨⟨Z917,Z6777,Z917,Z917⟩,(R (R Z2370 u38 38) u42 42),Z3325,(R Z4896 u72 72)⟩,⟨⟨Z1371,Z7065,Z1371,Z1371⟩,(R u113 Z2570 113),Z3665,(R Z5155 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5469 u87 87) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1464,Z7350,Z1464,Z1464⟩,(R u20 Z2665 20),Z3759⟩,⟨⟨(R u15 Z314 15),Z5828,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1809,(R (R Z2989 u26 26) u42 42),(R Z4114 u76 76)⟩,⟨⟨Z671,Z6563,Z671,Z671⟩,(R u106 Z2179 106),Z3200,(R (R (R Z4737 u26 26) u72 72) u76 76)⟩,⟨⟨(R u86 Z1058 86),Z6823,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3464,(R (R Z4965 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5528 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z7640,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,(R u113 Z2745 113),Z3830⟩,⟨⟨(R u65 Z434 65),Z5991,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1892 u38 38),(R u63 Z3037 63),(R (R Z4330 u87 87) u100 100)⟩,⟨⟨(R u15 Z728 15),Z6703,(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2240 u108 108),(R u63 Z3244 63),(R Z4767 u72 72)⟩,⟨⟨Z1247,Z6844,Z1247,Z1247⟩,(R u49 Z2518 49),Z3540,(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5584 u26 26) u120 120),Z139,Z139⟩,⟨(R u86 Z1544 86),Z7702,(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u63 Z2821 63),Z3879⟩,⟨⟨(R Z506 u76 76),Z6079,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u104 (R u102 Z1961 102) 104),Z3101,Z4450⟩,⟨⟨(R u15 Z760 15),Z6737,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2319,(R u63 Z3272 63),(R (R Z4822 u26 26) u72 72)⟩,⟨⟨Z1330,Z6928,Z1330,Z1330⟩,Z2541,Z3632,(R Z5102 u26 26)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5774 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7852,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2927 49),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z586,(R Z6275 u108 108),Z586,Z586⟩,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R u127 Z3152 127),Z4680⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6783,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u106 (R u102 Z2379 102) 106),Z3378,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R Z1389 u95 95),Z7118,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2594,Z3686,(R Z5187 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5419 u26 26) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1402 20),Z7304,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2623 113),Z3719⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5779 u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z1736 u42 42),(R u113 Z2943 113),(R (R Z4066 u26 26) u76 76)⟩,⟨⟨Z618,Z6455,Z618,Z618⟩,(R u106 Z2110 106),(R u127 Z3164 127),(R Z4698 u120 120)⟩,⟨⟨(R u20 Z978 20),Z6806,(R u20 Z978 20),(R u20 Z978 20)⟩,(R u106 (R u102 Z2385 102) 106),Z3397,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5501 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1490,Z7359,Z1490,Z1490⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3764⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5864,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R Z1815 u100 100),Z3004,Z4138⟩,⟨⟨Z690,Z6607,Z690,Z690⟩,(R (R u106 Z2184 106) u108 108),Z3220,(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u86 Z1110 86),Z6828,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3493,(R (R Z4975 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5550 u26 26) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1529 96),(R Z7655 u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R (R Z2776 u22 22) u38 38),Z3854⟩,⟨⟨(R u65 Z452 65),Z6023,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u102 Z1899 102),(R u127 Z3056 127),(R Z4366 u87 87)⟩,⟨⟨(R u15 Z741 15),Z6719,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2250,(R u127 Z3250 127),(R (R Z4807 u72 72) u87 87)⟩,⟨⟨Z1268,Z6853,Z1268,Z1268⟩,(R u113 Z2528 113),Z3559,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5616 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z7727,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R (R Z2855 u87 87) u120 120),Z3886⟩,⟨⟨(R u15 Z519 15),Z6099,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u104 (R u102 Z1966 102) 104),Z3115,Z4498⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6766,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2345,(R u127 (R u96 Z3297 96) 127),(R Z4836 u72 72)⟩,⟨⟨(R Z1339 u82 82),(R Z6996 u108 108),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u49 Z2547 49),Z3641,(R Z5113 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5429 u26 26) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1421 96),Z7333,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u113 Z2634 113),Z3735⟩,⟨⟨(R u102 Z291 102),(R Z5784 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1765,(R u113 Z2953 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u79 Z646 79),Z6527,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u106 Z2116 106),Z3177,Z4716⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z6815,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,Z2390,Z3434,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5508 u87 87),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1494 u95 95),Z7392,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2706 49),Z3810⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5870 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1826,Z3013,(R Z4178 u120 120)⟩,⟨⟨Z702,Z6627,Z702,Z702⟩,Z2189,Z3228,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6834 u108 108),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,Z2477,Z3515,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5576 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1534 86),(R Z7679 u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u102 (R u86 Z2789 86) 102),Z3861⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6043,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,Z1923,(R u127 Z3063 127),(R Z4400 u26 26)⟩,⟨⟨(R u79 Z747 79),Z6725,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2260,(R u127 Z3260 127),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨Z1286,Z6878,Z1286,Z1286⟩,(R u113 Z2532 113),Z3579,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5651 u120 120),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z7738,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z551 79),Z6147,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1990,(R Z3121 u108 108),(R Z4568 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6774 u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2358,Z3320,(R (R Z4867 u72 72) u100 100)⟩,⟨⟨Z1366,Z7031,Z1366,Z1366⟩,(R u49 (R u18 Z2551 18) 49),Z3647,(R Z5152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5440 u87 87) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1447,Z7342,Z1447,Z1447⟩,Z2647,Z3749⟩,⟨⟨(R u15 Z305 15),(R Z5788 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1789,Z2965,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z659 79),(R Z6551 u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u106 Z2170 106),Z3197,(R Z4726 u120 120)⟩,⟨⟨Z1038,Z6819,Z1038,Z1038⟩,(R u102 Z2394 102),Z3458,(R (R Z4962 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5518 u26 26) u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1499 u95 95),(R Z7448 u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2731 113),Z3823⟩,⟨⟨(R u1 Z415 1),Z5967,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1833,(R u63 Z3030 63),(R (R Z4315 u26 26) u87 87)⟩,⟨⟨Z721,(R Z6683 u108 108),Z721,Z721⟩,(R Z2236 u108 108),(R u63 Z3235 63),(R Z4763 u72 72)⟩,⟨⟨(R Z1153 u24 24),Z6838,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2509 49),Z3525,(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5581 u26 26) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z7692 u108 108),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R u102 (R u86 Z2799 86) 102),Z3874⟩,⟨⟨(R u106 Z503 106),Z6063,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u104 (R u102 Z1954 102) 104),Z3094,(R (R Z4410 u26 26) u120 120)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6730,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R Z2264 u42 42),(R u63 Z3267 63),(R (R (R Z4816 u26 26) u72 72) u100 100)⟩,⟨⟨Z1321,Z6883,Z1321,Z1321⟩,(R u113 Z2538 113),Z3603,(R Z5089 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5763 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7760 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2920 49),(R Z4002 u72 72)⟩,⟨⟨Z569,Z6243,Z569,Z569⟩,(R u104 Z2013 104),(R u63 Z3127 63),(R Z4584 u100 100)⟩,⟨⟨(R u20 Z922 20),Z6778,(R u20 Z922 20),(R u20 Z922 20)⟩,(R Z2372 u38 38),Z3326,(R Z4897 u72 72)⟩,⟨⟨Z1375,Z7107,Z1375,Z1375⟩,(R u113 Z2572 113),Z3666,(R Z5156 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1465,Z7351,Z1465,Z1465⟩,(R u20 Z2666 20),Z3760⟩,⟨⟨(R u15 Z317 15),Z5853,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1810,(R (R Z2991 u26 26) u42 42),(R Z4116 u76 76)⟩,⟨⟨Z679,Z6567,Z679,Z679⟩,(R u106 Z2180 106),Z3201,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R Z1075 u87 87),(R Z6824 u108 108),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u63 (R u15 Z2421 15) 63),Z3465,(R (R Z4966 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5546 u26 26) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z7643,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,Z2753,Z3831⟩,⟨⟨(R u65 Z437 65),Z5995,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1893 u38 38),(R u127 Z3045 127),(R Z4346 u87 87)⟩,⟨⟨(R u15 Z730 15),Z6707,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2241,(R u63 Z3245 63),(R (R (R Z4799 u26 26) u72 72) u87 87)⟩,⟨⟨Z1248,Z6845,Z1248,Z1248⟩,(R u49 (R Z2524 u17 17) 49),Z3542,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5585 u26 26) u120 120),Z141,Z141⟩,⟨(R u86 Z1546 86),Z7708,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u63 Z2824 63),Z3880⟩,⟨⟨Z512,(R Z6083 u108 108),Z512,Z512⟩,(R u104 (R u102 Z1962 102) 104),Z3106,Z4454⟩,⟨⟨(R u15 Z762 15),Z6738,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2338,(R u127 Z3291 127),(R (R (R Z4823 u26 26) u72 72) u120 120)⟩,⟨⟨Z1333,Z6929,Z1333,Z1333⟩,(R u49 Z2542 49),Z3633,(R (R Z5105 u26 26) u100 100)⟩⟩,⟨⟨⟨Z244,(R Z5775 u100 100),Z244,Z244⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2929 49),(R Z4042 u72 72)⟩,⟨⟨Z587,Z6291,Z587,Z587⟩,Z2083,(R u127 Z3153 127),Z4688⟩,⟨⟨(R Z967 u84 84),Z6785,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u106 Z2380 106),Z3380,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R Z1390 u95 95),(R Z7123 u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u49 Z2610 49),Z3697,Z5188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5421 u26 26) u87 87) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1403 20),Z7321,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2624 113),Z3726⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5780 u100 100) u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R (R Z1737 u38 38) u42 42),(R u113 Z2946 113),(R (R Z4068 u26 26) u76 76)⟩,⟨⟨(R u15 Z621 15),Z6495,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u106 Z2112 106),(R u127 Z3165 127),Z4708⟩,⟨⟨(R u20 Z980 20),Z6807,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u106 Z2386 106),Z3399,(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5504 u87 87),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1491,Z7360,Z1491,Z1491⟩,(R (R Z2697 u84 84) u100 100),Z3765⟩,⟨⟨(R Z374 u24 24),(R Z5866 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1820,(R u106 Z3005 106),Z4172⟩,⟨⟨Z691,(R Z6611 u108 108),Z691,Z691⟩,(R (R u106 Z2185 106) u108 108),Z3224,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R u86 Z1111 86),Z6829,(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2454,Z3495,(R (R (R Z4976 u26 26) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5564 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1530 96),(R Z7662 u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2778 u22 22) u38 38),Z3858⟩,⟨⟨Z459,Z6027,Z459,Z459⟩,(R u102 Z1901 102),(R u127 Z3057 127),(R Z4370 u26 26)⟩,⟨⟨(R u79 Z742 79),Z6720,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2251,(R u127 Z3253 127),(R (R Z4808 u72 72) u87 87)⟩,⟨⟨Z1274,Z6860,Z1274,Z1274⟩,(R u113 Z2529 113),Z3572,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5643,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z7730,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,Z2860,Z3959⟩,⟨⟨(R u15 Z525 15),Z6119,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u102 Z1975 102),(R Z3118 u108 108),Z4500⟩,⟨⟨(R u79 Z788 79),Z6767,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2348,(R u127 (R u96 Z3300 96) 127),(R Z4837 u72 72)⟩,⟨⟨(R Z1340 u82 82),Z6997,(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R u49 (R u18 Z2548 18) 49),Z3642,(R Z5117 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5430 u26 26) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1427 96),(R Z7338 u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2635 113),Z3742⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5785 u100 100),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,Z1786,(R u113 Z2955 113),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z647 79),Z6535,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2135,Z3194,Z4718⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6816,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R u106 (R u102 Z2391 102) 106),Z3437,(R (R (R Z4952 u26 26) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5511 u26 26) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1495 u95 95),Z7395,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2707 49),Z3813⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5871,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1827,Z3018,Z4182⟩,⟨⟨Z703,Z6659,Z703,Z703⟩,Z2191,Z3229,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z6835,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,(R Z2478 u40 40),Z3517,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5577 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z7680 u108 108),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,(R u102 Z2796 102),Z3863⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6051,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u104 (R u102 Z1951 102) 104),Z3071,(R Z4402 u26 26)⟩,⟨⟨(R u79 Z748 79),(R Z6726 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2261,(R u127 (R Z3263 u95 95) 127),(R (R Z4812 u72 72) u87 87)⟩,⟨⟨Z1287,Z6880,Z1287,Z1287⟩,(R u113 Z2533 113),Z3589,(R (R Z5054 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z5652,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7743 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z6151 u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2001 u40 40),(R Z3122 u108 108),(R Z4574 u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6775,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2364,Z3323,(R Z4894 u72 72)⟩,⟨⟨Z1369,Z7056,Z1369,Z1369⟩,(R u113 Z2568 113),Z3661,(R Z5153 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5441 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1452,Z7343,Z1452,Z1452⟩,(R u20 Z2654 20),Z3756⟩,⟨⟨(R u15 Z308 15),Z5823,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1791,(R Z2987 u26 26),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z660 79),Z6555,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u106 Z2171 106),Z3198,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6820,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u63 (R u15 Z2411 15) 63),Z3460,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5520 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1500,(R Z7592 u108 108),Z1500,Z1500⟩,(R u113 Z2739 113),Z3826⟩,⟨⟨(R u1 Z421 1),Z5981,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1834,(R u63 Z3031 63),(R Z4318 u87 87)⟩,⟨⟨Z722,(R Z6687 u108 108),Z722,Z722⟩,(R Z2237 u108 108),(R u63 Z3238 63),(R Z4764 u72 72)⟩,⟨⟨(R Z1154 u24 24),Z6839,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2510 49),Z3536,(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5582 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z7693,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R u63 Z2814 63),Z3875⟩,⟨⟨(R u106 Z504 106),Z6067,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u102 Z1957 102),Z3096,(R Z4418 u26 26)⟩,⟨⟨Z758,Z6732,Z758,Z758⟩,Z2300,(R u63 Z3269 63),(R (R Z4820 u26 26) u72 72)⟩,⟨⟨Z1324,Z6891,Z1324,Z1324⟩,(R u113 Z2539 113),Z3613,(R (R Z5092 u87 87) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5764 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7768,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2921 49),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z580,Z6255,Z580,Z580⟩,Z2029,(R u63 Z3128 63),(R Z4586 u100 100)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6781,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u106 Z2375 106),Z3327,(R Z4899 u72 72)⟩,⟨⟨Z1376,Z7108,Z1376,Z1376⟩,(R u113 Z2575 113),Z3668,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5471 u87 87) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1470,Z7352,Z1470,Z1470⟩,(R u20 Z2667 20),Z3761⟩,⟨⟨(R u15 Z320 15),Z5858,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1812 u100 100),(R u106 Z2994 106),(R Z4118 u76 76)⟩,⟨⟨Z685,(R Z6583 u108 108),Z685,Z685⟩,(R u106 Z2181 106),Z3208,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6825,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3467,(R (R (R Z4969 u26 26) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5547 u26 26) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z7647 u108 108),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,Z2755,Z3832⟩,⟨⟨(R u65 Z440 65),Z5999,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1894 u38 38),(R u127 Z3049 127),(R Z4354 u87 87)⟩,⟨⟨(R u15 Z731 15),Z6711,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2247,(R u63 Z3247 63),(R (R Z4800 u72 72) u87 87)⟩,⟨⟨(R (R Z1259 u17 17) u26 26),Z6846,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2525 113),Z3543,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5586 u26 26),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7709,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2826 63),Z3881⟩,⟨⟨(R u15 Z513 15),Z6087,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u104 (R u102 Z1963 102) 104),Z3108,(R Z4458 u120 120)⟩,⟨⟨(R u15 Z763 15),Z6744,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2342,(R u127 Z3293 127),(R (R Z4824 u26 26) u72 72)⟩,⟨⟨(R Z1335 u82 82),(R Z6977 u108 108),(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u49 Z2544 49),Z3635,(R Z5110 u26 26)⟩⟩,⟨⟨⟨Z247,(R (R Z5776 u100 100) u120 120),Z247,Z247⟩,Z1712,(R u49 Z2930 49),(R Z4046 u72 72)⟩,⟨⟨Z588,Z6311,Z588,Z588⟩,(R Z2104 u42 42),(R u127 Z3154 127),Z4690⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6790,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,(R u106 Z2381 106),Z3392,(R Z4903 u72 72)⟩,⟨⟨(R Z1392 u95 95),Z7125,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2619,Z3699,(R Z5190 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15229 ok15229)
